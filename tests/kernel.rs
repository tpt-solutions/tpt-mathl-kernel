//! Phase 1 and 2 tests: well-typed proofs verify, and known-bad terms are rejected.
//!
//! Proof terms are written with `v(depth, level)`, a variable addressed by its
//! binder level, and converted to de Bruijn indices. It is much less error-prone
//! than writing raw indices by hand.

use tpt_mathl_kernel::ast::Axiom;
use tpt_mathl_kernel::decl::{CtorDecl, Definition, InductiveDecl};
use tpt_mathl_kernel::{
    Expr, Kernel, KernelBuilder, KernelError, ProofTerm, VerificationError, normal_form,
    parse_proof_term, proof_term_to_json, propose, suggest, typecheck, verify, verify_batch,
};

// ---------- term-building helpers ----------

fn c(name: &str) -> Expr {
    Expr::constant(name)
}

fn nat() -> Expr {
    c("Nat")
}

fn zero() -> Expr {
    c("Nat.zero")
}

/// Variable bound at binder `level`, seen from `depth` enclosing binders.
fn v(depth: usize, level: usize) -> Expr {
    Expr::var(depth - 1 - level)
}

fn ap(f: Expr, args: Vec<Expr>) -> Expr {
    Expr::apply(f, args)
}

fn pi_all(doms: Vec<Expr>, body: Expr) -> Expr {
    Expr::pi_all(doms, body)
}

fn lam_all(doms: Vec<Expr>, body: Expr) -> Expr {
    doms.into_iter()
        .rev()
        .fold(body, |acc, d| Expr::lam(d, acc))
}

fn eq(ty: Expr, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Eq {
        ty: Box::new(ty),
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

fn refl(ty: Expr, term: Expr) -> Expr {
    Expr::Refl {
        ty: Box::new(ty),
        term: Box::new(term),
    }
}

fn list_of(a: Expr) -> Expr {
    ap(c("List"), vec![a])
}

// ---------- kernel setup ----------

/// `plus : Nat → Nat → Nat`, defined by recursion on the second argument.
fn plus_def() -> Definition {
    let motive = Expr::lam(nat(), nat());
    let minor_succ = Expr::lam(
        nat(),
        Expr::lam(nat(), Expr::app(c("Nat.succ"), Expr::var(0))),
    );
    let body = Expr::lam(
        nat(),
        Expr::lam(
            nat(),
            ap(c("Nat.rec"), vec![motive, v(2, 0), minor_succ, v(2, 1)]),
        ),
    );
    Definition {
        name: "plus".into(),
        ty: Expr::pi(nat(), Expr::pi(nat(), nat())),
        body,
    }
}

/// `cong : Π A B (f : A → B) a b (p : Eq A a b), Eq B (f a) (f b)`, by J.
fn cong_def() -> Definition {
    // Levels: A=0, B=1, f=2, a=3, b=4, p=5.
    let doms = vec![
        Expr::sort(0),
        Expr::sort(0),
        Expr::pi(v(2, 0), v(3, 1)),
        v(3, 0),
        v(4, 0),
        eq(v(5, 0), v(5, 3), v(5, 4)),
    ];
    let codomain = eq(
        v(6, 1),
        Expr::app(v(6, 2), v(6, 3)),
        Expr::app(v(6, 2), v(6, 4)),
    );
    let ty = pi_all(doms.clone(), codomain);

    // motive : Π (b' : A), Eq A a b' → Sort 0, written at depth 6.
    let motive = Expr::lam(
        v(6, 0),
        Expr::lam(
            eq(v(7, 0), v(7, 3), v(7, 6)),
            eq(
                v(8, 1),
                Expr::app(v(8, 2), v(8, 3)),
                Expr::app(v(8, 2), v(8, 6)),
            ),
        ),
    );
    let j = Expr::J {
        ty: Box::new(v(6, 0)),
        lhs: Box::new(v(6, 3)),
        motive: Box::new(motive),
        base: Box::new(refl(v(6, 1), Expr::app(v(6, 2), v(6, 3)))),
        rhs: Box::new(v(6, 4)),
        proof: Box::new(v(6, 5)),
    };
    Definition {
        name: "cong".into(),
        ty,
        body: lam_all(doms, j),
    }
}

/// `List A` with `nil` and `cons`, as an inductive with one parameter.
fn list_decl() -> InductiveDecl {
    InductiveDecl {
        name: "List".into(),
        params: vec![Expr::sort(0)],
        level: 0,
        ctors: vec![
            CtorDecl {
                name: "List.nil".into(),
                fields: vec![],
            },
            CtorDecl {
                name: "List.cons".into(),
                // head : A (A is Var 0 in context [A]); tail : List A (A is Var 1 in context [A, head]).
                fields: vec![Expr::var(0), list_of(Expr::var(1))],
            },
        ],
    }
}

/// `append A xs ys`, by recursion on `xs`.
fn append_def() -> Definition {
    // Levels: A=0, xs=1, ys=2, result at depth 3.
    let doms = vec![Expr::sort(0), list_of(v(1, 0)), list_of(v(2, 0))];
    let ty = pi_all(doms.clone(), list_of(v(3, 0)));

    let motive = Expr::lam(list_of(v(3, 0)), list_of(v(4, 0)));
    let minor_nil = v(3, 2);
    // Levels inside the cons minor: h=3, t=4, ih=5, at depth 6.
    let minor_cons = lam_all(
        vec![v(3, 0), list_of(v(4, 0)), list_of(v(5, 0))],
        ap(c("List.cons"), vec![v(6, 0), v(6, 3), v(6, 5)]),
    );
    let rec = ap(
        c("List.rec"),
        vec![v(3, 0), motive, minor_nil, minor_cons, v(3, 1)],
    );
    Definition {
        name: "append".into(),
        ty,
        body: lam_all(doms, rec),
    }
}

fn append(a: Expr, xs: Expr, ys: Expr) -> Expr {
    ap(c("append"), vec![a, xs, ys])
}

fn kernel() -> Kernel {
    let mut b = KernelBuilder::new();
    b.register_definition(plus_def());
    b.register_definition(cong_def());
    b.register_inductive(list_decl());
    b.register_definition(append_def());
    b.freeze().expect("the standard library must check")
}

fn plus(m: Expr, n: Expr) -> Expr {
    ap(c("plus"), vec![m, n])
}

/// `Π n, Eq Nat (plus 0 n) n`, proved by induction on `n`.
fn plus_zero_claim() -> Expr {
    let body = eq(nat(), plus(zero(), Expr::var(0)), Expr::var(0));
    Expr::pi(nat(), body)
}

fn plus_zero_proof() -> Expr {
    // motive m := Eq Nat (plus 0 m) m
    let motive = Expr::lam(nat(), eq(nat(), plus(zero(), Expr::var(0)), Expr::var(0)));
    let minor_zero = refl(nat(), zero());
    // minor_succ k ih := cong Nat Nat succ (plus 0 k) k ih
    let minor_succ = Expr::lam(
        nat(),
        Expr::lam(
            eq(nat(), plus(zero(), Expr::var(0)), Expr::var(0)),
            ap(
                c("cong"),
                vec![
                    nat(),
                    nat(),
                    c("Nat.succ"),
                    plus(zero(), v(3, 1)),
                    v(3, 1),
                    v(3, 2),
                ],
            ),
        ),
    );
    Expr::lam(
        nat(),
        ap(
            c("Nat.rec"),
            vec![motive, minor_zero, minor_succ, Expr::var(0)],
        ),
    )
}

/// `Π A xs ys zs, Eq (List A) (append (append xs ys) zs) (append xs (append ys zs))`.
fn assoc_claim() -> Expr {
    let doms = vec![
        Expr::sort(0),
        list_of(v(1, 0)),
        list_of(v(2, 0)),
        list_of(v(3, 0)),
    ];
    // Levels: A=0, xs=1, ys=2, zs=3.
    let body = eq(
        list_of(v(4, 0)),
        append(v(4, 0), append(v(4, 0), v(4, 1), v(4, 2)), v(4, 3)),
        append(v(4, 0), v(4, 1), append(v(4, 0), v(4, 2), v(4, 3))),
    );
    pi_all(doms, body)
}

fn assoc_proof() -> Expr {
    let doms = vec![
        Expr::sort(0),
        list_of(v(1, 0)),
        list_of(v(2, 0)),
        list_of(v(3, 0)),
    ];
    // Motive over xs' (level 4 inside the lambda at depth 5), with A=0, ys=2, zs=3.
    let motive = Expr::lam(
        list_of(v(4, 0)),
        eq(
            list_of(v(5, 0)),
            append(v(5, 0), append(v(5, 0), v(5, 4), v(5, 2)), v(5, 3)),
            append(v(5, 0), v(5, 4), append(v(5, 0), v(5, 2), v(5, 3))),
        ),
    );
    // nil case: both sides reduce to append ys zs.
    let minor_nil = refl(list_of(v(4, 0)), append(v(4, 0), v(4, 2), v(4, 3)));
    // cons case, levels: A=0, xs=1, ys=2, zs=3, h=4, t=5, ih=6, at depth 7.
    // Input ih : Eq (ys-side of t) ; output is cong (cons h) ih.
    let ih_ty = eq(
        list_of(v(6, 0)),
        append(v(6, 0), append(v(6, 0), v(6, 5), v(6, 2)), v(6, 3)),
        append(v(6, 0), v(6, 5), append(v(6, 0), v(6, 2), v(6, 3))),
    );
    let f = ap(c("List.cons"), vec![v(7, 0), v(7, 4)]);
    let lhs_inner = append(v(7, 0), append(v(7, 0), v(7, 5), v(7, 2)), v(7, 3));
    let rhs_inner = append(v(7, 0), v(7, 5), append(v(7, 0), v(7, 2), v(7, 3)));
    let minor_cons = lam_all(
        vec![v(4, 0), list_of(v(5, 0)), ih_ty],
        ap(
            c("cong"),
            vec![
                list_of(v(7, 0)),
                list_of(v(7, 0)),
                f,
                lhs_inner,
                rhs_inner,
                v(7, 6),
            ],
        ),
    );
    let rec = ap(
        c("List.rec"),
        vec![v(4, 0), motive, minor_nil, minor_cons, v(4, 1)],
    );
    lam_all(doms, rec)
}

fn claim(goal: Expr, term: Expr) -> ProofTerm {
    ProofTerm::with_goal(goal, term)
}

// ---------- Phase 1: well-typed terms verify ----------

#[test]
fn nat_type_checks_with_its_universe() {
    let k = kernel();
    assert_eq!(typecheck(&k, &nat()).unwrap(), Expr::sort(0));
    assert_eq!(typecheck(&k, &zero()).unwrap(), nat());
    assert_eq!(
        typecheck(&k, &c("Nat.succ")).unwrap(),
        Expr::pi(nat(), nat())
    );
}

#[test]
fn identity_on_nat_verifies() {
    let k = kernel();
    let id = Expr::lam(nat(), Expr::var(0));
    let cert = verify(&k, &ProofTerm::new(id)).unwrap();
    assert!(cert.axioms_used.is_empty());
    assert_eq!(cert.statement, Expr::pi(nat(), nat()));
}

#[test]
fn zero_plus_n_equals_n_verifies() {
    // Exit criterion for Phase 1.
    let k = kernel();
    let cert =
        verify(&k, &claim(plus_zero_claim(), plus_zero_proof())).expect("0 + n = n verifies");
    assert!(cert.axioms_used.is_empty());
}

#[test]
fn list_append_is_associative() {
    let k = kernel();
    verify(&k, &claim(assoc_claim(), assoc_proof())).expect("append associativity verifies");
}

#[test]
fn recursor_has_the_expected_type() {
    // Nat.rec : Π (P : Nat → Type0), P zero → (Π k, P k → P (succ k)) → Π n, P n
    let k = kernel();
    let ty = typecheck(&k, &c("Nat.rec")).unwrap();
    let Expr::Pi { domain, codomain } = &ty else {
        panic!("recursor is a Pi-type")
    };
    assert_eq!(**domain, Expr::pi(nat(), Expr::sort(0)));
    // Three more binders after the motive: zero case, succ case, target.
    let mut cur: &Expr = codomain;
    let mut binders = 0;
    while let Expr::Pi { codomain, .. } = cur {
        binders += 1;
        cur = codomain;
    }
    assert_eq!(binders, 3);
}

#[test]
fn plus_reduces_definitionally() {
    let k = kernel();
    let two = Expr::app(c("Nat.succ"), Expr::app(c("Nat.succ"), zero()));
    let lhs = plus(two.clone(), two);
    // Normal form is succ (succ (succ (succ zero))).
    let mut expect = zero();
    for _ in 0..4 {
        expect = Expr::app(c("Nat.succ"), expect);
    }
    assert_eq!(normal_form(&k, &lhs).unwrap(), expect);
}

#[test]
fn quotient_lift_reduces_on_mk() {
    let k = kernel();
    // rel a b := Eq Nat a b, as a Nat→Nat→Type0 relation.
    let rel = Expr::lam(nat(), Expr::lam(nat(), eq(nat(), v(2, 0), v(2, 1))));
    let quot = Expr::Quot {
        ty: Box::new(nat()),
        rel: Box::new(rel.clone()),
    };
    let id = Expr::lam(nat(), Expr::var(0));
    // proof : Π a b, rel a b → Eq Nat (id a) (id b), which is λ a b r. r.
    let proof = lam_all(
        vec![nat(), nat(), ap(rel.clone(), vec![v(2, 0), v(2, 1)])],
        v(3, 2),
    );
    let lift = Expr::QuotLift {
        ty: Box::new(nat()),
        rel: Box::new(rel.clone()),
        codomain: Box::new(nat()),
        func: Box::new(id),
        proof: Box::new(proof),
        target: Box::new(Expr::QuotMk {
            ty: Box::new(nat()),
            rel: Box::new(rel),
            term: Box::new(zero()),
        }),
    };
    assert_eq!(typecheck(&k, &quot).unwrap(), Expr::sort(0));
    verify(&k, &claim(eq(nat(), lift, zero()), refl(nat(), zero())))
        .expect("Quot.lift f h (Quot.mk a) reduces to f a");
}

#[test]
fn universe_hierarchy_is_three_levels() {
    let k = kernel();
    assert_eq!(typecheck(&k, &Expr::sort(0)).unwrap(), Expr::sort(1));
    assert_eq!(typecheck(&k, &Expr::sort(1)).unwrap(), Expr::sort(2));
    assert!(matches!(
        typecheck(&k, &Expr::sort(2)),
        Err(VerificationError::UniverseOutOfRange { .. })
    ));
}

#[test]
fn axiom_use_is_recorded_in_certificate() {
    let mut b = KernelBuilder::new();
    b.register_axiom(Axiom {
        name: "nat_inhabitant".into(),
        domain: Some("demo".into()),
        ty: nat(),
    });
    let k = b.freeze().unwrap();
    let cert = verify(&k, &ProofTerm::new(c("nat_inhabitant"))).unwrap();
    assert_eq!(cert.axioms_used, vec!["nat_inhabitant".to_string()]);
}

#[test]
fn certificates_are_deterministic() {
    let k = kernel();
    let term = claim(plus_zero_claim(), plus_zero_proof());
    let a = verify(&k, &term).unwrap();
    let b = verify(&k, &term).unwrap();
    assert_eq!(a.to_json(), b.to_json());
    assert_eq!(a.term_digest, b.term_digest);
}

// ---------- Known-bad proofs must be rejected ----------

#[test]
fn wrong_reflexivity_is_rejected() {
    let k = kernel();
    let one = Expr::app(c("Nat.succ"), zero());
    let bad = ProofTerm::with_goal(eq(nat(), zero(), one), refl(nat(), zero()));
    assert!(matches!(
        verify(&k, &bad),
        Err(VerificationError::TypeMismatch { .. })
    ));
}

#[test]
fn zero_plus_n_is_not_refl_by_computation() {
    // plus recurses on its second argument, so `plus 0 n` is stuck on a variable n.
    // `refl n` therefore cannot prove `0 + n = n`. The induction proof above is needed.
    let k = kernel();
    let goal = Expr::pi(nat(), eq(nat(), plus(zero(), v(1, 0)), v(1, 0)));
    let bad = lam_all(vec![nat()], refl(nat(), v(1, 0)));
    assert!(verify(&k, &claim(goal, bad)).is_err());
}

#[test]
fn n_plus_zero_is_refl_by_computation() {
    // The other side does reduce: plus n 0 ≡ n by ι on the second argument.
    let k = kernel();
    let goal = Expr::pi(nat(), eq(nat(), plus(v(1, 0), zero()), v(1, 0)));
    let good = lam_all(vec![nat()], refl(nat(), v(1, 0)));
    verify(&k, &claim(goal, good)).expect("n + 0 = n is refl");
}

#[test]
fn unbound_variable_is_rejected() {
    let k = kernel();
    assert!(matches!(
        verify(&k, &ProofTerm::new(Expr::var(0))),
        Err(VerificationError::UnboundVariable { .. })
    ));
}

#[test]
fn unknown_constant_is_rejected() {
    let k = kernel();
    assert!(matches!(
        verify(&k, &ProofTerm::new(c("no_such_lemma"))),
        Err(VerificationError::UnknownConstant { .. })
    ));
}

#[test]
fn applying_a_non_function_is_rejected() {
    let k = kernel();
    let bad = ap(zero(), vec![zero()]);
    assert!(matches!(
        verify(&k, &ProofTerm::new(bad)),
        Err(VerificationError::NotAFunction { .. })
    ));
}

#[test]
fn ill_typed_argument_is_rejected() {
    let k = kernel();
    // Nat.succ applied to a type.
    let bad = Expr::app(c("Nat.succ"), nat());
    assert!(matches!(
        verify(&k, &ProofTerm::new(bad)),
        Err(VerificationError::TypeMismatch { .. })
    ));
}

#[test]
fn hole_is_reported_as_unresolved_obligation() {
    let k = kernel();
    let hole = Expr::Hole {
        name: "h1".into(),
        goal: Box::new(nat()),
    };
    match verify(&k, &ProofTerm::new(hole)) {
        Err(VerificationError::UnresolvedObligation(o)) => assert_eq!(o.name, "h1"),
        other => panic!("expected an unresolved obligation, got {other:?}"),
    }
}

#[test]
fn non_positive_inductive_is_rejected_at_freeze() {
    // Bad := mk : (Bad → Nat) → Bad. Negative occurrence.
    let bad = InductiveDecl {
        name: "Bad".into(),
        params: vec![],
        level: 0,
        ctors: vec![CtorDecl {
            name: "Bad.mk".into(),
            fields: vec![Expr::pi(c("Bad"), nat())],
        }],
    };
    let mut b = KernelBuilder::new();
    b.register_inductive(bad);
    assert!(matches!(b.freeze(), Err(KernelError::NotPositive { .. })));
}

#[test]
fn oversized_field_universe_is_rejected_at_freeze() {
    // Small := mk : Type0 → Small, which lives in a universe above its level 0.
    let small = InductiveDecl {
        name: "Small".into(),
        params: vec![],
        level: 0,
        ctors: vec![CtorDecl {
            name: "Small.mk".into(),
            fields: vec![Expr::sort(0)],
        }],
    };
    let mut b = KernelBuilder::new();
    b.register_inductive(small);
    assert!(matches!(
        b.freeze(),
        Err(KernelError::UniverseTooLarge { .. })
    ));
}

#[test]
fn ill_typed_definition_is_rejected_at_freeze() {
    let mut b = KernelBuilder::new();
    b.register_definition(Definition {
        name: "bogus".into(),
        ty: nat(),
        body: Expr::sort(0),
    });
    assert!(matches!(
        b.freeze(),
        Err(KernelError::InvalidDeclaration { .. })
    ));
}

#[test]
fn cyclic_definitions_are_rejected_at_freeze() {
    let mut b = KernelBuilder::new();
    b.register_definition(Definition {
        name: "x".into(),
        ty: nat(),
        body: c("y"),
    });
    b.register_definition(Definition {
        name: "y".into(),
        ty: nat(),
        body: c("x"),
    });
    assert!(matches!(
        b.freeze(),
        Err(KernelError::DefinitionCycle { .. })
    ));
}

#[test]
fn duplicate_names_are_rejected() {
    let mut b = KernelBuilder::new();
    b.register_axiom(Axiom {
        name: "Nat".into(),
        domain: None,
        ty: Expr::sort(0),
    });
    assert!(matches!(b.freeze(), Err(KernelError::DuplicateName { .. })));
}

#[test]
fn domain_limit_is_enforced() {
    let mut b = KernelBuilder::new();
    b.set_domain_limit("ml", 1);
    for i in 0..2 {
        b.register_axiom(Axiom {
            name: format!("ax{i}"),
            domain: Some("ml".into()),
            ty: nat(),
        });
    }
    assert!(matches!(
        b.freeze(),
        Err(KernelError::DomainLimitExceeded { .. })
    ));
}

#[test]
fn ill_typed_axiom_is_rejected_at_freeze() {
    let mut b = KernelBuilder::new();
    b.register_axiom(Axiom {
        name: "bad".into(),
        domain: None,
        ty: zero(),
    });
    assert!(matches!(
        b.freeze(),
        Err(KernelError::InvalidDeclaration { .. })
    ));
}

// ---------- Phase 2: batch, search, and wire format ----------

#[test]
fn batch_preserves_input_order() {
    let k = kernel();
    let good = claim(plus_zero_claim(), plus_zero_proof());
    let bad = ProofTerm::new(Expr::var(0));
    let terms = vec![good.clone(), bad, good];
    let out = verify_batch(&k, &terms);
    assert!(out[0].is_ok());
    assert!(out[1].is_err());
    assert!(out[2].is_ok());
}

#[test]
fn propose_finds_holes_with_their_context() {
    // λ (n : Nat), ?h : Nat
    let term = Expr::lam(
        nat(),
        Expr::Hole {
            name: "h".into(),
            goal: Box::new(nat()),
        },
    );
    let obs = propose(&term);
    assert_eq!(obs.len(), 1);
    assert_eq!(obs[0].context, vec![nat()]);
}

#[test]
fn suggest_proposes_hypotheses_and_refl() {
    let k = kernel();
    let ob = tpt_mathl_kernel::Obligation {
        name: "h".into(),
        goal: eq(nat(), zero(), zero()),
        context: vec![nat()],
    };
    let out = suggest(&k, &ob).unwrap();
    assert!(out.iter().any(|p| p.term == refl(nat(), zero())));
}

#[test]
fn json_round_trip_is_lossless() {
    let term = claim(plus_zero_claim(), plus_zero_proof());
    let json = proof_term_to_json(&term);
    let back = parse_proof_term(&json).unwrap();
    assert_eq!(back, term);
}

#[test]
fn malformed_json_reports_position() {
    let err = parse_proof_term("{\"term\": ").unwrap_err();
    assert!(err.line >= 1);
    assert!(err.column >= 1);
}

#[test]
fn certificate_term_digest_is_stable_across_runs() {
    let term = ProofTerm::new(c("Nat.zero"));
    let d1 = tpt_mathl_kernel::certificate::digest(&term);
    let d2 = tpt_mathl_kernel::certificate::digest(&term);
    assert_eq!(d1, d2);
    assert_eq!(d1.len(), 16);
}

#[test]
fn library_import_adds_declarations() {
    use tpt_mathl_kernel::{Declaration, Library};
    let lib = Library {
        name: "demo".into(),
        declarations: vec![Declaration::Definition(Definition {
            name: "one".into(),
            ty: nat(),
            body: Expr::app(c("Nat.succ"), zero()),
        })],
    };
    let mut b = KernelBuilder::new();
    b.import_library(&lib).unwrap();
    let k = b.freeze().unwrap();
    verify(&k, &claim(nat(), c("one"))).unwrap();
    // Importing the same name again is rejected.
    let mut b2 = KernelBuilder::new();
    b2.import_library(&lib).unwrap();
    assert!(b2.import_library(&lib).is_err());
}

#[test]
fn typical_proof_term_is_under_10kb() {
    // Spec §7: typical proof term < 10 KB (wire size).
    let json = proof_term_to_json(&claim(plus_zero_claim(), plus_zero_proof()));
    eprintln!("0 + n = n proof: {} bytes of JSON", json.len());
    assert!(json.len() < 10 * 1024);
}
