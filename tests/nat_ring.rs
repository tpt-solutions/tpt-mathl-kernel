//! Phase 2 exit (decision 2, revised): 2×2 matrix multiplication over ℕ is associative,
//! proved for all twelve entries. The kernel checks every lemma at freeze time.
//!
//! Proofs are written with named free variables (`v("a00")`), and `lam_vars` and
//! `pi_vars` turn them into de Bruijn terms. Each lemma is registered as a
//! definition, so its proof is checked by the kernel.
//!
//! `result_large_err` is allowed for the same reason as in `tests/perf.rs`: errors are
//! on the cold path, and boxing `KernelError` would not change any caller.
#![allow(clippy::result_large_err)]

use std::sync::atomic::{AtomicUsize, Ordering};

use tpt_mathl_kernel::{Definition, Expr, Kernel, KernelBuilder, KernelError};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

/// A binder name that cannot clash with any user name.
fn fresh(base: &str) -> String {
    format!("{base}#{}", COUNTER.fetch_add(1, Ordering::Relaxed))
}

/// A free variable, to be abstracted by the enclosing `lam_vars` or `pi_vars`.
fn v(name: &str) -> Expr {
    Expr::constant(format!("?{name}"))
}

fn nat() -> Expr {
    Expr::constant("Nat")
}

fn zero() -> Expr {
    Expr::constant("Nat.zero")
}

fn sc() -> Expr {
    Expr::constant("Nat.succ")
}

fn succ(e: Expr) -> Expr {
    Expr::app(sc(), e)
}

fn plus(a: Expr, b: Expr) -> Expr {
    Expr::apply(Expr::constant("plus"), [a, b])
}

fn times(a: Expr, b: Expr) -> Expr {
    Expr::apply(Expr::constant("times"), [a, b])
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::Eq {
        ty: Box::new(nat()),
        lhs: Box::new(a),
        rhs: Box::new(b),
    }
}

fn refl(a: Expr) -> Expr {
    Expr::Refl {
        ty: Box::new(nat()),
        term: Box::new(a),
    }
}

fn lc(name: &str, args: impl IntoIterator<Item = Expr>) -> Expr {
    Expr::apply(Expr::constant(name), args)
}

/// Replaces the free variables named in `names` by de Bruijn indices.
/// `depth` is the number of binders between the root and this node.
fn abs_at(e: &Expr, names: &[String], depth: usize) -> Expr {
    let go = |x: &Expr| abs_at(x, names, depth);
    match e {
        Expr::Const { name } => {
            if let Some(bare) = name.strip_prefix('?') {
                if let Some(j) = names.iter().position(|n| n == bare) {
                    return Expr::var(depth + names.len() - 1 - j);
                }
            }
            e.clone()
        }
        Expr::Var { .. } | Expr::Sort { .. } => e.clone(),
        Expr::App { func, arg } => Expr::app(go(func), go(arg)),
        Expr::Pi { domain, codomain } => Expr::pi(go(domain), abs_at(codomain, names, depth + 1)),
        Expr::Lam { domain, body } => Expr::lam(go(domain), abs_at(body, names, depth + 1)),
        Expr::Eq { ty, lhs, rhs } => Expr::Eq {
            ty: Box::new(go(ty)),
            lhs: Box::new(go(lhs)),
            rhs: Box::new(go(rhs)),
        },
        Expr::Refl { ty, term } => Expr::Refl {
            ty: Box::new(go(ty)),
            term: Box::new(go(term)),
        },
        Expr::J {
            ty,
            lhs,
            motive,
            base,
            rhs,
            proof,
        } => Expr::J {
            ty: Box::new(go(ty)),
            lhs: Box::new(go(lhs)),
            motive: Box::new(go(motive)),
            base: Box::new(go(base)),
            rhs: Box::new(go(rhs)),
            proof: Box::new(go(proof)),
        },
        other => panic!("abstraction does not handle {other:?}"),
    }
}

fn wrap(vars: &[(String, Expr)], body: Expr, mk: fn(Expr, Expr) -> Expr) -> Expr {
    let names: Vec<String> = vars.iter().map(|(n, _)| n.clone()).collect();
    let mut acc = abs_at(&body, &names, 0);
    for i in (0..vars.len()).rev() {
        acc = mk(abs_at(&vars[i].1, &names[..i], 0), acc);
    }
    acc
}

fn lam_vars(vars: &[(String, Expr)], body: Expr) -> Expr {
    wrap(vars, body, Expr::lam)
}

fn pi_vars(vars: &[(String, Expr)], body: Expr) -> Expr {
    wrap(vars, body, Expr::pi)
}

// ---------- equality combinators (each builds a J-term) ----------

/// `sym x y p : Eq y x`, from `p : Eq x y`.
fn sym(x: Expr, y: Expr, p: Expr) -> Expr {
    let (z, w) = (fresh("z"), fresh("w"));
    let motive = lam_vars(
        &[(z.clone(), nat()), (w, eq(x.clone(), v(&z)))],
        eq(v(&z), x.clone()),
    );
    Expr::J {
        ty: Box::new(nat()),
        lhs: Box::new(x.clone()),
        motive: Box::new(motive),
        base: Box::new(refl(x)),
        rhs: Box::new(y),
        proof: Box::new(p),
    }
}

/// `trans x y z p q : Eq x z`, from `p : Eq x y` and `q : Eq y z`.
fn trans(x: Expr, y: Expr, z: Expr, p: Expr, q: Expr) -> Expr {
    let (m, w) = (fresh("m"), fresh("w"));
    let motive = lam_vars(
        &[(m.clone(), nat()), (w, eq(y.clone(), v(&m)))],
        eq(x, v(&m)),
    );
    Expr::J {
        ty: Box::new(nat()),
        lhs: Box::new(y),
        motive: Box::new(motive),
        base: Box::new(p),
        rhs: Box::new(z),
        proof: Box::new(q),
    }
}

/// `ap f a b p : Eq (f a) (f b)`, from `p : Eq a b`.
fn ap(f: Expr, a: Expr, b: Expr, p: Expr) -> Expr {
    let (m, w) = (fresh("m"), fresh("w"));
    let motive = lam_vars(
        &[(m.clone(), nat()), (w, eq(a.clone(), v(&m)))],
        eq(Expr::app(f.clone(), a.clone()), Expr::app(f.clone(), v(&m))),
    );
    let base = refl(Expr::app(f, a.clone()));
    Expr::J {
        ty: Box::new(nat()),
        lhs: Box::new(a),
        motive: Box::new(motive),
        base: Box::new(base),
        rhs: Box::new(b),
        proof: Box::new(p),
    }
}

/// A unary function `λ u, body(u)` with a fresh binder.
fn lam1(body: impl Fn(Expr) -> Expr) -> Expr {
    let u = fresh("u");
    lam_vars(&[(u.clone(), nat())], body(v(&u)))
}

/// Congruence for `+` in both arguments.
fn cong_plus(x: Expr, x2: Expr, y: Expr, y2: Expr, px: Expr, py: Expr) -> Expr {
    let y_fixed = y.clone();
    trans(
        plus(x.clone(), y.clone()),
        plus(x2.clone(), y.clone()),
        plus(x2.clone(), y2.clone()),
        ap(lam1(move |u| plus(u, y_fixed.clone())), x, x2.clone(), px),
        ap(Expr::app(Expr::constant("plus"), x2), y, y2, py),
    )
}

/// Induction on ℕ over the free variable `var`.
/// `stmt(x)` is the motive body. `step(k, ih)` proves `stmt(succ k)` from `ih : stmt(k)`.
fn ind(
    var: &str,
    stmt: impl FnOnce(Expr) -> Expr,
    base: Expr,
    step: impl FnOnce(Expr, Expr) -> Expr,
) -> Expr {
    let (n, k, ih) = (fresh("n"), fresh("k"), fresh("ih"));
    let motive = lam_vars(&[(n.clone(), nat())], stmt(v(&n)));
    let minor = lam_vars(
        &[
            (k.clone(), nat()),
            (ih.clone(), Expr::app(motive.clone(), v(&k))),
        ],
        step(v(&k), v(&ih)),
    );
    Expr::apply(Expr::constant("Nat.rec"), [motive, base, minor, v(var)])
}

// ---------- the library ----------

#[derive(Default)]
struct Library {
    defs: Vec<Definition>,
}

impl Library {
    /// Registers `name : Π params, stmt := λ params, proof`. Every parameter is a ℕ.
    fn lemma(&mut self, name: &str, params: &[&str], stmt: Expr, proof: Expr) {
        let vars: Vec<(String, Expr)> = params.iter().map(|p| (p.to_string(), nat())).collect();
        self.defs.push(Definition {
            name: name.to_string(),
            ty: pi_vars(&vars, stmt),
            body: lam_vars(&vars, proof),
        });
    }
}

fn va() -> Expr {
    v("a")
}
fn vb() -> Expr {
    v("b")
}
fn vc() -> Expr {
    v("c")
}

fn build_library() -> Library {
    let mut lib = Library::default();

    // plus m n recurses on n: plus m zero = m, plus m (succ k) = succ (plus m k).
    let motive = lam_vars(&[("x".into(), nat())], nat());
    let minor = lam_vars(&[("k".into(), nat()), ("ih".into(), nat())], succ(v("ih")));
    let rec = Expr::apply(Expr::constant("Nat.rec"), [motive, v("m"), minor, v("n")]);
    lib.lemma("plus", &["m", "n"], nat(), rec);

    // times m n recurses on n: times m zero = zero, times m (succ k) = plus m (times m k).
    let motive = lam_vars(&[("x".into(), nat())], nat());
    let minor = lam_vars(
        &[("k".into(), nat()), ("ih".into(), nat())],
        plus(v("m"), v("ih")),
    );
    let rec = Expr::apply(Expr::constant("Nat.rec"), [motive, zero(), minor, v("n")]);
    lib.lemma("times", &["m", "n"], nat(), rec);

    // 0 + n = n
    lib.lemma(
        "L.pz",
        &["n"],
        eq(plus(zero(), v("n")), v("n")),
        ind(
            "n",
            |x| eq(plus(zero(), x.clone()), x),
            refl(zero()),
            |k, ih| ap(sc(), plus(zero(), k.clone()), k, ih),
        ),
    );

    // succ a + b = succ (a + b)
    lib.lemma(
        "L.ps",
        &["a", "b"],
        eq(plus(succ(va()), vb()), succ(plus(va(), vb()))),
        ind(
            "b",
            |x| eq(plus(succ(va()), x.clone()), succ(plus(va(), x))),
            refl(succ(va())),
            |k, ih| ap(sc(), plus(succ(va()), k.clone()), succ(plus(va(), k)), ih),
        ),
    );

    // a + b = b + a
    lib.lemma(
        "L.pc",
        &["a", "b"],
        eq(plus(va(), vb()), plus(vb(), va())),
        ind(
            "b",
            |x| eq(plus(va(), x.clone()), plus(x, va())),
            sym(plus(zero(), va()), va(), lc("L.pz", [va()])),
            |k, ih| {
                trans(
                    plus(va(), succ(k.clone())),
                    succ(plus(va(), k.clone())),
                    plus(succ(k.clone()), va()),
                    refl(succ(plus(va(), k.clone()))),
                    trans(
                        succ(plus(va(), k.clone())),
                        succ(plus(k.clone(), va())),
                        plus(succ(k.clone()), va()),
                        ap(sc(), plus(va(), k.clone()), plus(k.clone(), va()), ih),
                        sym(
                            plus(succ(k.clone()), va()),
                            succ(plus(k.clone(), va())),
                            lc("L.ps", [k, va()]),
                        ),
                    ),
                )
            },
        ),
    );

    // (a + b) + c = a + (b + c)
    lib.lemma(
        "L.pa",
        &["a", "b", "c"],
        eq(plus(plus(va(), vb()), vc()), plus(va(), plus(vb(), vc()))),
        ind(
            "c",
            |x| eq(plus(plus(va(), vb()), x.clone()), plus(va(), plus(vb(), x))),
            refl(plus(va(), vb())),
            |k, ih| {
                ap(
                    sc(),
                    plus(plus(va(), vb()), k.clone()),
                    plus(va(), plus(vb(), k)),
                    ih,
                )
            },
        ),
    );

    // 0 * n = 0
    lib.lemma(
        "L.tz",
        &["n"],
        eq(times(zero(), v("n")), zero()),
        ind(
            "n",
            |x| eq(times(zero(), x.clone()), zero()),
            refl(zero()),
            |k, ih| {
                trans(
                    plus(zero(), times(zero(), k.clone())),
                    plus(zero(), zero()),
                    zero(),
                    ap(
                        Expr::app(Expr::constant("plus"), zero()),
                        times(zero(), k),
                        zero(),
                        ih,
                    ),
                    refl(zero()),
                )
            },
        ),
    );

    // succ k * a = a + k * a
    lib.lemma(
        "L.tsl",
        &["k", "a"],
        eq(times(succ(v("k")), va()), plus(va(), times(v("k"), va()))),
        ind(
            "a",
            |x| {
                eq(
                    times(succ(v("k")), x.clone()),
                    plus(x.clone(), times(v("k"), x)),
                )
            },
            refl(zero()),
            |j, ih| {
                let kk = v("k");
                let t = times(kk.clone(), j.clone());
                // A0 = succ k * succ j,  A1 = succ k + (j + t),  A2 = (succ k + j) + t,
                // A3 = succ (k + j) + t,  A4 = succ (j + k) + t.
                // R0 = succ j + (k + t),  R1 = (succ j + k) + t,  R2 = A4.
                let a0 = plus(succ(kk.clone()), times(succ(kk.clone()), j.clone()));
                let a1 = plus(succ(kk.clone()), plus(j.clone(), t.clone()));
                let a2 = plus(plus(succ(kk.clone()), j.clone()), t.clone());
                let a3 = plus(succ(plus(kk.clone(), j.clone())), t.clone());
                let a4 = plus(succ(plus(j.clone(), kk.clone())), t.clone());
                let r0 = plus(succ(j.clone()), plus(kk.clone(), t.clone()));
                let r1 = plus(plus(succ(j.clone()), kk.clone()), t.clone());

                let p1 = ap(
                    Expr::app(Expr::constant("plus"), succ(kk.clone())),
                    times(succ(kk.clone()), j.clone()),
                    plus(j.clone(), t.clone()),
                    ih,
                );
                let p2 = sym(
                    a2.clone(),
                    a1.clone(),
                    lc("L.pa", [succ(kk.clone()), j.clone(), t.clone()]),
                );
                let p3 = cong_plus(
                    plus(succ(kk.clone()), j.clone()),
                    succ(plus(kk.clone(), j.clone())),
                    t.clone(),
                    t.clone(),
                    lc("L.ps", [kk.clone(), j.clone()]),
                    refl(t.clone()),
                );
                let p4 = cong_plus(
                    succ(plus(kk.clone(), j.clone())),
                    succ(plus(j.clone(), kk.clone())),
                    t.clone(),
                    t.clone(),
                    ap(
                        sc(),
                        plus(kk.clone(), j.clone()),
                        plus(j.clone(), kk.clone()),
                        lc("L.pc", [kk.clone(), j.clone()]),
                    ),
                    refl(t.clone()),
                );
                let left = trans(a0.clone(), a1.clone(), a2.clone(), p1, p2);
                let mid = trans(a2.clone(), a3.clone(), a4.clone(), p3, p4);
                let l = trans(a0.clone(), a2.clone(), a4.clone(), left, mid);

                let q1 = sym(
                    r1.clone(),
                    r0.clone(),
                    lc("L.pa", [succ(j.clone()), kk.clone(), t.clone()]),
                );
                let q2 = cong_plus(
                    plus(succ(j.clone()), kk.clone()),
                    succ(plus(j.clone(), kk.clone())),
                    t.clone(),
                    t.clone(),
                    lc("L.ps", [j.clone(), kk.clone()]),
                    refl(t.clone()),
                );
                let rchain = trans(r0.clone(), r1, a4.clone(), q1, q2);
                let rback = sym(r0.clone(), a4.clone(), rchain);
                trans(a0, a4, r0, l, rback)
            },
        ),
    );

    // a * b = b * a
    lib.lemma(
        "L.tc",
        &["a", "b"],
        eq(times(va(), vb()), times(vb(), va())),
        ind(
            "b",
            |x| eq(times(va(), x.clone()), times(x, va())),
            sym(times(zero(), va()), zero(), lc("L.tz", [va()])),
            |k, ih| {
                trans(
                    plus(va(), times(va(), k.clone())),
                    plus(va(), times(k.clone(), va())),
                    times(succ(k.clone()), va()),
                    ap(
                        Expr::app(Expr::constant("plus"), va()),
                        times(va(), k.clone()),
                        times(k.clone(), va()),
                        ih,
                    ),
                    sym(
                        times(succ(k.clone()), va()),
                        plus(va(), times(k.clone(), va())),
                        lc("L.tsl", [k, va()]),
                    ),
                )
            },
        ),
    );

    // (q + r) + s regrouped: q + (r + s) = r + (q + s)
    lib.lemma(
        "L.swap3",
        &["q", "r", "s"],
        eq(
            plus(v("q"), plus(v("r"), v("s"))),
            plus(v("r"), plus(v("q"), v("s"))),
        ),
        trans(
            plus(v("q"), plus(v("r"), v("s"))),
            plus(plus(v("q"), v("r")), v("s")),
            plus(v("r"), plus(v("q"), v("s"))),
            sym(
                plus(plus(v("q"), v("r")), v("s")),
                plus(v("q"), plus(v("r"), v("s"))),
                lc("L.pa", [v("q"), v("r"), v("s")]),
            ),
            trans(
                plus(plus(v("q"), v("r")), v("s")),
                plus(plus(v("r"), v("q")), v("s")),
                plus(v("r"), plus(v("q"), v("s"))),
                ap(
                    lam1(|u| plus(u, v("s"))),
                    plus(v("q"), v("r")),
                    plus(v("r"), v("q")),
                    lc("L.pc", [v("q"), v("r")]),
                ),
                lc("L.pa", [v("r"), v("q"), v("s")]),
            ),
        ),
    );

    // p + q + (r + s) = p + r + (q + s)
    lib.lemma(
        "L.swap4",
        &["p", "q", "r", "s"],
        eq(
            plus(plus(v("p"), v("q")), plus(v("r"), v("s"))),
            plus(plus(v("p"), v("r")), plus(v("q"), v("s"))),
        ),
        trans(
            plus(plus(v("p"), v("q")), plus(v("r"), v("s"))),
            plus(v("p"), plus(v("q"), plus(v("r"), v("s")))),
            plus(plus(v("p"), v("r")), plus(v("q"), v("s"))),
            lc("L.pa", [v("p"), v("q"), plus(v("r"), v("s"))]),
            trans(
                plus(v("p"), plus(v("q"), plus(v("r"), v("s")))),
                plus(v("p"), plus(v("r"), plus(v("q"), v("s")))),
                plus(plus(v("p"), v("r")), plus(v("q"), v("s"))),
                ap(
                    Expr::app(Expr::constant("plus"), v("p")),
                    plus(v("q"), plus(v("r"), v("s"))),
                    plus(v("r"), plus(v("q"), v("s"))),
                    lc("L.swap3", [v("q"), v("r"), v("s")]),
                ),
                sym(
                    plus(plus(v("p"), v("r")), plus(v("q"), v("s"))),
                    plus(v("p"), plus(v("r"), plus(v("q"), v("s")))),
                    lc("L.pa", [v("p"), v("r"), plus(v("q"), v("s"))]),
                ),
            ),
        ),
    );

    // a + (x + y) = x + (a + y)
    lib.lemma(
        "L.plus_swap",
        &["a", "x", "y"],
        eq(
            plus(va(), plus(v("x"), v("y"))),
            plus(v("x"), plus(va(), v("y"))),
        ),
        trans(
            plus(va(), plus(v("x"), v("y"))),
            plus(plus(va(), v("x")), v("y")),
            plus(v("x"), plus(va(), v("y"))),
            sym(
                plus(plus(va(), v("x")), v("y")),
                plus(va(), plus(v("x"), v("y"))),
                lc("L.pa", [va(), v("x"), v("y")]),
            ),
            trans(
                plus(plus(va(), v("x")), v("y")),
                plus(plus(v("x"), va()), v("y")),
                plus(v("x"), plus(va(), v("y"))),
                ap(
                    lam1(|u| plus(u, v("y"))),
                    plus(va(), v("x")),
                    plus(v("x"), va()),
                    lc("L.pc", [va(), v("x")]),
                ),
                lc("L.pa", [v("x"), va(), v("y")]),
            ),
        ),
    );

    // a * (b + c) = a * b + a * c
    lib.lemma(
        "L.dist",
        &["a", "b", "c"],
        eq(
            times(va(), plus(vb(), vc())),
            plus(times(va(), vb()), times(va(), vc())),
        ),
        ind(
            "c",
            |x| {
                eq(
                    times(va(), plus(vb(), x.clone())),
                    plus(times(va(), vb()), times(va(), x)),
                )
            },
            refl(times(va(), vb())),
            |k, ih| {
                let x_ab = times(va(), vb());
                let y_ak = times(va(), k.clone());
                trans(
                    times(va(), plus(vb(), succ(k.clone()))),
                    plus(va(), times(va(), plus(vb(), k.clone()))),
                    plus(x_ab.clone(), times(va(), succ(k.clone()))),
                    refl(plus(va(), times(va(), plus(vb(), k.clone())))),
                    trans(
                        plus(va(), times(va(), plus(vb(), k.clone()))),
                        plus(va(), plus(x_ab.clone(), y_ak.clone())),
                        plus(x_ab.clone(), times(va(), succ(k.clone()))),
                        ap(
                            Expr::app(Expr::constant("plus"), va()),
                            times(va(), plus(vb(), k.clone())),
                            plus(x_ab.clone(), y_ak),
                            ih,
                        ),
                        lc("L.plus_swap", [va(), x_ab, times(va(), k)]),
                    ),
                )
            },
        ),
    );

    // (b + c) * a = b * a + c * a
    lib.lemma(
        "L.dist_r",
        &["a", "b", "c"],
        eq(
            times(plus(vb(), vc()), va()),
            plus(times(vb(), va()), times(vc(), va())),
        ),
        trans(
            times(plus(vb(), vc()), va()),
            times(va(), plus(vb(), vc())),
            plus(times(vb(), va()), times(vc(), va())),
            lc("L.tc", [plus(vb(), vc()), va()]),
            trans(
                times(va(), plus(vb(), vc())),
                plus(times(va(), vb()), times(va(), vc())),
                plus(times(vb(), va()), times(vc(), va())),
                lc("L.dist", [va(), vb(), vc()]),
                cong_plus(
                    times(va(), vb()),
                    times(vb(), va()),
                    times(va(), vc()),
                    times(vc(), va()),
                    lc("L.tc", [va(), vb()]),
                    lc("L.tc", [va(), vc()]),
                ),
            ),
        ),
    );

    // (a * b) * c = a * (b * c)
    lib.lemma(
        "L.ta",
        &["a", "b", "c"],
        eq(
            times(times(va(), vb()), vc()),
            times(va(), times(vb(), vc())),
        ),
        ind(
            "c",
            |x| {
                eq(
                    times(times(va(), vb()), x.clone()),
                    times(va(), times(vb(), x)),
                )
            },
            refl(zero()),
            |k, ih| {
                let x_ab = times(va(), vb());
                let w = times(va(), times(vb(), k.clone()));
                let y = plus(x_ab.clone(), times(x_ab.clone(), k.clone()));
                trans(
                    times(x_ab.clone(), succ(k.clone())),
                    y.clone(),
                    times(va(), times(vb(), succ(k.clone()))),
                    refl(y.clone()),
                    trans(
                        y,
                        plus(x_ab.clone(), w.clone()),
                        times(va(), times(vb(), succ(k.clone()))),
                        ap(
                            Expr::app(Expr::constant("plus"), x_ab.clone()),
                            times(x_ab.clone(), k.clone()),
                            w.clone(),
                            ih,
                        ),
                        sym(
                            times(va(), times(vb(), succ(k.clone()))),
                            plus(x_ab, w),
                            lc("L.dist", [va(), vb(), times(vb(), k)]),
                        ),
                    ),
                )
            },
        ),
    );

    // Entries of a 2×2 product: (XY)_ik = X_i0 Y_0k + X_i1 Y_1k.
    let a = |i: usize, l: usize| v(&format!("a{i}{l}"));
    let b = |l: usize, k: usize| v(&format!("b{l}{k}"));
    let c = |k: usize, j: usize| v(&format!("c{k}{j}"));
    let params: Vec<String> = ["a", "b", "c"]
        .iter()
        .flat_map(|m| (0..2).flat_map(move |i| (0..2).map(move |j| format!("{m}{i}{j}"))))
        .collect();
    let param_refs: Vec<&str> = params.iter().map(String::as_str).collect();

    for i in 0..2 {
        for j in 0..2 {
            let p = |l: usize, k: usize| times(a(i, l), b(l, k)); // a_il * b_lk
            let ab = |k: usize| plus(p(0, k), p(1, k)); // (A·B)_ik
            let bc = |l: usize| plus(times(b(l, 0), c(0, j)), times(b(l, 1), c(1, j))); // (B·C)_lj
            // m(l,k) = a_il * b_lk * c_kj, the monomials of both sides.
            let m = |l: usize, k: usize| times(p(l, k), c(k, j));

            let lhs = plus(times(ab(0), c(0, j)), times(ab(1), c(1, j)));
            let rhs = plus(times(a(i, 0), bc(0)), times(a(i, 1), bc(1)));
            let s1_rhs = plus(plus(m(0, 0), m(1, 0)), plus(m(0, 1), m(1, 1)));
            let s2_rhs = plus(plus(m(0, 0), m(0, 1)), plus(m(1, 0), m(1, 1)));

            // Left side: expand (A·B)_ik · c_kj by right distributivity, then regroup.
            let e0 = lc("L.dist_r", [c(0, j), p(0, 0), p(1, 0)]);
            let e1 = lc("L.dist_r", [c(1, j), p(0, 1), p(1, 1)]);
            let s1 = cong_plus(
                times(ab(0), c(0, j)),
                plus(m(0, 0), m(1, 0)),
                times(ab(1), c(1, j)),
                plus(m(0, 1), m(1, 1)),
                e0,
                e1,
            );
            let s2 = lc("L.swap4", [m(0, 0), m(1, 0), m(0, 1), m(1, 1)]);

            // Right side: expand a_il · (B·C)_lj by left distributivity, and reassociate.
            let ea = |l: usize| {
                let t0 = times(a(i, l), times(b(l, 0), c(0, j)));
                let t1 = times(a(i, l), times(b(l, 1), c(1, j)));
                let d = lc(
                    "L.dist",
                    [a(i, l), times(b(l, 0), c(0, j)), times(b(l, 1), c(1, j))],
                );
                let q = cong_plus(
                    t0.clone(),
                    m(l, 0),
                    t1.clone(),
                    m(l, 1),
                    sym(m(l, 0), t0, lc("L.ta", [a(i, l), b(l, 0), c(0, j)])),
                    sym(m(l, 1), t1, lc("L.ta", [a(i, l), b(l, 1), c(1, j)])),
                );
                trans(
                    times(a(i, l), bc(l)),
                    plus(
                        times(a(i, l), times(b(l, 0), c(0, j))),
                        times(a(i, l), times(b(l, 1), c(1, j))),
                    ),
                    plus(m(l, 0), m(l, 1)),
                    d,
                    q,
                )
            };
            let s3 = sym(
                rhs.clone(),
                s2_rhs.clone(),
                cong_plus(
                    times(a(i, 0), bc(0)),
                    plus(m(0, 0), m(0, 1)),
                    times(a(i, 1), bc(1)),
                    plus(m(1, 0), m(1, 1)),
                    ea(0),
                    ea(1),
                ),
            );

            let proof = trans(
                lhs.clone(),
                s1_rhs.clone(),
                rhs.clone(),
                s1,
                trans(s1_rhs, s2_rhs, rhs.clone(), s2, s3),
            );
            lib.lemma(
                &format!("L.mat_assoc_{i}{j}"),
                &param_refs,
                eq(lhs, rhs),
                proof,
            );
        }
    }
    lib
}

/// Builds the kernel with the Nat library and the four matrix lemmas. `freeze`
/// type-checks every proof.
fn build() -> Result<Kernel, KernelError> {
    let mut kb = KernelBuilder::new();
    for d in build_library().defs {
        kb.register_definition(d);
    }
    kb.freeze()
}

#[test]
fn nat_ring_lemmas_check() {
    if let Err(e) = build() {
        panic!("a lemma failed to check: {e}");
    }
}

#[test]
fn matrix_multiplication_is_associative_over_naturals() {
    let kernel = match build() {
        Ok(k) => k,
        Err(e) => panic!("a lemma failed to check: {e}"),
    };
    for i in 0..2 {
        for j in 0..2 {
            let name = format!("L.mat_assoc_{i}{j}");
            let ty = kernel
                .type_of_constant(&name)
                .unwrap_or_else(|| panic!("{name} is registered"));
            // Twelve Nat parameters, then the equation.
            let mut arity = 0;
            let mut cur = ty;
            while let Expr::Pi { codomain, .. } = cur {
                arity += 1;
                cur = codomain;
            }
            assert_eq!(arity, 12, "{name} quantifies over the twelve entries");
            assert!(matches!(cur, Expr::Eq { .. }), "{name} states an equality");
        }
    }
}
