//! Decision 1: the kernel check and the arithmetic discharge are attached to one result.

use tpt_mathl_core::LogicalExpr;
use tpt_mathl_kernel::attest::{ArithmeticStep, AttestError, verify_attested};
use tpt_mathl_kernel::solver_bridge::BridgeError;
use tpt_mathl_kernel::{Expr, KernelBuilder, ProofTerm};

fn var(name: &str) -> LogicalExpr {
    LogicalExpr::Var {
        name: name.to_string(),
    }
}

fn le(lhs: LogicalExpr, rhs: LogicalExpr) -> LogicalExpr {
    LogicalExpr::Le {
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

/// `refl Nat Nat.zero : Nat.zero = Nat.zero`
fn refl_zero() -> ProofTerm {
    let nat = Expr::constant("Nat");
    let zero = Expr::constant("Nat.zero");
    ProofTerm {
        goal: Some(Expr::Eq {
            ty: Box::new(nat.clone()),
            lhs: Box::new(zero.clone()),
            rhs: Box::new(zero.clone()),
        }),
        term: Expr::Refl {
            ty: Box::new(nat),
            term: Box::new(zero),
        },
    }
}

#[test]
fn kernel_and_arithmetic_succeed_together() {
    let kernel = KernelBuilder::new()
        .freeze()
        .expect("the Nat kernel freezes");
    let steps = vec![ArithmeticStep {
        premises: vec![],
        goal: le(var("x"), var("x")),
    }];
    let attested = verify_attested(&kernel, &refl_zero(), &steps).expect("both checks pass");
    assert_eq!(attested.arithmetic.len(), 1);
    assert_eq!(attested.arithmetic[0].conjuncts, 1);
    assert_eq!(
        attested.certificate.format,
        tpt_mathl_kernel::CERTIFICATE_FORMAT
    );
}

#[test]
fn failed_arithmetic_step_is_reported_with_its_index() {
    let kernel = KernelBuilder::new()
        .freeze()
        .expect("the Nat kernel freezes");
    let steps = vec![
        ArithmeticStep {
            premises: vec![],
            goal: le(var("x"), var("x")),
        },
        ArithmeticStep {
            premises: vec![],
            goal: le(var("x"), LogicalExpr::Rational { num: 0, den: 1 }),
        },
    ];
    match verify_attested(&kernel, &refl_zero(), &steps) {
        Err(AttestError::Arithmetic {
            index: 1,
            error: BridgeError::NotProved { .. },
        }) => {}
        other => panic!("expected step 1 to be unproved, got {other:?}"),
    }
}

#[test]
fn kernel_rejection_is_reported_before_arithmetic() {
    let kernel = KernelBuilder::new()
        .freeze()
        .expect("the Nat kernel freezes");
    // Claim `Nat.zero = Nat.succ Nat.zero` with `refl`, which the kernel rejects.
    let nat = Expr::constant("Nat");
    let zero = Expr::constant("Nat.zero");
    let one = Expr::app(Expr::constant("Nat.succ"), zero.clone());
    let bad = ProofTerm {
        goal: Some(Expr::Eq {
            ty: Box::new(nat.clone()),
            lhs: Box::new(zero.clone()),
            rhs: Box::new(one),
        }),
        term: Expr::Refl {
            ty: Box::new(nat),
            term: Box::new(zero),
        },
    };
    let steps = vec![ArithmeticStep {
        premises: vec![],
        goal: le(var("x"), var("x")),
    }];
    assert!(matches!(
        verify_attested(&kernel, &bad, &steps),
        Err(AttestError::Kernel(_))
    ));
}
