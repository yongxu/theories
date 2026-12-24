//! `Level::subst` pays for the arguments it copies. Written apart from the test of the same
//! defect in `daoli-wen-li`, so that this kernel stays a second opinion.

use daoli_kernel_v2::{KernelBudget, KernelErrorV2, Level, Term};

fn budget(max_traversals: u64) -> KernelBudget {
    KernelBudget { max_traversals, ..KernelBudget::default() }
}

#[test]
fn doubling_a_level_exhausts_the_budget() {
    let twice = Term::Sort(Level::imax(Level::param(0), Level::param(0)));
    let mut b = budget(10_000);
    let mut arg = Level::one();
    let mut last = Ok(());
    for _ in 0..18 {
        match twice.subst_levels(&[arg.clone()], &mut b) {
            Ok(Term::Sort(next)) => arg = next,
            Ok(other) => panic!("a sort became {other:?}"),
            Err(e) => {
                last = Err(e);
                break;
            }
        }
    }
    assert_eq!(last, Err(KernelErrorV2::BudgetTraversalsExceeded), "2^18 nodes for 10 000 visits");
}

#[test]
fn a_copy_is_charged_by_its_size_and_checked_for_its_depth() {
    let l = Level::max(Level::param(0), Level::zero());
    let three = Level::succ(Level::succ(Level::zero()));

    let mut b = budget(5);
    assert_eq!(l.subst(&[three.clone()], &mut b), Ok(Level::max(three.clone(), Level::zero())));
    assert_eq!(b.traversals, 5);

    let mut shallow = KernelBudget { max_depth: 2, ..KernelBudget::default() };
    assert_eq!(l.subst(&[three], &mut shallow), Err(KernelErrorV2::BudgetDepthExceeded));
}
