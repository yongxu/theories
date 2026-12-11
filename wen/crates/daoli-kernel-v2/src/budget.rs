//! Generous iterative safety guard against malformed or non-terminating inputs.
//!
//! `daoli-kernel-v2` imposes no artificial byte-size ceilings; this budget exists solely
//! to ensure deterministic termination of reduction, traversal, and decoding on adversarial
//! or malformed inputs.

use crate::error::KernelErrorV2;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelBudget {
    pub max_steps: u64,
    pub steps: u64,
    pub max_traversals: u64,
    pub traversals: u64,
    pub max_level_branches: u64,
    pub level_branches: u64,
    pub max_depth: u32,
}

impl Default for KernelBudget {
    fn default() -> Self {
        Self {
            max_steps: 2_000_000,
            steps: 0,
            max_traversals: 20_000_000,
            traversals: 0,
            max_level_branches: 16_384,
            level_branches: 0,
            max_depth: 4_096,
        }
    }
}

impl KernelBudget {
    pub fn charge_step(&mut self) -> Result<(), KernelErrorV2> {
        self.steps = self.steps.checked_add(1).ok_or(KernelErrorV2::BudgetStepsExceeded)?;
        if self.steps > self.max_steps {
            return Err(KernelErrorV2::BudgetStepsExceeded);
        }
        Ok(())
    }

    pub fn charge_traversal(&mut self) -> Result<(), KernelErrorV2> {
        self.traversals = self.traversals.checked_add(1).ok_or(KernelErrorV2::BudgetTraversalsExceeded)?;
        if self.traversals > self.max_traversals {
            return Err(KernelErrorV2::BudgetTraversalsExceeded);
        }
        Ok(())
    }

    pub fn charge_level_branch(&mut self) -> Result<(), KernelErrorV2> {
        self.level_branches = self.level_branches.checked_add(1).ok_or(KernelErrorV2::BudgetLevelBranchesExceeded)?;
        if self.level_branches > self.max_level_branches {
            return Err(KernelErrorV2::BudgetLevelBranchesExceeded);
        }
        Ok(())
    }

    pub fn check_depth(&self, depth: u32) -> Result<(), KernelErrorV2> {
        if depth > self.max_depth {
            return Err(KernelErrorV2::BudgetDepthExceeded);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_representable_charge_is_available_exactly_once() {
        let mut b = KernelBudget {
            steps: u64::MAX - 1,
            traversals: u64::MAX - 1,
            level_branches: u64::MAX - 1,
            max_steps: u64::MAX,
            max_traversals: u64::MAX,
            max_level_branches: u64::MAX,
            ..KernelBudget::default()
        };
        assert_eq!([b.charge_step(), b.charge_traversal(), b.charge_level_branch()], [Ok(()), Ok(()), Ok(())]);
        assert_eq!(
            [b.charge_step(), b.charge_traversal(), b.charge_level_branch()],
            [
                Err(KernelErrorV2::BudgetStepsExceeded),
                Err(KernelErrorV2::BudgetTraversalsExceeded),
                Err(KernelErrorV2::BudgetLevelBranchesExceeded),
            ]
        );
    }
}
