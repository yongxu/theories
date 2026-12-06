//! Shared kernel resource budget (DESIGN.md §1.5, K-ATK-10).
//!
//! All reduction steps, universe `IMax` branching, AST traversals, logical memory
//! allocations, and decoder nesting depth charge the exact same budget object.

use crate::error::KernelError;

#[derive(Clone, Debug)]
pub struct KernelBudget {
    pub max_steps: u64,
    pub steps: u64,
    pub max_level_branches: u64,
    pub level_branches: u64,
    pub max_traversals: u64,
    pub traversals: u64,
    pub max_alloc_bytes: u64,
    pub alloc_bytes: u64,
    pub max_depth: u32,
    pub alloc_probe: Option<fn() -> u64>,
}

impl PartialEq for KernelBudget {
    fn eq(&self, other: &Self) -> bool {
        self.max_steps == other.max_steps
            && self.steps == other.steps
            && self.max_level_branches == other.max_level_branches
            && self.level_branches == other.level_branches
            && self.max_traversals == other.max_traversals
            && self.traversals == other.traversals
            && self.max_alloc_bytes == other.max_alloc_bytes
            && self.alloc_bytes == other.alloc_bytes
            && self.max_depth == other.max_depth
    }
}

impl Eq for KernelBudget {}

impl Default for KernelBudget {
    fn default() -> Self {
        Self {
            max_steps: 200_000,
            steps: 0,
            max_level_branches: 4_096,
            level_branches: 0,
            max_traversals: 2_000_000,
            traversals: 0,
            max_alloc_bytes: 16 * 1024 * 1024,
            alloc_bytes: 0,
            max_depth: 1024,
            alloc_probe: None,
        }
    }
}

impl KernelBudget {
    pub fn tight(max_steps: u64, max_level_branches: u64, max_traversals: u64, max_depth: u32) -> Self {
        Self {
            max_steps,
            steps: 0,
            max_level_branches,
            level_branches: 0,
            max_traversals,
            traversals: 0,
            max_alloc_bytes: 4 * 1024 * 1024,
            alloc_bytes: 0,
            max_depth,
            alloc_probe: None,
        }
    }

    pub fn with_alloc_probe(mut self, probe: fn() -> u64) -> Self {
        self.alloc_probe = Some(probe);
        self
    }

    #[inline]
    pub fn charge_step(&mut self) -> Result<(), KernelError> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.max_steps {
            Err(KernelError::LimitSteps)
        } else {
            Ok(())
        }
    }

    #[inline]
    pub fn charge_level_branch(&mut self) -> Result<(), KernelError> {
        self.level_branches = self.level_branches.saturating_add(1);
        if self.level_branches > self.max_level_branches {
            Err(KernelError::LimitLevelBranch)
        } else {
            Ok(())
        }
    }

    #[inline]
    pub fn charge_traversal(&mut self) -> Result<(), KernelError> {
        self.traversals = self.traversals.saturating_add(1);
        if self.traversals > self.max_traversals {
            Err(KernelError::LimitTraversal)
        } else {
            Ok(())
        }
    }

    #[inline]
    pub fn charge_alloc(&mut self, bytes: u64) -> Result<(), KernelError> {
        if let Some(probe) = self.alloc_probe {
            if bytes > probe() {
                return Err(KernelError::LimitMemoryBudget);
            }
        }
        self.alloc_bytes = self.alloc_bytes.saturating_add(bytes);
        if self.alloc_bytes > self.max_alloc_bytes {
            Err(KernelError::LimitMemoryBudget)
        } else {
            Ok(())
        }
    }

    #[inline]
    pub fn check_depth(&self, depth: u32) -> Result<(), KernelError> {
        if depth > self.max_depth {
            Err(KernelError::LimitDepth)
        } else {
            Ok(())
        }
    }
}
