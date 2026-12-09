#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod graph;
mod lex;
mod macros;
mod parser;
mod prelude;
mod resolver;
mod types;

use alloc::{
    collections::{BTreeMap, BTreeSet},
    vec::Vec,
};
use daoli_kernel::{Env, KernelBudget, TaintEffect};
pub use graph::{
    encode_goal_graph, encode_goal_graph_with_guitu, prune_bundle_to_root, MAX_MODULES,
    USER_ID_FLOOR,
};
use lex::tokenize;
pub use prelude::PRELUDE_DCERT;
use types::{is_guitu_sym, stub_eff, Dec};
pub use types::{GoalError, GuituEntry, GuituKind};

pub fn encode_goal_bundle(source: &str) -> Result<Vec<u8>, GoalError> {
    encode_goal_bundle_with_guitu(source, &[])
}

pub fn encode_goal_bundle_with_guitu(
    source: &str,
    guitu: &[GuituEntry],
) -> Result<Vec<u8>, GoalError> {
    for g in guitu {
        if !is_guitu_sym(&g.symbol)
            || g.register.is_empty()
            || g.role.is_empty()
            || g.dep_tier.is_empty()
        {
            return Err(GoalError::new("E-GUITU-MISSING", g.symbol.clone()));
        }
        if g.expr.is_empty() {
            return Err(GoalError::new("E-GUITU-UNANCHORED", g.symbol.clone()));
        }
        stub_eff(g)?;
    }
    Dec {
        toks: tokenize(source)?,
        pos: 0,
        depth: 0,
        env: Env::new(),
        names: BTreeMap::new(),
        imps: BTreeMap::new(),
        offers: BTreeSet::new(),
        readings: BTreeSet::new(),
        domains: Vec::new(),
        domain_lps: Vec::new(),
        domain_scopes: Vec::new(),
        decls: Vec::new(),
        next_id: 1,
        own_taint: TaintEffect::clean_s1(),
        budget: KernelBudget::default(),
    }
    .compile(guitu)
}
