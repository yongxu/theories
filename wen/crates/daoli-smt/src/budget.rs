//! Resource-bounded SMT error & budget tracking (zero floats, zero unbounded loops).

use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SmtError {
    BudgetExceeded(&'static str),
    SchemaInvalid(&'static str),
    Unsupported(&'static str),
    DivByZero,
    CertError(&'static str),
}

impl SmtError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::BudgetExceeded(s)
            | Self::SchemaInvalid(s)
            | Self::Unsupported(s)
            | Self::CertError(s) => s,
            Self::DivByZero => "COMPILE_ERROR:DIV_ZERO",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResidualObligation {
    pub reason: String,
    pub operators: Vec<String>,
    pub variables: Vec<String>,
    pub residual_exprs: Vec<String>,
    pub lean_stub: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SolverBudget {
    pub max_decisions: u64,
    pub max_pivots: u64,
    pub max_propagations: u64,
    pub max_euf_steps: u64,
    pub max_ast_nodes: u64,
    pub max_depth: u32,
    pub used_decisions: u64,
    pub used_pivots: u64,
    pub used_propagations: u64,
    pub used_euf_steps: u64,
    pub used_ast_nodes: u64,
}

impl Default for SolverBudget {
    fn default() -> Self {
        Self {
            max_decisions: 16_384,
            max_pivots: 65_536,
            max_propagations: 262_144,
            max_euf_steps: 65_536,
            max_ast_nodes: 65_536,
            max_depth: 256,
            used_decisions: 0,
            used_pivots: 0,
            used_propagations: 0,
            used_euf_steps: 0,
            used_ast_nodes: 0,
        }
    }
}

impl SolverBudget {
    pub fn charge_decision(&mut self) -> Result<(), SmtError> {
        if self.used_decisions >= self.max_decisions {
            return Err(SmtError::BudgetExceeded("E-LIMIT:SMT_DECISIONS"));
        }
        self.used_decisions += 1;
        Ok(())
    }

    pub fn charge_pivot(&mut self) -> Result<(), SmtError> {
        if self.used_pivots >= self.max_pivots {
            return Err(SmtError::BudgetExceeded("E-LIMIT:SMT_PIVOTS"));
        }
        self.used_pivots += 1;
        Ok(())
    }

    pub fn charge_propagation(&mut self) -> Result<(), SmtError> {
        if self.used_propagations >= self.max_propagations {
            return Err(SmtError::BudgetExceeded("E-LIMIT:SMT_PROPAGATIONS"));
        }
        self.used_propagations += 1;
        Ok(())
    }

    pub fn charge_euf(&mut self) -> Result<(), SmtError> {
        if self.used_euf_steps >= self.max_euf_steps {
            return Err(SmtError::BudgetExceeded("E-LIMIT:SMT_EUF"));
        }
        self.used_euf_steps += 1;
        Ok(())
    }

    pub fn charge_ast(&mut self, depth: u32) -> Result<(), SmtError> {
        if depth > self.max_depth {
            return Err(SmtError::BudgetExceeded("E-LIMIT:DEPTH"));
        }
        if self.used_ast_nodes >= self.max_ast_nodes {
            return Err(SmtError::BudgetExceeded("E-LIMIT:AST_NODES"));
        }
        self.used_ast_nodes += 1;
        Ok(())
    }
}
