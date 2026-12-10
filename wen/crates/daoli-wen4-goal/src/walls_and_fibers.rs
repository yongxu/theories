//! Native `daoli-kernel-v2` Four-Wall algebraic lattice (`WallTaint`) and unbounded open
//! precondition fiber structures (`PrecondExpr` / `PrecondHeader`) for `daoli-wen4-goal`.

use alloc::{string::String, vec::Vec};
use daoli_kernel_v2::{ConstId, PrecondExpr, PrecondHeader, WallTaint};

/// Full lossless L1 operator refinement signature (`立定曰<细>，细化<粗>，入…，增须…`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpenOperatorDecl {
    pub decl_id: ConstId,
    pub name: String,
    pub refines_parent: Option<String>,
    pub params: Vec<(String, String)>,
    pub precond_header: PrecondHeader,
    pub precond_expr: PrecondExpr,
    pub action_clause: String,
}

/// Lossless header for Track B Turing execution declarations (`立运曰…乃止。`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecDeclHeader {
    pub id: ConstId,
    pub name: String,
    pub params: Vec<(String, String)>,
    pub promoted_to_yong: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ChronicleNodeKind {
    EpochHeader,
    CommentaryCi,
    HearsayWen,
    StanceYuan,
    AtlasCover,
    CausalOrSandboxAction,
}

/// Lossless Track C chronicle / narrative / stance / hearsay node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChronicleNode {
    pub kind: ChronicleNodeKind,
    pub wall_taint: WallTaint,
    pub head_label: String,
    pub body: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticTrackClassification {
    TrackALogical {
        wall_taint: WallTaint,
        allows_lean_0ax_export: bool,
    },
    TrackBTuringIsolated,
    TrackCChronicleIsolated,
}

/// Classify a module's semantic track directly using native `daoli_kernel_v2::WallTaint`.
pub fn classify_declaration_track(
    taint: WallTaint,
    has_logical_goal: bool,
) -> SemanticTrackClassification {
    if taint.has_eff && !has_logical_goal {
        return SemanticTrackClassification::TrackBTuringIsolated;
    }
    if taint.has_u || !has_logical_goal {
        return SemanticTrackClassification::TrackCChronicleIsolated;
    }
    SemanticTrackClassification::TrackALogical {
        wall_taint: taint,
        allows_lean_0ax_export: taint.is_pure_s1(),
    }
}
