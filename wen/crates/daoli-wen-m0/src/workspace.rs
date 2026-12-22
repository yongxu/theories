//! Persistent `no_std` workspace manifest (`"m0-workspace/v1"`) and replay engine.
//!
//! Tracks admitted `.wenz` sources, empirical receipt attachments, monotonic
//! `Delta::Tui` retirements, and verified evolution provenance with SHA-256
//! staleness detection and canonical deterministic JSON serialization (zero floats).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt::Write;

use daoli_wen_li::Rejection;
use daoli_wen_skin::Skin;
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::{CommitError, Delta, EpochState, FaceId, Fuel};

use crate::governance::GovState;
use crate::reality::{EmpiricalReceipt, GroundedStore, RealityError};
use crate::receipt_io::{
    hex32_lower, parse_hex_32, parse_skin_str, push_json_escaped, req_arr, req_bool, req_str,
    req_u64, JsonParser, JsonVal, ReceiptParseError,
};

pub const WORKSPACE_SCHEMA: &str = "m0-workspace/v1";

/// One `.wenz` source file tracked in a [`WorkspaceManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceSource {
    pub path: String,
    pub sha256_hex: String,
    pub skin: Skin,
}

/// One `.gwen` (General Wen) source file tracked in a [`WorkspaceManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceGwenSource {
    pub path: String,
    pub sha256_hex: String,
}

/// One empirical receipt file attached to an item in a [`WorkspaceManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceReceipt {
    pub item_name: String,
    pub path: String,
    pub sha256_hex: String,
    pub status: String,
}

/// Monotonic `Delta::Tui` retirement recorded in a [`WorkspaceManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceRetirement {
    pub old_face_hex: String,
    pub new_face_hex: String,
    pub superseded_law: String,
    pub heir_law: String,
}

/// Verified M1 evolution provenance recorded in a [`WorkspaceManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceEvolution {
    pub proposal_sha256_hex: String,
    pub old_face_hex: String,
    pub new_face_hex: String,
    pub pure_face_hex: String,
    pub referee_root_id: u32,
}

/// Persistent `"m0-workspace/v1"` workspace manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceManifest {
    pub schema: String,
    pub bootstrap_included: bool,
    pub sources: Vec<WorkspaceSource>,
    pub gwen_sources: Vec<WorkspaceGwenSource>,
    pub receipts: Vec<WorkspaceReceipt>,
    pub retirements: Vec<WorkspaceRetirement>,
    pub evolutions: Vec<WorkspaceEvolution>,
    pub governance: GovState,
}

/// Errors emitted while replaying a [`WorkspaceManifest`] into a [`GroundedStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WorkspaceError {
    Parse(ReceiptParseError),
    Reality(RealityError),
    Commit(CommitError<Rejection>),
    MissingBootstrap,
    SourceCountMismatch { expected: usize, found: usize },
    RetirementVerifyFailed { face: FaceId, heir: FaceId },
}

impl From<ReceiptParseError> for WorkspaceError {
    fn from(e: ReceiptParseError) -> Self {
        WorkspaceError::Parse(e)
    }
}

impl From<RealityError> for WorkspaceError {
    fn from(e: RealityError) -> Self {
        WorkspaceError::Reality(e)
    }
}

impl From<CommitError<Rejection>> for WorkspaceError {
    fn from(e: CommitError<Rejection>) -> Self {
        WorkspaceError::Commit(e)
    }
}

fn req_nonempty_str(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<String, ReceiptParseError> {
    let s = req_str(obj, field)?;
    if s.trim().is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field,
            detail: "must not be empty".to_string(),
        });
    }
    Ok(s.to_string())
}

fn req_hex32_lower(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<String, ReceiptParseError> {
    let s = req_str(obj, field)?;
    let bytes = parse_hex_32(s)?;
    Ok(hex32_lower(&bytes))
}

fn skin_str(skin: Skin) -> &'static str {
    match skin {
        Skin::Zh => "zh",
        Skin::En => "en",
    }
}

impl WorkspaceManifest {
    pub fn new(bootstrap_included: bool) -> Self {
        Self {
            schema: WORKSPACE_SCHEMA.to_string(),
            bootstrap_included,
            sources: Vec::new(),
            gwen_sources: Vec::new(),
            receipts: Vec::new(),
            retirements: Vec::new(),
            evolutions: Vec::new(),
            governance: GovState::default_clean(),
        }
    }

    /// Strict `"m0-workspace/v1"` JSON parser (zero floats, duplicate keys rejected).
    pub fn from_json(raw: &str) -> Result<Self, ReceiptParseError> {
        let mut parser = JsonParser::new(raw);
        let obj = parser.parse_root_object()?;
        let schema = req_str(&obj, "schema")?.to_string();
        if schema != WORKSPACE_SCHEMA {
            return Err(ReceiptParseError::UnknownSchema(schema));
        }
        let bootstrap_included = req_bool(&obj, "bootstrap_included")?;

        let raw_sources = req_arr(&obj, "sources")?;
        let mut sources = Vec::with_capacity(raw_sources.len());
        for entry in raw_sources {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "sources",
                    expected: "array of source objects",
                });
            };
            sources.push(WorkspaceSource {
                path: req_nonempty_str(m, "path")?,
                sha256_hex: req_hex32_lower(m, "sha256_hex")?,
                skin: parse_skin_str(req_str(m, "skin")?, "skin")?,
            });
        }

        let gwen_sources = match obj.get("gwen_sources") {
            None => Vec::new(),
            Some(JsonVal::Arr(raw_gwen)) => {
                let mut out = Vec::with_capacity(raw_gwen.len());
                for entry in raw_gwen {
                    let JsonVal::Obj(m) = entry else {
                        return Err(ReceiptParseError::InvalidFieldType {
                            field: "gwen_sources",
                            expected: "array of gwen source objects",
                        });
                    };
                    out.push(WorkspaceGwenSource {
                        path: req_nonempty_str(m, "path")?,
                        sha256_hex: req_hex32_lower(m, "sha256_hex")?,
                    });
                }
                out
            }
            Some(_) => {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "gwen_sources",
                    expected: "array of gwen source objects",
                });
            }
        };

        let raw_receipts = req_arr(&obj, "receipts")?;
        let mut receipts = Vec::with_capacity(raw_receipts.len());
        for entry in raw_receipts {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "receipts",
                    expected: "array of receipt objects",
                });
            };
            receipts.push(WorkspaceReceipt {
                item_name: req_nonempty_str(m, "item_name")?,
                path: req_nonempty_str(m, "path")?,
                sha256_hex: req_hex32_lower(m, "sha256_hex")?,
                status: req_nonempty_str(m, "status")?,
            });
        }

        let raw_retirements = req_arr(&obj, "retirements")?;
        let mut retirements = Vec::with_capacity(raw_retirements.len());
        for entry in raw_retirements {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "retirements",
                    expected: "array of retirement objects",
                });
            };
            retirements.push(WorkspaceRetirement {
                old_face_hex: req_hex32_lower(m, "old_face_hex")?,
                new_face_hex: req_hex32_lower(m, "new_face_hex")?,
                superseded_law: req_nonempty_str(m, "superseded_law")?,
                heir_law: req_nonempty_str(m, "heir_law")?,
            });
        }

        let raw_evolutions = req_arr(&obj, "evolutions")?;
        let mut evolutions = Vec::with_capacity(raw_evolutions.len());
        for entry in raw_evolutions {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "evolutions",
                    expected: "array of evolution objects",
                });
            };
            let root_u64 = req_u64(m, "referee_root_id")?;
            let referee_root_id =
                u32::try_from(root_u64).map_err(|_| ReceiptParseError::InvalidFieldValue {
                    field: "referee_root_id",
                    detail: format!("referee_root_id `{}` overflows u32", root_u64),
                })?;
            evolutions.push(WorkspaceEvolution {
                proposal_sha256_hex: req_hex32_lower(m, "proposal_sha256_hex")?,
                old_face_hex: req_hex32_lower(m, "old_face_hex")?,
                new_face_hex: req_hex32_lower(m, "new_face_hex")?,
                pure_face_hex: req_hex32_lower(m, "pure_face_hex")?,
                referee_root_id,
            });
        }

        let governance = match obj.get("governance") {
            None => GovState::default_clean(),
            Some(JsonVal::Obj(gov_obj)) => GovState::from_json_obj(gov_obj)?,
            Some(_) => {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "governance",
                    expected: "m0-governance/v1 object",
                });
            }
        };

        Ok(Self {
            schema,
            bootstrap_included,
            sources,
            gwen_sources,
            receipts,
            retirements,
            evolutions,
            governance,
        })
    }

    /// Canonical deterministic JSON serializer (zero floats, safe string escaping).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        out.push_str("  \"schema\": ");
        push_json_escaped(&mut out, &self.schema);
        out.push_str(",\n");
        let _ = writeln!(out, "  \"bootstrap_included\": {},", self.bootstrap_included);

        // sources
        out.push_str("  \"sources\": [");
        if !self.sources.is_empty() {
            out.push('\n');
            for (idx, src) in self.sources.iter().enumerate() {
                out.push_str("    {\n");
                out.push_str("      \"path\": ");
                push_json_escaped(&mut out, &src.path);
                out.push_str(",\n");
                out.push_str("      \"sha256_hex\": ");
                push_json_escaped(&mut out, &src.sha256_hex);
                out.push_str(",\n");
                out.push_str("      \"skin\": ");
                push_json_escaped(&mut out, skin_str(src.skin));
                out.push('\n');
                out.push_str("    }");
                if idx + 1 < self.sources.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str("  ");
        }
        out.push_str("],\n");

        // gwen_sources (omitted when empty for byte-identical legacy .wenz manifests)
        if !self.gwen_sources.is_empty() {
            out.push_str("  \"gwen_sources\": [\n");
            for (idx, src) in self.gwen_sources.iter().enumerate() {
                out.push_str("    {\n");
                out.push_str("      \"path\": ");
                push_json_escaped(&mut out, &src.path);
                out.push_str(",\n");
                out.push_str("      \"sha256_hex\": ");
                push_json_escaped(&mut out, &src.sha256_hex);
                out.push('\n');
                out.push_str("    }");
                if idx + 1 < self.gwen_sources.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str("  ],\n");
        }

        // receipts
        out.push_str("  \"receipts\": [");
        if !self.receipts.is_empty() {
            out.push('\n');
            for (idx, rc) in self.receipts.iter().enumerate() {
                out.push_str("    {\n");
                out.push_str("      \"item_name\": ");
                push_json_escaped(&mut out, &rc.item_name);
                out.push_str(",\n");
                out.push_str("      \"path\": ");
                push_json_escaped(&mut out, &rc.path);
                out.push_str(",\n");
                out.push_str("      \"sha256_hex\": ");
                push_json_escaped(&mut out, &rc.sha256_hex);
                out.push_str(",\n");
                out.push_str("      \"status\": ");
                push_json_escaped(&mut out, &rc.status);
                out.push('\n');
                out.push_str("    }");
                if idx + 1 < self.receipts.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str("  ");
        }
        out.push_str("],\n");

        // retirements
        out.push_str("  \"retirements\": [");
        if !self.retirements.is_empty() {
            out.push('\n');
            for (idx, ret) in self.retirements.iter().enumerate() {
                out.push_str("    {\n");
                out.push_str("      \"old_face_hex\": ");
                push_json_escaped(&mut out, &ret.old_face_hex);
                out.push_str(",\n");
                out.push_str("      \"new_face_hex\": ");
                push_json_escaped(&mut out, &ret.new_face_hex);
                out.push_str(",\n");
                out.push_str("      \"superseded_law\": ");
                push_json_escaped(&mut out, &ret.superseded_law);
                out.push_str(",\n");
                out.push_str("      \"heir_law\": ");
                push_json_escaped(&mut out, &ret.heir_law);
                out.push('\n');
                out.push_str("    }");
                if idx + 1 < self.retirements.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str("  ");
        }
        out.push_str("],\n");

        // evolutions
        out.push_str("  \"evolutions\": [");
        if !self.evolutions.is_empty() {
            out.push('\n');
            for (idx, ev) in self.evolutions.iter().enumerate() {
                out.push_str("    {\n");
                out.push_str("      \"proposal_sha256_hex\": ");
                push_json_escaped(&mut out, &ev.proposal_sha256_hex);
                out.push_str(",\n");
                out.push_str("      \"old_face_hex\": ");
                push_json_escaped(&mut out, &ev.old_face_hex);
                out.push_str(",\n");
                out.push_str("      \"new_face_hex\": ");
                push_json_escaped(&mut out, &ev.new_face_hex);
                out.push_str(",\n");
                out.push_str("      \"pure_face_hex\": ");
                push_json_escaped(&mut out, &ev.pure_face_hex);
                out.push_str(",\n");
                let _ = writeln!(out, "      \"referee_root_id\": {}", ev.referee_root_id);
                out.push_str("    }");
                if idx + 1 < self.evolutions.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str("  ");
        }
        out.push_str("],\n");

        // governance
        out.push_str("  \"governance\": ");
        self.governance.write_json(&mut out, 2);
        out.push('\n');
        out.push_str("}\n");
        out
    }

    /// Insert or update a tracked `.wenz` source entry by path.
    pub fn upsert_source(&mut self, source: WorkspaceSource) {
        if let Some(existing) = self.sources.iter_mut().find(|s| s.path == source.path) {
            *existing = source;
        } else {
            self.sources.push(source);
        }
    }

    /// Insert or update a tracked `.gwen` source entry by path.
    pub fn upsert_gwen_source(&mut self, source: WorkspaceGwenSource) {
        if let Some(existing) = self.gwen_sources.iter_mut().find(|s| s.path == source.path) {
            *existing = source;
        } else {
            self.gwen_sources.push(source);
        }
    }

    /// Insert or update a tracked receipt entry by `item_name`.
    pub fn upsert_receipt(&mut self, receipt: WorkspaceReceipt) {
        if let Some(existing) = self
            .receipts
            .iter_mut()
            .find(|r| r.item_name == receipt.item_name)
        {
            *existing = receipt;
        } else {
            self.receipts.push(receipt);
        }
    }

    /// Check whether a receipt file's current bytes drifted from its recorded SHA-256.
    ///
    /// Returns `Ok(Some(EmpiricalReceipt::Stale { expected_digest, actual_digest }))` on drift,
    /// or `Ok(None)` when the file hash still matches.
    pub fn check_receipt_drift(
        expected_sha256_hex: &str,
        actual_bytes: &[u8],
    ) -> Result<Option<EmpiricalReceipt>, ReceiptParseError> {
        let expected_digest = parse_hex_32(expected_sha256_hex)?;
        let actual_digest = Sha256::digest(actual_bytes);
        if actual_digest != expected_digest {
            Ok(Some(EmpiricalReceipt::Stale {
                expected_digest,
                actual_digest,
            }))
        } else {
            Ok(None)
        }
    }

    /// Replay workspace bootstrap, `.wenz` sources, and monotonic `Delta::Tui` retirements
    /// into an existing [`GroundedStore`].
    pub fn replay_into(
        &self,
        gs: &mut GroundedStore,
        bootstrap_source: Option<&str>,
        loaded_sources: &[&str],
        fuel: &mut Fuel,
    ) -> Result<(), WorkspaceError> {
        self.replay_into_with_gwen(gs, bootstrap_source, loaded_sources, &[], fuel)
    }

    /// Replay workspace bootstrap, `.wenz` sources, `.gwen` sources, and monotonic `Delta::Tui`
    /// retirements into an existing [`GroundedStore`].
    pub fn replay_into_with_gwen(
        &self,
        gs: &mut GroundedStore,
        bootstrap_source: Option<&str>,
        loaded_sources: &[&str],
        loaded_gwen_sources: &[&str],
        fuel: &mut Fuel,
    ) -> Result<(), WorkspaceError> {
        if self.bootstrap_included {
            let bs = bootstrap_source.ok_or(WorkspaceError::MissingBootstrap)?;
            gs.admit_wenz(bs, Skin::Zh, fuel)?;
        }
        if loaded_sources.len() != self.sources.len() {
            return Err(WorkspaceError::SourceCountMismatch {
                expected: self.sources.len(),
                found: loaded_sources.len(),
            });
        }
        if loaded_gwen_sources.len() != self.gwen_sources.len() {
            return Err(WorkspaceError::SourceCountMismatch {
                expected: self.gwen_sources.len(),
                found: loaded_gwen_sources.len(),
            });
        }
        for (entry, &src) in self.sources.iter().zip(loaded_sources.iter()) {
            gs.admit_wenz(src, entry.skin, fuel)?;
        }
        for &src in loaded_gwen_sources {
            let _ = gs.admit_gwen(src, fuel)?;
        }
        for ret in &self.retirements {
            let old_face = FaceId(parse_hex_32(&ret.old_face_hex)?);
            let new_face = FaceId(parse_hex_32(&ret.new_face_hex)?);
            gs.store.commit(
                Delta::Tui {
                    face: old_face,
                    heir: Some(new_face),
                },
                fuel,
            )?;
            let retired = gs
                .store
                .get(old_face)
                .ok_or(WorkspaceError::RetirementVerifyFailed {
                    face: old_face,
                    heir: new_face,
                })?;
            if retired.epoch() != (EpochState::Retired { heir: Some(new_face) }) {
                return Err(WorkspaceError::RetirementVerifyFailed {
                    face: old_face,
                    heir: new_face,
                });
            }
        }
        Ok(())
    }

    /// Convenience helper creating a fresh [`GroundedStore`] and replaying `self` into it.
    pub fn replay(
        &self,
        bootstrap_source: Option<&str>,
        loaded_sources: &[&str],
        fuel: &mut Fuel,
    ) -> Result<GroundedStore, WorkspaceError> {
        let mut gs = GroundedStore::new();
        self.replay_into(&mut gs, bootstrap_source, loaded_sources, fuel)?;
        Ok(gs)
    }
}
