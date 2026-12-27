//! Deterministic `#![no_std]`, zero-dependency, zero-float JSON serialization
//! and canonical surface-convention hashing for `GeneralBundle`,
//! `BundleComparison`, and `DefinitionComparison`.
//!
//! Strictly orthogonal to `open-mirror-statement-review-receipt/v1`: this
//! module captures formal Wen kernel identities, wall/stratum metadata, and
//! surface notation/precedence conventions (G2 drift detection), never prose-to-
//! Lean semantic fidelity claims.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::sha256::Sha256;

use super::bundle::{
    BundleComparison, CarryNote, DefinitionComparison, DerivedRuleSnapshot, EquivalenceVerdict,
    GeneralBundle, ReadingClass, ReadingEntry, ReadingReport, StatedThing, VerifiedChapter,
};
use super::elab_bridge::FillBackReport;
use super::instances::InstanceSnapshot;
use super::notation::NotationSnapshot;
use super::precedence::{Assoc, PrecedenceSnapshot};

const SURFACE_CONV_DOMAIN_TAG: &[u8] = b"WEN_SURFACE_CONV_V1";

pub(crate) fn hex_32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

fn hash_bytes(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

fn hash_str(h: &mut Sha256, s: &str) {
    hash_bytes(h, s.as_bytes());
}

fn assoc_wire(a: Assoc) -> &'static str {
    match a {
        Assoc::Left => "Left",
        Assoc::Right => "Right",
        Assoc::NonAssoc => "NonAssoc",
    }
}

fn hash_notations(h: &mut Sha256, notations: &[NotationSnapshot]) {
    let mut sorted: Vec<&NotationSnapshot> = notations.iter().collect();
    sorted.sort();
    h.update(&(sorted.len() as u64).to_le_bytes());
    for n in sorted {
        hash_str(h, &n.kind);
        hash_str(h, &n.surface);
        hash_str(h, &n.expansion);
    }
}

fn hash_precedence(h: &mut Sha256, prec: &PrecedenceSnapshot) {
    let mut edges = prec.edges.clone();
    edges.sort();
    h.update(&(edges.len() as u64).to_le_bytes());
    for e in &edges {
        hash_str(h, &e.tighter);
        hash_str(h, &e.looser);
    }
    let mut assoc = prec.assoc.clone();
    assoc.sort();
    h.update(&(assoc.len() as u64).to_le_bytes());
    for (op, a) in &assoc {
        hash_str(h, op);
        hash_str(h, assoc_wire(*a));
    }
}

fn hash_derived_rules(h: &mut Sha256, rules: &[DerivedRuleSnapshot]) {
    let mut sorted: Vec<&DerivedRuleSnapshot> = rules.iter().collect();
    sorted.sort();
    h.update(&(sorted.len() as u64).to_le_bytes());
    for r in sorted {
        hash_str(h, &r.name);
        hash_str(h, &r.theorem);
        h.update(&(r.params.len() as u64).to_le_bytes());
        for p in &r.params {
            hash_str(h, p);
        }
        match &r.expansion {
            Some(exp) => {
                h.update(&[1]);
                hash_str(h, exp);
            }
            None => h.update(&[0]),
        }
    }
}

fn hash_implicits(h: &mut Sha256, implicits: &BTreeMap<String, Vec<bool>>) {
    h.update(&(implicits.len() as u64).to_le_bytes());
    for (name, mask) in implicits {
        hash_str(h, name);
        h.update(&(mask.len() as u64).to_le_bytes());
        for &b in mask {
            h.update(&[u8::from(b)]);
        }
    }
}

fn hash_instances(h: &mut Sha256, instances: &[InstanceSnapshot]) {
    let mut sorted: Vec<&InstanceSnapshot> = instances.iter().collect();
    sorted.sort();
    h.update(&(sorted.len() as u64).to_le_bytes());
    for inst in sorted {
        hash_str(h, &inst.name);
        hash_str(h, &inst.en_name);
        hash_str(h, &inst.class_head);
        h.update(&[u8::from(inst.reach_out)]);
        hash_str(h, &inst.signature);
    }
}

fn hash_imports(h: &mut Sha256, imports: &[String]) {
    h.update(&(imports.len() as u64).to_le_bytes());
    for s in imports {
        hash_str(h, s);
    }
}

/// Hand-encoded zero-float JSON writer (matches `daoli-verdict-wasm/src/json.rs`).
struct JsonWriter {
    out: String,
}

impl JsonWriter {
    fn new() -> Self {
        Self { out: String::new() }
    }

    fn finish(self) -> String {
        self.out
    }

    fn push_raw(&mut self, s: &str) {
        self.out.push_str(s);
    }

    fn push_bool(&mut self, b: bool) {
        self.out.push_str(if b { "true" } else { "false" });
    }

    fn push_u64(&mut self, mut n: u64) {
        if n == 0 {
            self.out.push('0');
            return;
        }
        let mut buf = [0u8; 20];
        let mut i = 0usize;
        while n > 0 {
            buf[i] = b'0' + (n % 10) as u8;
            n /= 10;
            i += 1;
        }
        while i > 0 {
            i -= 1;
            self.out.push(buf[i] as char);
        }
    }

    fn push_str(&mut self, s: &str) {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        self.out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => self.out.push_str("\\\""),
                '\\' => self.out.push_str("\\\\"),
                '\n' => self.out.push_str("\\n"),
                '\r' => self.out.push_str("\\r"),
                '\t' => self.out.push_str("\\t"),
                '\u{08}' => self.out.push_str("\\b"),
                '\u{0c}' => self.out.push_str("\\f"),
                c if (c as u32) < 0x20 => {
                    let b = c as u8;
                    self.out.push_str("\\u00");
                    self.out.push(HEX[(b >> 4) as usize] as char);
                    self.out.push(HEX[(b & 0x0F) as usize] as char);
                }
                c => self.out.push(c),
            }
        }
        self.out.push('"');
    }

    fn push_key(&mut self, first: &mut bool, key: &str) {
        if !*first {
            self.out.push(',');
        }
        *first = false;
        self.push_str(key);
        self.out.push(':');
    }

    fn push_str_slice(&mut self, items: &[String]) {
        self.out.push('[');
        for (i, s) in items.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_str(s);
        }
        self.out.push(']');
    }

    fn push_notation(&mut self, n: &NotationSnapshot) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "kind");
        self.push_str(&n.kind);
        self.push_key(&mut first, "surface");
        self.push_str(&n.surface);
        self.push_key(&mut first, "expansion");
        self.push_str(&n.expansion);
        self.push_raw("}");
    }

    fn push_notations(&mut self, notations: &[NotationSnapshot]) {
        let mut sorted: Vec<&NotationSnapshot> = notations.iter().collect();
        sorted.sort();
        self.push_raw("[");
        for (i, n) in sorted.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_notation(n);
        }
        self.push_raw("]");
    }

    fn push_precedence(&mut self, prec: &PrecedenceSnapshot) {
        let mut edges = prec.edges.clone();
        edges.sort();
        let mut assoc = prec.assoc.clone();
        assoc.sort();

        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "edges");
        self.push_raw("[");
        for (i, e) in edges.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            let mut ef = true;
            self.push_raw("{");
            self.push_key(&mut ef, "tighter");
            self.push_str(&e.tighter);
            self.push_key(&mut ef, "looser");
            self.push_str(&e.looser);
            self.push_raw("}");
        }
        self.push_raw("]");
        self.push_key(&mut first, "assoc");
        self.push_raw("[");
        for (i, (op, a)) in assoc.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_raw("[");
            self.push_str(op);
            self.out.push(',');
            self.push_str(assoc_wire(*a));
            self.push_raw("]");
        }
        self.push_raw("]}");
    }

    fn push_derived_rules(&mut self, rules: &[DerivedRuleSnapshot]) {
        let mut sorted: Vec<&DerivedRuleSnapshot> = rules.iter().collect();
        sorted.sort();
        self.push_raw("[");
        for (i, r) in sorted.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            let mut first = true;
            self.push_raw("{");
            self.push_key(&mut first, "name");
            self.push_str(&r.name);
            self.push_key(&mut first, "theorem");
            self.push_str(&r.theorem);
            self.push_key(&mut first, "params");
            self.push_str_slice(&r.params);
            self.push_key(&mut first, "expansion");
            match &r.expansion {
                Some(exp) => self.push_str(exp),
                None => self.push_raw("null"),
            }
            self.push_raw("}");
        }
        self.push_raw("]");
    }

    fn push_reading_class(&mut self, c: &ReadingClass) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "class_id");
        self.push_u64(c.class_id as u64);
        self.push_key(&mut first, "representative");
        self.push_str(&c.representative);
        self.push_key(&mut first, "groupings");
        self.push_str_slice(&c.groupings);
        self.push_raw("}");
    }

    fn push_reading_entry(&mut self, e: &ReadingEntry) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "index");
        self.push_u64(e.index as u64);
        self.push_key(&mut first, "grouping");
        self.push_str(&e.grouping);
        self.push_key(&mut first, "class_id");
        self.push_u64(e.class_id as u64);
        self.push_key(&mut first, "term_repr");
        self.push_str(&e.term_repr);
        self.push_raw("}");
    }

    fn push_reading(&mut self, r: &ReadingReport) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "total_groupings");
        self.push_u64(r.total_groupings as u64);
        self.push_key(&mut first, "all_equivalent");
        self.push_bool(r.all_equivalent);
        self.push_key(&mut first, "classes");
        self.push_raw("[");
        for (i, c) in r.classes.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_reading_class(c);
        }
        self.push_raw("]");
        self.push_key(&mut first, "entries");
        self.push_raw("[");
        for (i, e) in r.entries.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_reading_entry(e);
        }
        self.push_raw("]}");
    }

    fn push_fill_back(&mut self, f: &FillBackReport) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "theorem_name");
        self.push_str(&f.theorem_name);
        self.push_key(&mut first, "orig_name");
        self.push_str(&f.orig_name);
        self.push_key(&mut first, "gen_name");
        self.push_str(&f.gen_name);
        self.push_key(&mut first, "concrete_args");
        self.push_str_slice(&f.concrete_args);
        self.push_key(&mut first, "verified");
        self.push_bool(f.verified);
        self.push_raw("}");
    }

    fn push_implicits(&mut self, implicits: &BTreeMap<String, Vec<bool>>) {
        let mut first = true;
        self.push_raw("{");
        for (name, mask) in implicits {
            self.push_key(&mut first, name);
            self.push_raw("[");
            for (i, &b) in mask.iter().enumerate() {
                if i > 0 {
                    self.out.push(',');
                }
                self.push_bool(b);
            }
            self.push_raw("]");
        }
        self.push_raw("}");
    }

    fn push_opt_str(&mut self, s: Option<&str>) {
        match s {
            Some(s) => self.push_str(s),
            None => self.push_raw("null"),
        }
    }

    fn push_stated(&mut self, s: &StatedThing) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "name");
        self.push_str(&s.name);
        self.push_key(&mut first, "source");
        self.push_opt_str(s.source.as_deref());
        if let Some(orig) = &s.origin_chapter {
            self.push_key(&mut first, "origin_chapter");
            self.push_str(orig);
        }
        self.push_key(&mut first, "says");
        self.push_str(&s.says);
        self.push_key(&mut first, "premise");
        self.push_bool(s.premise);
        self.push_key(&mut first, "granted");
        self.push_bool(s.granted);
        self.push_key(&mut first, "remarks");
        self.push_str_slice(&s.remarks);
        self.push_raw("}");
    }

    fn push_carried(&mut self, n: &CarryNote) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "kind");
        self.push_str(&n.kind);
        self.push_key(&mut first, "name");
        self.push_str(&n.name);
        self.push_key(&mut first, "takes");
        self.push_str_slice(&n.takes);
        self.push_key(&mut first, "whole");
        self.push_str(&n.whole);
        self.push_key(&mut first, "unused");
        self.push_str_slice(&n.unused);
        self.push_key(&mut first, "restates");
        self.push_opt_str(n.restates.as_deref());
        self.push_key(&mut first, "shown_by");
        self.push_opt_str(n.shown_by.as_deref());
        self.push_key(&mut first, "posited");
        self.push_str_slice(&n.posited);
        self.push_key(&mut first, "put_in");
        self.push_bool(n.put_in);
        self.push_key(&mut first, "remarks");
        self.push_str_slice(&n.remarks);
        self.push_raw("}");
    }

    fn push_instances(&mut self, instances: &[InstanceSnapshot]) {
        let mut sorted: Vec<&InstanceSnapshot> = instances.iter().collect();
        sorted.sort();
        self.push_raw("[");
        for (i, inst) in sorted.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            let mut f = true;
            self.push_raw("{");
            self.push_key(&mut f, "name");
            self.push_str(&inst.name);
            self.push_key(&mut f, "en_name");
            self.push_str(&inst.en_name);
            self.push_key(&mut f, "class_head");
            self.push_str(&inst.class_head);
            self.push_key(&mut f, "reach_out");
            self.push_bool(inst.reach_out);
            self.push_key(&mut f, "signature");
            self.push_str(&inst.signature);
            self.push_raw("}");
        }
        self.push_raw("]");
    }

    fn push_chapter(&mut self, ch: &VerifiedChapter) {
        let mut first = true;
        self.push_raw("{");
        self.push_key(&mut first, "id");
        self.push_str(&ch.id);
        self.push_key(&mut first, "zh_label");
        self.push_str(&ch.zh_label);
        self.push_key(&mut first, "en_label");
        self.push_str(&ch.en_label);
        self.push_key(&mut first, "face_hex");
        self.push_str(&ch.face_hex);
        self.push_key(&mut first, "root_hex");
        self.push_str(&ch.root_hex);
        self.push_key(&mut first, "wall_bits");
        self.push_u64(u64::from(ch.wall_bits));
        self.push_key(&mut first, "stratum");
        self.push_u64(u64::from(ch.stratum));
        self.push_key(&mut first, "dual_edition_verified");
        self.push_bool(ch.dual_edition_verified);
        self.push_key(&mut first, "canonical_zh_wenz");
        self.push_str(&ch.canonical_zh_wenz);
        self.push_key(&mut first, "canonical_en_wenz");
        self.push_str(&ch.canonical_en_wenz);
        self.push_key(&mut first, "verbatim_chapter_source");
        self.push_str(&ch.verbatim_chapter_source);
        self.push_key(&mut first, "readings");
        self.push_raw("[");
        for (i, r) in ch.readings.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_reading(r);
        }
        self.push_raw("]");
        self.push_key(&mut first, "fill_backs");
        self.push_raw("[");
        for (i, f) in ch.fill_backs.iter().enumerate() {
            if i > 0 {
                self.out.push(',');
            }
            self.push_fill_back(f);
        }
        self.push_raw("]");
        self.push_key(&mut first, "notations_after");
        self.push_notations(&ch.notations_after);
        self.push_key(&mut first, "precedence_after");
        self.push_precedence(&ch.precedence_after);
        self.push_key(&mut first, "implicits_after");
        self.push_implicits(&ch.implicits_after);
        if !ch.instances_after.is_empty() {
            self.push_key(&mut first, "instances_after");
            self.push_instances(&ch.instances_after);
        }
        self.push_key(&mut first, "imported_chapters");
        self.push_str_slice(&ch.imported_chapters);
        if let Some(from) = &ch.carried_from {
            self.push_key(&mut first, "carried_from");
            self.push_str(from);
        }
        if !ch.stated.is_empty() {
            self.push_key(&mut first, "stated");
            self.push_raw("[");
            for (i, s) in ch.stated.iter().enumerate() {
                if i > 0 {
                    self.out.push(',');
                }
                self.push_stated(s);
            }
            self.push_raw("]");
            self.push_key(&mut first, "carried");
            self.push_raw("[");
            for (i, n) in ch.carried.iter().enumerate() {
                if i > 0 {
                    self.out.push(',');
                }
                self.push_carried(n);
            }
            self.push_raw("]");
        }
        self.push_raw("}");
    }
}

impl GeneralBundle {
    /// Canonical SHA-256 digest of all active and per-chapter surface conventions
    /// (`notations`, `precedence.{edges,assoc}`, `derived_rules`), domain-separated
    /// by `"WEN_SURFACE_CONV_V1"`, enabling O(1) G2 surface-drift detection even
    /// when `FaceId` and `RootId` are bit-identical.
    pub fn surface_conventions_sha256(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(SURFACE_CONV_DOMAIN_TAG);
        hash_notations(&mut h, &self.active_notations);
        hash_precedence(&mut h, &self.active_precedence);
        hash_derived_rules(&mut h, &self.active_derived_rules);
        if !self.active_implicits.is_empty() {
            h.update(b"IMPLICITS_V1");
            hash_implicits(&mut h, &self.active_implicits);
        }
        if !self.active_instances.is_empty() {
            h.update(b"INSTANCES_V1");
            hash_instances(&mut h, &self.active_instances);
        }
        if !self.imported_chapters.is_empty() {
            h.update(b"IMPORTS_V1");
            hash_imports(&mut h, &self.imported_chapters);
        }
        h.update(&(self.chapters.len() as u64).to_le_bytes());
        for ch in &self.chapters {
            hash_str(&mut h, &ch.id);
            hash_notations(&mut h, &ch.notations_after);
            hash_precedence(&mut h, &ch.precedence_after);
            if !ch.implicits_after.is_empty() {
                h.update(b"IMPLICITS_V1");
                hash_implicits(&mut h, &ch.implicits_after);
            }
            if !ch.instances_after.is_empty() {
                h.update(b"INSTANCES_V1");
                hash_instances(&mut h, &ch.instances_after);
            }
            if !ch.imported_chapters.is_empty() {
                h.update(b"IMPORTS_V1");
                hash_imports(&mut h, &ch.imported_chapters);
            }
            if let Some(from) = &ch.carried_from {
                h.update(b"CARRIED_FROM_V1");
                hash_str(&mut h, from);
            }
        }
        h.finalize()
    }

    /// Serialize this bundle to deterministic zero-float JSON (`"wen-general-bundle/v1"`).
    pub fn to_json(&self) -> String {
        let surface_sha = hex_32(&self.surface_conventions_sha256());
        let source_sha = hex_32(&Sha256::digest(self.verbatim_source.as_bytes()));
        let mut w = JsonWriter::new();
        let mut first = true;
        w.push_raw("{");
        w.push_key(&mut first, "schema");
        w.push_str("wen-general-bundle/v1");
        w.push_key(&mut first, "surface_conventions_sha256");
        w.push_str(&surface_sha);
        w.push_key(&mut first, "verbatim_source_sha256");
        w.push_str(&source_sha);
        w.push_key(&mut first, "verbatim_source");
        w.push_str(&self.verbatim_source);
        w.push_key(&mut first, "chapters");
        w.push_raw("[");
        for (i, ch) in self.chapters.iter().enumerate() {
            if i > 0 {
                w.out.push(',');
            }
            w.push_chapter(ch);
        }
        w.push_raw("]");
        w.push_key(&mut first, "active_notations");
        w.push_notations(&self.active_notations);
        w.push_key(&mut first, "active_precedence");
        w.push_precedence(&self.active_precedence);
        w.push_key(&mut first, "active_derived_rules");
        w.push_derived_rules(&self.active_derived_rules);
        w.push_key(&mut first, "active_implicits");
        w.push_implicits(&self.active_implicits);
        if !self.active_instances.is_empty() {
            w.push_key(&mut first, "active_instances");
            w.push_instances(&self.active_instances);
        }
        w.push_key(&mut first, "imported_chapters");
        w.push_str_slice(&self.imported_chapters);
        if !self.library_units.is_empty() {
            w.push_key(&mut first, "library_units");
            w.push_raw("[");
            for (i, u) in self.library_units.iter().enumerate() {
                if i > 0 {
                    w.out.push(',');
                }
                let mut f = true;
                w.push_raw("{");
                w.push_key(&mut f, "id");
                w.push_str(&u.id);
                w.push_key(&mut f, "face");
                w.push_str(&hex_32(&u.face.0));
                w.push_key(&mut f, "root");
                w.push_str(&hex_32(&u.root.0));
                w.push_raw("}");
            }
            w.push_raw("]");
        }
        w.push_raw("}");
        w.finish()
    }
}

impl BundleComparison {
    /// Serialize this G2 bundle comparison to deterministic zero-float JSON
    /// (`"wen-bundle-comparison/v1"`).
    pub fn to_json(&self) -> String {
        let mut w = JsonWriter::new();
        let mut first = true;
        w.push_raw("{");
        w.push_key(&mut first, "schema");
        w.push_str("wen-bundle-comparison/v1");
        w.push_key(&mut first, "same_chapter_count");
        w.push_bool(self.same_chapter_count);
        w.push_key(&mut first, "same_faces");
        w.push_bool(self.same_faces);
        w.push_key(&mut first, "same_roots");
        w.push_bool(self.same_roots);
        w.push_key(&mut first, "surface_conventions_equal");
        w.push_bool(self.surface_conventions_equal);
        w.push_key(&mut first, "kernel_identical_but_surface_divergent");
        w.push_bool(self.kernel_identical_but_surface_divergent);
        w.push_key(&mut first, "notation_diffs");
        w.push_str_slice(&self.notation_diffs);
        w.push_key(&mut first, "precedence_diffs");
        w.push_str_slice(&self.precedence_diffs);
        w.push_key(&mut first, "rule_diffs");
        w.push_str_slice(&self.rule_diffs);
        w.push_key(&mut first, "implicit_diffs");
        w.push_str_slice(&self.implicit_diffs);
        w.push_key(&mut first, "instance_diffs");
        w.push_str_slice(&self.instance_diffs);
        w.push_key(&mut first, "import_diffs");
        w.push_str_slice(&self.import_diffs);
        w.push_key(&mut first, "source_differs");
        w.push_bool(self.source_differs);
        w.push_raw("}");
        w.finish()
    }
}

impl DefinitionComparison {
    /// Serialize this G7 definition comparison to deterministic zero-float JSON
    /// (`"wen-def-comparison/v1"`). Maps `EquivalenceVerdict` onto the canonical
    /// 4-state verdict axis (`DING`/`BEI`/`WEI`) with an explicit `subkind` so
    /// finite sample agreement (`AgreedOnSamplesOnly`) NEVER masquerades as
    /// `DING` or `QUE`.
    pub fn to_json(&self) -> String {
        let mut w = JsonWriter::new();
        let mut first = true;
        w.push_raw("{");
        w.push_key(&mut first, "schema");
        w.push_str("wen-def-comparison/v1");
        w.push_key(&mut first, "name_a");
        w.push_str(&self.name_a);
        w.push_key(&mut first, "name_b");
        w.push_str(&self.name_b);
        match &self.verdict {
            EquivalenceVerdict::DefinitionallyEquivalent => {
                w.push_key(&mut first, "verdict");
                w.push_str("DING");
                w.push_key(&mut first, "verdict_zh");
                w.push_str("定");
                w.push_key(&mut first, "subkind");
                w.push_str("DefinitionallyEquivalent");
            }
            EquivalenceVerdict::PropositionallyEquivalent { proof_theorem } => {
                w.push_key(&mut first, "verdict");
                w.push_str("DING");
                w.push_key(&mut first, "verdict_zh");
                w.push_str("定");
                w.push_key(&mut first, "subkind");
                w.push_str("PropositionallyEquivalent");
                w.push_key(&mut first, "proof_theorem");
                w.push_str(proof_theorem);
            }
            EquivalenceVerdict::WitnessedDivergence {
                witness,
                lhs_whnf,
                rhs_whnf,
            } => {
                w.push_key(&mut first, "verdict");
                w.push_str("BEI");
                w.push_key(&mut first, "verdict_zh");
                w.push_str("悖");
                w.push_key(&mut first, "subkind");
                w.push_str("WitnessedDivergence");
                w.push_key(&mut first, "witness");
                w.push_str(witness);
                w.push_key(&mut first, "lhs_whnf");
                w.push_str(lhs_whnf);
                w.push_key(&mut first, "rhs_whnf");
                w.push_str(rhs_whnf);
            }
            EquivalenceVerdict::Unresolved {
                sample,
                lhs_whnf,
                rhs_whnf,
            } => {
                w.push_key(&mut first, "verdict");
                w.push_str("WEI");
                w.push_key(&mut first, "verdict_zh");
                w.push_str("未");
                w.push_key(&mut first, "subkind");
                w.push_str("Unresolved");
                w.push_key(&mut first, "sample");
                w.push_str(sample);
                w.push_key(&mut first, "lhs_whnf");
                w.push_str(lhs_whnf);
                w.push_key(&mut first, "rhs_whnf");
                w.push_str(rhs_whnf);
            }
            EquivalenceVerdict::AgreedOnSamplesOnly { tested_count } => {
                w.push_key(&mut first, "verdict");
                w.push_str("WEI");
                w.push_key(&mut first, "verdict_zh");
                w.push_str("未");
                w.push_key(&mut first, "subkind");
                w.push_str("AgreedOnSamplesOnly");
                w.push_key(&mut first, "tested_count");
                w.push_u64(*tested_count as u64);
            }
        }
        w.push_raw("}");
        w.finish()
    }
}
