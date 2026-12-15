import Prevention
import AnonymousBound

/-!
# FiniteRepair: Finite-Message Capacity Bounds for Revisable Preventing Rules

Combines the exact local realizability of revisable, risk-preventing rules (`Prevention`)
with finite-table compilation for both wired (`FiniteMessages`) and anonymous-feed
(`AnonymousBound`) channels:

- `Catalog H q g r ys` witnesses a finite event list covering exactly the events seen
  in the three milestone configurations `g`, `H.origin q`, and `r` (duplicates allowed).
- `wired_pair` and `anonymous_pair` compile `PairPermit` into a wired or anonymous-feed
  machine with at most `ys.length + 1` distinct messages.
- `pair_iff`, `finite_anonymous_iff`, and `finite_wired_iff` show that finite-message
  realizability at capacity `ys.length + 1` is equivalent to the semantic `Checks`,
  `Retains`, and `Separates` conditions on `PairPermit`.
- Scope limit: these results bound only abstract message-alphabet capacity; they do not
  provide or claim an autonomous learning mechanism for discovering the table or rule.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E A : Type u} {D : System S}

/-- Finite event catalog covering exactly the events occurring in `g`, `H.origin q`, or `r`
(duplicates permitted). -/
def Catalog (H : Presentation D E) (q : E) (g r : S) (ys : List E) : Prop :=
  ∀ e, e ∈ ys ↔ ∃ w, Outcomes H q g r w ∧ H.seen w e

/-- Every triple `(g, H.origin q, r)` admits a finite event catalog. -/
theorem catalog_exists (H : Presentation D E) (q : E) (g r : S) : ∃ ys, Catalog H q g r ys := by
  rcases seen_list H g with ⟨esg, hsg⟩
  rcases seen_list H (H.origin q) with ⟨esq, hsq⟩
  rcases seen_list H r with ⟨esr, hsr⟩
  refine ⟨esg ++ esq ++ esr, fun e => ?_⟩
  constructor
  · intro he
    rcases List.mem_append.mp he with hegq | her
    · rcases List.mem_append.mp hegq with heg | heq
      · exact ⟨g, Or.inl rfl, (hsg e).mp heg⟩
      · exact ⟨H.origin q, Or.inr (Or.inl rfl), (hsq e).mp heq⟩
    · exact ⟨r, Or.inr (Or.inr rfl), (hsr e).mp her⟩
  · rintro ⟨w, hw, hwe⟩
    rcases hw with rfl | rfl | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ((hsg e).mpr hwe))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ((hsq e).mpr hwe))))
    · exact List.mem_append.mpr (Or.inr ((hsr e).mpr hwe))

section

variable {H : Presentation D E} {P : A → Type u} {q : E} {g r : S} {ys : List E}

/-- Any catalog is downward closed under strict causal precedence. -/
theorem Catalog.lower (cat : Catalog H q g r ys) {d e : E} (he : e ∈ ys)
    (hd : H.net.prec d e) : d ∈ ys := by
  rcases (cat e).mp he with ⟨w, hOw, hwe⟩
  exact (cat d).mpr ⟨w, hOw, H.down w hd hwe⟩

/-- `PairPermit` over a wired channel compiles to at most `ys.length + 1` messages. -/
theorem wired_pair (L : Wiring H P) (free : E → Prop) (cat : Catalog H q g r ys) :
    SmallLocal L free (PairPermit L.channel free q g r) (ys.length + 1) :=
  small_of_patterns L free
    (fun t => ∃ d, Needed H D.root (Outcomes H q g r) d ∧ ¬ free d ∧ L.view d = t)
    ys
    (fun d hd i => cat.lower hd (L.earlier d i))
    (fun _ ⟨d, ⟨⟨w, hOw, hwd⟩, _⟩, _, hEq⟩ => ⟨d, (cat d).mpr ⟨w, hOw, hwd⟩, hEq⟩)

/-- `PairPermit` over an anonymous feed compiles to at most `ys.length + 1` messages. -/
theorem anonymous_pair (I : Feed H) (free : E → Prop) (cat : Catalog H q g r ys) :
    SmallAnonymous I free (PairPermit I.channel free q g r) (ys.length + 1) :=
  small_anonymous I free
    (fun t => ∃ d, Needed H D.root (Outcomes H q g r) d ∧ ¬ free d ∧ I.view d = t)
    ys
    (fun _ he _ hde => cat.lower he (I.earlier hde))
    (fun _ ⟨d, ⟨⟨w, hOw, hwd⟩, _⟩, _, hEq⟩ => ⟨d, (cat d).mpr ⟨w, hOw, hwd⟩, hEq⟩)

/-- Exact characterization of when `PairPermit` is both revisable and risk-preventing. -/
theorem pair_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S) (before after risk : S → Prop) :
    (Revisable H q g r before after (PairPermit L free q g r) ∧
      Prevents H q (PairPermit L free q g r) risk) ↔
      Checks H q g r before after (PairPermit L free q g r) ∧
      Retains H q (PairPermit L free q g r) ∧
      ∀ t, risk t → ¬D.Reach t (H.origin q) → Separates L free q g r t := by
  constructor
  · rintro ⟨hrev, hprev⟩
    exact (local_prevent_retaining_iff L free q g r before after risk).mp
      ⟨PairPermit L free q g r, pair_local L free q g r, hrev, hprev⟩
  · rintro ⟨hchk, hret, hsep⟩
    exact ⟨(revisable_iff H q g r before after (PairPermit L free q g r)).mpr
        ⟨pair_responsive hchk, hret⟩,
      (pair_prevents_retaining_iff L free q g r risk hret).mpr hsep⟩

/-- Exact finite-capacity realizability over an anonymous feed at bound `ys.length + 1`. -/
theorem finite_anonymous_iff (I : Feed H) (free : E → Prop) (before after risk : S → Prop)
    (cat : Catalog H q g r ys) :
    (∃ b, SmallAnonymous I free b (ys.length + 1) ∧ Revisable H q g r before after b ∧
      Prevents H q b risk) ↔
      Checks H q g r before after (PairPermit I.channel free q g r) ∧
      Retains H q (PairPermit I.channel free q g r) ∧
      ∀ t, risk t → ¬D.Reach t (H.origin q) → Separates I.channel free q g r t := by
  constructor
  · rintro ⟨b, hsmall, hrev, hprev⟩
    exact (local_prevent_retaining_iff I.channel free q g r before after risk).mp
      ⟨b, hsmall.toAnonymous, hrev, hprev⟩
  · intro h
    rcases (pair_iff I.channel free q g r before after risk).mpr h with ⟨hrev, hprev⟩
    exact ⟨PairPermit I.channel free q g r, anonymous_pair I free cat, hrev, hprev⟩

/-- Exact finite-capacity realizability over a wired channel at bound `ys.length + 1`. -/
theorem finite_wired_iff (L : Wiring H P) (free : E → Prop) (before after risk : S → Prop)
    (cat : Catalog H q g r ys) :
    (∃ b, SmallLocal L free b (ys.length + 1) ∧ Revisable H q g r before after b ∧
      Prevents H q b risk) ↔
      Checks H q g r before after (PairPermit L.channel free q g r) ∧
      Retains H q (PairPermit L.channel free q g r) ∧
      ∀ t, risk t → ¬D.Reach t (H.origin q) → Separates L.channel free q g r t := by
  constructor
  · rintro ⟨b, hsmall, hrev, hprev⟩
    exact (local_prevent_retaining_iff L.channel free q g r before after risk).mp
      ⟨b, hsmall.toLocal, hrev, hprev⟩
  · intro h
    rcases (pair_iff L.channel free q g r before after risk).mpr h with ⟨hrev, hprev⟩
    exact ⟨PairPermit L.channel free q g r, wired_pair L free cat, hrev, hprev⟩

end

end

end Intrinsic.Repair
