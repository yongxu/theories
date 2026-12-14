/-
一般历史拼接等价关系的构造（纯 Init）。

记录以逆序列表 `List S` 表示，列表首元素为最近一次条目，尾部为较早历史，
追加新条目 `x : S` 对应在表头前插 `x :: a`。

定理 `Intrinsic.splice_exists` 仅依赖元素类型 `S : Type u` 及两条等长且略去首项后
仍不同的记录 `u v : List S`（`u.length = v.length` 与 `u.tail ≠ v.tail`），
构造列表上的等价关系 `R`，使 `u` 与 `v` 合并、对前插任意后续相容，
且不把任何尾部相同但自身不同的两条记录合并。
-/

set_option autoImplicit false

universe u

namespace Intrinsic

/-- 若两个列表拼接相等且左前缀等长，则左前缀与右后缀分别相等。 -/
private theorem append_inj_of_left_length_eq {S : Type u} :
    ∀ {l₁ l₂ s₁ s₂ : List S},
      l₁.length = l₂.length → l₁ ++ s₁ = l₂ ++ s₂ → l₁ = l₂ ∧ s₁ = s₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => nomatch hlen
  | [], _ :: _, _, _, hlen, _ => nomatch hlen
  | x :: l₁, y :: l₂, s₁, s₂, hlen, h => by
    have hcons : x = y ∧ l₁ ++ s₁ = l₂ ++ s₂ := List.cons.inj h
    have hlen' : l₁.length = l₂.length := Nat.succ.inj hlen
    have hrec : l₁ = l₂ ∧ s₁ = s₂ := append_inj_of_left_length_eq hlen' hcons.2
    exact ⟨by rw [hcons.1, hrec.1], hrec.2⟩

/-- 若两个列表拼接相等且右后缀等长，则左前缀与右后缀分别相等。 -/
private theorem append_inj_of_right_length_eq {S : Type u} {l₁ l₂ s₁ s₂ : List S}
    (hs : s₁.length = s₂.length) (h : l₁ ++ s₁ = l₂ ++ s₂) :
    l₁ = l₂ ∧ s₁ = s₂ := by
  have htot : (l₁ ++ s₁).length = (l₂ ++ s₂).length := congrArg List.length h
  rw [List.length_append, List.length_append, hs] at htot
  have hl : l₁.length = l₂.length := Nat.add_right_cancel htot
  exact append_inj_of_left_length_eq hl h

/-- 将所有形如 `l ++ u` 与 `l ++ v` 的记录两两配对而成的最小对称自反关系。 -/
private def SpliceRel {S : Type u} (u v : List S) (a b : List S) : Prop :=
  a = b ∨
  (∃ l : List S, a = l ++ u ∧ b = l ++ v) ∨
  (∃ l : List S, a = l ++ v ∧ b = l ++ u)

/-- 当 `u` 与 `v` 等长且不等时，`SpliceRel u v` 是等价关系。 -/
private theorem spliceRel_equiv {S : Type u} {u v : List S}
    (hlen : u.length = v.length) (huv : u ≠ v) :
    Equivalence (SpliceRel u v) where
  refl _ := Or.inl rfl
  symm h := by
    rcases h with rfl | ⟨l, ha, hb⟩ | ⟨l, ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨l, hb, ha⟩)
    · exact Or.inr (Or.inl ⟨l, hb, ha⟩)
  trans hab hbc := by
    rcases hab with rfl | ⟨l₁, ha, hb₁⟩ | ⟨l₁, ha, hb₁⟩
    · exact hbc
    · rcases hbc with rfl | ⟨l₂, hb₂, hc⟩ | ⟨l₂, hb₂, hc⟩
      · exact Or.inr (Or.inl ⟨l₁, ha, hb₁⟩)
      · have hvu : l₁ ++ v = l₂ ++ u := hb₁.symm.trans hb₂
        have ⟨_, heq⟩ := append_inj_of_right_length_eq hlen.symm hvu
        exact False.elim (huv heq.symm)
      · have hvv : l₁ ++ v = l₂ ++ v := hb₁.symm.trans hb₂
        have ⟨hl, _⟩ := append_inj_of_right_length_eq rfl hvv
        exact Or.inl (by rw [ha, hl, hc])
    · rcases hbc with rfl | ⟨l₂, hb₂, hc⟩ | ⟨l₂, hb₂, hc⟩
      · exact Or.inr (Or.inr ⟨l₁, ha, hb₁⟩)
      · have huu : l₁ ++ u = l₂ ++ u := hb₁.symm.trans hb₂
        have ⟨hl, _⟩ := append_inj_of_right_length_eq rfl huu
        exact Or.inl (by rw [ha, hl, hc])
      · have huv' : l₁ ++ u = l₂ ++ v := hb₁.symm.trans hb₂
        have ⟨_, heq⟩ := append_inj_of_right_length_eq hlen huv'
        exact False.elim (huv heq)

/-- `SpliceRel u v` 对在表头追加相同元素保持相容。 -/
private theorem spliceRel_cons {S : Type u} {u v a b : List S}
    (h : SpliceRel u v a b) (x : S) :
    SpliceRel u v (x :: a) (x :: b) := by
  rcases h with rfl | ⟨l, ha, hb⟩ | ⟨l, ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨x :: l, congrArg (List.cons x) ha, congrArg (List.cons x) hb⟩)
  · exact Or.inr (Or.inr ⟨x :: l, congrArg (List.cons x) ha, congrArg (List.cons x) hb⟩)

/-- 当 `u` 与 `v` 等长且去首后不同时，`SpliceRel u v` 不会合并任何去首后相等的不同记录。 -/
private theorem spliceRel_tail_inj {S : Type u} {u v a b : List S}
    (hlen : u.length = v.length) (hne : u.tail ≠ v.tail)
    (h : SpliceRel u v a b) (htail : a.tail = b.tail) :
    a = b := by
  have huv : u ≠ v := fun heq => hne (congrArg List.tail heq)
  rcases h with rfl | ⟨l, ha, hb⟩ | ⟨l, ha, hb⟩
  · rfl
  · subst ha; subst hb
    cases l with
    | nil => exact False.elim (hne htail)
    | cons _ l' =>
      have ⟨_, heq⟩ := append_inj_of_right_length_eq hlen htail
      exact False.elim (huv heq)
  · subst ha; subst hb
    cases l with
    | nil => exact False.elim (hne htail.symm)
    | cons _ l' =>
      have ⟨_, heq⟩ := append_inj_of_right_length_eq hlen.symm htail
      exact False.elim (huv heq.symm)

/--
一般拼接引理。

假设：
- `S : Type u` 为任意元素类型；
- `u v : List S` 为两条逆序记录（表头为最近一项）；
- `hlen : u.length = v.length` 表示两记录等长；
- `hne : u.tail ≠ v.tail` 表示略去最近一项后两记录仍不同。

结论：存在 `List S` 上的二元关系 `R`，同时满足：
1. `Equivalence R`：`R` 为等价关系；
2. `R u v`：`R` 合并 `u` 与 `v`；
3. `∀ ⦃a b⦄, R a b → ∀ x : S, R (x :: a) (x :: b)`：`R` 对追加任意相同后续项相容；
4. `∀ ⦃a b⦄, R a b → a.tail = b.tail → a = b`：若 `R` 合并 `a` 与 `b` 且二者略去最近一项后相同，
   则 `a = b`（即不会合并任何仅最近一项不同的记录）。
-/
theorem splice_exists {S : Type u} (u v : List S)
    (hlen : u.length = v.length) (hne : u.tail ≠ v.tail) :
    ∃ R : List S → List S → Prop, Equivalence R ∧ R u v ∧
      (∀ ⦃a b⦄, R a b → ∀ x : S, R (x :: a) (x :: b)) ∧
      (∀ ⦃a b⦄, R a b → a.tail = b.tail → a = b) := by
  have huv : u ≠ v := fun heq => hne (congrArg List.tail heq)
  refine ⟨SpliceRel u v, spliceRel_equiv hlen huv, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inl ⟨[], rfl, rfl⟩)
  · intro a b hab x
    exact spliceRel_cons hab x
  · intro a b hab htail
    exact spliceRel_tail_inj hlen hne hab htail

end Intrinsic
