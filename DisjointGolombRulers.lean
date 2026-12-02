module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

/-!
# Disproof of the Disjoint Golomb Rulers Conjecture (arXiv:1405.4535, Conjecture 1)

We disprove the main conjecture on disjoint Golomb rulers due to Xiu–Fan–Liang
(arXiv:1405.4535, Conjecture 1) and Xu–Xiu–Fan–Liang (arXiv:2409.14409, Conjecture 1),
building on Kløve (1990), Shearer (1998), and Komlós–Sulyok–Szemerédi (1975), at
`I = 2`, `J = 9` (where `H(2, 9) = 46`):

* `{1, …, 46}` contains the two disjoint 9-mark Golomb rulers
  `{1, 4, 10, 18, 20, 33, 40, 44, 45}` and `{2, 3, 7, 14, 27, 29, 37, 43, 46}`, so `H(2, 9) ≤ 46`
  (in fact `H(2, 9) = 46`).
* The 46-element punctured interval `A = {1, …, 47} \ {2}` contains no two disjoint 9-mark
  Golomb rulers: any 9-mark Golomb ruler in `A` not containing `1` lies in `{3, …, 47}` (span `44`),
  hence equals `S₁ = {3, 4, 8, 15, 28, 30, 38, 44, 47}` or
  `S₂ = {3, 6, 12, 20, 22, 35, 42, 46, 47}`, and neither `A \ S₁` nor `A \ S₂` contains any
  9-mark Golomb ruler.
-/

@[expose] public section

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace DisjointGolombRulers

/-- A family of $I$ disjoint $J$-mark Golomb rulers contained in the finite set $A$. -/
def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidon (r : Set ℕ)) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

/-- The set $A$ contains $I$ disjoint $J$-mark Golomb rulers. -/
def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

/-- The interval $\{1,\ldots,N\}$ is the smallest positive interval admitting the family. -/
def IsLeastDGRScope (I J N : ℕ) : Prop :=
  0 < N ∧ HasDGRIn I J (Finset.Icc 1 N) ∧
    ∀ M : ℕ, 0 < M → M < N → ¬ HasDGRIn I J (Finset.Icc 1 M)

section Helpers

private lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (b = a) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  cases decEq a b with
  | isTrue h => subst h; simp
  | isFalse h => have : b ≠ a := Ne.symm h; simp [h, this]

private lemma testBit_one_eq (b : ℕ) : (1 : ℕ).testBit b = decide (b = 0) := by
  simpa using testBit_one_shiftLeft 0 b

private def maskOfList (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc ||| (1 <<< x)) 0

private lemma testBit_maskOfList_aux (xs : List ℕ) (acc b : ℕ) :
    (xs.foldl (fun a x => a ||| (1 <<< x)) acc).testBit b =
      (acc.testBit b || xs.any (· == b)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, testBit_one_shiftLeft, List.any_cons,
      Bool.or_assoc]
    have hxb : decide (b = x) = (x == b) := by
      cases decEq b x with
      | isTrue h => subst h; simp
      | isFalse h => have : (x == b) = false := beq_false_of_ne (Ne.symm h); simp [h, this]
    rw [hxb]

private lemma testBit_maskOfList (xs : List ℕ) (b : ℕ) :
    (maskOfList xs).testBit b = true ↔ b ∈ xs := by
  rw [maskOfList, testBit_maskOfList_aux]
  simp [Nat.zero_testBit, beq_iff_eq]

/-! ### Explicit Sidon verification for `{1, …, 46}` -/

private def addDiffs (x : ℕ) : List ℕ → ℕ → Option ℕ
  | [], dm => some dm
  | y :: ys, dm =>
    if y < x then
      let d := x - y
      if dm.testBit d then none else addDiffs x ys (dm ||| (1 <<< d))
    else none

private def isGolombListAux : List ℕ → List ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: xs, prev, dm =>
    match addDiffs x prev dm with
    | none => false
    | some dm' => isGolombListAux xs (x :: prev) dm'

private lemma addDiffs_spec {x : ℕ} {ys : List ℕ} {dm dm' : ℕ}
    (h : addDiffs x ys dm = some dm') :
    (∀ y ∈ ys, y < x ∧ dm.testBit (x - y) = false) ∧
      (∀ d, dm'.testBit d = true ↔ dm.testBit d = true ∨ ∃ y ∈ ys, x - y = d) ∧
      (∀ y₁ ∈ ys, ∀ y₂ ∈ ys, x - y₁ = x - y₂ → y₁ = y₂) := by
  induction ys generalizing dm with
  | nil =>
    simp only [addDiffs, Option.some.injEq] at h
    subst h
    simp
  | cons y ys ih =>
    simp only [addDiffs] at h
    split_ifs at h with hyx htb
    · obtain ⟨h1, h2, h3⟩ := ih h
      have hne : ∀ z ∈ ys, x - z ≠ x - y := by
        intro z hz heq
        have := (h1 z hz).2
        simp [Nat.testBit_or, heq] at this
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hyx, Bool.eq_false_iff.mpr htb⟩
        · have ⟨hzl, hzf⟩ := h1 z hz
          simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hzf
          exact ⟨hzl, hzf.1⟩
      · intro d
        rw [h2 d]
        simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_cons, exists_eq_or_imp, eq_comm (a := x - y)]
        tauto
      · intro y₁ hy₁ y₂ hy₂ heq
        have g1 := List.mem_cons.mp hy₁
        have g2 := List.mem_cons.mp hy₂
        rcases g1 with rfl | h1'
        · rcases g2 with rfl | h2'; · rfl
          exact absurd heq.symm (hne y₂ h2')
        · rcases g2 with rfl | h2'
          · exact absurd heq (hne y₁ h1')
          · exact h3 y₁ h1' y₂ h2' heq

private lemma isGolombListAux_spec {xs prev : List ℕ} {dm : ℕ}
    (hok : isGolombListAux xs prev dm = true)
    (hprev : ∀ a ∈ prev, ∀ b ∈ prev, a < b → dm.testBit (b - a) = true)
    (hinj : ∀ a₁ ∈ prev, ∀ b₁ ∈ prev, ∀ a₂ ∈ prev, ∀ b₂ ∈ prev,
      a₁ < b₁ → a₂ < b₂ → b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ a₁ ∈ prev ++ xs, ∀ b₁ ∈ prev ++ xs, ∀ a₂ ∈ prev ++ xs, ∀ b₂ ∈ prev ++ xs,
      a₁ < b₁ → a₂ < b₂ → b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  induction xs generalizing prev dm with
  | nil => simpa using hinj
  | cons x xs ih =>
    simp only [isGolombListAux] at hok
    cases hadd : addDiffs x prev dm with
    | none => simp [hadd] at hok
    | some dm' =>
      rw [hadd] at hok
      obtain ⟨h1, h2, h3⟩ := addDiffs_spec hadd
      have hprev' : ∀ a ∈ x :: prev, ∀ b ∈ x :: prev, a < b → dm'.testBit (b - a) = true := by
        intro a ha b hb hab
        rw [h2]
        have ga := List.mem_cons.mp ha
        have gb := List.mem_cons.mp hb
        rcases ga with rfl | ha'
        · rcases gb with rfl | hb'; · omega
          exact absurd hab (not_lt.mpr (h1 b hb').1.le)
        · rcases gb with rfl | hb'
          · exact Or.inr ⟨a, ha', rfl⟩
          · exact Or.inl (hprev a ha' b hb' hab)
      have hinj' : ∀ a₁ ∈ x :: prev, ∀ b₁ ∈ x :: prev, ∀ a₂ ∈ x :: prev, ∀ b₂ ∈ x :: prev,
          a₁ < b₁ → a₂ < b₂ → b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hlt₁ hlt₂ heq
        have hb₁' : b₁ = x ∨ b₁ ∈ prev := List.mem_cons.mp hb₁
        have hb₂' : b₂ = x ∨ b₂ ∈ prev := List.mem_cons.mp hb₂
        have ha₁' : a₁ ∈ prev := by
          rcases List.mem_cons.mp ha₁ with rfl | h
          · rcases hb₁' with rfl | hb₁'; · omega
            exact absurd hlt₁ (not_lt.mpr (h1 b₁ hb₁').1.le)
          · exact h
        have ha₂' : a₂ ∈ prev := by
          rcases List.mem_cons.mp ha₂ with rfl | h
          · rcases hb₂' with rfl | hb₂'; · omega
            exact absurd hlt₂ (not_lt.mpr (h1 b₂ hb₂').1.le)
          · exact h
        rcases hb₁' with rfl | hb₁' <;> rcases hb₂' with rfl | hb₂'
        · exact ⟨h3 a₁ ha₁' a₂ ha₂' heq, rfl⟩
        · have ht := hprev a₂ ha₂' b₂ hb₂' hlt₂
          rw [← heq, (h1 a₁ ha₁').2] at ht; cases ht
        · have ht := hprev a₁ ha₁' b₁ hb₁' hlt₁
          rw [heq, (h1 a₂ ha₂').2] at ht; cases ht
        · exact hinj a₁ ha₁' b₁ hb₁' a₂ ha₂' b₂ hb₂' hlt₁ hlt₂ heq
      have hres := ih hok hprev' hinj'
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
      have mem_iff : ∀ z, z ∈ prev ++ x :: xs ↔ z ∈ (x :: prev) ++ xs := by simp [or_left_comm]
      exact hres a₁ ((mem_iff a₁).mp ha₁) b₁ ((mem_iff b₁).mp hb₁)
        a₂ ((mem_iff a₂).mp ha₂) b₂ ((mem_iff b₂).mp hb₂)

private lemma isSidon_of_diff_inj {S : Set ℕ}
    (h : ∀ a₁ ∈ S, ∀ b₁ ∈ S, ∀ a₂ ∈ S, ∀ b₂ ∈ S,
      a₁ < b₁ → a₂ < b₂ → b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂) :
    IsSidon S := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  rcases lt_trichotomy i₁ j₁ with h1 | rfl | h1
  · have h2 : j₂ < i₂ := by omega
    obtain ⟨ha, hb⟩ := h i₁ hi₁ j₁ hj₁ j₂ hj₂ i₂ hi₂ h1 h2 (by omega)
    exact Or.inr ⟨ha, hb.symm⟩
  · exact Or.inl ⟨rfl, by omega⟩
  · have h2 : i₂ < j₂ := by omega
    obtain ⟨ha, hb⟩ := h j₁ hj₁ i₁ hi₁ i₂ hi₂ j₂ hj₂ h1 h2 (by omega)
    exact Or.inr ⟨hb, ha.symm⟩

private lemma isSidon_toFinset_of_isGolombList {xs : List ℕ}
    (h : isGolombListAux xs [] 0 = true) : IsSidon (xs.toFinset : Set ℕ) := by
  apply isSidon_of_diff_inj
  have hspec := isGolombListAux_spec h (by simp) (by simp)
  simpa using hspec

private def ruler1 : Finset ℕ := ([1, 4, 10, 18, 20, 33, 40, 44, 45] : List ℕ).toFinset
private def ruler2 : Finset ℕ := ([2, 3, 7, 14, 27, 29, 37, 43, 46] : List ℕ).toFinset

private lemma hasDGRIn_two_nine_46 : HasDGRIn 2 9 (Finset.Icc 1 46) := by
  refine ⟨{ruler1, ruler2}, ?_, ?_, ?_⟩
  · have hne : ruler1 ≠ ruler2 := by
      intro heq
      have h1 : (1 : ℕ) ∈ ruler1 := by decide
      rw [heq] at h1
      exact absurd h1 (by decide)
    exact Finset.card_pair hne
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine ⟨?_, by decide, isSidon_toFinset_of_isGolombList (by rfl)⟩
      intro x hx
      simp only [ruler1, List.mem_toFinset, Finset.mem_Icc] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · refine ⟨?_, by decide, isSidon_toFinset_of_isGolombList (by rfl)⟩
      intro x hx
      simp only [ruler2, List.mem_toFinset, Finset.mem_Icc] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · have hdisj : Disjoint ruler1 ruler2 := by decide
    intro r hr s hs hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne

/-! ### Pure-kernel branch-and-bound Golomb ruler classifier -/

private lemma isSidon_diff_inj {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (hS : IsSidon (Set.range f)) {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (heq : f j₁ - f i₁ = f j₂ - f i₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hlt₁ : f i₁ < f j₁ := hf h₁
  have hlt₂ : f i₂ < f j₂ := hf h₂
  rcases hS (f j₁) ⟨j₁, rfl⟩ (f j₂) ⟨j₂, rfl⟩ (f i₂) ⟨i₂, rfl⟩ (f i₁) ⟨i₁, rfl⟩ (by omega) with
    ⟨ha, hb⟩ | ⟨ha, _⟩
  · exact ⟨hf.injective hb.symm, hf.injective ha⟩
  · omega

private lemma isSidon_shift_sub {S : Set ℕ} (hS : IsSidon S) (c : ℕ) (hc : ∀ x ∈ S, c ≤ x) :
    IsSidon ((· - c) '' S) := by
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨j₁, hj₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ hsum
  have h1 := hc i₁ hi₁; have h2 := hc j₁ hj₁; have h3 := hc i₂ hi₂; have h4 := hc j₂ hj₂
  have hsum' : i₁ + i₂ = j₁ + j₂ := by dsimp at hsum; omega
  rcases hS i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma isSidon_reflect {n M : ℕ} {f : Fin n → ℕ}
    (hM : ∀ i, f i ≤ M) (hS : IsSidon (Set.range f)) :
    IsSidon (Set.range fun i : Fin n => M - f i.rev) := by
  rintro _ ⟨i₁, rfl⟩ _ ⟨j₁, rfl⟩ _ ⟨i₂, rfl⟩ _ ⟨j₂, rfl⟩ hsum
  have h1 := hM i₁.rev; have h2 := hM j₁.rev; have h3 := hM i₂.rev; have h4 := hM j₂.rev
  have hsum' : f i₁.rev + f i₂.rev = f j₁.rev + f j₂.rev := by dsimp at hsum; omega
  rcases hS (f i₁.rev) ⟨_, rfl⟩ (f j₁.rev) ⟨_, rfl⟩ (f i₂.rev) ⟨_, rfl⟩ (f j₂.rev) ⟨_, rfl⟩
      hsum' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨by dsimp; rw [ha], by dsimp; rw [hb]⟩
  · exact Or.inr ⟨by dsimp; rw [ha], by dsimp; rw [hb]⟩

private def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => p.1 < p.2

private lemma card_upperPairs (n : ℕ) : (upperPairs n).card = n * (n - 1) / 2 := by
  have h2 : 2 * (upperPairs n).card = n * (n - 1) := by
    let U : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
    let lower : Finset (Fin n × Fin n) := U.filter fun p => p.2 < p.1
    have hdisj : Disjoint (upperPairs n) lower := by
      change Disjoint (U.filter fun p => p.1 < p.2) (U.filter fun p => p.2 < p.1)
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hswap : lower.card = (upperPairs n).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [lower, upperPairs, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and] at hp ⊢
        exact hp
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simpa [Prod.mk.injEq, and_comm] using h
      · intro ⟨a, b⟩ hp; refine ⟨(b, a), ?_, rfl⟩
        simp only [lower, upperPairs, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and] at hp ⊢
        exact hp
    have hunion : upperPairs n ∪ lower = U.filter (fun p => p.1 ≠ p.2) := by
      ext ⟨a, b⟩
      simp only [upperPairs, lower, U, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and]
      exact ne_iff_lt_or_gt.symm
    have hdiag : (U.filter (fun p => ¬ p.1 ≠ p.2)).card = n := by
      have hdeq : U.filter (fun p => ¬ p.1 ≠ p.2) =
          (Finset.univ : Finset (Fin n)).image (fun i => (i, i)) := by
        ext ⟨a, b⟩
        simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
          not_ne_iff, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨i, ha, hb⟩ => ha.symm.trans hb⟩
      rw [hdeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
    have htot := Finset.card_filter_add_card_filter_not (s := U) (fun p => p.1 ≠ p.2)
    have hU : U.card = n * n := by simp [U, Finset.card_product]
    rw [hdiag, hU, ← hunion, Finset.card_union_of_disjoint hdisj, hswap] at htot
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  omega

private lemma sum_Icc_one (M : ℕ) : ∑ x ∈ Finset.Icc 1 M, x = M * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp), ih]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self k).two_dvd
    have hq2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

private lemma weighted_diff_sum {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) (hf : StrictMono f) :
    let m := n - 1
    (∑ p ∈ upperPairs n, (f p.2 - f p.1)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 * i.1 < m), (m - 2 * i.1) * f i) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < 2 * i.1), (2 * i.1 - m) * f i := by
  intro m
  have csum : ∀ {α : Type} (s : Finset α) (g : α → ℕ),
      ((∑ x ∈ s, g x : ℕ) : ℤ) = ∑ x ∈ s, (g x : ℤ) := fun s g => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, csum, csum, csum]
  simp only [Nat.cast_mul]
  have hsub : ∑ p ∈ upperPairs n, ((f p.2 - f p.1 : ℕ) : ℤ) =
      (∑ p ∈ upperPairs n, (f p.2 : ℤ)) - ∑ p ∈ upperPairs n, (f p.1 : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
      true_and] at hp
    exact Int.ofNat_sub (hf hp).le
  have h2 : ∑ p ∈ upperPairs n, (f p.2 : ℤ) = ∑ j : Fin n, (j.1 : ℤ) * (f j : ℤ) := by
    have : ∑ p ∈ upperPairs n, (f p.2 : ℤ) =
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), (f j : ℤ) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and, Finset.mem_sigma] at hp ⊢; exact hp
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨j, i⟩ h; refine ⟨(i, j), ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and, upperPairs] at h ⊢; exact h
      · intro _ _; rfl
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (Finset.univ.filter (fun i : Fin n => i < j)).card = j.1 := by
      have : (Finset.univ.filter (fun i : Fin n => i < j)).image Fin.val = Finset.range j.1 := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨i, hij, hix⟩ => hix ▸ hij, fun hx => ⟨⟨x, lt_trans hx j.2⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
    simp [hc]
  have h1 : ∑ p ∈ upperPairs n, (f p.1 : ℤ) = ∑ i : Fin n, ((m : ℤ) - i.1) * (f i : ℤ) := by
    have : ∑ p ∈ upperPairs n, (f p.1 : ℤ) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (f i : ℤ) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and, Finset.mem_sigma] at hp ⊢; exact hp
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨i, j⟩ h; refine ⟨(i, j), ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and, upperPairs] at h ⊢; exact h
      · intro _ _; rfl
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (Finset.univ.filter (fun j : Fin n => i < j)).card = m - i.1 := by
      have : (Finset.univ.filter (fun j : Fin n => i < j)).image Fin.val =
          Finset.Ico (i.1 + 1) n := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨j, hij, hjx⟩ => ⟨by have : i.1 < j.1 := hij; omega, hjx ▸ j.2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨x, h2⟩, by change i.1 < x; omega, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Nat.card_Ico]
      omega
    have him : i.1 ≤ m := by omega
    simp [hc, Int.ofNat_sub him]
  rw [hsub, h2, h1, ← Finset.sum_sub_distrib]
  have hcomb : (∑ x : Fin n, ((x.1 : ℤ) * (f x : ℤ) - ((m : ℤ) - x.1) * (f x : ℤ))) =
      ∑ x : Fin n, (2 * (x.1 : ℤ) - m) * (f x : ℤ) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hcomb]
  have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 * i.1 < m),
      (((m - 2 * i.1 : ℕ) : ℤ) * (f i : ℤ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 * i.1 < m),
        ((m : ℤ) - 2 * i.1) * (f i : ℤ) :=
    Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Int.ofNat_sub hi.le]; push_cast; ring
  have hgt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < 2 * i.1),
      (((2 * i.1 - m : ℕ) : ℤ) * (f i : ℤ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < 2 * i.1),
        (2 * (i.1 : ℤ) - m) * (f i : ℤ) :=
    Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Int.ofNat_sub hi.le]; push_cast; ring
  rw [hlt, hgt]
  have hsplit : ∀ i : Fin n,
      (2 * (i.1 : ℤ) - m) * (f i : ℤ) +
        (if 2 * i.1 < m then ((m : ℤ) - 2 * i.1) * (f i : ℤ) else 0) =
      if m < 2 * i.1 then (2 * (i.1 : ℤ) - m) * (f i : ℤ) else 0 := by
    intro i
    split_ifs with h_a h_b h_b
    · omega
    · ring
    · ring
    · have : 2 * (i.1 : ℤ) = m := by omega
      rw [this]; ring
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib, hsplit]

private def sumTopUnused : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | _ + 1, 0, _, acc => acc
  | cnt + 1, d + 1, dmask, acc =>
    if dmask.testBit (d + 1) then sumTopUnused (cnt + 1) d dmask acc
    else sumTopUnused cnt d dmask (acc + (d + 1))

private lemma sumTopUnused_ge (d cnt dmask acc : ℕ) (U : Finset ℕ)
    (hcard : U.card = cnt) (hsub : U ⊆ Finset.Icc 1 d)
    (hfree : ∀ u ∈ U, dmask.testBit u = false) :
    (∑ u ∈ U, u) + acc ≤ sumTopUnused cnt d dmask acc := by
  induction d generalizing cnt acc U with
  | zero =>
    have hempty : U = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    subst hempty; subst hcard; simp [sumTopUnused]
  | succ d ih =>
    cases cnt with
    | zero =>
      rw [Finset.card_eq_zero.mp hcard]; simp [sumTopUnused]
    | succ cnt =>
      simp only [sumTopUnused]
      split_ifs with htb
      · have hnot : d + 1 ∉ U := fun hm => by rw [hfree _ hm] at htb; cases htb
        refine ih (cnt + 1) acc U hcard (fun u hu => ?_) hfree
        have := Finset.mem_Icc.mp (hsub hu)
        have hne : u ≠ d + 1 := fun he => hnot (he ▸ hu)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · by_cases hmem : d + 1 ∈ U
        · have hsub' : U.erase (d + 1) ⊆ Finset.Icc 1 d := fun u hu => by
            have ⟨hne, huU⟩ := Finset.mem_erase.mp hu
            have := Finset.mem_Icc.mp (hsub huU)
            exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
          have hstep := ih cnt (acc + (d + 1)) (U.erase (d + 1))
            (by rw [Finset.card_erase_of_mem hmem, hcard]; rfl) hsub'
            (fun u hu => hfree u (Finset.mem_of_mem_erase hu))
          have hsum := Finset.sum_erase_add U id hmem
          simp only [id] at hsum; omega
        · have hsub' : U ⊆ Finset.Icc 1 d := fun u hu => by
            have := Finset.mem_Icc.mp (hsub hu)
            have hne : u ≠ d + 1 := fun he => hmem (he ▸ hu)
            exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
          have hwd : w ≤ d := (Finset.mem_Icc.mp (hsub' hw)).2
          have hstep := ih cnt (acc + (d + 1)) (U.erase w)
            (by rw [Finset.card_erase_of_mem hw, hcard]; rfl)
            (Finset.erase_subset w U |>.trans hsub')
            (fun u hu => hfree u (Finset.mem_of_mem_erase hu))
          have hsum := Finset.sum_erase_add U id hw
          simp only [id] at hsum; omega

private def SpanLB (ogr : List ℕ) : Prop :=
  ∀ t (g : Fin (t + 1) → ℕ), StrictMono g → IsSidon (Set.range g) →
    ogr.getD t 0 ≤ g (Fin.last t) - g 0

private lemma spanLB_slice {ogr : List ℕ} (hogr : SpanLB ogr) {n : ℕ} {f : Fin n → ℕ}
    (hf : StrictMono f) (hS : IsSidon (Set.range f)) {a b : Fin n} (hab : a.1 ≤ b.1) :
    ogr.getD (b.1 - a.1) 0 ≤ f b - f a := by
  let t := b.1 - a.1
  let g : Fin (t + 1) → ℕ := fun j => f ⟨a.1 + j.1, by omega⟩
  have hg_mono : StrictMono g := fun i j hij =>
    hf (by change a.1 + i.1 < a.1 + j.1; have : i.1 < j.1 := hij; omega)
  have hg_sidon : IsSidon (Set.range g) := fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ => by
    rcases hx₁ with ⟨i₁, rfl⟩; rcases hy₁ with ⟨j₁, rfl⟩
    rcases hx₂ with ⟨i₂, rfl⟩; rcases hy₂ with ⟨j₂, rfl⟩
    exact hS _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  have h := hogr t g hg_mono hg_sidon
  have hlast : g (Fin.last t) = f b := by
    change f ⟨a.1 + t, by omega⟩ = f b; congr 1; ext; dsimp; omega
  have hzero : g 0 = f a := by
    change f ⟨a.1 + 0, by omega⟩ = f a; congr 1
  simpa [hlast, hzero] using h

private def innerBoundsOK (ogr : List ℕ) (m k al ar : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, lhs, rhs => decide (rhs ≤ lhs)
  | cnt + 1, v, lhs, rhs =>
    if 2 * v < m then
      innerBoundsOK ogr m k al ar cnt (v + 1) lhs
        (rhs + (m - 2 * v) * (al + ogr.getD (v + 1 - k) 0))
    else if m < 2 * v then
      let dv := ogr.getD (cnt + 1) 0
      if ar < dv then false
      else innerBoundsOK ogr m k al ar cnt (v + 1) (lhs + (2 * v - m) * (ar - dv)) rhs
    else
      innerBoundsOK ogr m k al ar cnt (v + 1) lhs rhs

private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | cnt + 1, x, p => p x && allRange cnt (x + 1) p

private lemma allRange_spec {cnt lo : ℕ} {p : ℕ → Bool} (h : allRange cnt lo p = true)
    {x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + cnt) : p x = true := by
  induction cnt generalizing lo with
  | zero => omega
  | succ cnt ih =>
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hx : x = lo
    · exact hx ▸ h.1
    · exact ih h.2 (by omega) (by omega)

private def dfsNoRuler (ogr : List ℕ) (n m M amask excl excess triM : ℕ) (sym : Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, k, q, al, ar, mfwd, mrev, dmask, lhsK, rhsK =>
    if n ≤ k + q then mfwd == excl
    else
      let rem := n - (k + q)
      if ar < al + ogr.getD (rem + 1) 0 then true
      else
        let topU := sumTopUnused excess M dmask 0
        if !(innerBoundsOK ogr m k al ar rem k lhsK (rhsK + (triM - topU))) then true
        else
          let step := ogr.getD rem 0
          if k ≤ q then
            let lo := al + 1
            if ar < lo + step then true
            else
              allRange (ar - step + 1 - lo) lo fun x =>
                if !(amask.testBit x) then true
                else
                  let dLo := mrev >>> (M - x)
                  let dHi := mfwd >>> x
                  if (dLo &&& dHi) != 0 || ((dLo ||| dHi) &&& dmask) != 0 then true
                  else
                    let nl := if m < 2 * k then lhsK + (2 * k - m) * x else lhsK
                    let nr := if 2 * k < m then rhsK + (m - 2 * k) * x else rhsK
                    dfsNoRuler ogr n m M amask excl excess triM sym fuel (k + 1) q x ar
                      (mfwd ||| (1 <<< x)) (mrev ||| (1 <<< (M - x)))
                      (dmask ||| dLo ||| dHi) nl nr
          else
            let v := m - q
            let lo := al + step
            if sym && (k == 2 && q == 1) then
              if M ≤ al + 1 then true
              else
                let hi := min (ar - 1) (M - al - 1)
                if hi < lo then true
                else
                  allRange (hi + 1 - lo) lo fun x =>
                    if !(amask.testBit x) then true
                    else
                      let dLo := mrev >>> (M - x)
                      let dHi := mfwd >>> x
                      if (dLo &&& dHi) != 0 || ((dLo ||| dHi) &&& dmask) != 0 then true
                      else
                        let nl := if m < 2 * v then lhsK + (2 * v - m) * x else lhsK
                        let nr := if 2 * v < m then rhsK + (m - 2 * v) * x else rhsK
                        dfsNoRuler ogr n m M amask excl excess triM sym fuel k (q + 1) al x
                          (mfwd ||| (1 <<< x)) (mrev ||| (1 <<< (M - x)))
                          (dmask ||| dLo ||| dHi) nl nr
            else
              if ar ≤ lo then true
              else
                let hi := ar - 1
                allRange (hi + 1 - lo) lo fun x =>
                  if !(amask.testBit x) then true
                  else
                    let dLo := mrev >>> (M - x)
                    let dHi := mfwd >>> x
                    if (dLo &&& dHi) != 0 || ((dLo ||| dHi) &&& dmask) != 0 then true
                    else
                      let nl := if m < 2 * v then lhsK + (2 * v - m) * x else lhsK
                      let nr := if 2 * v < m then rhsK + (m - 2 * v) * x else rhsK
                      dfsNoRuler ogr n m M amask excl excess triM sym fuel k (q + 1) al x
                        (mfwd ||| (1 <<< x)) (mrev ||| (1 <<< (M - x)))
                        (dmask ||| dLo ||| dHi) nl nr

private def noRulerSpan (ogr : List ℕ) (n M amask excl : ℕ) (sym : Bool) : Bool :=
  let m := n - 1
  let totP := n * m / 2
  if M < totP then true
  else if !(amask.testBit 0) || !(amask.testBit M) then true
  else
    let initM := 1 ||| (1 <<< M)
    dfsNoRuler ogr n m M amask excl (M - totP) (M * (M + 1) / 2) sym
      n 1 1 0 M initM initM (1 <<< M) (m * M) 0

private def Placed (n k q i : ℕ) : Prop := i < k ∨ n - q ≤ i

private instance (n k q i : ℕ) : Decidable (Placed n k q i) := by
  unfold Placed; infer_instance

private structure StateInv {n : ℕ} (M : ℕ) (f : Fin n → ℕ)
    (k q al ar mfwd mrev dmask lhsK rhsK : ℕ) : Prop where
  hk : 1 ≤ k
  hq : 1 ≤ q
  hkq : k + q ≤ n
  hal : al = f ⟨k - 1, by omega⟩
  har : ar = f ⟨n - q, by omega⟩
  hfwd : ∀ x, mfwd.testBit x = true ↔ ∃ i : Fin n, Placed n k q i.1 ∧ f i = x
  hrev : ∀ z, mrev.testBit z = true ↔ ∃ i : Fin n, Placed n k q i.1 ∧ z + f i = M
  hdmask : ∀ d, dmask.testBit d = true ↔
    ∃ i j : Fin n, Placed n k q i.1 ∧ Placed n k q j.1 ∧ i < j ∧ f j - f i = d
  hlhs : lhsK = ∑ i ∈ Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ n - 1 < 2 * i.1),
    (2 * i.1 - (n - 1)) * f i
  hrhs : rhsK = ∑ i ∈ Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ 2 * i.1 < n - 1),
    ((n - 1) - 2 * i.1) * f i

private lemma stateInv_step {n M : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (hS : IsSidon (Set.range f)) (hM : ∀ i, f i ≤ M)
    {k q al ar mfwd mrev dmask lhsK rhsK : ℕ}
    (hinv : StateInv M f k q al ar mfwd mrev dmask lhsK rhsK)
    (idx : Fin n) (hnotP : ¬ Placed n k q idx.1) :
    let x := f idx
    let m := n - 1
    let dLo := mrev >>> (M - x)
    let dHi := mfwd >>> x
    (dLo &&& dHi) = 0 ∧ ((dLo ||| dHi) &&& dmask) = 0 ∧
      (∀ y, (mfwd ||| (1 <<< x)).testBit y = true ↔
        ∃ i : Fin n, (Placed n k q i.1 ∨ i = idx) ∧ f i = y) ∧
      (∀ z, (mrev ||| (1 <<< (M - x))).testBit z = true ↔
        ∃ i : Fin n, (Placed n k q i.1 ∨ i = idx) ∧ z + f i = M) ∧
      (∀ d, (dmask ||| dLo ||| dHi).testBit d = true ↔
        ∃ i j : Fin n, (Placed n k q i.1 ∨ i = idx) ∧ (Placed n k q j.1 ∨ j = idx) ∧
          i < j ∧ f j - f i = d) ∧
      (if m < 2 * idx.1 then lhsK + (2 * idx.1 - m) * x else lhsK) =
        (∑ i ∈ Finset.univ.filter
            (fun i : Fin n => (Placed n k q i.1 ∨ i = idx) ∧ m < 2 * i.1),
          (2 * i.1 - m) * f i) ∧
      (if 2 * idx.1 < m then rhsK + (m - 2 * idx.1) * x else rhsK) =
        (∑ i ∈ Finset.univ.filter
            (fun i : Fin n => (Placed n k q i.1 ∨ i = idx) ∧ 2 * i.1 < m),
          (m - 2 * i.1) * f i) := by
  intro x m dLo dHi
  have hxM : x ≤ M := hM idx
  have hdLo : ∀ d, dLo.testBit d = true ↔
      ∃ i : Fin n, Placed n k q i.1 ∧ i < idx ∧ x - f i = d := by
    intro d
    simp only [dLo, Nat.testBit_shiftRight, hinv.hrev]
    constructor
    · rintro ⟨i, hiP, heq⟩
      have hne : i ≠ idx := fun h => hnotP (h ▸ hiP)
      have hlt_f : f i ≤ x := by omega
      have hlt : i < idx := lt_of_le_of_ne (hf.le_iff_le.mp hlt_f) hne
      exact ⟨i, hiP, hlt, by omega⟩
    · rintro ⟨i, hiP, hlt, rfl⟩
      have := hf hlt
      exact ⟨i, hiP, by omega⟩
  have hdHi : ∀ d, dHi.testBit d = true ↔
      ∃ j : Fin n, Placed n k q j.1 ∧ idx < j ∧ f j - x = d := by
    intro d
    simp only [dHi, Nat.testBit_shiftRight, hinv.hfwd]
    constructor
    · rintro ⟨j, hjP, heq⟩
      have hne : idx ≠ j := fun h => hnotP (h ▸ hjP)
      have hlt : idx < j := lt_of_le_of_ne (hf.le_iff_le.mp (by omega : x ≤ f j)) hne
      exact ⟨j, hjP, hlt, by omega⟩
    · rintro ⟨j, hjP, hlt, rfl⟩
      have := hf hlt
      exact ⟨j, hjP, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro d
    rw [Nat.zero_testBit, Nat.testBit_and]; apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i, _, hi, hdi⟩ := (hdLo d).mp h1
    obtain ⟨j, _, hj, hdj⟩ := (hdHi d).mp h2
    obtain ⟨heq, _⟩ := isSidon_diff_inj hf hS hi hj (hdi.trans hdj.symm)
    subst heq; exact lt_irrefl _ hi
  · apply Nat.eq_of_testBit_eq; intro d
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_or]; apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨h12, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases Bool.or_eq_true_iff.mp h12 with h1 | h1
    · obtain ⟨i, _, hi, hdi⟩ := (hdLo d).mp h1
      obtain ⟨i', j', _, hj'P, hij', hd'⟩ := (hinv.hdmask d).mp h2
      obtain ⟨_, rfl⟩ := isSidon_diff_inj hf hS hi hij' (hdi.trans hd'.symm)
      exact hnotP hj'P
    · obtain ⟨j, _, hj, hdj⟩ := (hdHi d).mp h1
      obtain ⟨i', j', hi'P, _, hij', hd'⟩ := (hinv.hdmask d).mp h2
      obtain ⟨rfl, _⟩ := isSidon_diff_inj hf hS hj hij' (hdj.trans hd'.symm)
      exact hnotP hi'P
  · intro y
    simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
      hinv.hfwd]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Or.inl hi, rfl⟩
      · exact ⟨idx, Or.inr rfl, rfl⟩
    · rintro ⟨i, hi | rfl, rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr rfl
  · intro z
    simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
      hinv.hrev]
    constructor
    · rintro (⟨i, hi, heq⟩ | heq)
      · exact ⟨i, Or.inl hi, heq⟩
      · exact ⟨idx, Or.inr rfl, by omega⟩
    · rintro ⟨i, hi | rfl, heq⟩
      · exact Or.inl ⟨i, hi, heq⟩
      · exact Or.inr (by omega)
  · intro d
    simp only [Nat.testBit_or, Bool.or_eq_true, hinv.hdmask, hdLo, hdHi]
    constructor
    · rintro ((⟨i, j, hi, hj, hij, hd⟩ | ⟨i, hi, hij, hd⟩) | ⟨j, hj, hij, hd⟩)
      · exact ⟨i, j, Or.inl hi, Or.inl hj, hij, hd⟩
      · exact ⟨i, idx, Or.inl hi, Or.inr rfl, hij, hd⟩
      · exact ⟨idx, j, Or.inr rfl, Or.inl hj, hij, hd⟩
    · rintro ⟨i, j, hi | rfl, hj | rfl, hij, hd⟩
      · exact Or.inl (Or.inl ⟨i, j, hi, hj, hij, hd⟩)
      · exact Or.inl (Or.inr ⟨i, hi, hij, hd⟩)
      · exact Or.inr ⟨j, hj, hij, hd⟩
      · exact absurd hij (lt_irrefl _)
  · rw [hinv.hlhs]
    split_ifs with hgt
    · have hset : Finset.univ.filter
          (fun i : Fin n => (Placed n k q i.1 ∨ i = idx) ∧ m < 2 * i.1) =
          insert idx (Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ m < 2 * i.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨h, hm⟩ => h.elim (fun hp => Or.inr ⟨hp, hm⟩) Or.inl,
          fun h => h.elim (fun he => ⟨Or.inr he, he ▸ hgt⟩) (fun ⟨hp, hm⟩ => ⟨Or.inl hp, hm⟩)⟩
      rw [hset, Finset.sum_insert (by simp [hnotP]), add_comm]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, hm⟩ => ⟨Or.inl h, hm⟩,
        fun ⟨h, hm⟩ => ⟨h.elim id (fun he => absurd (he ▸ hm) hgt), hm⟩⟩
  · rw [hinv.hrhs]
    split_ifs with hlt
    · have hset : Finset.univ.filter
          (fun i : Fin n => (Placed n k q i.1 ∨ i = idx) ∧ 2 * i.1 < m) =
          insert idx (Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ 2 * i.1 < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨h, hm⟩ => h.elim (fun hp => Or.inr ⟨hp, hm⟩) Or.inl,
          fun h => h.elim (fun he => ⟨Or.inr he, he ▸ hlt⟩) (fun ⟨hp, hm⟩ => ⟨Or.inl hp, hm⟩)⟩
      rw [hset, Finset.sum_insert (by simp [hnotP]), add_comm]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, hm⟩ => ⟨Or.inl h, hm⟩,
        fun ⟨h, hm⟩ => ⟨h.elim id (fun he => absurd (he ▸ hm) hlt), hm⟩⟩

-- Inductive soundness of `dfsNoRuler` on `fuel`:
private lemma dfsNoRuler_sound {ogr : List ℕ} (hogr : SpanLB ogr)
    {n M amask excl : ℕ} {sym : Bool} (hn : 2 ≤ n)
    (f : Fin n → ℕ) (hf : StrictMono f) (hS : IsSidon (Set.range f))
    (hf0 : f ⟨0, by omega⟩ = 0) (hfm : f ⟨n - 1, by omega⟩ = M)
    (hamask : ∀ i, amask.testBit (f i) = true)
    (hsym : sym = true → ∀ (h : 3 < n), f ⟨1, by omega⟩ < M - f ⟨n - 2, by omega⟩) :
    let m := n - 1
    let totP := n * m / 2
    ∀ fuel k q al ar mfwd mrev dmask lhsK rhsK,
      StateInv M f k q al ar mfwd mrev dmask lhsK rhsK →
      dfsNoRuler ogr n m M amask excl (M - totP) (M * (M + 1) / 2) sym
        fuel k q al ar mfwd mrev dmask lhsK rhsK = true →
      ∀ x, x ∈ Set.range f ↔ excl.testBit x = true := by
  intro m totP
  have hM : ∀ i, f i ≤ M := fun i => hfm ▸ hf.monotone (by simp [Fin.le_def]; omega)
  let D : Finset ℕ := (upperPairs n).image (fun p => f p.2 - f p.1)
  have hDsub : D ⊆ Finset.Icc 1 M := by
    intro d hd
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hd
    simp only [upperPairs, Finset.mem_filter] at hij
    have := hf hij.2; have := hM j
    dsimp; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hDinj : Set.InjOn (fun p : Fin n × Fin n => f p.2 - f p.1) (upperPairs n) := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [upperPairs, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := isSidon_diff_inj hf hS h₁.2 h₂.2 heq
    rfl
  have hDcard : D.card = totP := by
    rw [Finset.card_image_of_injOn hDinj, card_upperPairs]
  have hDsum : ∑ d ∈ D, d = ∑ p ∈ upperPairs n, (f p.2 - f p.1) :=
    Finset.sum_image hDinj
  let U : Finset ℕ := Finset.Icc 1 M \ D
  have hUcard : U.card = M - totP := by
    rw [Finset.card_sdiff_of_subset hDsub, Nat.card_Icc, hDcard]; omega
  have hDUsum : (∑ d ∈ D, d) + (∑ u ∈ U, u) = M * (M + 1) / 2 := by
    rw [add_comm, Finset.sum_sdiff hDsub, sum_Icc_one]
  intro fuel
  induction fuel with
  | zero => simp [dfsNoRuler]
  | succ fuel ih =>
    intro k q al ar mfwd mrev dmask lhsK rhsK hinv hok
    have hk := hinv.hk; have hq := hinv.hq; have hkq := hinv.hkq
    simp only [dfsNoRuler] at hok
    by_cases hdone : n ≤ k + q
    · rw [if_pos hdone, beq_iff_eq] at hok
      subst hok
      intro x
      rw [hinv.hfwd x]
      have hall : ∀ i : Fin n, Placed n k q i.1 := fun i => by simp [Placed]; omega
      simp [hall]
    · rw [if_neg hdone] at hok
      have hgap : ¬ ar < al + ogr.getD (n - (k + q) + 1) 0 := by
        have hs := spanLB_slice hogr hf hS (a := ⟨k - 1, by omega⟩) (b := ⟨n - q, by omega⟩)
          (by simp; omega)
        have hle : f ⟨k - 1, by omega⟩ ≤ f ⟨n - q, by omega⟩ :=
          hf.monotone (by simp [Fin.le_def]; omega)
        have heq : n - q - (k - 1) = n - (k + q) + 1 := by omega
        rw [heq, ← hinv.hal, ← hinv.har] at hs; rw [← hinv.hal, ← hinv.har] at hle; omega
      rw [if_neg hgap] at hok
      have hinner : innerBoundsOK ogr m k al ar (n - (k + q)) k lhsK
          (rhsK + (M * (M + 1) / 2 - sumTopUnused (M - totP) M dmask 0)) = false → False := by
        intro hfalse
        have hUfree : ∀ u ∈ U, dmask.testBit u = false := by
          intro u hu
          have huD : u ∉ D := (Finset.mem_sdiff.mp hu).2
          apply Bool.eq_false_iff.mpr; intro htb
          obtain ⟨i, j, _, _, hij, rfl⟩ := (hinv.hdmask u).mp htb
          exact huD (Finset.mem_image.mpr ⟨(i, j), by simp [upperPairs, hij], rfl⟩)
        have hUle : ∑ u ∈ U, u ≤ sumTopUnused (M - totP) M dmask 0 := by
          simpa using sumTopUnused_ge M (M - totP) dmask 0 U hUcard Finset.sdiff_subset hUfree
        have hDlb : M * (M + 1) / 2 - sumTopUnused (M - totP) M dmask 0 ≤
            ∑ p ∈ upperPairs n, (f p.2 - f p.1) := by omega
        have hw := weighted_diff_sum (by omega : 1 ≤ n) f hf
        have htrue : ∀ cnt v lhs rhs, k ≤ v → v + cnt = n - q →
            rhs + (∑ i ∈ Finset.univ.filter
                (fun i : Fin n => v ≤ i.1 ∧ i.1 < n - q ∧ 2 * i.1 < m), (m - 2 * i.1) * f i) ≤
              lhs + (∑ i ∈ Finset.univ.filter
                (fun i : Fin n => v ≤ i.1 ∧ i.1 < n - q ∧ m < 2 * i.1), (2 * i.1 - m) * f i) →
            innerBoundsOK ogr m k al ar cnt v lhs rhs = true := by
          intro cnt
          induction cnt with
          | zero =>
            intro v lhs rhs _ hvc hle
            have he1 : Finset.univ.filter
                (fun i : Fin n => v ≤ i.1 ∧ i.1 < n - q ∧ 2 * i.1 < m) = ∅ := by
              ext i; simp; omega
            have he2 : Finset.univ.filter
                (fun i : Fin n => v ≤ i.1 ∧ i.1 < n - q ∧ m < 2 * i.1) = ∅ := by
              ext i; simp; omega
            simp only [he1, he2, Finset.sum_empty, add_zero] at hle
            simp [innerBoundsOK, hle]
          | succ cnt ihc =>
            intro v lhs rhs hkv hvc hle
            let fv : Fin n := ⟨v, by omega⟩
            have hsp : ∀ P : ℕ → Prop, [DecidablePred P] →
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.1 ∧ i.1 < n - q ∧ P i.1),
                    (if 2 * i.1 < m then (m - 2 * i.1) * f i else (2 * i.1 - m) * f i)) =
                  (if P v then
                    (if 2 * v < m then (m - 2 * v) * f fv else (2 * v - m) * f fv) else 0) +
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n => v + 1 ≤ i.1 ∧ i.1 < n - q ∧ P i.1),
                    (if 2 * i.1 < m then (m - 2 * i.1) * f i else (2 * i.1 - m) * f i) := by
              intro P _
              have hset : Finset.univ.filter (fun i : Fin n => v ≤ i.1 ∧ i.1 < n - q ∧ P i.1) =
                  (if P v then {fv} else ∅) ∪
                    Finset.univ.filter (fun i : Fin n => v + 1 ≤ i.1 ∧ i.1 < n - q ∧ P i.1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                split_ifs with hp
                · simp only [Finset.mem_singleton, Fin.ext_iff, fv]
                  exact ⟨fun ⟨a, b, c⟩ =>
                      if he : i.1 = v then Or.inl he else Or.inr ⟨by omega, b, c⟩,
                    fun h => h.elim (fun he => ⟨by omega, by omega, he ▸ hp⟩)
                      (fun ⟨a, b, c⟩ => ⟨by omega, b, c⟩)⟩
                · simp only [Finset.notMem_empty, false_or]
                  exact ⟨fun ⟨a, b, c⟩ =>
                      ⟨by by_contra h; exact hp ((show i.1 = v by omega) ▸ c), b, c⟩,
                    fun ⟨a, b, c⟩ => ⟨by omega, b, c⟩⟩
              rw [hset, Finset.sum_union (by split_ifs <;> simp [fv])]
              by_cases hp : P v <;> simp [hp, fv]
            have hsumLt : ∀ w,
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => w ≤ i.1 ∧ i.1 < n - q ∧ 2 * i.1 < m),
                  (m - 2 * i.1) * f i) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => w ≤ i.1 ∧ i.1 < n - q ∧ 2 * i.1 < m),
                  (if 2 * i.1 < m then (m - 2 * i.1) * f i else (2 * i.1 - m) * f i) :=
              fun w => Finset.sum_congr rfl fun i hi => by
                simp only [Finset.mem_filter] at hi; rw [if_pos hi.2.2.2]
            have hsumGt : ∀ w,
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => w ≤ i.1 ∧ i.1 < n - q ∧ m < 2 * i.1),
                  (2 * i.1 - m) * f i) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => w ≤ i.1 ∧ i.1 < n - q ∧ m < 2 * i.1),
                  (if 2 * i.1 < m then (m - 2 * i.1) * f i else (2 * i.1 - m) * f i) :=
              fun w => Finset.sum_congr rfl fun i hi => by
                simp only [Finset.mem_filter] at hi
                rw [if_neg (by have := hi.2.2.2; omega)]
            rw [hsumLt v, hsp (fun t => 2 * t < m), ← hsumLt (v + 1),
              hsumGt v, hsp (fun t => m < 2 * t), ← hsumGt (v + 1)] at hle
            simp only [innerBoundsOK]
            by_cases h1 : 2 * v < m
            · have hn2 : ¬ m < 2 * v := by omega
              simp only [h1, ↓reduceIte, hn2] at hle ⊢
              have hlb : al + ogr.getD (v + 1 - k) 0 ≤ f fv := by
                have hs := spanLB_slice hogr hf hS (a := ⟨k - 1, by omega⟩) (b := fv)
                  (by simp [fv]; omega)
                have hfle : f ⟨k - 1, by omega⟩ ≤ f fv :=
                  hf.monotone (by simp [Fin.le_def, fv]; omega)
                have heq : v - (k - 1) = v + 1 - k := by omega
                rw [hinv.hal]; simp only [fv] at hs hfle ⊢; rw [heq] at hs; omega
              have hm1 := Nat.mul_le_mul_left (m - 2 * v) hlb
              exact ihc (v + 1) lhs _ (by omega) (by omega) (by omega)
            · by_cases h2 : m < 2 * v
              · simp only [h1, ↓reduceIte, h2] at hle ⊢
                have hs := spanLB_slice hogr hf hS (a := fv) (b := ⟨n - q, by omega⟩)
                  (by simp [fv]; omega)
                have hfle : f fv ≤ f ⟨n - q, by omega⟩ :=
                  hf.monotone (by simp [Fin.le_def, fv]; omega)
                have heq : n - q - v = cnt + 1 := by omega
                simp only [fv] at hs; rw [heq, ← hinv.har] at hs
                have hnar : ¬ ar < ogr.getD (cnt + 1) 0 := by omega
                rw [if_neg hnar]
                have hub : f fv ≤ ar - ogr.getD (cnt + 1) 0 := by
                  rw [← hinv.har] at hfle; simp only [fv] at hfle ⊢; omega
                have hm2 := Nat.mul_le_mul_left (2 * v - m) hub
                exact ihc (v + 1) _ rhs (by omega) (by omega) (by omega)
              · simp only [h1, ↓reduceIte, h2] at hle ⊢
                exact ihc (v + 1) lhs rhs (by omega) (by omega) (by omega)
        have hpart : ∀ (P : ℕ → Prop) [DecidablePred P] (g : Fin n → ℕ),
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ P i.1), g i) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < n - q ∧ P i.1), g i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => P i.1), g i := by
          intro P _ g
          have hd : Disjoint
              (Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ P i.1))
              (Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < n - q ∧ P i.1)) := by
            refine Finset.disjoint_filter.mpr fun i _ ⟨hp, _⟩ ⟨h1, h2, _⟩ => ?_
            rcases hp with hp | hp <;> omega
          have hu : Finset.univ.filter (fun i : Fin n => Placed n k q i.1 ∧ P i.1) ∪
              Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < n - q ∧ P i.1) =
              Finset.univ.filter (fun i : Fin n => P i.1) := by
            ext i
            constructor
            · intro hi
              rcases Finset.mem_union.mp hi with hi | hi
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.2⟩
            · intro hi
              have hp : P i.1 := (Finset.mem_filter.mp hi).2
              apply Finset.mem_union.mpr
              by_cases h1 : i.1 < k
              · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1, hp⟩)
              · by_cases h2 : n - q ≤ i.1
                · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2, hp⟩)
                · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hp⟩)
          rw [← Finset.sum_union hd, hu]
        have hlpart := hpart (fun t => m < 2 * t) (fun i => (2 * i.1 - m) * f i)
        have hrpart := hpart (fun t => 2 * t < m) (fun i => (m - 2 * i.1) * f i)
        rw [← hinv.hlhs] at hlpart; rw [← hinv.hrhs] at hrpart
        have htrue' := htrue (n - (k + q)) k lhsK
          (rhsK + (M * (M + 1) / 2 - sumTopUnused (M - totP) M dmask 0))
          le_rfl (by omega) (by dsimp only [m] at hlpart hrpart ⊢; omega)
        rw [htrue'] at hfalse; cases hfalse
      cases hib : innerBoundsOK ogr m k al ar (n - (k + q)) k lhsK
          (rhsK + (M * (M + 1) / 2 - sumTopUnused (M - totP) M dmask 0)) with
      | false => exact absurd hib hinner
      | true =>
        simp only [hib, Bool.not_true] at hok
        by_cases hkq_le : k ≤ q
        · rw [if_pos hkq_le] at hok
          let idx : Fin n := ⟨k, by omega⟩
          have hnotP : ¬ Placed n k q idx.1 := by simp [Placed, idx]; omega
          have hx_lo : al + 1 ≤ f idx := by
            have := hf (show (⟨k - 1, by omega⟩ : Fin n) < idx by simp [Fin.lt_def, idx]; omega)
            rw [hinv.hal]; omega
          have hx_hi : f idx + ogr.getD (n - (k + q)) 0 ≤ ar := by
            have hs := spanLB_slice hogr hf hS (a := idx) (b := ⟨n - q, by omega⟩)
              (by simp [idx]; omega)
            have hfle : f idx ≤ f ⟨n - q, by omega⟩ :=
              hf.monotone (by simp [Fin.le_def, idx]; omega)
            have heq : (⟨n - q, by omega⟩ : Fin n).1 - idx.1 = n - (k + q) := by
              simp [idx]; omega
            rw [heq, ← hinv.har] at hs; rw [← hinv.har] at hfle; omega
          have hnar : ¬ ar < al + 1 + ogr.getD (n - (k + q)) 0 := by omega
          rw [if_neg hnar] at hok
          have hcell := allRange_spec hok hx_lo (by omega)
          simp only [hamask idx, Bool.not_true] at hcell
          obtain ⟨hd1, hd2, hfw, hrv, hdm, hlh, hrh⟩ := stateInv_step hf hS hM hinv idx hnotP
          simp only [hd1, hd2, bne_self_eq_false, Bool.or_self] at hcell
          have hPeq : ∀ i : Fin n, Placed n k q i.1 ∨ i = idx ↔ Placed n (k + 1) q i.1 := by
            intro i; simp only [Placed, Fin.ext_iff, idx]; omega
          have hinv' : StateInv M f (k + 1) q (f idx) ar _ _ _ _ _ :=
            ⟨by omega, hq, by omega, rfl, hinv.har,
              fun y => (hfw y).trans (by simp only [hPeq]),
              fun z => (hrv z).trans (by simp only [hPeq]),
              fun d => (hdm d).trans (by simp only [hPeq]),
              hlh.trans (by congr 1; ext i; simp [hPeq]),
              hrh.trans (by congr 1; ext i; simp [hPeq])⟩
          exact ih (k + 1) q (f idx) ar _ _ _ _ _ hinv' hcell
        · rw [if_neg hkq_le] at hok
          let idx : Fin n := ⟨n - q - 1, by omega⟩
          have hv_eq : m - q = idx.1 := by simp [idx, m]; omega
          have hnotP : ¬ Placed n k q idx.1 := by simp [Placed, idx]; omega
          have hx_lo : al + ogr.getD (n - (k + q)) 0 ≤ f idx := by
            have hs := spanLB_slice hogr hf hS (a := ⟨k - 1, by omega⟩) (b := idx)
              (by simp [idx]; omega)
            have hfle : f ⟨k - 1, by omega⟩ ≤ f idx :=
              hf.monotone (by simp [Fin.le_def, idx]; omega)
            have heq : idx.1 - (⟨k - 1, by omega⟩ : Fin n).1 = n - (k + q) := by
              simp [idx]; omega
            rw [heq, ← hinv.hal] at hs; rw [← hinv.hal] at hfle; omega
          have hx_ar : f idx < ar := by
            rw [hinv.har]
            exact hf (show idx < ⟨n - q, by omega⟩ by simp [Fin.lt_def, idx]; omega)
          obtain ⟨hd1, hd2, hfw, hrv, hdm, hlh, hrh⟩ := stateInv_step hf hS hM hinv idx hnotP
          have hPeq : ∀ i : Fin n, Placed n k q i.1 ∨ i = idx ↔ Placed n k (q + 1) i.1 := by
            intro i; simp only [Placed, Fin.ext_iff, idx]; omega
          have hinv' : StateInv M f k (q + 1) al (f idx) _ _ _ _ _ :=
            ⟨hk, by omega, by omega, hinv.hal, by congr 1,
              fun y => (hfw y).trans (by simp only [hPeq]),
              fun z => (hrv z).trans (by simp only [hPeq]),
              fun d => (hdm d).trans (by simp only [hPeq]),
              hlh.trans (by congr 1; ext i; simp [hPeq]),
              hrh.trans (by congr 1; ext i; simp [hPeq])⟩
          have hcell : dfsNoRuler ogr n m M amask excl (M - totP) (M * (M + 1) / 2) sym
              fuel k (q + 1) al (f idx) (mfwd ||| (1 <<< f idx)) (mrev ||| (1 <<< (M - f idx)))
              (dmask ||| (mrev >>> (M - f idx)) ||| (mfwd >>> f idx))
              (if m < 2 * idx.1 then lhsK + (2 * idx.1 - m) * f idx else lhsK)
              (if 2 * idx.1 < m then rhsK + (m - 2 * idx.1) * f idx else rhsK) = true := by
            by_cases hsc : (sym && (k == 2 && q == 1)) = true
            · rw [if_pos hsc] at hok
              simp only [Bool.and_eq_true, beq_iff_eq] at hsc
              obtain ⟨hsT, rfl, rfl⟩ := hsc
              have h3n : 3 < n := by omega
              have hsym' := hsym hsT h3n
              have hal1 : al = f ⟨1, by omega⟩ := hinv.hal
              have hidx2 : f idx = f ⟨n - 2, by omega⟩ := by congr 1
              have hf2M : f ⟨n - 2, by omega⟩ ≤ M := hM ⟨n - 2, by omega⟩
              have hnM : ¬ M ≤ al + 1 := by
                have hpos : 0 < f ⟨n - 2, by omega⟩ := by
                  have := hf (show (⟨0, by omega⟩ : Fin n) < ⟨n - 2, by omega⟩ by
                    simp [Fin.lt_def]; omega)
                  omega
                omega
              rw [if_neg hnM] at hok
              have hhi : f idx ≤ min (ar - 1) (M - al - 1) := by omega
              have hnhi : ¬ min (ar - 1) (M - al - 1) < al + ogr.getD (n - (2 + 1)) 0 := by omega
              rw [if_neg hnhi] at hok
              have hc := allRange_spec hok hx_lo (by omega)
              simp only [hamask idx, Bool.not_true, hd1, hd2, bne_self_eq_false,
                Bool.or_self, hv_eq] at hc
              exact hc
            · rw [if_neg hsc] at hok
              have hnar : ¬ ar ≤ al + ogr.getD (n - (k + q)) 0 := by omega
              rw [if_neg hnar] at hok
              have hc := allRange_spec hok hx_lo (by omega)
              simp only [hamask idx, Bool.not_true, hd1, hd2, bne_self_eq_false,
                Bool.or_self, hv_eq] at hc
              exact hc
          exact ih k (q + 1) al (f idx) _ _ _ _ _ hinv' hcell

private lemma noRulerSpan_spec {ogr : List ℕ} (hogr : SpanLB ogr)
    {n M amask excl : ℕ} {sym : Bool} (hn : 2 ≤ n)
    (hok : noRulerSpan ogr n M amask excl sym = true)
    (f : Fin n → ℕ) (hf : StrictMono f) (hS : IsSidon (Set.range f))
    (hf0 : f ⟨0, by omega⟩ = 0) (hfm : f ⟨n - 1, by omega⟩ = M)
    (hamask : ∀ i, amask.testBit (f i) = true)
    (hsym : sym = true → ∀ (h : 3 < n), f ⟨1, by omega⟩ < M - f ⟨n - 2, by omega⟩) :
    ∀ x, x ∈ Set.range f ↔ excl.testBit x = true := by
  let m := n - 1
  let totP := n * m / 2
  have hM : ∀ i, f i ≤ M := fun i => hfm ▸ hf.monotone (by simp [Fin.le_def]; omega)
  have hDsub : (upperPairs n).image (fun p => f p.2 - f p.1) ⊆ Finset.Icc 1 M := by
    intro d hd
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hd
    simp only [upperPairs, Finset.mem_filter] at hij
    have := hf hij.2; have := hM j
    dsimp; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hDinj : Set.InjOn (fun p : Fin n × Fin n => f p.2 - f p.1) (upperPairs n) := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [upperPairs, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := isSidon_diff_inj hf hS h₁.2 h₂.2 heq; rfl
  have htotP_le : totP ≤ M := by
    have h := Finset.card_le_card hDsub
    rw [Finset.card_image_of_injOn hDinj, card_upperPairs, Nat.card_Icc] at h
    dsimp [totP, m]; omega
  simp only [noRulerSpan] at hok
  rw [if_neg (not_lt.mpr htotP_le)] at hok
  have ha0 : amask.testBit 0 = true := hf0 ▸ hamask ⟨0, by omega⟩
  have haM : amask.testBit M = true := hfm ▸ hamask ⟨n - 1, by omega⟩
  simp only [ha0, haM, Bool.not_true] at hok
  have h0ltM : 0 < M := by
    have := hf (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by simp [Fin.lt_def]; omega)
    omega
  have hP11 : ∀ i : Fin n, Placed n 1 1 i.1 ↔ i = ⟨0, by omega⟩ ∨ i = ⟨n - 1, by omega⟩ := by
    intro i; simp only [Placed, Fin.ext_iff]; omega
  have hinit : StateInv M f 1 1 0 M (1 ||| (1 <<< M)) (1 ||| (1 <<< M)) (1 <<< M) (m * M) 0 := by
    refine ⟨le_rfl, le_rfl, hn, hf0.symm, hfm.symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [Nat.testBit_or, testBit_one_eq, testBit_one_shiftLeft,
        Bool.or_eq_true, decide_eq_true_eq, hP11]
      exact ⟨fun h => h.elim (fun hx => ⟨⟨0, by omega⟩, Or.inl rfl, by omega⟩)
          (fun hx => ⟨⟨n - 1, by omega⟩, Or.inr rfl, by omega⟩),
        fun ⟨i, hi, hx⟩ => hi.elim (fun h => Or.inl (by subst h; omega))
          (fun h => Or.inr (by subst h; omega))⟩
    · intro z
      simp only [Nat.testBit_or, testBit_one_eq, testBit_one_shiftLeft,
        Bool.or_eq_true, decide_eq_true_eq, hP11]
      exact ⟨fun h => h.elim (fun hz => ⟨⟨n - 1, by omega⟩, Or.inr rfl, by omega⟩)
          (fun hz => ⟨⟨0, by omega⟩, Or.inl rfl, by omega⟩),
        fun ⟨i, hi, hz⟩ => hi.elim (fun h => Or.inr (by subst h; omega))
          (fun h => Or.inl (by subst h; omega))⟩
    · intro d
      simp only [testBit_one_shiftLeft, decide_eq_true_eq, hP11]
      refine ⟨fun hd => ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, Or.inl rfl, Or.inr rfl,
          by simp [Fin.lt_def]; omega, by omega⟩, ?_⟩
      rintro ⟨i, j, rfl | rfl, rfl | rfl, hij, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · omega
      · simp [Fin.lt_def] at hij
      · exact absurd hij (lt_irrefl _)
    · have : Finset.univ.filter (fun i : Fin n => Placed n 1 1 i.1 ∧ m < 2 * i.1) =
          {⟨n - 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP11,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [this, Finset.sum_singleton, hfm]
      have : 2 * (n - 1) - m = m := by omega
      rw [this]
    · have : Finset.univ.filter (fun i : Fin n => Placed n 1 1 i.1 ∧ 2 * i.1 < m) =
          {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP11,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [this, Finset.sum_singleton, hf0, mul_zero]
  exact dfsNoRuler_sound hogr hn f hf hS hf0 hfm hamask hsym n 1 1 0 M _ _ _ _ _ hinit hok

private def checkOGRRange (ogr : List ℕ) (t lo cnt : ℕ) : Bool :=
  allRange cnt lo fun M => noRulerSpan ogr (t + 1) M ((1 <<< (M + 1)) - 1) 0 true

private lemma spanLB_snoc_of {ogr : List ℕ} (hogr : SpanLB ogr) (bound : ℕ)
    (hlen : 1 ≤ ogr.length)
    (hok : ∀ M < bound,
      noRulerSpan ogr (ogr.length + 1) M ((1 <<< (M + 1)) - 1) 0 true = true) :
    SpanLB (ogr ++ [bound]) := by
  intro t g hg hS
  by_cases ht : t < ogr.length
  · rw [List.getD_append ogr [bound] 0 t ht]
    exact hogr t g hg hS
  · by_cases hteq : t = ogr.length
    · subst hteq
      simp only [List.getD_append_right ogr [bound] 0 ogr.length le_rfl, Nat.sub_self,
        List.getD_cons_zero]
      by_contra! hlt
      let M := g (Fin.last ogr.length) - g 0
      have hMlt : M < bound := hlt
      let f : Fin (ogr.length + 1) → ℕ := fun i => g i - g 0
      have hf : StrictMono f := fun i j hij => by
        have := hg hij; have := hg.monotone (Fin.zero_le i); dsimp [f]; omega
      have hSf : IsSidon (Set.range f) := by
        have heq : Set.range f = (· - g 0) '' Set.range g := by
          ext x; simp [f]
        rw [heq]
        exact isSidon_shift_sub hS (g 0) (by rintro _ ⟨i, rfl⟩; exact hg.monotone (Fin.zero_le i))
      have hf0 : f ⟨0, by omega⟩ = 0 := Nat.sub_self _
      have hfm : f ⟨ogr.length, by omega⟩ = M := rfl
      have hcell := hok M hMlt
      have hones : ∀ x ≤ M, ((1 <<< (M + 1)) - 1).testBit x = true := fun x hx => by
        rw [show (1 <<< (M + 1)) - 1 = 2 ^ (M + 1) - 1 by simp [Nat.shiftLeft_eq],
          Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hrun : ∀ (h : Fin (ogr.length + 1) → ℕ), StrictMono h → IsSidon (Set.range h) →
          h ⟨0, by omega⟩ = 0 → h ⟨ogr.length, by omega⟩ = M →
          (∀ h3 : 3 < ogr.length + 1, h ⟨1, by omega⟩ < M - h ⟨ogr.length - 1, by omega⟩) →
          False := fun h hh hSh hh0 hhm hhsym => by
        have hres := noRulerSpan_spec hogr (by omega) hcell h hh hSh hh0 hhm
          (fun i => hones _ (hhm ▸ hh.monotone (by simp [Fin.le_def]; omega)))
          (fun _ h3 => hhsym h3)
        have := (hres 0).mp ⟨⟨0, by omega⟩, hh0⟩
        simp at this
      by_cases h3 : 3 < ogr.length + 1
      · have hne : f ⟨1, by omega⟩ ≠ M - f ⟨ogr.length - 1, by omega⟩ := by
          intro heq
          have ⟨h0eq, _⟩ := isSidon_diff_inj hf hSf
            (i₁ := ⟨0, by omega⟩) (j₁ := ⟨1, by omega⟩)
            (i₂ := ⟨ogr.length - 1, by omega⟩) (j₂ := ⟨ogr.length, by omega⟩)
            (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega) (by omega)
          simp [Fin.ext_iff] at h0eq; omega
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact hrun f hf hSf hf0 hfm (fun _ => hlt')
        · let f' : Fin (ogr.length + 1) → ℕ := fun i => M - f i.rev
          have hfM : ∀ i, f i ≤ M := fun i => hfm ▸ hf.monotone (by simp [Fin.le_def]; omega)
          have hf' : StrictMono f' := fun i j hij => by
            have := hf (Fin.rev_lt_rev.mpr hij); have := hfM i.rev; have := hfM j.rev
            dsimp [f']; omega
          have hf'0 : f' ⟨0, by omega⟩ = 0 := by
            have hr0 : (⟨0, by omega⟩ : Fin (ogr.length + 1)).rev = ⟨ogr.length, by omega⟩ := by
              ext; simp [Fin.rev]
            change M - f (⟨0, by omega⟩ : Fin (ogr.length + 1)).rev = 0
            rw [hr0, hfm, Nat.sub_self]
          have hf'm : f' ⟨ogr.length, by omega⟩ = M := by
            have hrm : (⟨ogr.length, by omega⟩ : Fin (ogr.length + 1)).rev = ⟨0, by omega⟩ := by
              ext; simp [Fin.rev]
            change M - f (⟨ogr.length, by omega⟩ : Fin (ogr.length + 1)).rev = M
            rw [hrm, hf0, Nat.sub_zero]
          refine hrun f' hf' (isSidon_reflect hfM hSf) hf'0 hf'm (fun _ => ?_)
          have hr1 : (⟨1, by omega⟩ : Fin (ogr.length + 1)).rev = ⟨ogr.length - 1, by omega⟩ := by
            ext; simp [Fin.rev]
          have hr2 : (⟨ogr.length - 1, by omega⟩ : Fin (ogr.length + 1)).rev = ⟨1, by omega⟩ := by
            ext; simp [Fin.rev]; omega
          have := hfM ⟨1, by omega⟩; have := hfM ⟨ogr.length - 1, by omega⟩
          dsimp [f']; rw [hr1, hr2]; omega
      · exact hrun f hf hSf hf0 hfm (fun h3' => absurd h3' h3)
    · have : ogr.length + 1 ≤ t := by omega
      rw [List.getD_eq_default _ _ (by simp; omega)]
      exact Nat.zero_le _

private lemma spanLB_snoc {ogr : List ℕ} (hogr : SpanLB ogr) (bound : ℕ)
    (hlen : 1 ≤ ogr.length) (hok : checkOGRRange ogr ogr.length 0 bound = true) :
    SpanLB (ogr ++ [bound]) :=
  spanLB_snoc_of hogr bound hlen fun _ hM => allRange_spec hok (Nat.zero_le _) (by omega)

private def ogrTable8 : List ℕ := [0, 1, 3, 6, 11, 17, 25, 34]
private def ogrTable : List ℕ := [0, 1, 3, 6, 11, 17, 25, 34, 44]

set_option maxHeartbeats 1200000 in
-- Pure-kernel branch-and-bound reduction for OGR-9 lower bound (kernel reduction).
private lemma checkOGR9_a : checkOGRRange ogrTable8 8 0 41 = true := by rfl
set_option maxHeartbeats 1200000 in
-- Pure-kernel branch-and-bound reduction for OGR-9 lower bound (kernel reduction).
private lemma checkOGR9_b : checkOGRRange ogrTable8 8 41 2 = true := by rfl
set_option maxHeartbeats 1200000 in
-- Pure-kernel branch-and-bound reduction for OGR-9 lower bound (kernel reduction).
private lemma checkOGR9_c : checkOGRRange ogrTable8 8 43 1 = true := by rfl

private lemma spanLB_ogrTable : SpanLB ogrTable := by
  have h0 : SpanLB [0] := fun t _ _ _ => by cases t <;> simp
  have h1 : SpanLB [0, 1] := spanLB_snoc h0 1 (by decide) (by rfl)
  have h2 : SpanLB [0, 1, 3] := spanLB_snoc h1 3 (by decide) (by rfl)
  have h3 : SpanLB [0, 1, 3, 6] := spanLB_snoc h2 6 (by decide) (by rfl)
  have h4 : SpanLB [0, 1, 3, 6, 11] := spanLB_snoc h3 11 (by decide) (by rfl)
  have h5 : SpanLB [0, 1, 3, 6, 11, 17] := spanLB_snoc h4 17 (by decide) (by rfl)
  have h6 : SpanLB [0, 1, 3, 6, 11, 17, 25] := spanLB_snoc h5 25 (by decide) (by rfl)
  have h7 : SpanLB ogrTable8 := spanLB_snoc h6 34 (by decide) (by rfl)
  refine spanLB_snoc_of h7 44 (by decide) fun M hM => ?_
  by_cases h41 : M < 41
  · exact allRange_spec checkOGR9_a (Nat.zero_le M) (by omega)
  · by_cases h43 : M < 43
    · exact allRange_spec checkOGR9_b (by omega) (by omega)
    · exact allRange_spec checkOGR9_c (by omega) (by omega)

private def ogr9Fwd : List ℕ := [0, 1, 5, 12, 25, 27, 35, 41, 44]
private def sAList : List ℕ := [3, 4, 8, 15, 28, 30, 38, 44, 47]
private def sBList : List ℕ := [3, 6, 12, 20, 22, 35, 42, 46, 47]

set_option maxHeartbeats 1600000 in
-- Pure-kernel branch-and-bound reduction for OGR-9 uniqueness (kernel reduction).
private lemma unique_ogr9 :
    noRulerSpan ogrTable 9 44 ((1 <<< 45) - 1) (maskOfList ogr9Fwd) true = true := by rfl

private def setA : Finset ℕ := (Finset.Icc 1 47).erase 2

/-- Bitmask of `{x - 1 | x ∈ A \ S}` for `x ∈ {1, 3, 4, …, 47}`. -/
private def shiftedAvoidMask (forb : List ℕ) : ℕ :=
  (List.range 47).foldl
    (fun acc y => if y + 1 == 2 || forb.contains (y + 1) then acc else acc ||| (1 <<< y)) 0

private lemma testBit_shiftedAvoidMask (forb : List ℕ) (x : ℕ) (hx : x ∈ setA)
    (hnot : x ∉ forb) : (shiftedAvoidMask forb).testBit (x - 1) = true := by
  have hx' : 1 ≤ x ∧ x ≤ 47 ∧ x ≠ 2 := by
    simp only [setA, Finset.mem_erase, Finset.mem_Icc] at hx
    exact ⟨hx.2.1, hx.2.2, hx.1⟩
  let bad : ℕ → Bool := fun y => y + 1 == 2 || forb.contains (y + 1)
  have aux : ∀ (ys : List ℕ) (acc b : ℕ),
      (ys.foldl (fun a y => if bad y then a else a ||| (1 <<< y)) acc).testBit b =
      (acc.testBit b || ys.any (fun y => !(bad y) && (y == b))) := by
    intro ys; induction ys with
    | nil => simp
    | cons y ys ih =>
      intro acc b; simp only [List.foldl_cons, List.any_cons]
      cases hc : bad y
      · rw [if_neg (by simp), ih, Nat.testBit_or, testBit_one_shiftLeft]
        have hxb : decide (b = y) = (y == b) := by
          cases decEq b y with
          | isTrue h => subst h; simp
          | isFalse h => simp [h, beq_false_of_ne (Ne.symm h)]
        simp [hxb, Bool.or_assoc]
      · rw [if_pos rfl, ih]; simp
  change ((List.range 47).foldl (fun a y => if bad y then a else a ||| (1 <<< y)) 0).testBit
      (x - 1) = true
  rw [aux]
  simp only [bad, Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
    List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq]
  refine ⟨x - 1, by omega, ⟨by omega, ?_⟩, rfl⟩
  rwa [show x - 1 + 1 = x by omega]

set_option maxHeartbeats 800000 in
-- Pure-kernel branch-and-bound reduction on `A \ S₁` of span 44 (kernel reduction).
private lemma no_ruler_avoid_sA_44 :
    noRulerSpan ogrTable 9 44 (shiftedAvoidMask sAList) 0 false = true := by rfl

set_option maxHeartbeats 1200000 in
-- Pure-kernel branch-and-bound reduction on `A \ S₁` of span 45 (kernel reduction).
private lemma no_ruler_avoid_sA_45 :
    noRulerSpan ogrTable 9 45 (shiftedAvoidMask sAList) 0 false = true := by rfl

set_option maxHeartbeats 1000000 in
-- Pure-kernel branch-and-bound reduction on `A \ S₂` of span 44 (kernel reduction).
private lemma no_ruler_avoid_sB_44 :
    noRulerSpan ogrTable 9 44 (shiftedAvoidMask sBList) 0 false = true := by rfl

private lemma ruler9_in_Icc_3_47 {s : Finset ℕ} (hsub : s ⊆ Finset.Icc 3 47)
    (hcard : s.card = 9) (hS : IsSidon (s : Set ℕ)) :
    s = sAList.toFinset ∨ s = sBList.toFinset := by
  let g : Fin 9 → ℕ := s.orderEmbOfFin hcard
  have hg : StrictMono g := (s.orderEmbOfFin hcard).strictMono
  have hrange : Set.range g = (s : Set ℕ) := by simp [g]
  have hSg : IsSidon (Set.range g) := hrange ▸ hS
  have hg0 : 3 ≤ g 0 := (Finset.mem_Icc.mp (hsub (s.orderEmbOfFin_mem hcard 0))).1
  have hg8 : g (Fin.last 8) ≤ 47 :=
    (Finset.mem_Icc.mp (hsub (s.orderEmbOfFin_mem hcard (Fin.last 8)))).2
  have hspan : 44 ≤ g (Fin.last 8) - g 0 := spanLB_ogrTable 8 g hg hSg
  have hg0_eq : g 0 = 3 := by omega
  have hg8_eq : g (Fin.last 8) = 47 := by omega
  let f : Fin 9 → ℕ := fun i => g i - 3
  have hf : StrictMono f := fun i j hij => by
    have := hg hij; have := hg.monotone (Fin.zero_le i); dsimp [f]; omega
  have hSf : IsSidon (Set.range f) := by
    have : Set.range f = (· - 3) '' Set.range g := by ext x; simp [f]
    rw [this]
    exact isSidon_shift_sub hSg 3 (by
      rintro _ ⟨i, rfl⟩; have := hg.monotone (Fin.zero_le i); omega)
  have hf0 : f ⟨0, by omega⟩ = 0 := by dsimp [f]; change g 0 - 3 = 0; omega
  have hf8 : f ⟨8, by omega⟩ = 44 := by dsimp [f]; change g (Fin.last 8) - 3 = 44; omega
  have hfM : ∀ i, f i ≤ 44 := fun i => hf8 ▸ hf.monotone (by simp [Fin.le_def]; omega)
  have hones : ∀ x ≤ 44, ((1 <<< 45) - 1).testBit x = true := fun x hx => by
    rw [show (1 <<< 45) - 1 = 2 ^ 45 - 1 by rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have hne : f ⟨1, by omega⟩ ≠ 44 - f ⟨7, by omega⟩ := by
    intro heq
    have hlt01 : (⟨0, by omega⟩ : Fin 9) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    have hlt78 : (⟨7, by omega⟩ : Fin 9) < ⟨8, by omega⟩ := by simp [Fin.lt_def]
    have ⟨h01, _⟩ := isSidon_diff_inj hf hSf hlt01 hlt78 (by omega)
    cases h01
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem := noRulerSpan_spec spanLB_ogrTable (by decide) unique_ogr9 f hf hSf hf0 hf8
      (fun i => hones _ (hfM i)) (fun _ _ => hlt)
    left; ext x
    simp only [List.mem_toFinset]
    constructor
    · intro hxs
      have h3x : 3 ≤ x := (Finset.mem_Icc.mp (hsub hxs)).1
      have hfx : x - 3 ∈ Set.range f := by
        obtain ⟨i, rfl⟩ : x ∈ Set.range g := hrange.symm ▸ hxs
        exact ⟨i, rfl⟩
      have hin : x - 3 ∈ ogr9Fwd := (testBit_maskOfList ogr9Fwd (x - 3)).mp ((hmem (x - 3)).mp hfx)
      simp only [ogr9Fwd, sAList, List.mem_cons, List.not_mem_nil, or_false] at hin ⊢
      omega
    · intro hxs
      have h3x : 3 ≤ x ∧ x - 3 ∈ ogr9Fwd := by
        simp only [sAList, ogr9Fwd, List.mem_cons, List.not_mem_nil, or_false] at hxs ⊢
        omega
      obtain ⟨i, hi⟩ := (hmem (x - 3)).mpr ((testBit_maskOfList ogr9Fwd (x - 3)).mpr h3x.2)
      have hgi : g i = x := by have := hg.monotone (Fin.zero_le i); dsimp [f] at hi; omega
      exact hgi ▸ s.orderEmbOfFin_mem hcard i
  · let f' : Fin 9 → ℕ := fun i => 44 - f i.rev
    have hf' : StrictMono f' := fun i j hij => by
      have := hf (Fin.rev_lt_rev.mpr hij); have := hfM i.rev; have := hfM j.rev; dsimp [f']; omega
    have hf'0 : f' ⟨0, by omega⟩ = 0 := by change 44 - f ⟨8, by omega⟩ = 0; omega
    have hf'8 : f' ⟨8, by omega⟩ = 44 := by change 44 - f ⟨0, by omega⟩ = 44; omega
    have hlt' : f' ⟨1, by omega⟩ < 44 - f' ⟨7, by omega⟩ := by
      change 44 - f ⟨7, by omega⟩ < 44 - (44 - f ⟨1, by omega⟩)
      have := hfM ⟨1, by omega⟩; have := hfM ⟨7, by omega⟩; omega
    have hmem := noRulerSpan_spec spanLB_ogrTable (by decide) unique_ogr9 f' hf'
      (isSidon_reflect hfM hSf) hf'0 hf'8
      (fun i => hones _ (by dsimp [f']; omega)) (fun _ _ => hlt')
    right; ext x
    simp only [List.mem_toFinset]
    constructor
    · intro hxs
      have hxI := Finset.mem_Icc.mp (hsub hxs)
      have hfx : 47 - x ∈ Set.range f' := by
        obtain ⟨i, rfl⟩ : x ∈ Set.range g := hrange.symm ▸ hxs
        refine ⟨i.rev, ?_⟩
        dsimp [f', f]; rw [Fin.rev_rev]; omega
      have hin : 47 - x ∈ ogr9Fwd :=
        (testBit_maskOfList ogr9Fwd (47 - x)).mp ((hmem (47 - x)).mp hfx)
      simp only [ogr9Fwd, sBList, List.mem_cons, List.not_mem_nil, or_false] at hin ⊢
      omega
    · intro hxs
      have hx' : x ≤ 47 ∧ 47 - x ∈ ogr9Fwd := by
        simp only [sBList, ogr9Fwd, List.mem_cons, List.not_mem_nil, or_false] at hxs ⊢
        omega
      obtain ⟨i, hi⟩ := (hmem (47 - x)).mpr ((testBit_maskOfList ogr9Fwd (47 - x)).mpr hx'.2)
      have hgi : g i.rev = x := by
        have h1 := hg.monotone (Fin.zero_le i.rev)
        have h2 : g i.rev - 3 ≤ 44 := hfM i.rev
        have h3 : x ≤ 47 := hx'.1
        dsimp [f', f] at hi; omega
      exact hgi ▸ s.orderEmbOfFin_mem hcard i.rev

private lemma not_ruler9_in_setA_sdiff {r : Finset ℕ} (hsub : r ⊆ setA) (hcard : r.card = 9)
    (hS : IsSidon (r : Set ℕ)) (hdisj : Disjoint r sAList.toFinset ∨ Disjoint r sBList.toFinset) :
    False := by
  let g : Fin 9 → ℕ := r.orderEmbOfFin hcard
  have hg : StrictMono g := (r.orderEmbOfFin hcard).strictMono
  have hrange : Set.range g = (r : Set ℕ) := by simp [g]
  have hSg : IsSidon (Set.range g) := hrange ▸ hS
  have hmemA : ∀ i, g i ∈ setA := fun i => hsub (r.orderEmbOfFin_mem hcard i)
  have hspan : 44 ≤ g (Fin.last 8) - g 0 := spanLB_ogrTable 8 g hg hSg
  have hg0A := hmemA 0
  have hg8A := hmemA (Fin.last 8)
  have hg0I : 1 ≤ g 0 ∧ g 0 ≤ 47 ∧ g 0 ≠ 2 := by
    simp only [setA, Finset.mem_erase, Finset.mem_Icc] at hg0A
    exact ⟨hg0A.2.1, hg0A.2.2, hg0A.1⟩
  have hg8I : 1 ≤ g (Fin.last 8) ∧ g (Fin.last 8) ≤ 47 ∧ g (Fin.last 8) ≠ 2 := by
    simp only [setA, Finset.mem_erase, Finset.mem_Icc] at hg8A
    exact ⟨hg8A.2.1, hg8A.2.2, hg8A.1⟩
  let f : Fin 9 → ℕ := fun i => g i - 1
  have hf : StrictMono f := fun i j hij => by
    have := hg hij; have := hg.monotone (Fin.zero_le i); dsimp [f]; omega
  have hSf : IsSidon (Set.range f) := by
    have : Set.range f = (· - 1) '' Set.range g := by ext x; simp [f]
    rw [this]
    exact isSidon_shift_sub hSg 1 (by
      rintro _ ⟨i, rfl⟩; have := hg.monotone (Fin.zero_le i); omega)
  rcases hdisj with hdA | hdB
  · have hnot : ∀ i, g i ∉ sAList := fun i hi =>
      Finset.disjoint_left.mp hdA (r.orderEmbOfFin_mem hcard i) (List.mem_toFinset.mpr hi)
    have hg0_ne3 : g 0 ≠ 3 := fun h => hnot 0 (by rw [h]; decide)
    have hg8_ne47 : g (Fin.last 8) ≠ 47 := fun h => hnot (Fin.last 8) (by rw [h]; decide)
    have hg0_eq : g 0 = 1 := by omega
    have hf0 : f ⟨0, by omega⟩ = 0 := by dsimp [f]; change g 0 - 1 = 0; omega
    have ham : ∀ i, (shiftedAvoidMask sAList).testBit (f i) = true := fun i =>
      testBit_shiftedAvoidMask sAList (g i) (hmemA i) (hnot i)
    have hcases : g (Fin.last 8) = 45 ∨ g (Fin.last 8) = 46 := by omega
    rcases hcases with h8 | h8
    · have hres := noRulerSpan_spec spanLB_ogrTable (by decide) no_ruler_avoid_sA_44
        f hf hSf hf0 (by dsimp [f]; change g (Fin.last 8) - 1 = 44; omega) ham (by simp)
      exact absurd ((hres 0).mp ⟨⟨0, by omega⟩, hf0⟩) (by simp)
    · have hres := noRulerSpan_spec spanLB_ogrTable (by decide) no_ruler_avoid_sA_45
        f hf hSf hf0 (by dsimp [f]; change g (Fin.last 8) - 1 = 45; omega) ham (by simp)
      exact absurd ((hres 0).mp ⟨⟨0, by omega⟩, hf0⟩) (by simp)
  · have hnot : ∀ i, g i ∉ sBList := fun i hi =>
      Finset.disjoint_left.mp hdB (r.orderEmbOfFin_mem hcard i) (List.mem_toFinset.mpr hi)
    have hg0_ne3 : g 0 ≠ 3 := fun h => hnot 0 (by rw [h]; decide)
    have hg8_ne47 : g (Fin.last 8) ≠ 47 := fun h => hnot (Fin.last 8) (by rw [h]; decide)
    have hg8_ne46 : g (Fin.last 8) ≠ 46 := fun h => hnot (Fin.last 8) (by rw [h]; decide)
    have hg0_eq : g 0 = 1 := by omega
    have hg8_eq : g (Fin.last 8) = 45 := by omega
    have hf0 : f ⟨0, by omega⟩ = 0 := by dsimp [f]; change g 0 - 1 = 0; omega
    have ham : ∀ i, (shiftedAvoidMask sBList).testBit (f i) = true := fun i =>
      testBit_shiftedAvoidMask sBList (g i) (hmemA i) (hnot i)
    have hres := noRulerSpan_spec spanLB_ogrTable (by decide) no_ruler_avoid_sB_44
      f hf hSf hf0 (by dsimp [f]; change g (Fin.last 8) - 1 = 44; omega) ham (by simp)
    exact absurd ((hres 0).mp ⟨⟨0, by omega⟩, hf0⟩) (by simp)

private lemma not_hasDGRIn_two_nine_setA : ¬ HasDGRIn 2 9 setA := by
  rintro ⟨R, hcard, hmem, hdisj⟩
  obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hrA, hrc, hrS⟩ := hmem r (by simp)
  obtain ⟨hsA, hsc, hsS⟩ := hmem s (by simp)
  have hd : Disjoint r s := hdisj r (by simp) s (by simp) hrs
  have sub3 : ∀ {t : Finset ℕ}, t ⊆ setA → 1 ∉ t → t ⊆ Finset.Icc 3 47 := fun ht h1 x hx => by
    have hxA := ht hx
    simp only [setA, Finset.mem_erase, Finset.mem_Icc] at hxA ⊢
    have hx1 : x ≠ 1 := fun he => h1 (he ▸ hx)
    omega
  by_cases h1s : 1 ∈ s
  · have h1r : 1 ∉ r := Finset.disjoint_right.mp hd h1s
    rcases ruler9_in_Icc_3_47 (sub3 hrA h1r) hrc hrS with rfl | rfl
    · exact not_ruler9_in_setA_sdiff hsA hsc hsS (Or.inl hd.symm)
    · exact not_ruler9_in_setA_sdiff hsA hsc hsS (Or.inr hd.symm)
  · rcases ruler9_in_Icc_3_47 (sub3 hsA h1s) hsc hsS with rfl | rfl
    · exact not_ruler9_in_setA_sdiff hrA hrc hrS (Or.inl hd)
    · exact not_ruler9_in_setA_sdiff hrA hrc hrS (Or.inr hd)

end Helpers

/--
The exact minimum interval length admitting two disjoint $9$-mark Golomb rulers is
$H(2, 9) = 46$: $\{1, \ldots, 46\}$ contains the two disjoint $9$-mark Golomb rulers
$\{1, 4, 10, 18, 20, 33, 40, 44, 45\}$ and $\{2, 3, 7, 14, 27, 29, 37, 43, 46\}$, whereas for
every $1 \le M < 46$ any $9$-mark Golomb ruler in $\{1, \ldots, M\}$ has span at least
$G(9) = 44$ and therefore must contain $1$, preventing two such rulers from being disjoint.
-/
theorem isLeastDGRScope_two_nine : IsLeastDGRScope 2 9 46 := by
  refine ⟨by omega, hasDGRIn_two_nine_46, fun M _ hM ⟨R, hcard, hmem, hdisj⟩ => ?_⟩
  obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp hcard
  have h1 : ∀ {t : Finset ℕ}, t ⊆ Finset.Icc 1 M → t.card = 9 → IsSidon (t : Set ℕ) → 1 ∈ t := by
    intro t ht hc hS
    let g : Fin 9 → ℕ := t.orderEmbOfFin hc
    have h0 := (Finset.mem_Icc.mp (ht (t.orderEmbOfFin_mem hc 0))).1
    have h8 := (Finset.mem_Icc.mp (ht (t.orderEmbOfFin_mem hc (Fin.last 8)))).2
    have hsp : 44 ≤ g (Fin.last 8) - g 0 :=
      spanLB_ogrTable 8 g (t.orderEmbOfFin hc).strictMono (by simpa [g] using hS)
    have hg0 : (t.orderEmbOfFin hc) 0 = 1 := by dsimp only [g] at hsp; omega
    exact hg0 ▸ t.orderEmbOfFin_mem hc 0
  obtain ⟨hrM, hrc, hrS⟩ := hmem r (by simp)
  obtain ⟨hsM, hsc, hsS⟩ := hmem s (by simp)
  exact Finset.disjoint_left.mp (hdisj r (by simp) s (by simp) hrs)
    (h1 hrM hrc hrS) (h1 hsM hsc hsS)

/--
The $46$-element singly punctured positive-integer interval
$A = \{1, \ldots, 47\} \setminus \{2\}$ contains no two disjoint $9$-mark Golomb rulers.
-/
theorem not_hasDGRIn_two_nine_punctured : ¬ HasDGRIn 2 9 ((Finset.Icc 1 47).erase 2) :=
  not_hasDGRIn_two_nine_setA

/--
Disproof of the Disjoint Golomb Rulers Conjecture (Xiu–Fan–Liang, arXiv:1405.4535, Conjecture 1;
Xu–Xiu–Fan–Liang, arXiv:2409.14409, Conjecture 1): at $I = 2$, $J = 9$, $H(2, 9) = 46$, yet the
$46$-element set $A = \{1, \ldots, 47\} \setminus \{2\}$ contains no two disjoint $9$-mark Golomb
rulers.
-/
theorem disjoint_golomb_rulers :
    ¬ (∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A) := by
  intro h
  obtain ⟨N, ⟨_, _, hmin⟩, hA⟩ := h 2 9 (by omega) (by omega)
  have hNle : N ≤ 46 := by
    by_contra! hlt
    exact hmin 46 (by omega) hlt hasDGRIn_two_nine_46
  have hAcard : setA.card = 46 := by
    simp [setA, Finset.card_erase_of_mem]
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (hNle.trans_eq hAcard.symm)
  have hA'pos : ∀ a ∈ A', 0 < a := fun a ha => by
    have := hA'sub ha
    simp only [setA, Finset.mem_erase, Finset.mem_Icc] at this
    exact this.2.1
  obtain ⟨R, hRc, hRm, hRd⟩ := hA A' hA'pos hA'card
  exact not_hasDGRIn_two_nine_setA
    ⟨R, hRc, fun r hr => ⟨(hRm r hr).1.trans hA'sub, (hRm r hr).2⟩, hRd⟩

set_option linter.hashCommand false in
/--
info: 'DisjointGolombRulers.disjoint_golomb_rulers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms disjoint_golomb_rulers

set_option linter.hashCommand false in
/--
info: 'DisjointGolombRulers.isLeastDGRScope_two_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isLeastDGRScope_two_nine

set_option linter.hashCommand false in
/--
info: 'DisjointGolombRulers.not_hasDGRIn_two_nine_punctured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_hasDGRIn_two_nine_punctured

end DisjointGolombRulers
