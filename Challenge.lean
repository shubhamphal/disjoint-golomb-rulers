module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Challenge Statement — Disproof of the Disjoint Golomb Rulers Conjecture

For positive integers `I` and `J`, let `H(I, J)` denote the least positive integer `N` such that
`{1, …, N}` contains `I` pairwise disjoint `J`-mark Golomb rulers (that is, `J`-element Sidon
subsets of `ℕ`). Conjecture 1 of B. Xiu, C. Fan, and M. Liang (*On Disjoint Golomb Rulers*,
arXiv:1405.4535, 2014), restated as Conjecture 1 of X. Xu, B. Xiu, C. Fan, and M. Liang (*Some
constructive results on Disjoint Golomb Rulers*, arXiv:2409.14409, 2024), asserts that every set
`A` of `H(I, J)` positive integers contains `I` pairwise disjoint `J`-mark Golomb rulers.

We disprove this conjecture at `I = 2`, `J = 9`: the minimum interval scope is `H(2, 9) = 46`, yet
the 46-element punctured interval `A = {1, …, 47} \ {2}` contains no two disjoint 9-mark Golomb
rulers. All definitions match `FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean` and
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` verbatim.
-/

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

/-- The exact minimum interval scope for two disjoint $9$-mark Golomb rulers is $H(2, 9) = 46$. -/
theorem isLeastDGRScope_two_nine : IsLeastDGRScope 2 9 46 := by
  sorry

/-- The $46$-element set $\{1, \ldots, 47\} \setminus \{2\}$ contains no two disjoint $9$-mark
Golomb rulers. -/
theorem not_hasDGRIn_two_nine_punctured : ¬ HasDGRIn 2 9 ((Finset.Icc 1 47).erase 2) := by
  sorry

/-- Disproof of the Disjoint Golomb Rulers Conjecture (Xiu–Fan–Liang 2014, arXiv:1405.4535,
Conjecture 1; Xu–Xiu–Fan–Liang 2024, arXiv:2409.14409, Conjecture 1). -/
theorem disjoint_golomb_rulers :
    ¬ (∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A) := by
  sorry

end DisjointGolombRulers
