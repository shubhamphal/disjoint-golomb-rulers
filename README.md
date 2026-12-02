# Disproof of the Disjoint Golomb Rulers Conjecture — Lean 4 Formalization

Unconditional, formally verified Lean 4 disproof of **Conjecture 1** of B. Xiu, C. Fan, and
M. Liang, [*On Disjoint Golomb Rulers*](https://arxiv.org/abs/1405.4535) (2014), restated as
**Conjecture 1** of X. Xu, B. Xiu, C. Fan, and M. Liang,
[*Some constructive results on Disjoint Golomb Rulers*](https://arxiv.org/abs/2409.14409) (2024)
(building on Kløve 1990, Shearer 1998, and Komlós–Sulyok–Szemerédi 1975), matching the exact
definitions and conjecture statement in
[`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean).

## Main Results

For positive integers $I$ and $J$, let $H(I, J)$ denote the least positive integer $N$ such that
$\{1, \ldots, N\}$ contains $I$ pairwise disjoint $J$-mark Golomb rulers (equivalently, $J$-element
Sidon sets). Conjecture 1 asserts that every set of $H(I, J)$ positive integers contains $I$
pairwise disjoint $J$-mark Golomb rulers. We refute this at $(I, J) = (2, 9)$:

1. **`DisjointGolombRulers.isLeastDGRScope_two_nine`**: $H(2, 9) = 46$, witnessed in $\{1, \ldots, 46\}$
   by the disjoint $9$-mark Golomb rulers $\{1, 4, 10, 18, 20, 33, 40, 44, 45\}$ and
   $\{2, 3, 7, 14, 27, 29, 37, 43, 46\}$ and obstructed below $46$ by the optimal Golomb ruler
   length $G(9) = 44$.
2. **`DisjointGolombRulers.not_hasDGRIn_two_nine_punctured`**: The $46$-element punctured interval
   $A = \{1, \ldots, 47\} \setminus \{2\}$ contains no two disjoint $9$-mark Golomb rulers.
3. **`DisjointGolombRulers.disjoint_golomb_rulers`**: Exact negation of Conjecture 1.

The proof establishes the optimal Golomb ruler length lower bounds $G(1), \ldots, G(9)$, the
uniqueness (up to reflection) of the length-$44$ $9$-mark ruler, and the non-existence of a disjoint
partner in $A$ entirely inside the Lean 4 kernel via a verified branch-and-bound procedure using
Shearer's missing-difference inequality. All declarations depend strictly on
`[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` `native_decide`).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (64 lines, Mathlib imports only).
- `Solution.lean` — re-exports `DisjointGolombRulers` for mechanical verification by `lake comparator`.
- `DisjointGolombRulers.lean` — complete self-contained Lean 4 proof (1,564 lines).
- `paper/disjoint_golomb_rulers.tex`, `paper/disjoint_golomb_rulers.pdf` — standalone 12-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
