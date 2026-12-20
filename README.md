# Singly exponential semialgebraic triangulation — Lean problem statements

`Triang/Statements.lean` states, in Lean 4 with Mathlib, whether every closed and bounded
semialgebraic set `S ⊆ ℝᵏ` defined by `s` polynomials of degree at most `d` admits a
semialgebraic triangulation with `(sd)^(k^O(1))` simplices. The best known bound, from
cylindrical algebraic decomposition, is `(sd)^(2^O(k))`.

## Build

* Toolchain: `leanprover/lean4:v4.34.1` (see `lean-toolchain`).
* Mathlib pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612` (the revision used by
  `openai/math`), see `lakefile.lean`.
* `lake exe cache get && lake build`. The file imports only the parts of Mathlib it needs.

## What to prove

The definitions are in `Triang/Statements.lean`. Use `import Triang` for the
checked library. Each unfinished theorem has its own file in `Problems/` so
that no open goal or opposing conjecture is available as a premise. For
example, run `lake env lean Problems/fixedDegreeTorsion.lean` to work on that
goal. These files still contain the original placeholders and are excluded
from the library build.

| Target | Status | Notes |
|---|---|---|
| `singlyExpEffectiveTriangulation` / `not_…` | open | main conjecture; homeomorphism must also have singly exponential description |
| `singlyExpTriangulation` / `not_…` | open | existence of small triangulations only |
| `singlyExpHomotopyModel` / `not_…` | open | requires full homotopy equivalence, beyond a truncated replacement |
| `quasiSinglyExpHomotopyModel` | open | `(sd)^(k^O(log k))`; would already be new |
| `singlyExpLerayCover` / `not_…` | open | closed pieces with contractible nonempty intersections |
| `singlyExpComponentCover` | open | multinerve: each component of each intersection contractible; weaker than Leray |
| `singlyExpAcyclicComponentCover` | open | each component of each intersection integrally acyclic; weakest cover target |
| `singlyExpBasicTorsion` | open | torsion for basic closed sets (one clause); implies the general bound given neighbourhood retracts |
| `singlyExpSmoothTorsion` | open | torsion for compact smooth hypersurface pieces; implies the general bound given retracts and Sard |
| `singlyExpCompactSmoothTorsion` | open | torsion for whole compact smooth hypersurfaces `{G = 0}`; equivalent to `singlyExpTorsion` given neighbourhood retracts |
| `singlyExpFermatTorsion` | open | torsion for smooth hypersurfaces `{∑ xᵢ^m + Q = 0}`, `m` even, `deg Q < m`; equivalent to `singlyExpTorsion` given neighbourhood retracts |
| `singlyExpTorsion` / `not_…` | open | necessary for singly exponential triangulations and homotopy models |
| `doublyExpEffectiveTriangulation` | calibration | needs quantitative bounds for both faces and graph complexity |
| `fixedDegreeTorsion` | calibration | the geometric replacement step of Basu–Karisani Thm 1 remains to be formalized |
| `homotopyModel_implies_torsion` | proved | `Triang/HomotopyModel.lean` |

The implications `effective → size → homotopy model → torsion`, the calibration lemma
`singlyExp_le_doublyExp`, and `not_torsion_implies_not_triangulation` are proved.
`singlyExpHomotopyModel_implies_quasi` and
`quasiHomotopyModel_implies_quasiTorsion` give the corresponding implications
with a logarithmic factor in the exponent. Failure of the singly exponential
torsion bound alone leaves the quasi-singly exponential case open.

## Checked results

* `Chains.torsion_count` bounds the size of the torsion subgroup in each degree by
  `(2*M^2+1)^M` for a complex with `M` faces. Subdivision makes a torsion relation
  small for the open vertex stars. Projecting onto ordered faces preserves the
  homology class. Reducing the bounding chain modulo the order of the class then
  gives a representative with every coefficient between `-M^2` and `M^2`.
* `Chains.Stars.comparison` gives a linear equivalence between ordered simplicial
  homology over ℤ and Mathlib's singular homology for finite geometric complexes.
  It covers ordinary degree zero as well. The proof of injectivity uses
  `ordered_filling` in `Triang/Retraction.lean`. Subdivision followed by projection
  fixes each ordered simplex in the chosen degree.
  `faceCoordinates` identifies the ordered chain group with the free abelian
  group on faces of that dimension. `homology_rank`, `total_rank` and
  `homology_above_finrank` give finite generation, the face bound on sums of
  Betti numbers and vanishing above the ambient dimension.
* `Triang/LowDimension.lean` proves the effective triangulation, homotopy model,
  Leray cover and torsion bounds for ambient dimension at most one. In one
  variable, left endpoints of components are roots of nonzero input polynomials.
  Each component needs at most three faces, including the endpoints.
* `effectiveTriangulation_affine` proves the effective bound with `C = 3` for
  bounded affine inputs in every dimension. Choose one point for each
  realized weak sign pattern. Chains of comparable patterns form simplices,
  and extending rays until another inequality becomes an equality proves
  coverage. The identity graph uses at most `2s + k` polynomials.
  `homotopyModel_affine` and `torsion_affine` give the corresponding bounds.
  `lerayCover_affine` proves the cover bound with `C = 2` even for unbounded inputs.
  `AffineProduct.linearize` extends these results to products of affine and
  nowhere-zero factors, including arbitrary univariate polynomials applied to
  affine forms. The equivalent affine formula has at most the original complexity.
* For `c = φ.complexity`, `small_clause_cover` covers any input by at most
  `(4c + 3)^k` of its own clauses. If the individual clauses define convex
  sets, `lerayCover_convex_clauses` gives the full cover conclusion with
  `C = 2`. Both results allow arbitrary degrees.
* `homotopyModel_convex_clauses` and `torsion_convex_clauses` prove the full
  homotopy-model and all-degree torsion bounds for bounded inputs with convex
  clauses, with `C = 6` and `C = 9`, respectively. The union need not be convex.
  For any bounded union of `M` closed convex sets in ℝᵏ,
  `ConvexNerve.approximation` gives a homotopy equivalent polyhedral set in ℝᵏ
  using at most `(M+1)^(k+1)*(k+1)+2*k` distinct affine polynomials.
  Helly's theorem and successive separations preserve the nonempty intersections.
  Continuous maps in both directions use distance weights, and straight-line
  homotopies stay in the corresponding pieces.
* `component_count` bounds the number of connected components of a bounded
  input by `(4c + 3)^k`. The proof isolates finitely many witnesses, then
  perturbs a product of the input polynomials to obtain distinct local
  maxima. At those maxima each coordinate satisfies an equation
  `xᵢ^D = qᵢ(x)` with `deg qᵢ < D`. Monomial reduction and interpolation
  bound the number of solutions by `D^k`.
* `effectiveTriangulation_totallyDisconnected` gives `C = 2`. Such bounded
  inputs are finite by the component bound. If the components are contractible,
  `homotopyModel_contractible_components` uses one vertex per component, and
  `torsion_contractible_components` proves trivial torsion in every degree.
* `effectiveTriangulation_projection` gives `C = 3` when a polynomial of
  degree at most `φ.size` is injective on the set. This includes graphs
  over a single coordinate. Each connected component projects to a compact
  interval. `lerayCover_projection` describes the pieces by pulling back
  those intervals, with `C = 2`.
* `ClosedFormula.intersection_complexity` gives a description of complexity
  at most `M · B²` for an intersection of `M` pieces of complexity at most `B`.
* `lerayCover_implies_torsion_of_compatible` in `Triang/LerayTorsion.lean`
  proves a conditional implication from `SinglyExpLerayCover` to
  `SinglyExpTorsion`, increasing `C` to `C+8`. The unproved geometric assumption
  `CompatibleTriangulations` asks for a triangulation of dimension at most `k`
  in which each cover piece is a full subcomplex. There is no size restriction.
  For at most `B` pieces of complexity at most `B`, at most `(4B³+3)^k` joint
  sign patterns suffice as vertex labels. Chains reconstructed from the labels
  preserve the homology classes of ordered cycles. Only degrees below `k`
  require counting, since the top degree has trivial torsion.
* `acyclicComponentCover_implies_torsion_of_compatible` in
  `Triang/AcyclicComponentTorsion.lean` weakens the Leray hypothesis to
  `SinglyExpAcyclicComponentCover`, with `C+9`. Intersections may be
  disconnected, and each connected component only needs to be path-connected
  with vanishing integral homology in positive degrees. The multinerve
  itself is never built. A vertex label is the joint weak sign pattern
  together with the component of the corresponding weak sign region. That
  region is one closed clause, so `component_count` bounds its components,
  and it determines the component of every intersection through the point.
  The alphabet has at most `((4B³+3)²)^k` letters. Cones are replaced by
  fillings chosen by acyclicity (`Chains.Fills`, `fills_of_acyclic`). The
  contractible-component version `componentCover_implies_torsion_of_compatible`
  and the implications `Leray ⇒ contractible components ⇒ acyclic components`
  are also proved. See `notes/strategies.md` for this and for unformalized
  research directions.
* `smoothTorsion_implies_torsion` in `Triang/SmoothReduction.lean` reduces
  `SinglyExpTorsion` to compact pieces of smooth algebraic hypersurfaces, with
  `C ↦ 6C+11`. It assumes two qualitative classical facts:
  `NeighborhoodRetracts` (bounded closed semialgebraic sets are neighbourhood
  retracts) and `FiniteCriticalValues` (semialgebraic Sard). The proof has
  two retractions, and integral homology of a retract is a direct summand.
  - `basicTorsion_implies_torsion` (`Triang/UnionTorsion.lean`) handles unions.
    A union of `M ≤ (4c+3)^k` clauses is a retract of one basic closed set
    in `ℝ^(3k+2)`. Pairs `(t_a,z_a)`, `a ≤ k`, select a clause through
    `∏ᵢ(z_a-(i+1)t_a) = 0` and `t_a·qᵢ(x)·∏_{ℓ≠i}(z_a-(ℓ+1)t_a)² ≥ 0`. The
    section uses `Colored.partition`, a `k+1`-colored partition of unity
    built from shifted cube grids with no triangulation. Its complexity is
    `(sd)^O(k)` (`complexity_encode`).
  - `smoothTorsion_implies_basicTorsion` is Milnor's doubling:
    `Z = {y² = ∏(g+ε) - δ, g+ε ≥ 0}` with `δ` a regular value. `∇G ≠ 0` on `Z`
    and every `g+ε > 0`, so `Z` is open and closed in `G = 0`. The section
    `x ↦ (x, √(F x - δ))` and projection give the retraction.
    The manifold with boundary is never built.
* `compactSmoothTorsion_iff_torsion` in `Triang/CompactSmoothReduction.lean`
  removes the Sard hypothesis. Given only `NeighborhoodRetracts`,
  `SinglyExpTorsion` is equivalent to its special case for whole compact
  smooth hypersurfaces `{G = 0}` with `∇G ≠ 0` on the zero set
  (`SinglyExpCompactSmoothTorsion`). The forward direction again has
  `C ↦ 6C+11`. The doubling uses `P = ∏(g+ε) - η∑xᵢ^m` with `m > deg F`
  even.
  - A critical point of `P` satisfies `xᵢ^(m-1) = (ηm)⁻¹∂ᵢF`.
    `PowerSystem.count` gives at most `(m-1)^n` critical points, so only
    finitely many critical values (`Perturb.finite_criticalValues`).
  - `{P ≥ 0}` is bounded (`Perturb.bounded_dominated`), so all of
    `H = {y² = P - δ}` is compact. `H` is smooth because `δ` is a regular
    value.
  - The doubled region is open and closed in `H`, so it is a retract of `H`.
* `fermatTorsion_iff_torsion` in `Triang/FermatReduction.lean` adds a normal
  form. Given `NeighborhoodRetracts`, it suffices to bound torsion for smooth
  `{∑_{i≤N} xᵢ^m + Q = 0}` with `m` even and `deg Q < m`
  (`SinglyExpFermatTorsion`). The doubling equation becomes
  `y^m + ∑xᵢ^m − λF + δ = 0`, with `λ` large instead of `η` small, so no
  rescaling is needed. The section uses the nonnegative `m`-th root.
  - Every such zero set is compact (`fermat_bounded`), and its projective
    closure is nonsingular at infinity.
  - `height_critical_count`: the height `x_N` has at most `m^N` critical
    points, by `PowerSystem.count`. Mixed exponents would give
    `m(m−1)^(N−1)`.
* `degreeZeroTorsion` holds in every dimension. The conditional theorem
  `fixedDegreeTorsion_of_vertices` isolates the remaining geometric input for
  `fixedDegreeTorsion`. For `k ≥ 2` and `i ≥ 1` it suffices to embed the
  degree-`i` homology in that of a finite complex with a bounded number of
  vertices. A different complex can be used for each degree.
  `fixedDegreeTorsion_of_simplicial` in `Triang/Consequences.lean` accepts
  the injection into ordered simplicial homology directly.

## Rules for agents

1. Do not edit any `def`. Prove the theorems exactly as stated.
2. Never prove both a target and its negation; if you believe a definition makes a target
   trivially true or false (a loophole), stop and report it.
3. `sorry`, `axiom`, `native_decide`, and `implemented_by` are not allowed in submitted
   proofs. Check with `#print axioms` (expect only `propext`, `Classical.choice`,
   `Quot.sound`).
4. Auxiliary definitions and lemmas go in new files that import `Triang.Statements`.

## Modelling choices

* Work over `ℝ`, with points as `Fin k → ℝ`.
* Inputs are *closed formulas* (DNF, no negation, atoms `p ≥ 0` and `p ≤ 0`).
  The bounds measure the supplied formula. Converting a different representation
  to a closed formula may change its complexity.
* Complexity is `s · max(1, d)` for `s` distinct polynomials of maximum degree `d`.
  The base of the bounds is this complexity plus two. Clause counts, repeated
  occurrences, monomial counts and coefficient sizes are outside this measure.
* Simplex counts include faces of all dimensions (Mathlib's `SimplicialComplex.faces`).
* The effective form bounds the ambient dimension and the algebraic complexity
  of the triangulating homeomorphism's graph. The model omits running time.
* Torsion bounds use the integer floor of the base-two logarithm.

## References

* U. Bauer, M. Kerber, F. Roll, A. Rolle, [A unified view on the functorial
  nerve theorem and its variations](https://arxiv.org/abs/2203.03571), §3
  (closed convex covers).
* R. Hardt, P. Lambrechts, V. Turchin, I. Volić, [Real homotopy theory of
  semi-algebraic sets](https://msp.org/agt/2011/11-5/agt-v11-n5-p01-s.pdf#page=6),
  §2 (qualitative compatible triangulation).
* S. Basu, N. Karisani, *Efficient simplicial replacement of semialgebraic sets*,
  Forum Math. Sigma 11 (2023), e41.
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
  Springer, 2006, Ch. 5 (triangulation), Ch. 16 (covers by contractible sets).
* S. Basu, N. Vorobjov, *On the number of homotopy types of fibres of a definable map*,
  J. London Math. Soc. 76 (2007).
* C. W. Brown, J. H. Davenport, *The complexity of quantifier elimination and cylindrical
  algebraic decomposition*, ISSAC 2007 (cylindrical methods are doubly exponential).
