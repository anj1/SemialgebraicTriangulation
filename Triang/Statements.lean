/-
# Singly exponential semialgebraic triangulation: formal problem statements

This file states, in Lean 4 / Mathlib, the open problem of whether every closed and
bounded semialgebraic set `S ⊆ ℝᵏ` admits a semialgebraic triangulation whose size is
*singly exponential* in `k`, together with weaker intermediate targets, a necessary
condition (torsion growth), and calibration statements that are already known.

Background: Basu–Karisani, *Efficient simplicial replacement of semialgebraic sets*,
Forum Math. Sigma 11 (2023) e41, call the algorithmic version a "holy grail" of
algorithmic real algebraic geometry. The only known general construction (cylindrical
algebraic decomposition, BPR *Algorithms in Real Algebraic Geometry*, Ch. 5) produces
triangulations of size `(s d)^(2^O(k))`, where `s` is the number of input polynomials
and `d` bounds their degrees. Betti numbers are `(O(s d))^k`, so nothing rules out
a singly exponential triangulation.

## Scope

* We work over `ℝ` (Basu works over an arbitrary real closed field `R`; the statements
  over `ℝ` are the natural targets and transfer by Tarski–Seidenberg).
* We do **not** formalize a model of computation (Blum–Shub–Smale). Instead the
  "effective" form asks that the triangulating homeomorphism have a *description* of
  singly exponential complexity. This is the non-uniform shadow of the algorithmic
  problem: any singly exponential algorithm would produce such a description, and a
  disproof of the effective form refutes the algorithmic conjecture.
* "Complexity" of a formula is `s * max 1 d` (number of distinct polynomials times max
  total degree), following Basu's convention `card(P) · deg(P)`. Coefficient sizes are
  not counted.

## How to use this file (for provers)

Statements of open problems are `def … : Prop`. Targets to prove are `theorem`s ending in
`sorry`. Where a problem is open in both directions there are two targets (`…` and
`not_…`); at most one can be proved. Targets tagged **[KNOWN]** are true by the
literature and are included for calibration; formalizing them is a large but well-defined
project and is not the main goal. Targets tagged **[PLUMBING]** are implications whose
mathematical content is standard but whose Mathlib infrastructure is missing.

Do not change any `def` in this file; prove the `theorem`s as stated. If a statement
appears to be false or exploitable for a trivial reason, report it instead of using the
loophole.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.GroupTheory.Torsion

noncomputable section

open MvPolynomial

namespace SemialgebraicTriangulation

/-- Euclidean space `ℝᵏ`, as functions `Fin k → ℝ` (sup metric; boundedness is
insensitive to the choice of norm). -/
abbrev RSpace (k : ℕ) := Fin k → ℝ

/-- Real polynomials in `k` variables. -/
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℝ

/-! ## Quantifier-free formulas -/

/-- An atom `p = 0` or `p > 0`. Disjunctive normal forms over such atoms define exactly
the semialgebraic sets. -/
inductive Atom (k : ℕ) where
  | eq (p : Poly k)
  | pos (p : Poly k)

namespace Atom

variable {k : ℕ}

/-- The polynomial occurring in an atom. -/
def poly : Atom k → Poly k
  | eq p => p
  | pos p => p

/-- Truth of an atom at a point. -/
def Holds : Atom k → RSpace k → Prop
  | eq p, x => eval x p = 0
  | pos p, x => 0 < eval x p

end Atom

/-- A quantifier-free formula in disjunctive normal form: a list of clauses, each a list of
atoms. -/
structure Formula (k : ℕ) where
  clauses : List (List (Atom k))

namespace Formula

variable {k : ℕ}

/-- The set defined by the formula. -/
def realization (φ : Formula k) : Set (RSpace k) :=
  {x | ∃ c ∈ φ.clauses, ∀ a ∈ c, a.Holds x}

/-- The distinct polynomials occurring in the formula. -/
def polys (φ : Formula k) : Finset (Poly k) := by
  classical
  exact (φ.clauses.flatten.map Atom.poly).toFinset

/-- Basu's complexity measure `card(P) · max(1, deg(P))`. -/
def complexity (φ : Formula k) : ℕ :=
  φ.polys.card * max 1 (φ.polys.sup totalDegree)

end Formula

/-- A *closed* atom `p ≥ 0` or `p ≤ 0`. -/
inductive ClosedAtom (k : ℕ) where
  | ge (p : Poly k)
  | le (p : Poly k)

namespace ClosedAtom

variable {k : ℕ}

/-- The polynomial occurring in a closed atom. -/
def poly : ClosedAtom k → Poly k
  | ge p => p
  | le p => p

/-- Truth of a closed atom at a point. -/
def Holds : ClosedAtom k → RSpace k → Prop
  | ge p, x => 0 ≤ eval x p
  | le p, x => eval x p ≤ 0

end ClosedAtom

/-- A *closed formula* in Basu's sense: disjunctive normal form, no negations, atoms
`p ≥ 0` or `p ≤ 0`. Its realization is a closed semialgebraic set. -/
structure ClosedFormula (k : ℕ) where
  clauses : List (List (ClosedAtom k))

namespace ClosedFormula

variable {k : ℕ}

/-- The (closed) set defined by the formula. -/
def realization (φ : ClosedFormula k) : Set (RSpace k) :=
  {x | ∃ c ∈ φ.clauses, ∀ a ∈ c, a.Holds x}

/-- The distinct polynomials occurring in the formula. -/
def polys (φ : ClosedFormula k) : Finset (Poly k) := by
  classical
  exact (φ.clauses.flatten.map ClosedAtom.poly).toFinset

/-- Basu's complexity measure `s · max(1, d)`. -/
def complexity (φ : ClosedFormula k) : ℕ :=
  φ.polys.card * max 1 (φ.polys.sup totalDegree)

/-- The quantity `s d + 2` used as the base of all bounds (the `+ 2` avoids degenerate
bases `0` and `1`). -/
def size (φ : ClosedFormula k) : ℕ := φ.complexity + 2

end ClosedFormula

/-- A set is semialgebraic if some quantifier-free formula defines it. -/
def IsSemialgebraic {k : ℕ} (S : Set (RSpace k)) : Prop :=
  ∃ φ : Formula k, φ.realization = S

/-- The graph of a map `A → B` with `A ⊆ ℝᵐ`, `B ⊆ ℝⁿ`, as a subset of `ℝ^(m+n)`. -/
def graph {m n : ℕ} {A : Set (RSpace m)} {B : Set (RSpace n)} (f : A → B) :
    Set (RSpace (m + n)) :=
  {z | ∃ x : A, z = Fin.append (x : RSpace m) (f x : RSpace n)}

/-! ## Triangulations -/

/-- A semialgebraic triangulation of `S ⊆ ℝᵏ`: a finite geometric simplicial complex `K`
in some `ℝᴺ` and a semialgebraic homeomorphism `|K| ≃ S`. -/
structure Triangulation {k : ℕ} (S : Set (RSpace k)) where
  /-- Ambient dimension of the simplicial complex. -/
  N : ℕ
  /-- The simplicial complex. -/
  K : Geometry.SimplicialComplex ℝ (RSpace N)
  finite_faces : K.faces.Finite
  /-- The triangulating homeomorphism. -/
  homeo : K.space ≃ₜ S
  semialgebraic : IsSemialgebraic (graph (A := K.space) (B := S) homeo)

namespace Triangulation

variable {k : ℕ} {S : Set (RSpace k)}

/-- Number of simplices (all faces, of every dimension). -/
def numSimplices (T : Triangulation S) : ℕ := T.K.faces.ncard

/-- The triangulation has *description complexity* at most `b`: the ambient dimension of
`K` is at most `b`, and the graph of the homeomorphism (which determines `|K|` and `S`)
is defined by a quantifier-free formula of complexity at most `b`. -/
def DescribedWithin (T : Triangulation S) (b : ℕ) : Prop :=
  T.N ≤ b ∧ ∃ ψ : Formula (T.N + k),
    ψ.realization = graph (A := T.K.space) (B := S) T.homeo ∧ ψ.complexity ≤ b

end Triangulation

/-! ## Bound shapes

A bound is a function `B k sd` of the ambient dimension `k` and the input size
`sd = s · max(1,d) + 2`. -/

/-- Singly exponential: `(sd)^((k+1)^C)`, i.e. `(sd)^(k^O(1))`. -/
def singlyExp (C : ℕ) (k sd : ℕ) : ℕ := sd ^ ((k + 1) ^ C)

/-- Doubly exponential: `(sd)^(2^(C(k+1)))`, i.e. `(sd)^(2^O(k))`. -/
def doublyExp (C : ℕ) (k sd : ℕ) : ℕ := sd ^ (2 ^ (C * (k + 1)))

/-- Quasi-singly exponential: `(sd)^((k+1)^(C log k))`. -/
def quasiSinglyExp (C : ℕ) (k sd : ℕ) : ℕ := sd ^ ((k + 1) ^ (C * Nat.log 2 (k + 2)))

/-! ## Families of properties parametrized by a bound -/

/-- Every closed bounded semialgebraic set has a triangulation that has at most `B k sd`
simplices **and** is described within `B k sd`. -/
def EffectiveTriangulationWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ B k φ.size ∧ T.DescribedWithin (B k φ.size)

/-- Every closed bounded semialgebraic set has a semialgebraic triangulation with at most
`B k sd` simplices (no constraint on how complicated the homeomorphism is). -/
def TriangulationSizeWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ T : Triangulation φ.realization, T.numSimplices ≤ B k φ.size

/-- Every closed bounded semialgebraic set is *homotopy equivalent* to (the realization of)
a finite simplicial complex with at most `B k sd` simplices. -/
def HomotopyModelWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)),
      K.faces.Finite ∧ K.faces.ncard ≤ B k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space φ.realization)

/-- Integral singular homology `Hᵢ(S; ℤ)`. -/
def integralHomology {k : ℕ} (S : Set (RSpace k)) (i : ℕ) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of S)

/-- The torsion subgroup of `Hᵢ(S; ℤ)` is finite and `log₂ |tors Hᵢ(S; ℤ)| ≤ B k sd`,
for the homological degrees `i` selected by `degs`. -/
def TorsionWithin (degs : ℕ → Prop) (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∀ i, degs i →
      Finite (AddCommGroup.torsion (integralHomology φ.realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion (integralHomology φ.realization i)))
        ≤ B i k φ.size

/-- A *Leray cover* of every closed bounded semialgebraic set by at most `B k sd` closed
semialgebraic pieces, each of complexity at most `B k sd`, such that every nonempty
intersection of pieces is contractible. Basu–Karisani (§2.4.1) note that a singly
exponential construction of such covers would give all Betti numbers in singly
exponential time. Intersections of pieces have complexity at most the sum of the pieces'
complexities, so such a cover does not suffer the degree compounding that makes their
recursive simplicial replacement cost `(sd)^(k^O(ℓ))`. -/
def LerayCoverWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ B k φ.size ∧ (∀ j, (U j).complexity ≤ B k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k))

/-! ## The open problems -/

/-- **Main conjecture (effective form).** Singly exponential semialgebraic triangulation:
size and description complexity `(sd)^(k^O(1))`. -/
def SinglyExpEffectiveTriangulation : Prop :=
  ∃ C : ℕ, EffectiveTriangulationWithin (singlyExp C)

/-- **Main conjecture (existence form).** Every closed bounded semialgebraic set has a
triangulation with `(sd)^(k^O(1))` simplices. Basu–Vorobjov and Basu–Karisani note that
even the existence of such a triangulation is open. -/
def SinglyExpTriangulation : Prop :=
  ∃ C : ℕ, TriangulationSizeWithin (singlyExp C)

/-- **Intermediate target.** Singly exponential homotopy model. The best known bound,
from Basu–Karisani with `ℓ ≈ k`, is `(sd)^(k^O(k))`, which is *worse* than the
`(sd)^(2^O(k))` of cylindrical decomposition. -/
def SinglyExpHomotopyModel : Prop :=
  ∃ C : ℕ, HomotopyModelWithin (singlyExp C)

/-- **Intermediate target.** Quasi-singly exponential homotopy model, `(sd)^(k^O(log k))`.
This would follow from reducing the recursion depth in Basu–Karisani's construction to
`O(log k)`, as divide-and-conquer did for roadmaps. It would already be new. -/
def QuasiSinglyExpHomotopyModel : Prop :=
  ∃ C : ℕ, HomotopyModelWithin (quasiSinglyExp C)

/-- **Strategy target.** Singly exponential Leray covers. -/
def SinglyExpLerayCover : Prop :=
  ∃ C : ℕ, LerayCoverWithin (singlyExp C)

/-- **Necessary condition.** `log₂ |tors Hᵢ(S; ℤ)| ≤ (sd)^(k^O(1))` in *every* degree.
A simplicial complex with `N` simplices has `log |torsion| = O(N)` (Hadamard bound on
the boundary matrices), so `SinglyExpHomotopyModel` implies this. A family violating it
would refute all of the conjectures above. -/
def SinglyExpTorsion : Prop :=
  ∃ C : ℕ, TorsionWithin (fun _ => True) (fun _ k sd => singlyExp C k sd)

/-! ## Targets: open problems (prove exactly one of each pair) -/

theorem singlyExpEffectiveTriangulation : SinglyExpEffectiveTriangulation := by
  sorry

theorem not_singlyExpEffectiveTriangulation : ¬ SinglyExpEffectiveTriangulation := by
  sorry

theorem singlyExpTriangulation : SinglyExpTriangulation := by
  sorry

theorem not_singlyExpTriangulation : ¬ SinglyExpTriangulation := by
  sorry

theorem singlyExpHomotopyModel : SinglyExpHomotopyModel := by
  sorry

theorem not_singlyExpHomotopyModel : ¬ SinglyExpHomotopyModel := by
  sorry

theorem quasiSinglyExpHomotopyModel : QuasiSinglyExpHomotopyModel := by
  sorry

theorem singlyExpLerayCover : SinglyExpLerayCover := by
  sorry

theorem not_singlyExpLerayCover : ¬ SinglyExpLerayCover := by
  sorry

/-- The cheapest test of the whole programme: prove the torsion bound in all degrees, or
build a family of sets whose torsion grows faster. -/
theorem singlyExpTorsion : SinglyExpTorsion := by
  sorry

theorem not_singlyExpTorsion : ¬ SinglyExpTorsion := by
  sorry

/-! ## Calibration: known results [KNOWN] -/

/-- **[KNOWN]** Cylindrical algebraic decomposition gives effective triangulations of
doubly exponential size and complexity (BPR, *Algorithms in Real Algebraic Geometry*,
Thm. 5.43 and §5.7). -/
theorem doublyExpEffectiveTriangulation :
    ∃ C : ℕ, EffectiveTriangulationWithin (doublyExp C) := by
  sorry

/-- **[KNOWN]** Torsion in each *fixed* degree `i` is singly exponential:
`log₂ |tors Hᵢ(S;ℤ)| ≤ (sd)^(k^O(i))`. This follows from Basu–Karisani, Thm. 1
(a simplicial complex of size `(sd)^(k^O(ℓ))` homologically `ℓ`-equivalent to `S`, with
`ℤ` coefficients) together with the Hadamard bound. -/
theorem fixedDegreeTorsion :
    ∃ C : ℕ, TorsionWithin (fun _ => True)
      (fun i k sd => sd ^ ((k + 1) ^ (C * (i + 1)))) := by
  sorry

/-! ## Implications between the statements -/

theorem EffectiveTriangulationWithin.mono {B B' : ℕ → ℕ → ℕ}
    (hB : ∀ k sd, B k sd ≤ B' k sd) (h : EffectiveTriangulationWithin B) :
    EffectiveTriangulationWithin B' := by
  intro k φ hb
  obtain ⟨T, h1, h2, ψ, hψ, h3⟩ := h k φ hb
  exact ⟨T, h1.trans (hB _ _), h2.trans (hB _ _), ψ, hψ, h3.trans (hB _ _)⟩

theorem effective_implies_size {B : ℕ → ℕ → ℕ} (h : EffectiveTriangulationWithin B) :
    TriangulationSizeWithin B := by
  intro k φ hb
  obtain ⟨T, hT, -⟩ := h k φ hb
  exact ⟨T, hT⟩

theorem size_implies_homotopyModel {B : ℕ → ℕ → ℕ} (h : TriangulationSizeWithin B) :
    HomotopyModelWithin B := by
  intro k φ hb
  obtain ⟨T, hT⟩ := h k φ hb
  exact ⟨T.N, T.K, T.finite_faces, hT, ⟨T.homeo.toHomotopyEquiv⟩⟩

/-- Sanity check: the singly exponential bound is below the doubly exponential one, so
the main conjecture strengthens the known theorem. -/
theorem singlyExp_le_doublyExp (C k sd : ℕ) (hsd : 1 ≤ sd) :
    singlyExp C k sd ≤ doublyExp C k sd := by
  unfold singlyExp doublyExp
  apply Nat.pow_le_pow_right hsd
  calc (k + 1) ^ C ≤ (2 ^ (k + 1)) ^ C := Nat.pow_le_pow_left Nat.lt_two_pow_self.le C
    _ = 2 ^ (C * (k + 1)) := by rw [← pow_mul, Nat.mul_comm]

theorem singlyExpEffective_implies_singlyExp
    (h : SinglyExpEffectiveTriangulation) : SinglyExpTriangulation := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, effective_implies_size hC⟩

theorem singlyExp_implies_homotopyModel
    (h : SinglyExpTriangulation) : SinglyExpHomotopyModel := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, size_implies_homotopyModel hC⟩

/-- **[PLUMBING]** A singly exponential homotopy model forces singly exponential torsion.
Needs: singular homology of `|K|` agrees with simplicial homology, and the Hadamard bound
for torsion of an integer chain complex. -/
theorem homotopyModel_implies_torsion
    (h : SinglyExpHomotopyModel) : SinglyExpTorsion := by
  sorry

/-- So disproving the torsion bound refutes every conjecture above. -/
theorem not_torsion_implies_not_triangulation
    (h : ¬ SinglyExpTorsion) : ¬ SinglyExpTriangulation :=
  fun ht => h (homotopyModel_implies_torsion (singlyExp_implies_homotopyModel ht))

end SemialgebraicTriangulation
