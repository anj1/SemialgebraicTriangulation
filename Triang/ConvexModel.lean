import Triang.AffineTriangulation
import Triang.ConvexApproximation

/-! Full homotopy models for bounded unions of convex sets. The model is
realized in the original ambient dimension. No restriction on overlap or on
the degrees of the clause polynomials is needed. -/
noncomputable section
open Geometry
namespace SemialgebraicTriangulation
open AffineCover
variable {k M : ℕ}

/-- Every bounded union of M closed convex sets admits a finite geometric
homotopy model in the same dimension, with size bounded solely by M and k. -/
theorem homotopyModel_of_convex_cover (hk : 0 < k) (A : Fin M → Set (RSpace k))
    (ha : ∀ i, Convex ℝ (A i)) (hc : ∀ i, IsClosed (A i))
    (hb : Bornology.IsBounded (⋃ i, A i)) :
    ∃ K : SimplicialComplex ℝ (RSpace k), K.faces.Finite ∧
      K.faces.ncard ≤ singlyExp 3 k ((M+1)^(k+1)*(k+1)+2*k+2) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space ↥(⋃ i, A i)) := by
  obtain ⟨ψ,hψ,hd,hs,⟨e⟩⟩ := ConvexNerve.approximation ha hc hb
  exact ⟨complex ψ hd,(complex_count hd).1,(faces_bound hk hd).trans
    (Nat.pow_le_pow_left hs _),
    ⟨(Homeomorph.setCongr (complex_space hd hψ)).toHomotopyEquiv.trans e⟩⟩

lemma ConvexNerve.size_bound (hk : 0 < k) (φ : ClosedFormula k)
    (hm : M ≤ (4*φ.complexity+3)^k) :
    (M+1)^(k+1)*(k+1)+2*k+2 ≤ singlyExp 3 k φ.size := by
  have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
  have hm' : M+1 ≤ (φ.size^2)^k :=
    hm.trans_lt (Nat.pow_lt_pow_left (by unfold ClosedFormula.size; nlinarith) hk.ne')
  let b := ((φ.size^2)^k)^(k+1)
  have hb : 2 ≤ b := by
    have h2 : 2 ≤ φ.size^2 := hs.trans (Nat.le_self_pow (by decide) _)
    exact (h2.trans (Nat.le_self_pow hk.ne' _)).trans (Nat.le_self_pow (by omega) _)
  calc
    _ ≤ (b+2)*(k+1) := by
      have h := Nat.mul_le_mul_right (k+1) (Nat.pow_le_pow_left hm' (k+1))
      change _ ≤ b*(k+1) at h
      rw [Nat.add_mul]
      omega
    _ ≤ b*(2*(k+1)) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ b*(φ.size^(k+1)) := by
      apply Nat.mul_le_mul_left
      rw [pow_succ']
      exact Nat.mul_le_mul hs ((show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hs _))
    _ ≤ _ := by
      unfold b singlyExp
      rw [← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      calc
        2*(k*(k+1))+(k+1) = (2*k+1)*(k+1) := by ring
        _ ≤ (k+1)^2*(k+1) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := (pow_succ _ _).symm

/-- The hypothesis concerns only the sets defined by the individual
clauses. A union can have noncontractible components and arbitrary overlap. -/
theorem homotopyModel_convex_clauses (φ : ClosedFormula k)
    (h : ∀ c ∈ φ.clauses, Convex ℝ (oneClause c).realization)
    (hb : Bornology.IsBounded φ.realization) :
    ∃ (N : ℕ) (K : SimplicialComplex ℝ (RSpace N)),
      K.faces.Finite ∧ K.faces.ncard ≤ singlyExp 6 k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space φ.realization) := by
  by_cases hk : k = 0
  · subst k
    simpa [singlyExp] using homotopyModel_le_one (by decide : 0 ≤ 1) φ hb
  obtain ⟨M,U,hM,hU,he⟩ := small_clause_cover φ
  have ha (i : Fin M) : Convex ℝ (U i).realization := by
    obtain ⟨c,hc,hu⟩ := hU i
    rw [hu]
    exact h c hc
  rw [← he] at hb ⊢
  obtain ⟨K,hf,hb',he'⟩ := homotopyModel_of_convex_cover (by omega)
    (fun i ↦ (U i).realization) ha (fun i ↦ (U i).isClosed) hb
  refine ⟨k,K,hf,hb'.trans ?_,he'⟩
  apply (Nat.pow_le_pow_left (ConvexNerve.size_bound (by omega) φ hM) ((k+1)^3)).trans
  unfold singlyExp
  rw [← pow_mul,← pow_add]

theorem torsion_convex_clauses (φ : ClosedFormula k)
    (h : ∀ c ∈ φ.clauses, Convex ℝ (oneClause c).realization)
    (hb : Bornology.IsBounded φ.realization) (i : ℕ) :
    Finite (AddCommGroup.torsion (integralHomology φ.realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion (integralHomology φ.realization i))) ≤
        singlyExp 9 k φ.size := by
  change Finite (Chains.Tor φ.realization i) ∧
    Nat.log 2 (Nat.card (Chains.Tor φ.realization i)) ≤ singlyExp 9 k φ.size
  by_cases hk : k = 0
  · subst k
    exact Chains.bound_of_subsingleton (Chains.torsion_trivial (X := φ.realization) i) _
  obtain ⟨_,_,hf,hm,⟨e⟩⟩ := homotopyModel_convex_clauses φ h hb
  obtain ⟨ht,he⟩ := Chains.torsion_bound hf e i
  exact ⟨ht,he.trans (absorb_torsion_bound (by omega) (by unfold ClosedFormula.size; omega) hm)⟩

end SemialgebraicTriangulation
