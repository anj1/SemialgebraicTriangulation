import Triang.ChamberSpace
import Triang.Graph
import Triang.AffineProducts
import Triang.LowDimension
import Triang.HomotopyModel

/-! Effective triangulation for bounded affine inputs and products of affine
and nowhere-zero factors. There is no restriction on the number of variables or clauses. -/
noncomputable section
open Geometry Classical
namespace SemialgebraicTriangulation
variable {k : ℕ} {φ : ClosedFormula k}

/-- To triangulate in place it suffices to control the faces. The graph is
the diagonal over the input realization. -/
theorem effective_of_realization {K : SimplicialComplex ℝ (RSpace k)}
    (hf : K.faces.Finite) (he : K.space = φ.realization)
    {d : ℕ} (hd : 1 ≤ d) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ d) :
    ∃ T : Triangulation φ.realization, T.numSimplices = K.faces.ncard ∧
      T.DescribedWithin ((2*φ.polys.card+k)*d) := by
  obtain ⟨ψ,hψ,hb⟩ := identity_graph he hd h
  exact ⟨⟨k,K,hf,Homeomorph.setCongr he,ψ,hψ⟩,rfl,
    (show k ≤ 2*φ.polys.card+k by omega).trans (Nat.le_mul_of_pos_right _ hd),ψ,hψ,hb⟩

namespace AffineCover

lemma size_sq (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) : φ.polys.card*2+1 < φ.size^2 := by
  unfold ClosedFormula.size ClosedFormula.complexity
  rw [max_eq_left (Finset.sup_le_iff.mpr h),mul_one]
  nlinarith

lemma faces_bound (hk : 0 < k) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    (complex φ h).faces.ncard ≤ singlyExp 3 k φ.size := by
  have hv : (vertices φ).card < (φ.size^2)^(k+1) :=
    lt_of_le_of_lt (Finset.card_image_le.trans (family_card h))
      (Nat.pow_lt_pow_left (size_sq h) (by omega))
  refine (complex_count h).2.trans ((Nat.pow_le_pow_left hv (k+1)).trans ?_)
  rw [← pow_mul,← pow_mul,singlyExp,pow_succ (k+1) 2,pow_two (k+1)]
  apply Nat.pow_le_pow_right (by unfold ClosedFormula.size; omega)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ k+1))

lemma description_bound (hk : 0 < k) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    2*φ.polys.card+k ≤ singlyExp 3 k φ.size := by
  have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
  calc
    _ ≤ (φ.polys.card*2+1)*(k+1) := by nlinarith
    _ ≤ φ.size^2 * φ.size^k := Nat.mul_le_mul (size_sq h).le
      ((show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hs _))
    _ ≤ _ := by
      rw [← pow_add,singlyExp]
      apply Nat.pow_le_pow_right (by omega)
      exact (show 2+k ≤ (k+1)^2 by nlinarith).trans
        (Nat.pow_le_pow_right (by omega) (by decide))

end AffineCover
open AffineCover

/-- The effective conjecture holds for affine inputs with C = 3. -/
theorem effectiveTriangulation_affine (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (hb : Bornology.IsBounded φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 3 k φ.size ∧ T.DescribedWithin (singlyExp 3 k φ.size) := by
  by_cases hk : k = 0
  · subst k
    simpa [singlyExp] using effectiveTriangulation_le_one (by decide : 0 ≤ 1) φ hb
  obtain ⟨T,ht,hN,ψ,he,hψ⟩ := effective_of_realization (complex_count h).1
    (complex_space h hb) le_rfl h
  have hd : (2*φ.polys.card+k)*1 ≤ singlyExp 3 k φ.size := by
    simpa using description_bound (by omega) h
  exact ⟨T,ht.le.trans (faces_bound (by omega) h),hN.trans hd,ψ,he,hψ.trans hd⟩

/-- Products of affine and nowhere-zero factors satisfy the same effective
bound, with no restriction on degree. -/
theorem effectiveTriangulation_products (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, AffineProduct p) (hb : Bornology.IsBounded φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 3 k φ.size ∧ T.DescribedWithin (singlyExp 3 k φ.size) := by
  obtain ⟨ψ,he,hs,hψ⟩ := AffineProduct.linearize φ h
  rw [← he] at hb ⊢
  obtain ⟨T,ht,hN,θ,hθ,hb'⟩ := effectiveTriangulation_affine ψ hψ hb
  have hb'' : singlyExp 3 k ψ.size ≤ singlyExp 3 k φ.size := Nat.pow_le_pow_left hs _
  exact ⟨T,ht.trans hb'',hN.trans hb'',θ,hθ,hb'.trans hb''⟩

theorem lerayCover_products (φ : ClosedFormula k) (h : ∀ p ∈ φ.polys, AffineProduct p) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 2 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 2 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  obtain ⟨ψ,he,hs,hψ⟩ := AffineProduct.linearize φ h
  obtain ⟨M,U,hM,hU,he',hc⟩ := lerayCover_affine ψ hψ
  have hb : singlyExp 2 k ψ.size ≤ singlyExp 2 k φ.size := Nat.pow_le_pow_left hs _
  exact ⟨M,U,hM.trans hb,fun j ↦ (hU j).trans hb,he'.trans he,hc⟩

theorem homotopyModel_affine (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (hb : Bornology.IsBounded φ.realization) :
    ∃ (N : ℕ) (K : SimplicialComplex ℝ (RSpace N)),
      K.faces.Finite ∧ K.faces.ncard ≤ singlyExp 3 k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space φ.realization) := by
  obtain ⟨T,ht,_⟩ := effectiveTriangulation_affine φ h hb
  exact ⟨_,_,T.finite_faces,ht,⟨T.homeo.toHomotopyEquiv⟩⟩

theorem torsion_affine (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (hb : Bornology.IsBounded φ.realization) (i : ℕ) :
    Finite (AddCommGroup.torsion (integralHomology φ.realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion (integralHomology φ.realization i))) ≤
        singlyExp 6 k φ.size := by
  change Finite (Chains.Tor φ.realization i) ∧
    Nat.log 2 (Nat.card (Chains.Tor φ.realization i)) ≤ singlyExp 6 k φ.size
  by_cases hk : k = 0
  · subst k
    exact Chains.bound_of_subsingleton (Chains.torsion_trivial (X := φ.realization) i) _
  obtain ⟨_,_,hf,hm,⟨e⟩⟩ := homotopyModel_affine φ h hb
  obtain ⟨ht,he⟩ := Chains.torsion_bound hf e i
  exact ⟨ht,he.trans (absorb_torsion_bound (by omega) (by unfold ClosedFormula.size; omega) hm)⟩

theorem homotopyModel_products (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, AffineProduct p) (hb : Bornology.IsBounded φ.realization) :
    ∃ (N : ℕ) (K : SimplicialComplex ℝ (RSpace N)),
      K.faces.Finite ∧ K.faces.ncard ≤ singlyExp 3 k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space φ.realization) := by
  obtain ⟨T,ht,_⟩ := effectiveTriangulation_products φ h hb
  exact ⟨_,_,T.finite_faces,ht,⟨T.homeo.toHomotopyEquiv⟩⟩

theorem torsion_products (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, AffineProduct p) (hb : Bornology.IsBounded φ.realization) (i : ℕ) :
    Finite (AddCommGroup.torsion (integralHomology φ.realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion (integralHomology φ.realization i))) ≤
        singlyExp 6 k φ.size := by
  obtain ⟨ψ,he,hs,hψ⟩ := AffineProduct.linearize φ h
  rw [← he] at hb ⊢
  obtain ⟨hf,hb'⟩ := torsion_affine ψ hψ hb i
  exact ⟨hf,hb'.trans (Nat.pow_le_pow_left hs _)⟩

end SemialgebraicTriangulation
