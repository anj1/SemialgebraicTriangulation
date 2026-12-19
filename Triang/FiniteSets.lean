import Triang.PolynomialProjection
import Triang.AffineTriangulation

/-! Effective triangulations and covers in dimension zero, with arbitrary
ambient dimension and arbitrary defining polynomials. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation
variable {k : ℕ}

theorem finite_of_totallyDisconnected (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) (h : IsTotallyDisconnected φ.realization) :
    φ.realization.Finite ∧ φ.realization.ncard ≤ singlyExp 2 k φ.size := by
  have := totallyDisconnectedSpace_subtype_iff.mpr h
  obtain ⟨hf,hc⟩ := component_count φ hb
  have hi : Function.Injective (ConnectedComponents.mk (α := φ.realization)) := by
    intro x y hxy
    simpa only [connectedComponent_eq_singleton,Set.mem_singleton_iff] using
      ConnectedComponents.coe_eq_coe'.mp hxy
  refine ⟨finite_coe_iff.mp (Finite.of_injective _ hi),?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective _ hi).trans (hc.trans (AffineCover.absorb_count φ))

lemma finite_count (φ : ClosedFormula k) (hf : φ.realization.Finite) :
    φ.realization.ncard ≤ singlyExp 2 k φ.size := by
  have := hf.to_subtype
  exact (finite_of_totallyDisconnected φ hf.isBounded
    (totallyDisconnectedSpace_subtype_iff.mp inferInstance)).2

theorem effectiveTriangulation_finite (φ : ClosedFormula k) (hf : φ.realization.Finite) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 2 k φ.size ∧ T.DescribedWithin (singlyExp 2 k φ.size) := by
  by_cases hk : k = 0
  · subst k
    simpa [singlyExp] using effectiveTriangulation_le_one (by decide : 0 ≤ 1) φ hf.isBounded
  have hs := φ.size_ge_two
  have hK : (points φ.realization).faces.Finite := hf.image _
  obtain ⟨T,he,hN,ψ,hψ,hc⟩ := effective_of_realization hK (points_space _)
    (by omega : 1 ≤ φ.size) (fun _ h ↦ ClosedFormula.degree_le_size h)
  have hd : (2*φ.polys.card+k)*φ.size ≤ singlyExp 2 k φ.size := by
    calc
      _ ≤ (φ.size^2 * φ.size^k)*φ.size := by
        apply Nat.mul_le_mul_right
        apply le_trans (b := (2*φ.polys.card+1)*(k+1)) (by nlinarith)
        refine Nat.mul_le_mul ?_ ((show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans
          (Nat.pow_le_pow_left hs _))
        unfold ClosedFormula.size
        nlinarith [φ.card_le_complexity]
      _ ≤ _ := by
        rw [← pow_add,← pow_succ,singlyExp]
        apply Nat.pow_le_pow_right (by omega)
        have : 1 ≤ k := by omega
        nlinarith
  exact ⟨T,he.le.trans ((ncard_image_le hf).trans (finite_count φ hf)),
    hN.trans hd,ψ,hψ,hc.trans hd⟩

theorem effectiveTriangulation_totallyDisconnected (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) (h : IsTotallyDisconnected φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 2 k φ.size ∧ T.DescribedWithin (singlyExp 2 k φ.size) :=
  effectiveTriangulation_finite φ (finite_of_totallyDisconnected φ hb h).1

def pointPoly (x : RSpace k) : Poly k := ∑ i, (X i - C (x i))^2

def pointFormula (x : RSpace k) : ClosedFormula k := ⟨[[.le (pointPoly x)]]⟩

lemma pointFormula_size (x : RSpace k) : (pointFormula x).complexity ≤ 2 := by
  have h : (pointPoly x).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _
      (totalDegree_sub_C_le _ _)).trans (by simp))
  simp [ClosedFormula.complexity,ClosedFormula.polys,pointFormula,ClosedAtom.poly,h]

lemma pointFormula_set (x : RSpace k) : (pointFormula x).realization = {x} := by
  ext y
  simp [ClosedFormula.realization,pointFormula,pointPoly,ClosedAtom.Holds]
  constructor
  · intro h
    funext i
    have hn : ∀ j ∈ Finset.univ, 0 ≤ (y j - x j)^2 := fun _ _ ↦ sq_nonneg _
    have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
      (le_antisymm h (Finset.sum_nonneg hn)) i (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro rfl; simp

theorem lerayCover_finite (φ : ClosedFormula k) (hf : φ.realization.Finite) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 2 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 2 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  let e := hf.toFinset.equivFin.symm
  let U := fun i ↦ pointFormula (e i).val
  refine ⟨_,U,?_,fun i ↦ (pointFormula_size _).trans
    (φ.size_ge_two.trans (Nat.le_self_pow (by positivity) _)),?_,?_⟩
  · rw [← Set.ncard_coe_finset,hf.coe_toFinset]
    exact finite_count φ hf
  · ext y
    simp only [Set.mem_iUnion,U,pointFormula_set,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      exact hf.mem_toFinset.mp (e i).property
    · intro hy
      obtain ⟨i,hi⟩ := e.surjective ⟨y,hf.mem_toFinset.mpr hy⟩
      exact ⟨i,by rw [hi]⟩
  · intro J _ hJ
    have hv (i) : Convex ℝ (U i).realization := by
      simp [U,pointFormula_set]
    exact (convex_iInter fun i ↦ convex_iInter fun _ ↦ hv i).contractibleSpace hJ

theorem torsion_finite (φ : ClosedFormula k) (hf : φ.realization.Finite) (i : ℕ) :
    Subsingleton (AddCommGroup.torsion (integralHomology φ.realization i)) := by
  change Subsingleton (Chains.Tor φ.realization i)
  rw [← points_space φ.realization]
  refine Chains.torsion_top (show (points φ.realization).faces.Finite from hf.image _) ?_
  rintro _ ⟨_,_,rfl⟩
  simp

end SemialgebraicTriangulation
