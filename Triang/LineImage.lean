import Triang.Components
import Triang.LowDimension

/-! The image of a compact realization under any continuous real-valued
function is a union of at most one compact interval per component. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Intervals
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

lemma interval_image (f : Y → ℝ) (hf : Continuous f) (x : Y) :
    ∃ a b, a ≤ b ∧ Icc a b = f '' connectedComponent x := by
  let S := f '' connectedComponent x
  have hc : IsCompact S := isClosed_connectedComponent.isCompact.image hf
  have hn : S.Nonempty := ⟨_,x,mem_connectedComponent,rfl⟩
  have hp : IsPreconnected S := isPreconnected_connectedComponent.image _ hf.continuousOn
  exact ⟨sInf S,sSup S,csInf_le hc.bddBelow (hc.sSup_mem hn),
    Subset.antisymm (hp.Icc_subset (hc.sInf_mem hn) (hc.sSup_mem hn))
      (fun _ hy ↦ ⟨csInf_le hc.bddBelow hy,le_csSup hc.bddAbove hy⟩)⟩

theorem image_formula [Finite (ConnectedComponents Y)] (f : Y → ℝ) (hf : Continuous f) :
    ∃ ψ : ClosedFormula 1, ψ.realization = range (fun y ↦ vec (f y)) ∧
      ψ.complexity ≤ Nat.card (ConnectedComponents Y) * 2 := by
  let I := ConnectedComponents Y
  let := Fintype.ofFinite I
  choose x hx using (ConnectedComponents.surjective_coe (α := Y))
  choose a b hab he using fun i ↦ interval_image f hf (x i)
  let p : I → Poly 1 := fun i ↦ test 0 (a i) (b i)
  let ψ : ClosedFormula 1 := ⟨Finset.univ.toList.map (fun i ↦ [.ge (p i)])⟩
  refine ⟨ψ,?_,?_⟩
  · ext z
    have hz : z ∈ ψ.realization ↔ ∃ i, z 0 ∈ f '' connectedComponent (x i) := by
      simp [I,ψ,ClosedFormula.realization,ClosedAtom.Holds,p,test_nonneg _ (hab _),he]
    rw [hz]
    constructor
    · rintro ⟨i,y,_,hy⟩
      exact ⟨y,by simp [hy]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨ConnectedComponents.mk y,y,ConnectedComponents.coe_eq_coe'.mp
        (hx (ConnectedComponents.mk y)).symm,rfl⟩
  · have hs : ψ.polys ⊆ Finset.univ.image p := by
      intro u hu
      simpa [I,ψ,ClosedFormula.polys,ClosedAtom.poly,eq_comm] using hu
    refine Nat.mul_le_mul ((Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_))
      (max_le (by decide) (Finset.sup_le_iff.mpr ?_))
    · rw [Finset.card_univ,Nat.card_eq_fintype_card]
    · intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs hq)
      exact test_degree _ _ _

/-- The image has a geometric complex with at most six faces per
component. No injectivity assumption is needed to bound the image. -/
theorem image_complex [Finite (ConnectedComponents Y)] (f : Y → ℝ) (hf : Continuous f) :
    ∃ K : Geometry.SimplicialComplex ℝ (RSpace 1), K.faces.Finite ∧
      K.space = range (fun y ↦ vec (f y)) ∧ K.faces.ncard ≤ 3 * (Nat.card (ConnectedComponents Y) * 2) := by
  obtain ⟨ψ,he,hc⟩ := image_formula f hf
  have hb : Bornology.IsBounded ψ.realization := by
    rw [he]
    exact (isCompact_range (continuous_pi fun _ ↦ hf)).isBounded
  exact ⟨_,complex_finite hb,(complex_space hb).trans he,
    (complex_card hb).trans (Nat.mul_le_mul_left _ hc)⟩

end SemialgebraicTriangulation.Intervals
