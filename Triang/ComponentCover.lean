import Triang.ComponentModel
import Triang.PolynomialProjection

/-! Covers by individual connected components and an application to
polynomial projections to the line. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation
variable {k : ℕ} {φ : ClosedFormula k}

theorem lerayCover_of_components (φ : ClosedFormula k) (hb : Bornology.IsBounded φ.realization)
    (hc : ∀ x : φ.realization, ContractibleSpace (connectedComponent x))
    (hd : ∀ x : φ.realization, ∃ ψ : ClosedFormula k,
      ψ.realization = Subtype.val '' connectedComponent x ∧ ψ.complexity ≤ singlyExp 2 k φ.size) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 2 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 2 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  obtain ⟨hf,hM⟩ := component_count φ hb
  let e := (Finite.equivFin (ConnectedComponents φ.realization)).symm
  choose x hx using fun i ↦ ConnectedComponents.surjective_coe (e i)
  choose U he hu using fun i ↦ hd (x i)
  have hm (i) (y : φ.realization) :
      y.val ∈ (U i).realization ↔ ConnectedComponents.mk y = e i := by
    rw [he,← hx,ConnectedComponents.coe_eq_coe']
    exact Subtype.val_injective.mem_set_image
  refine ⟨_,U,hM.trans (AffineCover.absorb_count φ),hu,?_,?_⟩
  · ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hy⟩
      rw [he] at hy
      obtain ⟨z,_,rfl⟩ := hy
      exact z.property
    · intro hy
      obtain ⟨i,hi⟩ := e.surjective (ConnectedComponents.mk (⟨y,hy⟩ : φ.realization))
      exact ⟨i,(hm _ ⟨y,hy⟩).mpr hi.symm⟩
  · rintro J ⟨j,hj⟩ ⟨y,hy⟩
    have hy' : ∀ i ∈ J, y ∈ (U i).realization := by simpa only [mem_iInter] using hy
    have hys : y ∈ φ.realization := by
      have hh := hy' j hj
      rw [he] at hh
      obtain ⟨z,_,rfl⟩ := hh
      exact z.property
    have hJ : J = {j} := by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun hi ↦ e.injective (((hm i ⟨y,hys⟩).mp (hy' i hi)).symm.trans
        ((hm j ⟨y,hys⟩).mp (hy' j hj))),by rintro rfl; exact hj⟩
    rw [hJ,Finset.set_biInter_singleton,he]
    exact (Topology.IsEmbedding.subtypeVal.homeomorphImage
      (connectedComponent (x j))).contractibleSpace_iff.mp (hc _)

lemma contractible_components_of_injection {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) (hi : Function.Injective f) (x : X) :
    ContractibleSpace (connectedComponent x) := by
  let e := (hf.isClosedEmbedding hi).isEmbedding.homeomorphImage (connectedComponent x)
  have hv : Convex ℝ (f '' connectedComponent x) :=
    (isPreconnected_connectedComponent.image f hf.continuousOn).convex
  exact e.contractibleSpace_iff.mpr (hv.contractibleSpace ⟨_,x,mem_connectedComponent,rfl⟩)

lemma restriction_formula {p : Poly k} (hp : p.totalDegree ≤ φ.size) (a b : ℝ) :
    ∃ ψ : ClosedFormula k, ψ.realization = {x ∈ φ.realization | eval x p ∈ Icc a b} ∧
      ψ.complexity ≤ φ.size^2 := by
  let B := insert (p - C a) (insert (p - C b) φ.polys)
  let P := fun u : ClosedAtom k ↦ u.poly ∈ B
  have hl : DNF ClosedAtom.Holds P (ClosedAtom.Holds (.ge (p - C a))) :=
    DNF.atom (by simp [P,B,ClosedAtom.poly])
  have hr : DNF ClosedAtom.Holds P (ClosedAtom.Holds (.le (p - C b))) :=
    DNF.atom (by simp [P,B,ClosedAtom.poly])
  have hφ : DNF ClosedAtom.Holds P (fun x ↦ x ∈ φ.realization) :=
    φ.dnf fun _ hu ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  obtain ⟨l,h,he⟩ := hφ.and (hl.and hr)
  let ψ : ClosedFormula k := ⟨l⟩
  have hs : ψ.polys ⊆ B := by
    intro u hu
    simp only [ψ,ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hu
    obtain ⟨v,⟨c,hc,hv⟩,rfl⟩ := hu
    exact h c hc v hv
  refine ⟨ψ,Set.ext fun x ↦ ?_,?_⟩
  · simpa only [ψ,ClosedFormula.realization,mem_ofPred_eq,ClosedAtom.Holds,map_sub,
      eval_C,sub_nonneg,sub_nonpos,mem_Icc] using he x
  · rw [pow_two]
    refine Nat.mul_le_mul ((Finset.card_le_card hs).trans ?_)
      (max_le ((by decide : 1 ≤ 2).trans φ.size_ge_two) (Finset.sup_le_iff.mpr ?_))
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right φ.card_le_complexity 1)) 1)
    · intro q hq
      have hq' := hs hq
      simp only [B,Finset.mem_insert] at hq'
      rcases hq' with rfl|rfl|h'
      · exact (totalDegree_sub_C_le _ _).trans hp
      · exact (totalDegree_sub_C_le _ _).trans hp
      · exact ClosedFormula.degree_le_size h'

theorem lerayCover_projection (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) (p : Poly k) (hp : p.totalDegree ≤ φ.size)
    (hi : Set.InjOn (fun x ↦ eval x p) φ.realization) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 2 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 2 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  by_cases hk : k = 0
  · subst k
    simpa [singlyExp] using lerayCover_le_one (by decide : 0 ≤ 1) φ hb
  have := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩)
  let f := fun x : φ.realization ↦ eval x.val p
  have hf : Continuous f := p.continuous_eval.comp continuous_subtype_val
  have hinj : Function.Injective f := fun x y h ↦ Subtype.ext (hi x.property y.property h)
  refine lerayCover_of_components φ hb (contractible_components_of_injection f hf hinj) ?_
  intro x
  obtain ⟨a,b,_,he⟩ := Intervals.interval_image f hf x
  obtain ⟨ψ,hψ,hc⟩ := restriction_formula hp a b
  refine ⟨ψ,?_,hc.trans (Nat.pow_le_pow_right (by have := φ.size_ge_two; omega) ?_)⟩
  · rw [hψ,he]
    ext y
    constructor
    · rintro ⟨hy,z,hz,hzy⟩
      exact ⟨z,hz,hi z.property hy hzy⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,z,hz,rfl⟩
  · exact (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)

theorem torsion_of_injection (φ : ClosedFormula k) (hb : Bornology.IsBounded φ.realization)
    (f : φ.realization → ℝ) (hf : Continuous f) (hi : Function.Injective f) (i : ℕ) :
    Subsingleton (AddCommGroup.torsion (integralHomology φ.realization i)) := by
  have := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩)
  exact torsion_contractible_components φ hb (contractible_components_of_injection f hf hi) i

end SemialgebraicTriangulation
