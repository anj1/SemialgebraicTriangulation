import Triang.Components
import Triang.LowDimension

/-! Homotopy models with one vertex per connected component when each
component is contractible. The contractions glue because there are only
finitely many components of a compact realization. -/
noncomputable section
open Classical Set Geometry
namespace SemialgebraicTriangulation.Components
open ContinuousMap
variable {X : Type} [TopologicalSpace X]

abbrev fiber (i : ConnectedComponents X) := {x : X | ConnectedComponents.mk x = i}

lemma glue [DiscreteTopology (ConnectedComponents X)]
    (H : ∀ i : ConnectedComponents X, C(unitInterval × fiber i, fiber i)) :
    Continuous (fun z : unitInterval × X ↦
      (H (ConnectedComponents.mk z.2) (z.1,⟨z.2,rfl⟩)).val) := by
  let f := fun z : unitInterval × X ↦
    (H (ConnectedComponents.mk z.2) (z.1,⟨z.2,rfl⟩)).val
  let U (i : ConnectedComponents X) := {z : unitInterval × X | ConnectedComponents.mk z.2 = i}
  have hc (i) : ContinuousOn f (U i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (z : U i) : unitInterval × fiber i := (z.val.1,⟨z.val.2,z.property⟩)
    have he : (U i).domRestrict f = fun z ↦ (H i (g z)).val := by
      funext z
      obtain ⟨z,hz⟩ := z
      change ConnectedComponents.mk z.2 = i at hz
      subst i
      rfl
    rw [he]
    have hg : Continuous g := by unfold g; fun_prop
    exact continuous_subtype_val.comp ((H i).continuous.comp hg)
  rw [continuous_iff_continuousAt]
  intro z
  have hu : IsOpen (U (ConnectedComponents.mk z.2)) :=
    (isOpen_discrete {ConnectedComponents.mk z.2}).preimage
      (ConnectedComponents.continuous_coe.comp continuous_snd)
  exact (hc _).continuousAt (hu.mem_nhds (show z ∈ U _ from rfl))

theorem collapse [DiscreteTopology (ConnectedComponents X)]
    (h : ∀ x : X, ContractibleSpace (connectedComponent x)) :
    Nonempty (HomotopyEquiv (ConnectedComponents X) X) := by
  have ht (i : ConnectedComponents X) : ContractibleSpace (fiber i) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    have he : fiber (ConnectedComponents.mk x) = connectedComponent x :=
      Set.ext fun _ ↦ ConnectedComponents.coe_eq_coe'
    rw [he]
    exact h x
  choose b hb using fun i : ConnectedComponents X ↦ @id_nullhomotopic (fiber i) _ (ht i)
  let H := fun i ↦ (hb i).some
  let e : C(ConnectedComponents X,X) := ⟨fun i ↦ (b i).val,continuous_of_discreteTopology⟩
  let q : C(X,ConnectedComponents X) := ⟨_,ConnectedComponents.continuous_coe⟩
  refine ⟨⟨e,q,?_,Homotopic.symm ?_⟩⟩
  · have he : q.comp e = ContinuousMap.id _ := ContinuousMap.ext fun i ↦ (b i).property
    rw [he]
  · refine ⟨⟨⟨_,glue (fun i ↦ (H i).toContinuousMap)⟩,?_,?_⟩⟩
    · intro x
      exact congrArg Subtype.val ((H (ConnectedComponents.mk x)).apply_zero ⟨x,rfl⟩)
    · intro x
      exact congrArg Subtype.val ((H (ConnectedComponents.mk x)).apply_one ⟨x,rfl⟩)

end SemialgebraicTriangulation.Components

namespace SemialgebraicTriangulation
variable {k : ℕ}

theorem component_model (φ : ClosedFormula k) (hb : Bornology.IsBounded φ.realization)
    (h : ∀ x : φ.realization, ContractibleSpace (connectedComponent x)) :
    ∃ S : Set (RSpace k), S.Finite ∧ (points S).faces.ncard ≤ singlyExp 2 k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv (points S).space φ.realization) := by
  have := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩)
  obtain ⟨hf,hc⟩ := component_count φ hb
  obtain ⟨e⟩ := Components.collapse h
  choose x hx using (ConnectedComponents.surjective_coe (α := φ.realization))
  let f := fun i ↦ (x i).val
  have hi : Function.Injective f := by
    intro i j he
    exact (hx i).symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext he)).trans (hx j))
  have hg : Continuous (Equiv.ofInjective f hi) := continuous_of_discreteTopology
  have hs : (range f).ncard ≤ singlyExp 2 k φ.size :=
    (ncard_range_of_injective hi).le.trans (hc.trans (AffineCover.absorb_count φ))
  let u := (Homeomorph.setCongr (points_space (range f))).trans hg.homeoOfEquivCompactToT2.symm
  exact ⟨range f,finite_range _,(ncard_image_le (finite_range _)).trans hs,
    ⟨u.toHomotopyEquiv.trans e⟩⟩

theorem homotopyModel_contractible_components (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization)
    (h : ∀ x : φ.realization, ContractibleSpace (connectedComponent x)) :
    ∃ (N : ℕ) (K : SimplicialComplex ℝ (RSpace N)),
      K.faces.Finite ∧ K.faces.ncard ≤ singlyExp 2 k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space φ.realization) := by
  obtain ⟨S,hf,hc,he⟩ := component_model φ hb h
  exact ⟨k,points S,hf.image _,hc,he⟩

theorem torsion_contractible_components (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization)
    (h : ∀ x : φ.realization, ContractibleSpace (connectedComponent x)) (i : ℕ) :
    Subsingleton (AddCommGroup.torsion (integralHomology φ.realization i)) := by
  obtain ⟨S,hf,_,⟨e⟩⟩ := component_model φ hb h
  have hs : Subsingleton (Chains.Tor (points S).space i) := by
    refine Chains.torsion_top (show (points S).faces.Finite from hf.image _) ?_
    rintro _ ⟨_,_,rfl⟩
    simp
  obtain ⟨f⟩ := Chains.torsion_injection e i
  exact ⟨fun x y ↦ f.injective (Subsingleton.elim _ _)⟩

end SemialgebraicTriangulation
