import Triang.Comparison

/-! Ordered simplices correspond bijectively to the nonempty faces of the
same dimension. In particular the ordered chain groups are free on faces. -/
noncomputable section
open Geometry Classical
namespace SemialgebraicTriangulation.Chains.Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  {K : SimplicialComplex ℝ E} {n : ℕ}

lemma greatest_vertex {X : Type} (s : Finset X) (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ x ∈ s, x ≠ v → WellOrderingRel x v := by
  let := linearOrderOfSTO (α := X) WellOrderingRel
  exact ⟨s.max' hs, s.max'_mem hs,fun x hx hne ↦
    show x < s.max' hs from lt_of_le_of_ne (s.le_max' x hx) hne⟩

lemma flag_exists {t : Finset E} (ht : t ∈ K.faces) {s : Finset K.space}
    (hs : ∀ x ∈ s, x.val ∈ t) (hc : s.card = n) :
    ∃ σ : Simplex K.space n, (fans K).Flag σ s := by
  let : DecidableEq K.space := fun _ _ ↦ Classical.propDecidable _
  induction n generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hc]
    exact ⟨⟨fun x ↦ isEmptyElim x,continuous_of_discreteTopology⟩,.empty _⟩
  | succ n ih =>
    obtain ⟨v,hv,hm⟩ := greatest_vertex s (Finset.card_pos.mp (by omega))
    have hs' : ∀ x ∈ s.erase v, x.val ∈ t := fun _ hx ↦ hs _ (Finset.mem_of_mem_erase hx)
    obtain ⟨σ,hσ⟩ := ih hs' (by rw [Finset.card_erase_of_mem hv,hc,Nat.add_sub_cancel])
    have hg := patch_good ht (v := v) (hs _ hv) (flag_inside hσ ht hs')
    have h := Fans.Flag.cons v hσ hg (fun x hx ↦
      hm x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    rw [Finset.insert_erase hv] at h
    exact ⟨_,h⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma flag_face_unique {σ : Simplex K.space n} {s u : Finset K.space}
    (hs : (fans K).Flag σ s) (hu : (fans K).Flag σ u)
    (ht : s.image Subtype.val ∈ K.faces) (hv : u.image Subtype.val ∈ K.faces) : s = u := by
  have hi := flag_inside hu hv fun _ h ↦ Finset.mem_image_of_mem _ h
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hu.card,hs.card])
  intro x hx
  have h : x.val ∈ K.vertices := K.down_closed ht
    (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hx)) (Finset.singleton_nonempty _)
  simpa using (Geometry.SimplicialComplex.vertex_mem_convexHull_iff h hv).mp
    (flag_vertices hs hi _ hx)

/-- Faces indexed by their number of vertices. -/
abbrev Faces (K : SimplicialComplex ℝ E) (n : ℕ) := {t : Finset E // t ∈ K.faces ∧ t.card = n}

def faceOf (K : SimplicialComplex ℝ E) (n : ℕ)
    (σ : {σ : Simplex K.space n // Ordered σ}) : Faces K n :=
  ⟨σ.property.choose.image Subtype.val,σ.property.choose_spec.2,by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,σ.property.choose_spec.1.card]⟩

theorem faceOf_bijective (K : SimplicialComplex ℝ E) (n : ℕ) :
    Function.Bijective (faceOf K n) := by
  constructor
  · intro σ τ h
    have he : σ.property.choose = τ.property.choose :=
      Finset.image_injective Subtype.val_injective (congrArg Subtype.val h)
    exact Subtype.ext (σ.property.choose_spec.1.unique (he.symm ▸ τ.property.choose_spec.1))
  · rintro ⟨t,ht,hc⟩
    let v : t → K.space := fun x ↦ ⟨x.val,Geometry.SimplicialComplex.subset_space ht x.property⟩
    let s := t.attach.image v
    have he : s.image Subtype.val = t := by
      rw [show s = _ from (rfl : s = t.attach.image v),Finset.image_image]
      exact Finset.attach_image_val
    have hc' : s.card = n := by
      rw [← hc,← he,Finset.card_image_of_injective _ Subtype.val_injective]
    have hsub : ∀ x ∈ s, x.val ∈ t := fun _ hx ↦ he ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨σ,hσ⟩ := flag_exists ht hsub hc'
    have hs : s.image Subtype.val ∈ K.faces := he.symm ▸ ht
    have ho : Ordered σ := ⟨_,hσ,hs⟩
    refine ⟨⟨σ,ho⟩,Subtype.ext ?_⟩
    change ho.choose.image Subtype.val = t
    rw [flag_face_unique ho.choose_spec.1 hσ ho.choose_spec.2 hs,he]

def orderedChains (K : SimplicialComplex ℝ E) (n : ℕ) : Submodule ℤ (Ch K.space n) :=
  Finsupp.supported ℤ ℤ {σ | Ordered σ}

/-- Topological assumptions are only needed for the existence of the cones.
The chain identification itself works even with infinitely many faces. -/
def faceCoordinates (K : SimplicialComplex ℝ E) (n : ℕ) :
    orderedChains K n ≃ₗ[ℤ] Faces K n →₀ ℤ :=
  (Finsupp.supportedEquivFinsupp _).trans
    (Finsupp.domLCongr (Equiv.ofBijective _ (faceOf_bijective K n)))

end SemialgebraicTriangulation.Chains.Stars
