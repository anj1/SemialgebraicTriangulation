import Triang.Torsion

/-! Degree-specific torsion bounds in terms of vertices. A complex may
have many large faces without affecting the bound in low degrees. -/
noncomputable section
open Geometry Geometry.SimplicialComplex Classical
namespace SemialgebraicTriangulation.Chains.Stars

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {K : SimplicialComplex ℝ E}

lemma vertices_finite (hf : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hf.biUnion fun s _ ↦ s.finite_toSet

lemma vertices_le_faces (hf : K.faces.Finite) : K.vertices.ncard ≤ K.faces.ncard :=
  Set.ncard_le_ncard_of_injOn (fun x ↦ {x}) (fun _ hx ↦ hx)
    Finset.singleton_injective.injOn hf

variable [TopologicalSpace E]

lemma count_le_vertices (hf : K.faces.Finite) (n : ℕ) : Count K n ≤ K.vertices.ncard^n := by
  let A := {σ : Simplex K.space n // Ordered σ}
  let s (σ : A) := σ.property.choose
  have hs (σ : A) : (fans K).Flag σ.val (s σ) := σ.property.choose_spec.1
  have hv (σ : A) (z : s σ) : z.val.val ∈ K.vertices :=
    K.down_closed σ.property.choose_spec.2
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ z.property))
      (Finset.singleton_nonempty _)
  let e (σ : A) := (Finset.equivFinOfCardEq (hs σ).card).symm
  let code (σ : A) (i : Fin n) : K.vertices := ⟨_,hv σ (e σ i)⟩
  have hcode (σ : A) (x : K.space) : x ∈ s σ ↔ ∃ i, (code σ i).val = x.val := by
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := (e σ).surjective ⟨x,hx⟩
      exact ⟨i,congrArg (fun z : s σ ↦ z.val.val) hi⟩
    · rintro ⟨i,hi⟩
      have he : (e σ i).val = x := Subtype.ext hi
      exact he ▸ (e σ i).property
  have hi : Function.Injective code := by
    intro σ τ h
    have he : s σ = s τ := Finset.ext fun x ↦ by rw [hcode,hcode,h]
    exact Subtype.ext ((hs σ).unique (he.symm ▸ hs τ))
  have := (vertices_finite hf).to_subtype
  simpa only [Nat.card_fun,Nat.card_coe_set_eq,Nat.card_fin] using
    Nat.card_le_card_of_injective code hi

lemma vertex_bounds (hf : K.faces.Finite) (n : ℕ) {V : ℕ}
    (hv : K.vertices.ncard ≤ V) (hv' : 2 ≤ V) : Bounds K n (V^(n+2)) where
  cycles := (count_le_vertices hf _).trans ((Nat.pow_le_pow_left hv _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))
  bounds := (count_le_vertices hf _).trans (Nat.pow_le_pow_left hv _)
  width _ _ := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hv' _)

end SemialgebraicTriangulation.Chains.Stars
