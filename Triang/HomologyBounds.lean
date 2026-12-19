import Triang.FaceBasis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Finite generation, Betti bounds, and vanishing above the ambient dimension. -/
noncomputable section
open Geometry Classical
namespace SemialgebraicTriangulation.Chains.Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  {K : SimplicialComplex ℝ E} {n : ℕ}

def cycleCoordinates (K : SimplicialComplex ℝ E) (n : ℕ) :
    orderedCycles K n →ₗ[ℤ] Faces K (n+1) →₀ ℤ :=
  (faceCoordinates K _).toLinearMap.comp
    (((cycles K.space n).subtype.comp (orderedCycles K n).subtype).codRestrict (orderedChains K _)
      fun z ↦ (Finsupp.mem_supported ℤ _).mpr fun _ h ↦ z.property _ h)

lemma cycleCoordinates_injective (K : SimplicialComplex ℝ E) (n : ℕ) :
    Function.Injective (cycleCoordinates K n) := by
  intro z w he
  have h := congrArg Subtype.val ((faceCoordinates K _).injective he)
  exact Subtype.ext (Subtype.ext h)

variable [T2Space E]

theorem homology_rank (hf : K.faces.Finite) (n : ℕ) :
    Module.Finite ℤ (H K.space n) ∧
      Module.finrank ℤ (H K.space n) ≤ Nat.card (Faces K (n+1)) := by
  have := (ordered_count hf (n+1)).1
  have hf' : Finite (Faces K (n+1)) := Finite.of_equiv _
    (Equiv.ofBijective _ (faceOf_bijective K (n+1)))
  let := Fintype.ofFinite (Faces K (n+1))
  have hi := cycleCoordinates_injective K n
  have := Module.Finite.of_injective (cycleCoordinates K n) hi
  refine ⟨Module.Finite.of_surjective _ (inclusion_surjective hf n),?_⟩
  apply (LinearMap.finrank_le_finrank_of_surjective (inclusion_surjective hf n)).trans
  apply (LinearMap.finrank_le_finrank_of_injective hi).trans
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

theorem homology_vanishes (hf : K.faces.Finite) (h : ∀ t ∈ K.faces, t.card ≠ n+1) :
    Subsingleton (H K.space n) := by
  have : IsEmpty (Faces K (n+1)) := ⟨fun t ↦ h _ t.property.1 t.property.2⟩
  have := (cycleCoordinates_injective K n).subsingleton
  exact (inclusion_surjective hf n).subsingleton

theorem homology_above_finrank [Module.Finite ℝ E] (hf : K.faces.Finite)
    (hn : Module.finrank ℝ E < n) : Subsingleton (H K.space n) := by
  apply homology_vanishes hf
  intro t ht he
  have h := (K.indep ht).card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le _) 1)
  rw [Fintype.card_coe] at h
  omega

variable {Y : Type} [TopologicalSpace Y]

theorem model_rank (hf : K.faces.Finite) (e : ContinuousMap.HomotopyEquiv K.space Y)
    (n : ℕ) : Module.Finite ℤ (H Y n) ∧ Module.finrank ℤ (H Y n) ≤ Nat.card (Faces K (n+1)) := by
  obtain ⟨f,hi⟩ := homology_injection e n
  obtain ⟨hfin,hr⟩ := homology_rank hf n
  exact ⟨Module.Finite.of_injective f hi,(LinearMap.finrank_le_finrank_of_injective hi).trans hr⟩

/-- The sum of the Betti numbers over any finite set of degrees is bounded
by the total number of faces. Different degrees use disjoint sets of faces. -/
theorem total_rank (hf : K.faces.Finite) (e : ContinuousMap.HomotopyEquiv K.space Y)
    (s : Finset ℕ) : ∑ n ∈ s, Module.finrank ℤ (H Y n) ≤ K.faces.ncard := by
  let F (n : s) := Faces K (n.val+1)
  let f : (Σ n : s, F n) → K.faces := fun x ↦ ⟨x.2.val,x.2.property.1⟩
  have hi : Function.Injective f := by
    rintro ⟨n,x⟩ ⟨m,y⟩ he
    have he' : x.val = y.val := congrArg Subtype.val he
    have hn : n = m := Subtype.ext (Nat.succ.inj
      (x.property.2.symm.trans ((congrArg Finset.card he').trans y.property.2)))
    subst m
    exact congrArg (Sigma.mk n) (Subtype.ext he')
  have := hf.to_subtype
  have hfin (n : s) : Finite (F n) := Finite.of_injective (fun x ↦ f ⟨n,x⟩)
    (fun x y h ↦ sigma_mk_injective (β := F) (hi h))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma, Nat.card_coe_set_eq] at h
  rw [← Finset.sum_attach]
  apply le_trans _ h
  exact Finset.sum_le_sum fun n _ ↦ (model_rank hf e n.val).2

end SemialgebraicTriangulation.Chains.Stars
