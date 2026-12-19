import Triang.HomologyBounds
import Triang.FixedDegree

/-! Consequences for the homotopy-model and fixed-degree targets. -/
namespace SemialgebraicTriangulation

/-- A bound on model size bounds the sum of ranks over all selected degrees. -/
theorem HomotopyModelWithin.betti {B : ℕ → ℕ → ℕ} (h : HomotopyModelWithin B)
    {k : ℕ} (φ : ClosedFormula k) (hb : Bornology.IsBounded φ.realization) :
    (∀ i, Module.Finite ℤ (integralHomology φ.realization i)) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, Module.finrank ℤ (integralHomology φ.realization i) ≤
      B k φ.size := by
  obtain ⟨_,_,hf,hM,⟨e⟩⟩ := h k φ hb
  exact ⟨fun i ↦ (Chains.Stars.model_rank hf e i).1,
    fun s ↦ (Chains.Stars.total_rank hf e s).trans hM⟩

/-- A degree-specific replacement can be supplied directly in terms of
ordered simplicial homology. Only the number of vertices needs a bound. -/
theorem fixedDegreeTorsion_of_simplicial
    (h : ∃ C : ℕ, ∀ (k : ℕ), 2 ≤ k → ∀ (φ : ClosedFormula k),
      Bornology.IsBounded φ.realization → ∀ i : ℕ, 0 < i →
      ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)),
        K.faces.Finite ∧ K.vertices.ncard ≤ singlyExp (C * (i+1)) k φ.size ∧
        ∃ f : integralHomology φ.realization i →ₗ[ℤ] Chains.Stars.simplicialHomology K i,
          Function.Injective f) :
    ∃ C : ℕ, TorsionWithin (fun _ => True)
      (fun i k sd => sd ^ ((k + 1) ^ (C * (i + 1)))) := by
  obtain ⟨C,hC⟩ := h
  apply fixedDegreeTorsion_of_vertices
  refine ⟨C,fun k hk φ hb i hi ↦ ?_⟩
  obtain ⟨N,K,hf,hM,f,hinj⟩ := hC k hk φ hb i hi
  let e := Chains.Stars.comparison hf i
  exact ⟨N,K,hf,hM,e.toLinearMap.comp f,e.injective.comp hinj⟩

theorem singlyExpHomotopyModel_implies_quasi
    (h : SinglyExpHomotopyModel) : QuasiSinglyExpHomotopyModel := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun k φ hb ↦ ?_⟩
  obtain ⟨N,K,hf,hM,he⟩ := hC k φ hb
  refine ⟨N,K,hf,hM.trans ?_,he⟩
  apply Nat.pow_le_pow_right (by unfold ClosedFormula.size; omega)
  exact Nat.pow_le_pow_right (Nat.succ_pos k)
    (Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) (by omega)))

/-- A quasi-singly exponential model yields the corresponding torsion bound.
The permitted exponent includes the logarithmic factor in the dimension. -/
theorem quasiHomotopyModel_implies_quasiTorsion
    (h : QuasiSinglyExpHomotopyModel) :
    ∃ C : ℕ, TorsionWithin (fun _ => True) (fun _ k sd ↦ quasiSinglyExp C k sd) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+3,?_⟩
  intro k φ hb i _
  change Finite (Chains.Tor φ.realization i) ∧
    Nat.log 2 (Nat.card (Chains.Tor φ.realization i)) ≤ quasiSinglyExp (C+3) k φ.size
  by_cases hk : k = 0
  · subst k
    exact Chains.bound_of_subsingleton (Chains.torsion_trivial (X := φ.realization) i) _
  obtain ⟨N,K,hf,hM,⟨e⟩⟩ := hC k φ hb
  have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
  have hl : 0 < Nat.log 2 (k+2) := Nat.log_pos (by decide) (by omega)
  obtain ⟨ht,ht'⟩ := Chains.torsion_bound hf e i
  change K.faces.ncard ≤ singlyExp (C * Nat.log 2 (k+2)) k φ.size at hM
  refine ⟨ht,(ht'.trans (absorb_torsion_bound (by omega) hs hM)).trans ?_⟩
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.pow_le_pow_right (Nat.succ_pos k)
  rw [Nat.add_mul]
  omega

end SemialgebraicTriangulation
