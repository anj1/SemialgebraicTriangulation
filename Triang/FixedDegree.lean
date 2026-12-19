import Triang.HomotopyModel
import Triang.LowDimension
import Triang.VertexBounds

/-! A reduction of the fixed-degree estimate to a quantitative simplicial
replacement. Only the degree being bounded needs to be preserved. -/
namespace SemialgebraicTriangulation

/-- It suffices to control the number of vertices of each replacement and
obtain an injection of integral homology in degree i. A different complex can
be used for each degree. The cases k ≤ 1 and i = 0 need no replacement. -/
theorem fixedDegreeTorsion_of_vertices
    (h : ∃ C : ℕ, ∀ (k : ℕ), 2 ≤ k → ∀ (φ : ClosedFormula k),
      Bornology.IsBounded φ.realization → ∀ i : ℕ, 0 < i →
      ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)),
        K.faces.Finite ∧ K.vertices.ncard ≤ singlyExp (C * (i+1)) k φ.size ∧
        ∃ f : integralHomology φ.realization i →ₗ[ℤ] integralHomology K.space i,
          Function.Injective f) :
    ∃ C : ℕ, TorsionWithin (fun _ => True)
      (fun i k sd => sd ^ ((k + 1) ^ (C * (i + 1)))) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+4,?_⟩
  intro k φ hb i _
  change Finite (Chains.Tor φ.realization i) ∧
    Nat.log 2 (Nat.card (Chains.Tor φ.realization i)) ≤ singlyExp ((C+4)*(i+1)) k φ.size
  by_cases hk : k ≤ 1
  · exact Chains.bound_of_subsingleton (torsion_le_one hk φ hb i) _
  by_cases hi : i = 0
  · subst i
    exact Chains.bound_of_subsingleton (Chains.torsion_zero _) _
  obtain ⟨N,K,hf,hM,f,hinj⟩ := hC k (by omega) φ hb i (by omega)
  obtain ⟨e⟩ := Chains.torEmbedding f hinj
  have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
  have hV : 2 ≤ singlyExp (C * (i+1)) k φ.size :=
    hs.trans (Nat.le_self_pow (by positivity) _)
  obtain ⟨ht,he⟩ := Chains.torsion_bound_of_bounds (Y := φ.realization) hf
    (Chains.Stars.vertex_bounds hf i hM hV) e
  have hpow : (singlyExp (C * (i+1)) k φ.size)^(i+2) ≤
      singlyExp (C * (i+1) + (i+1)) k φ.size := by
    unfold singlyExp
    rw [← pow_mul,pow_add (k+1)]
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_left _ ((show i+2 ≤ 2^(i+1) from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (by omega) _))
  refine ⟨ht,(he.trans (absorb_torsion_bound (by omega) hs hpow)).trans ?_⟩
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.pow_le_pow_right (Nat.succ_pos k)
  rw [Nat.add_mul]
  omega

/-- A bound on all faces of each degree-specific model also suffices. -/
theorem fixedDegreeTorsion_of_replacement
    (h : ∃ C : ℕ, ∀ (k : ℕ), 2 ≤ k → ∀ (φ : ClosedFormula k),
      Bornology.IsBounded φ.realization → ∀ i : ℕ, 0 < i →
      ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)),
        K.faces.Finite ∧ K.faces.ncard ≤ singlyExp (C * (i+1)) k φ.size ∧
        ∃ f : integralHomology φ.realization i →ₗ[ℤ] integralHomology K.space i,
          Function.Injective f) :
    ∃ C : ℕ, TorsionWithin (fun _ => True)
      (fun i k sd => sd ^ ((k + 1) ^ (C * (i + 1)))) := by
  obtain ⟨C,hC⟩ := h
  apply fixedDegreeTorsion_of_vertices
  refine ⟨C,fun k hk φ hb i hi ↦ ?_⟩
  obtain ⟨N,K,hf,hM,he⟩ := hC k hk φ hb i hi
  exact ⟨N,K,hf,(Chains.Stars.vertices_le_faces hf).trans hM,he⟩

end SemialgebraicTriangulation
