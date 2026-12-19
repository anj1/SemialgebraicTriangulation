import Triang.Statements
import Triang.DegreeZero

/-! The torsion obstruction to a singly exponential homotopy model. -/
namespace SemialgebraicTriangulation

lemma absorb_torsion_bound {M C k sd : ℕ} (hk : 0 < k) (hsd : 2 ≤ sd)
    (hM : M ≤ singlyExp C k sd) :
    (2*M^2+1)*M ≤ singlyExp (C+3) k sd := by
  let B := singlyExp C k sd
  have hb : 2 ≤ B := hsd.trans (Nat.le_self_pow (by positivity : (k+1)^C ≠ 0) _)
  have h2 : 4 ≤ B^2 := by simpa using Nat.pow_le_pow_left hb 2
  calc
    _ ≤ (2*B^2+1)*B :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM 2)) _) hM
    _ ≤ (B^2 * B^2)*B := Nat.mul_le_mul_right _ (by nlinarith)
    _ = B^5 := by ring
    _ ≤ singlyExp (C+3) k sd := by
      change (sd ^ ((k+1)^C))^5 ≤ sd ^ ((k+1)^(C+3))
      rw [← pow_mul, pow_add]
      apply Nat.pow_le_pow_right (by omega)
      apply Nat.mul_le_mul_left
      exact (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _)

/-- A singly exponential homotopy model forces singly exponential torsion.
The estimate uses ordered representatives of singular chains and coefficient
reduction modulo the order of a torsion class. -/
theorem homotopyModel_implies_torsion
    (h : SinglyExpHomotopyModel) : SinglyExpTorsion := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+3, ?_⟩
  intro k φ hb i _
  change Finite (Chains.Tor φ.realization i) ∧
    Nat.log 2 (Nat.card (Chains.Tor φ.realization i)) ≤ singlyExp (C+3) k φ.size
  cases k with
  | zero =>
    exact Chains.bound_of_subsingleton (Chains.torsion_trivial (X := φ.realization) i) _
  | succ k =>
    obtain ⟨N,K,hf,hM,⟨e⟩⟩ := hC _ φ hb
    obtain ⟨ht,hbound⟩ := Chains.torsion_bound hf e i
    have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
    exact ⟨ht,hbound.trans (absorb_torsion_bound (Nat.succ_pos _) hs hM)⟩

/-- Failure of the torsion bound also rules out singly exponential triangulation. -/
theorem not_torsion_implies_not_triangulation
    (h : ¬ SinglyExpTorsion) : ¬ SinglyExpTriangulation :=
  fun ht => h (homotopyModel_implies_torsion (singlyExp_implies_homotopyModel ht))

end SemialgebraicTriangulation
