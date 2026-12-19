import Triang.Torsion
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Products

/-! The degree-zero part of the torsion problems holds without assumptions
on the set. The zeroth homology group is free on its path components. -/
noncomputable section
open CategoryTheory Classical
namespace SemialgebraicTriangulation
namespace Chains

theorem torsion_zero (X : Type) [TopologicalSpace X] : Subsingleton (Tor X 0) := by
  let A := ZerothHomotopy X
  let e : H X 0 ≅ ModuleCat.of ℤ (DirectSum A (fun _ ↦ ℤ)) :=
    TopCat.singularHomology₀Iso (TopCat.of X) R ≪≫
      ModuleCat.coprodIsoDirectSum (fun _ : A ↦ R)
  have hz (x : Tor X 0) : e.hom.hom x.val = 0 := by
    obtain ⟨m,hm,hx⟩ := ((AddCommGroup.mem_torsion _).mp x.property).exists_nsmul_eq_zero
    have he : m • e.hom.hom x.val = 0 := by rw [← map_nsmul,hx,map_zero]
    apply DirectSum.ext
    intro i
    let c := DirectSum.component ℤ A (fun _ ↦ ℤ) i
    change c (e.hom.hom x.val) = 0
    have hc : m • c (e.hom.hom x.val) = 0 := by rw [← map_nsmul,he,map_zero]
    rw [nsmul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  exact ⟨fun x y ↦ Subtype.ext ((ModuleCat.mono_iff_injective e.hom).mp inferInstance
    ((hz x).trans (hz y).symm))⟩

lemma bound_of_subsingleton {X : Type} [TopologicalSpace X] {i : ℕ}
    (h : Subsingleton (Tor X i)) (b : ℕ) :
    Finite (Tor X i) ∧ Nat.log 2 (Nat.card (Tor X i)) ≤ b := by
  have hc : Nat.card (Tor X i) ≤ 1 := by simp
  refine ⟨inferInstance, ?_⟩
  rw [Nat.log_of_lt (show Nat.card (Tor X i) < 2 by omega)]
  exact Nat.zero_le _

end Chains

theorem degreeZeroTorsion : TorsionWithin (· = 0) (fun _ _ _ ↦ 0) := by
  intro k φ _ i hi
  subst i
  exact Chains.bound_of_subsingleton (Chains.torsion_zero _) _

end SemialgebraicTriangulation
