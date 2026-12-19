import Triang.Cone

/-! A version of the acyclic carrier argument for augmented chains.
Each carrier has a specified contraction to its apex. -/
noncomputable section
namespace SemialgebraicTriangulation.Chains
variable {X : Type} [TopologicalSpace X] {n : ℕ}

def Inside (s : Set X) (σ : Simplex X n) : Prop := ∀ x, σ x ∈ s

def Cycle : ∀ {n}, Ch X n → Prop
  | 0, _ => True
  | _+1, z => d z = 0

lemma cycle_d (z : Ch X (n+1)) : Cycle (d z) := by
  cases n
  · trivial
  · exact dd _

lemma Fan.fill (F : Fan X) {z : Ch X n} (hz : Cycle z) (hg : On F.Good z) :
    d (F.lift z) = z := by
  cases n with
  | zero => exact F.d_lift_zero _
  | succ n =>
    change d z = 0 at hz
    rw [F.d_lift hg, hz, map_zero, sub_zero]

structure Carrier (X : Type) [TopologicalSpace X] where
  allowed : ∀ {n}, Simplex X n → Prop
  region : ∀ {n}, Simplex X n → Set X
  face : ∀ {n} {σ : Simplex X (n+1)}, allowed σ → ∀ i,
    allowed (σ.comp (δ i)) ∧ region (σ.comp (δ i)) ⊆ region σ
  fan : ∀ {n}, Simplex X (n+1) → Fan X
  contract : ∀ {n} {σ : Simplex X (n+1)}, allowed σ →
    (fan σ).apex ∈ region σ ∧
    ∀ {m} (τ : Simplex X m), Inside (region σ) τ →
      (fan σ).Good τ ∧ Inside (region σ) ((fan σ).cone τ)

namespace Carrier
variable (U : Carrier X) (A : ∀ n, Ch X n →ₗ[ℤ] Ch X n)

lemma homotopy (h0 : A 0 = 0)
    (hd : ∀ {n} (σ : Simplex X (n+1)), U.allowed σ →
      d (A _ (pt σ)) = A _ (d (pt σ)))
    (ha : ∀ {n} (σ : Simplex X n), U.allowed σ → On (Inside (U.region σ)) (A _ (pt σ)))
    (n : ℕ) :
    ∃ H : Ch X n →ₗ[ℤ] Ch X (n+1),
      (∀ σ, U.allowed σ → On (Inside (U.region σ)) (H (pt σ))) ∧
      ∀ z, On U.allowed z → Cycle z → d (H z) = A n z := by
  induction n with
  | zero => exact ⟨0, fun _ _ ↦ On.zero, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨H, hH, he⟩ := ih
    let B (σ : Simplex X (n+1)) := A _ (pt σ) - H (d (pt σ))
    have hb (σ : Simplex X (n+1)) (hσ : U.allowed σ) :
        On (Inside (U.region σ)) (B σ) := by
      refine (ha σ hσ).sub (On.map (p := fun τ ↦ U.allowed τ ∧ U.region τ ⊆ U.region σ)
        (on_d σ (U.face hσ)) H ?_)
      exact fun τ hτ ↦ (hH τ hτ.1).mono fun _ ht x ↦ hτ.2 (ht x)
    let G := extend fun σ : Simplex X (n+1) ↦ (U.fan σ).lift (B σ)
    refine ⟨G, ?_, ?_⟩
    · intro σ hσ
      simp only [G, ext_pt]
      refine (hb σ hσ).map (U.fan σ).lift ?_
      intro τ ht
      rw [Fan.lift_pt]
      exact On.atom ((U.contract hσ).2 τ ht).2
    · have e (σ : Simplex X (n+1)) (hσ : U.allowed σ) : d (G (pt σ)) = B σ := by
        simp only [G, ext_pt]
        apply Fan.fill
        · change d (A _ _ - _) = 0
          rw [map_sub, hd σ hσ, he _ (on_d σ fun i ↦ (U.face hσ i).1) (cycle_d _), sub_self]
        · exact (hb σ hσ).mono fun τ hτ ↦ ((U.contract hσ).2 τ hτ).1
      intro z hz hc
      change d z = 0 at hc
      suffices d (G z) = A _ z - H (d z) by simpa [hc] using this
      rw [expand z, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha' ↦ by
        simp only [map_smul, e a (hz a ha'), B, smul_sub]

end Carrier
end SemialgebraicTriangulation.Chains
