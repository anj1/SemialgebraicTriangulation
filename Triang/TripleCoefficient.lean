import Triang.Statements
import Triang.TripleQuartic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! All sufficiently large dimensions admit the lower coefficient, with
arbitrarily small loss. No eventual choice of a triangulation is needed. -/
noncomputable section
open Classical Filter Real
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic

lemma log_bound {n v : ℕ} (h : 2^(3^n) ≤ v) :
    n * logb 2 3 ≤ logb 2 (logb 2 v) := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have h' : (2:ℝ)^(3^n) ≤ v := by exact_mod_cast h
  have ht := logb_le_logb_of_le h2 (by positivity) h'
  rw [logb_pow,logb_self_eq_one h2,mul_one,Nat.cast_pow,Nat.cast_ofNat] at ht
  rw [← logb_pow]
  exact logb_le_logb_of_le h2 (by positivity) ht

lemma fit (m : ℕ) (hm : 37 ≤ m) :
    ∃ n, budget n ≤ m ∧ m ≤ 3*n + 27 + 12*Nat.sqrt m := by
  let n := (m-25-12*Nat.sqrt m)/3
  refine ⟨n,?_,by unfold n; omega⟩
  by_cases h : 25 + 12*Nat.sqrt m ≤ m
  · have hn : 3*n+25+12*Nat.sqrt m ≤ m := by unfold n; omega
    have hr : Nat.sqrt (3*n+2) ≤ Nat.sqrt m := Nat.sqrt_le_sqrt (by omega)
    unfold budget; omega
  have h2 : Nat.sqrt 2 = 1 := by
    have h₁ := (Nat.le_sqrt (m := 1) (n := 2)).mpr (by decide)
    have h₂ : Nat.sqrt 2 < 2 := Nat.sqrt_lt.mpr (by decide)
    omega
  rw [show n = 0 by unfold n; omega,show budget 0 = 37 by norm_num [budget,h2]]
  exact hm

/-- Explicit additive loss in the double logarithm, counting all faces. -/
theorem face_bound (m : ℕ) (hm : 37 ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧ locus g ⊆ cube m ∧ IsCompact (locus g) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ locus g) →
        (logb 2 3 / 3) * ((m : ℝ) - 27 - 12*(Nat.sqrt m : ℝ)) ≤
          logb 2 (logb 2 K.faces.ncard) := by
  obtain ⟨n,hn,he⟩ := fit m hm
  obtain ⟨g,hg,hb,hk,hh⟩ := quartic_inputs n m hn
  refine ⟨g,hg,hb,hk,fun N K hf e ↦ le_trans ?_
    (log_bound ((hh N K hf e).trans (Chains.Stars.vertices_le_faces hf)))⟩
  have h : (m:ℝ) ≤ 3*n + 27 + 12*(Nat.sqrt m : ℝ) := by exact_mod_cast he
  have ha : 0 < logb 2 3 := logb_pos (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h ha.le]

lemma depth (c : ℝ) (hc : c < logb 2 3 / 3) :
    ∀ᶠ m : ℕ in atTop, ∃ n, budget n ≤ m ∧ c * m ≤ n * logb 2 3 := by
  let a := logb 2 3
  have ha : 0 < a := logb_pos (by norm_num) (by norm_num)
  have hd : 0 < a - 3*c := by unfold a; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (39*a/(a-3*c))
  filter_upwards [eventually_ge_atTop (N*N),eventually_ge_atTop (40*40)] with m hm hm'
  let s := Nat.sqrt m
  have hs : s*s ≤ m := Nat.sqrt_le m
  have hn : N ≤ s := Nat.le_sqrt.mpr hm
  have h40 : 40 ≤ s := Nat.le_sqrt.mpr hm'
  obtain ⟨n,hn',he⟩ := fit m (by omega)
  refine ⟨n,hn',?_⟩
  have hmn : (m:ℝ) ≤ 3*n+39*(s:ℝ) := by
    change m ≤ 3*n+27+12*s at he
    exact_mod_cast (show m ≤ 3*n+39*s by omega)
  have hss : (s:ℝ)*s ≤ m := by exact_mod_cast hs
  have hNs : (N:ℝ) ≤ s := by exact_mod_cast hn
  have ht : 39*a ≤ (s:ℝ)*(a-3*c) := ((div_lt_iff₀ hd).mp (hN.trans_le hNs)).le
  change c * m ≤ n * a
  linarith [mul_le_mul_of_nonneg_right hmn ha.le, mul_le_mul_of_nonneg_right hss hd.le,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) s)]

/-- Every coefficient strictly below log₂(3)/3 works for all sufficiently
large m, with a single compact quartic witness in each dimension. -/
theorem lower_coefficient (c : ℝ) (hc : c < logb 2 3 / 3) :
    ∀ᶠ m : ℕ in atTop, ∃ g : Poly m, g.totalDegree = 4 ∧ locus g ⊆ cube m ∧
      IsCompact (locus g) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ locus g) → c ≤ logb 2 (logb 2 K.vertices.ncard) / m := by
  filter_upwards [depth c hc,eventually_ge_atTop 1] with m hm hp
  obtain ⟨n,hn,he⟩ := hm
  obtain ⟨g,hg,hb,hk,hh⟩ := quartic_inputs n m hn
  exact ⟨g,hg,hb,hk,fun N K hf e ↦ (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr
    (he.trans (log_bound (hh N K hf e)))⟩

end SemialgebraicTriangulation.Lower.Triple
