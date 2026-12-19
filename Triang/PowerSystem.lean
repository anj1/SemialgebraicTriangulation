import Triang.SignConditions
import Mathlib.Data.Finsupp.Weight

/-! Count real solutions to equations xᵢᴰ = qᵢ(x) with deg qᵢ < D.
Reduction of monomials and interpolation suffice. -/
noncomputable section
open Classical MvPolynomial
namespace SemialgebraicTriangulation.PowerSystem
variable {A : Type} [Fintype A] {k D : ℕ} {x : A → RSpace k}

def exponent (u : Fin k → Fin D) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (u i).val)

lemma degree_mono {p : Poly k} {m} (h : m ∈ p.support) :
    Finsupp.degree m ≤ p.totalDegree := le_totalDegree h

lemma monomial_degree (m : Fin k →₀ ℕ) (a : ℝ) :
    (monomial m a).totalDegree ≤ Finsupp.degree m := totalDegree_monomial_le _ _

/-- Any weighted sum of evaluations that vanishes on the box of reduced
monomials vanishes on all polynomials. -/
lemma reduce (q : Fin k → Poly k) (hd : ∀ i, (q i).totalDegree < D)
    (he : ∀ a i, x a i ^ D = eval (x a) (q i)) (g : A → ℝ)
    (hg : ∀ u : Fin k → Fin D, ∑ a, g a * eval (x a) (monomial (exponent u) 1) = 0)
    (p : Poly k) : ∑ a, g a * eval (x a) p = 0 := by
  have hp := as_sum p
  conv => lhs; arg 2; ext a; rhs; rhs; rw [hp]
  simp only [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  by_cases h : ∀ i, m i < D
  · let u := fun i ↦ (⟨m i,h i⟩ : Fin D)
    have hu : exponent u = m := by ext; simp [exponent,u]
    have hz := hg u
    rw [hu] at hz
    simp only [eval_monomial,one_mul] at hz ⊢
    simp_rw [mul_left_comm (g _) (p.coeff m)]
    rw [← Finset.mul_sum,hz,mul_zero]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    let t := m - Finsupp.single i D
    have ht : Finsupp.single i D + t = m :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have heq : monomial m (p.coeff m) = X i ^ D * monomial t (p.coeff m) := by
      rw [X_pow_eq_monomial,monomial_mul_monomial,ht,one_mul]
    have hlt : (q i * monomial t (p.coeff m)).totalDegree < p.totalDegree := by
      have hm' : D + Finsupp.degree t ≤ p.totalDegree := by
        simpa only [map_add,Finsupp.degree_single] using
          (show Finsupp.degree (Finsupp.single i D + t) ≤ p.totalDegree by
            rw [ht]; exact degree_mono hm)
      exact (totalDegree_mul _ _).trans_lt
        ((Nat.add_lt_add_of_lt_of_le (hd i) (monomial_degree _ _)).trans_le hm')
    have hh := reduce q hd he g hg (q i * monomial t (p.coeff m))
    simpa only [heq,map_mul,map_pow,eval_X,he] using hh
termination_by p.totalDegree

lemma interpolate (hx : Function.Injective x) (a : A) :
    ∃ p : Poly k, eval (x a) p ≠ 0 ∧ ∀ b, b ≠ a → eval (x b) p = 0 := by
  have h (b : A) : ∃ p : Poly k, eval (x a) p ≠ 0 ∧ (b ≠ a → eval (x b) p = 0) := by
    by_cases hb : b = a
    · exact ⟨1,by simp,by simp [hb]⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hx.ne (Ne.symm hb))
    exact ⟨X i - C (x b i),by simp [sub_ne_zero.mpr hi],by simp⟩
  choose p hp hp' using h
  refine ⟨∏ b, p b,?_,fun b hb ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ hp b
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (hp' b hb)

theorem count (hx : Function.Injective x) (q : Fin k → Poly k)
    (hd : ∀ i, (q i).totalDegree < D) (he : ∀ a i, x a i ^ D = eval (x a) (q i)) :
    Fintype.card A ≤ D^k := by
  let v (a : A) (u : Fin k → Fin D) := eval (x a) (monomial (exponent u) 1)
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hz (u : Fin k → Fin D) : ∑ a, g a * eval (x a) (monomial (exponent u) 1) = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using congrFun hg u
    obtain ⟨p,hp,hp'⟩ := interpolate hx a
    have hr := reduce q hd he g hz p
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [hp' b hb,mul_zero])
      (fun ha ↦ (ha (Finset.mem_univ _)).elim)] at hr
    exact (mul_eq_zero.mp hr).resolve_right hp
  simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] using
    hi.fintype_card_le_finrank

end SemialgebraicTriangulation.PowerSystem
