import Triang.Statements
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A sign-pattern bound for a family of weak inequalities expressed in
a common finite-dimensional space of functions. -/
noncomputable section
open Classical
namespace SemialgebraicTriangulation.SignConditions

variable {X α ι : Type} [Fintype α] [Fintype ι]

def pattern (f : α → X → ℝ) (x : X) : Finset α :=
  Finset.univ.filter fun i ↦ 0 ≤ f i x

@[simp] lemma mem_pattern {f : α → X → ℝ} {x : X} {i : α} :
    i ∈ pattern f x ↔ 0 ≤ f i x := by simp [pattern]

def patterns (f : α → X → ℝ) (S : Set X) : Finset (Finset α) :=
  Finset.univ.filter fun s ↦ ∃ x ∈ S, pattern f x = s

@[simp] lemma mem_patterns {f : α → X → ℝ} {S : Set X} {s : Finset α} :
    s ∈ patterns f S ↔ ∃ x ∈ S, pattern f x = s := by simp [patterns]

variable [DecidableEq α]

/-- A shattered set realizes every choice of signs on its indices. -/
lemma realize_signs {f : α → X → ℝ} {S : Set X} {s : Finset α}
    (h : (patterns f S).Shatters s) (g : s → ℝ) :
    ∃ x, ∀ i : s, 0 ≤ f i x ↔ 0 ≤ g i := by
  let t := (s.attach.filter fun i ↦ 0 ≤ g i).image Subtype.val
  have ht : t ⊆ s := by
    intro i hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact i.property
  obtain ⟨u,hu,he⟩ := h ht
  obtain ⟨x,_,rfl⟩ := mem_patterns.mp hu
  refine ⟨x,fun i ↦ ?_⟩
  have hi : i.val ∈ t ↔ 0 ≤ g i := by
    simp [t]
  rw [← hi,← he,Finset.mem_inter,and_iff_right i.property,mem_pattern]

/-- Two sign choices, for g and its negative, rule out any nontrivial
linear relation among the coefficient vectors. -/
lemma independent {f : α → X → ℝ} {S : Set X} {s : Finset α}
    (h : (patterns f S).Shatters s) (c : α → ι → ℝ) (v : X → ι → ℝ)
    (he : ∀ i x, f i x = ∑ j, c i j * v x j) :
    LinearIndependent ℝ (fun i : s ↦ c i) := by
  have nonneg (g : s → ℝ) (hg : ∑ i : s, g i • c i = 0) (a : s) : 0 ≤ g a := by
    by_contra! hn
    obtain ⟨x,hx⟩ := realize_signs h g
    have hp : 0 < ∑ i : s, g i * f i x := by
      refine Finset.sum_pos' ?_ ⟨a,Finset.mem_univ _,mul_pos_of_neg_of_neg hn ?_⟩
      · intro i _
        by_cases hi : 0 ≤ g i
        · exact mul_nonneg hi ((hx i).mpr hi)
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi)
          (le_of_not_ge (mt (hx i).mp hi))
      · exact lt_of_not_ge (mt (hx a).mp hn.not_ge)
    have hz (j : ι) : ∑ i : s, g i * c i j = 0 := by
      simpa [Finset.sum_apply] using congrFun hg j
    simp_rw [he,Finset.mul_sum,← mul_assoc] at hp
    rw [Finset.sum_comm] at hp
    simp only [← Finset.sum_mul,hz, zero_mul,Finset.sum_const_zero, lt_self_iff_false] at hp
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hneg := nonneg (-g) (by simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,hg,neg_zero]) i
  exact le_antisymm (neg_nonneg.mp hneg) (nonneg g hg i)

omit [DecidableEq α] in
/-- Encode a subset of size at most d by listing its members, padding
unused entries by none. -/
lemma family_bound (A : Finset (Finset α)) (d : ℕ) (h : ∀ s ∈ A, s.card ≤ d) :
    A.card ≤ (Fintype.card α + 1)^d := by
  let code (s : A) (i : Fin d) : Option α :=
    if hi : i.val < s.val.card then some (s.val.equivFin.symm ⟨i,hi⟩).val else none
  have hm (s : A) (a : α) : a ∈ s.val ↔ ∃ i, code s i = some a := by
    constructor
    · intro ha
      let j := s.val.equivFin ⟨a,ha⟩
      refine ⟨⟨j.val,j.isLt.trans_le (h _ s.property)⟩,?_⟩
      simp only [code,dite_eq_left j.isLt]
      exact congrArg (fun b : s.val ↦ some b.val) (s.val.equivFin.symm_apply_apply ⟨a,ha⟩)
    · rintro ⟨i,hi⟩
      unfold code at hi
      split at hi
      · exact (Option.some.inj hi) ▸ (s.val.equivFin.symm _).property
      · contradiction
  have hinj : Function.Injective code := by
    intro s t he
    exact Subtype.ext (Finset.ext fun a ↦ by rw [hm,hm,he])
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_option]
    using Fintype.card_le_of_injective code hinj

theorem count {f : α → X → ℝ} (S : Set X) (c : α → ι → ℝ) (v : X → ι → ℝ)
    (he : ∀ i x, f i x = ∑ j, c i j * v x j) :
    (patterns f S).card ≤ (Fintype.card α + 1)^Fintype.card ι := by
  apply (Finset.card_le_card_shatterer _).trans
  apply family_bound
  intro s hs
  have hi := independent (Finset.mem_shatterer.mp hs) c v he
  simpa only [Fintype.card_coe,Module.finrank_pi] using hi.fintype_card_le_finrank

end SemialgebraicTriangulation.SignConditions
