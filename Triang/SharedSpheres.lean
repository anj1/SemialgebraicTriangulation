import Triang.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The shared coordinates in Section 3 of paper/quadratic.typ.
Fix a base point and let r be the list of test values divided by four.
All labels use the same y coordinates. The equations below cut out
exactly one sphere for each vanishing test, joined at the common pole. -/
noncomputable section
open Classical Set
namespace SemialgebraicTriangulation.Lower.Quadratic

variable {l : ℕ}

def dim (i : Fin l) := 5 * (i.val + 1)

def equations (r u : RSpace l) (y : RSpace (5*l)) : Prop :=
  (∀ i, u i * r i = 0) ∧
  (∀ i, u i * ((∑ a, u a) - u i) = 0) ∧
  (∀ j : Fin (5*l), y j * (∑ i : Fin l with dim i ≤ j.val, u i) = 0) ∧
  (∑ j, y j ^ 2) + (∑ i, u i ^ 2) = ∑ i, u i

def sphere (i : Fin l) (r u : RSpace l) (y : RSpace (5*l)) : Prop :=
  r i = 0 ∧ (∀ a, a ≠ i → u a = 0) ∧ (∀ j : Fin (5*l), dim i ≤ j.val → y j = 0) ∧
  (u i - 1/2)^2 + (∑ j, y j^2) = 1/4

lemma sums {i : Fin l} {u : RSpace l} (hu : ∀ a, a ≠ i → u a = 0) :
    (∑ a, u a) = u i ∧ (∑ a, u a^2) = u i^2 := by
  constructor
  · exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun a _ ha ↦ hu a ha
  · exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun a _ ha ↦ by simp [hu a ha]

lemma unique_tag {u : RSpace l} (h : ∀ i, u i * ((∑ a, u a) - u i) = 0)
    {i : Fin l} (hi : u i ≠ 0) : ∀ a, a ≠ i → u a = 0 := by
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp (h i)).resolve_left hi)
  have he : ∑ a ∈ Finset.univ.erase i, u a = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),hs,sub_self]
  have he' : ∑ a ∈ Finset.univ.erase i, u a ^ 2 = 0 := by
    calc
      _ = ∑ a ∈ Finset.univ.erase i, u a * (∑ b, u b) :=
        Finset.sum_congr rfl fun a _ ↦ by linarith [h a]
      _ = 0 := by rw [← Finset.sum_mul,he,zero_mul]
  intro a ha
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (u j))).mp he'
    a (Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩)
  exact sq_eq_zero_iff.mp hz

theorem equations_iff {r u : RSpace l} {y : RSpace (5*l)} (dummy : ∃ i, r i = 0) :
    equations r u y ↔ ∃ i, sphere i r u y := by
  constructor
  · rintro ⟨hr,h,hy,he⟩
    by_cases hn : ∃ i, u i ≠ 0
    · obtain ⟨i,hi⟩ := hn
      have hu := unique_tag h hi
      obtain ⟨hs,hs'⟩ := sums hu
      rw [hs,hs'] at he
      refine ⟨i,(mul_eq_zero.mp (hr i)).resolve_left hi,hu,?_,by linarith⟩
      intro j hj
      have eq : (∑ a : Fin l with dim a ≤ j.val, u a) = u i :=
        Finset.sum_eq_single_of_mem i (by simp [hj]) fun a _ ha ↦ hu a ha
      exact (mul_eq_zero.mp (hy j)).resolve_right (eq.symm ▸ hi)
    push Not at hn
    obtain ⟨i,hi⟩ := dummy
    simp only [hn,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero] at he
    refine ⟨i,hi,fun a _ ↦ hn a,fun j _ ↦ ?_,by rw [hn,he]; norm_num⟩
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg (y a))).mp he j (Finset.mem_univ _))
  rintro ⟨i,hr,hu,hy,he⟩
  obtain ⟨hs,hs'⟩ := sums hu
  refine ⟨fun a ↦ ?_,fun a ↦ ?_,fun j ↦ ?_,by rw [hs,hs']; linarith⟩
  · by_cases ha : a = i
    · simp [ha,hr]
    · simp [hu a ha]
  · by_cases ha : a = i
    · simp [ha,hs]
    · simp [hu a ha]
  by_cases hj : dim i ≤ j.val
  · simp [hy j hj]
  apply mul_eq_zero_of_right
  exact Finset.sum_eq_zero fun a ha ↦ hu a (fun e ↦ hj (e ▸ (Finset.mem_filter.mp ha).2))

lemma common_pole {i j : Fin l} (hne : i ≠ j) {r u : RSpace l} {y : RSpace (5*l)}
    (hi : sphere i r u y) (hj : sphere j r u y) : u = 0 ∧ y = 0 := by
  have hu := hj.2.1 i hne
  constructor
  · funext a
    by_cases ha : a = i
    · exact ha.symm ▸ hu
    exact hi.2.1 a ha
  have he : ∑ a, y a ^ 2 = 0 := by
    have h := hi.2.2.2
    rw [hu] at h
    linarith
  funext a
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ ↦ sq_nonneg (y b))).mp he a (Finset.mem_univ _))

end SemialgebraicTriangulation.Lower.Quadratic
