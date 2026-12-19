import Triang.AffineCover
import Triang.Intervals
import Mathlib.Analysis.Convex.Combination

/-! Select one point for each realized sign condition. A face is a chain
of these points ordered by inclusion of their weak sign conditions. -/
noncomputable section
open Classical MvPolynomial
namespace SemialgebraicTriangulation.AffineCover
open SignConditions
variable {k : ℕ} {φ : ClosedFormula k} {x y : RSpace k}

abbrev signs (φ : ClosedFormula k) := pattern (value φ)

lemma value_combo (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (i : Labels φ)
    (x y : RSpace k) {a b : ℝ} (hab : a+b=1) :
    value φ i (a • x + b • y) = a * value φ i x + b * value φ i y := by
  simp only [value, eval_combo (h _ i.1.property) x y hab]
  split <;> ring

lemma value_neg (i : Labels φ) (x : RSpace k) :
    value φ (i.1,!i.2) x = -value φ i x := by
  cases hi : i.2 <;> simp [value,hi]

lemma weak (he : signs φ x ⊆ signs φ y) (i : Labels φ) (hx : 0 ≤ value φ i x) :
    0 ≤ value φ i y := mem_pattern.mp (he (mem_pattern.mpr hx))

lemma weak_neg (he : signs φ x ⊆ signs φ y) (i : Labels φ) (hx : value φ i x ≤ 0) :
    value φ i y ≤ 0 := by
  have hv := weak he (i.1,!i.2) (by rw [value_neg]; exact neg_nonneg.mpr hx)
  rwa [value_neg,neg_nonneg] at hv

lemma realize_mono (hx : x ∈ φ.realization) (he : signs φ x ⊆ signs φ y) :
    y ∈ φ.realization := by
  obtain ⟨c,hc,h⟩ := hx
  refine ⟨c,hc,fun u hu ↦ ?_⟩
  have hp := ClosedFormula.atom_mem hc hu
  specialize h u hu
  cases u with
  | ge p => exact weak he (⟨p,hp⟩,true) h
  | le p => exact weak_neg he (⟨p,hp⟩,true) h

lemma convex_chamber (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (x : RSpace k) :
    Convex ℝ {y | signs φ x ⊆ signs φ y} := by
  intro y hy z hz a b ha hb hab i hi
  apply mem_pattern.mpr
  rw [value_combo h i y z hab]
  exact add_nonneg (mul_nonneg ha (mem_pattern.mp (hy hi)))
    (mul_nonneg hb (mem_pattern.mp (hz hi)))

def center (φ : ClosedFormula k) (s : Finset (Labels φ)) : RSpace k :=
  if h : ∃ x ∈ φ.realization, signs φ x = s then h.choose else 0

def vertices (φ : ClosedFormula k) := (family φ).image (center φ)

lemma center_spec {s : Finset (Labels φ)} (hs : s ∈ family φ) :
    center φ s ∈ φ.realization ∧ signs φ (center φ s) = s := by
  have h := mem_patterns.mp hs
  rw [center,dite_eq_left h]
  exact h.choose_spec

lemma vertex_spec (hx : x ∈ vertices φ) :
    x ∈ φ.realization ∧ center φ (signs φ x) = x := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(center_spec hs).1,congrArg _ (center_spec hs).2⟩

structure Face (φ : ClosedFormula k) (s : Finset (RSpace k)) : Prop where
  nonempty : s.Nonempty
  subset : s ⊆ vertices φ
  ordered : ∀ x ∈ s, ∀ y ∈ s, signs φ x ⊆ signs φ y ∨ signs φ y ⊆ signs φ x

variable {s t : Finset (RSpace k)}

lemma Face.mono (hs : Face φ s) (h : t ⊆ s) (hn : t.Nonempty) : Face φ t :=
  ⟨hn,h.trans hs.subset,fun _ hx _ hy ↦ hs.ordered _ (h hx) _ (h hy)⟩

lemma Face.least (hs : Face φ s) :
    ∃ a ∈ s, ∀ x ∈ s, signs φ a ⊆ signs φ x := by
  obtain ⟨a,ha,hle⟩ := s.exists_min_image (fun x ↦ (signs φ x).card) hs.nonempty
  refine ⟨a,ha,fun x hx ↦ ?_⟩
  rcases hs.ordered a ha x hx with h|h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hle x hx)).symm.subset

lemma Face.hull (hs : Face φ s) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    convexHull ℝ (s : Set (RSpace k)) ⊆ φ.realization := by
  obtain ⟨a,ha,hle⟩ := hs.least
  exact fun _ hx ↦ realize_mono (vertex_spec (hs.subset ha)).1
    (convexHull_min (fun y hy ↦ hle y hy) (convex_chamber h a) hx)

variable {β : Type} {u : Finset β} {v : β → RSpace k} {g : β → ℝ}

/-- The extra coordinate of a vertex is 1. A linear dependence in these
coordinates is an affine dependence, annihilated by every signed input. -/
lemma sum_value (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hz : ∑ b ∈ u, g b • coord (v b) = 0) (i : Labels φ) :
    ∑ b ∈ u, g b * value φ i (v b) = 0 := by
  have hz' (j) : ∑ b ∈ u, g b * coord (v b) j = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hz j
  have H : ∑ b ∈ u, g b * eval (v b) i.1.val = 0 := by
    simp_rw [eval_eq (h _ i.1.property),Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (g _) (i.1.val.coeff _)]
    rw [← Finset.mul_sum,hz',mul_zero]
  cases hi : i.2 <;> simp only [value,hi, Bool.false_eq_true, ↓reduceIte, mul_neg,
    Finset.sum_neg_distrib,H,neg_zero]

/-- For a relation between two chains of sign conditions, compare the
smallest pattern on the positive side with the smallest on the negative
side. A missing inequality would give a strict sign to the whole sum. -/
lemma min_subset (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hz : ∑ b ∈ u, g b • coord (v b) = 0) {a b : β}
    (ha : ∀ j ∈ u, 0 < g j → signs φ (v a) ⊆ signs φ (v j))
    (hb : ∀ j ∈ u, g j < 0 → signs φ (v b) ⊆ signs φ (v j))
    (hbu : b ∈ u) (hneg : g b < 0) : signs φ (v a) ⊆ signs φ (v b) := by
  intro i hi
  by_contra hn
  have hlt : value φ i (v b) < 0 := lt_of_not_ge (mt mem_pattern.mpr hn)
  have hp : 0 < ∑ j ∈ u, g j * value φ i (v j) := by
    refine Finset.sum_pos' ?_ ⟨b,hbu,mul_pos_of_neg_of_neg hneg hlt⟩
    intro j hj
    rcases lt_trichotomy (g j) 0 with hneg'|he|hpos
    · exact mul_nonneg_of_nonpos_of_nonpos hneg'.le (weak_neg (hb j hj hneg') i hlt.le)
    · simp [he]
    · exact mul_nonneg hpos.le (mem_pattern.mp (ha j hj hpos hi))
  exact hp.ne' (sum_value h hz i)

lemma min_side (φ : ClosedFormula k) (u : Finset β) (v : β → RSpace k) (g : β → ℝ)
    (ordered : ∀ a ∈ u, 0 < g a → ∀ b ∈ u, 0 < g b →
      signs φ (v a) ⊆ signs φ (v b) ∨ signs φ (v b) ⊆ signs φ (v a))
    (hp : ∃ a ∈ u, 0 < g a) :
    ∃ a ∈ u, 0 < g a ∧ ∀ j ∈ u, 0 < g j → signs φ (v a) ⊆ signs φ (v j) := by
  obtain ⟨a,ha,hle⟩ := (u.filter (fun i ↦ 0 < g i)).exists_min_image
    (fun i ↦ (signs φ (v i)).card) (by simpa [Finset.filter_nonempty_iff])
  obtain ⟨hau,hga⟩ := Finset.mem_filter.mp ha
  refine ⟨a,hau,hga,fun j hj hpj ↦ ?_⟩
  rcases ordered a hau hga j hj hpj with he|he
  · exact he
  · exact (Finset.eq_of_subset_of_card_le he (hle j (Finset.mem_filter.mpr ⟨hj,hpj⟩))).symm.subset

lemma no_relation (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hi : Function.Injective v) (hs : Face φ s) (ht : Face φ t)
    (hp : ∀ a ∈ u, 0 < g a → v a ∈ s) (hn : ∀ a ∈ u, g a < 0 → v a ∈ t)
    (hz : ∑ b ∈ u, g b • coord (v b) = 0) : ∀ i ∈ u, g i = 0 := by
  have hsum : ∑ j ∈ u, g j = 0 := by simpa [Finset.sum_apply,coord] using congrFun hz none
  by_cases hpos : ∃ a ∈ u, 0 < g a
  swap
  · push Not at hpos
    exact (Finset.sum_eq_zero_iff_of_nonpos hpos).mp hsum
  have hneg : ∃ b ∈ u, g b < 0 := by
    by_contra! hh
    obtain ⟨a,ha,hga⟩ := hpos
    exact hga.ne' ((Finset.sum_eq_zero_iff_of_nonneg hh).mp hsum a ha)
  obtain ⟨a,ha,hga,hpa⟩ := min_side φ u v g
    (fun i hi gi j hj gj ↦ hs.ordered _ (hp i hi gi) _ (hp j hj gj)) hpos
  obtain ⟨b,hb,hgb,hnb⟩ := min_side φ u v (-g)
    (fun i hi gi j hj gj ↦ ht.ordered _ (hn i hi (neg_pos.mp gi)) _ (hn j hj (neg_pos.mp gj)))
    (by simpa using hneg)
  have hgn : ∑ j ∈ u, (-g) j • coord (v j) = 0 := by
    simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,hz,neg_zero]
  have he := Finset.Subset.antisymm
    (min_subset h hz hpa (fun j hj gj ↦ hnb j hj (neg_pos.mpr gj)) hb (neg_pos.mp hgb))
    (min_subset h hgn hnb (fun j hj gj ↦ hpa j hj (neg_neg_iff_pos.mp gj)) ha (neg_neg_iff_pos.mpr hga))
  have hav := (vertex_spec (hs.subset (hp _ ha hga))).2
  have hbv := (vertex_spec (ht.subset (hn _ hb (neg_pos.mp hgb)))).2
  have e : a = b := hi (hav.symm.trans ((congrArg _ he).trans hbv))
  subst b
  exact (hga.not_ge (neg_pos.mp hgb).le).elim

end SemialgebraicTriangulation.AffineCover
