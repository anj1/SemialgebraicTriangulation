import Triang.Intervals

/-! Triangulate a bounded closed subset of the line in place, using one
edge per nontrivial component and one vertex per isolated point. -/
noncomputable section
open Set Geometry Classical
namespace SemialgebraicTriangulation.Intervals

variable {φ : ClosedFormula 1}

def edge (φ : ClosedFormula 1) (a : ℝ) : Finset (RSpace 1) := {vec a, vec (right φ a)}

lemma edge_hull (hb : Bornology.IsBounded φ.realization) {a : ℝ} (ha : a ∈ lefts φ)
    {x : RSpace 1} :
    x ∈ convexHull ℝ (edge φ a : Set (RSpace 1)) ↔ x 0 ∈ Icc a (right φ a) := by
  rw [edge, Finset.coe_insert, Finset.coe_singleton, convexHull_pair, ← segment_eq_Icc (ordered hb ha)]
  constructor
  · rintro ⟨u,v,hu,hv,h,e⟩
    exact ⟨u,v,hu,hv,h,congrFun e 0⟩
  · rintro ⟨u,v,hu,hv,h,e⟩
    exact ⟨u,v,hu,hv,h,funext fun i ↦ by rw [Subsingleton.elim i 0]; exact e⟩

lemma pair_independent (u v : RSpace 1) :
    AffineIndependent ℝ (fun x : ({u,v} : Set (RSpace 1)) ↦ x.val) := by
  rw [affineIndependent_set_iff_linearIndependent_vsub ℝ (Set.mem_insert _ _)]
  have hs : ((fun x ↦ x -ᵥ u) '' (({u,v} : Set (RSpace 1)) \ {u})).Subsingleton := by
    apply Set.Subsingleton.image
    intro x hx y hy
    simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff] at hx hy
    exact (hx.1.resolve_left hx.2).trans (hy.1.resolve_left hy.2).symm
  have := hs.coe_sort
  rw [linearIndependent_subsingleton_index_iff]
  rintro ⟨_,x,hx,rfl⟩
  exact vsub_ne_zero.mpr hx.2

def simplices (φ : ClosedFormula 1) : Finset (Finset (RSpace 1)) :=
  (lefts φ).biUnion fun a ↦ (edge φ a).powerset.erase ∅

lemma mem_simplices {s : Finset (RSpace 1)} :
    s ∈ simplices φ ↔ s.Nonempty ∧ ∃ a ∈ lefts φ, s ⊆ edge φ a := by
  simp [simplices, Finset.nonempty_iff_ne_empty]
  grind

lemma singleton_of_proper {s : Finset (RSpace 1)} {a : ℝ} (hs : s.Nonempty)
    (he : s ⊆ edge φ a) (hn : s ≠ edge φ a) : ∃ x, s = {x} := by
  have h := (Finset.card_lt_card (show s ⊂ edge φ a from ⟨he,fun h ↦ hn (he.antisymm h)⟩))
  have h2 : (edge φ a).card ≤ 2 := Finset.card_le_two
  exact Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hs; omega)

def complex (φ : ClosedFormula 1) (hb : Bornology.IsBounded φ.realization) :
    SimplicialComplex ℝ (RSpace 1) where
  faces := ↑(simplices φ)
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨hn,a,ha,he⟩ := mem_simplices.mp hs
    exact ⟨hn,fun t ht ht' ↦ mem_simplices.mpr ⟨ht',a,ha,ht.trans he⟩⟩
  indep := by
    intro s hs
    obtain ⟨_,a,_,he⟩ := mem_simplices.mp hs
    apply (pair_independent (vec a) (vec (right φ a))).mono
    simpa [edge] using (show (s : Set (RSpace 1)) ⊆ ↑(edge φ a) from he)
  inter_subset_convexHull := by
    rintro s t hs ht x ⟨hx,hy⟩
    obtain ⟨hn,a,ha,he⟩ := mem_simplices.mp hs
    obtain ⟨hm,b,hb',hf⟩ := mem_simplices.mp ht
    obtain rfl := disjoint hb ha hb' ((edge_hull hb ha).mp (convexHull_mono he hx))
      ((edge_hull hb hb').mp (convexHull_mono hf hy))
    by_cases h : s = edge φ a
    · subst s; exact convexHull_mono (Set.subset_inter hf (Set.Subset.refl _)) hy
    by_cases h' : t = edge φ a
    · subst t; exact convexHull_mono (Set.subset_inter (Set.Subset.refl _) he) hx
    obtain ⟨p,rfl⟩ := singleton_of_proper hn he h
    obtain ⟨q,rfl⟩ := singleton_of_proper hm hf h'
    simp only [Finset.coe_singleton,convexHull_singleton] at hx hy
    rw [Finset.coe_singleton, Finset.coe_singleton]
    exact subset_convexHull ℝ _ ⟨hx,hy⟩

lemma complex_space (hb : Bornology.IsBounded φ.realization) :
    (complex φ hb).space = φ.realization := by
  ext x
  have he : x 0 ∈ locus φ ↔ x ∈ φ.realization := by simp [locus]
  rw [SimplicialComplex.mem_space_iff, ← he, mem_iff hb]
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨_,a,ha,he'⟩ := mem_simplices.mp hs
    exact ⟨a,ha,(edge_hull hb ha).mp (convexHull_mono he' hx)⟩
  · rintro ⟨a,ha,hx⟩
    exact ⟨edge φ a, mem_simplices.mpr ⟨by simp [edge],a,ha,Finset.Subset.refl _⟩,
      (edge_hull hb ha).mpr hx⟩

lemma complex_finite (hb : Bornology.IsBounded φ.realization) : (complex φ hb).faces.Finite :=
  (simplices φ).finite_toSet

lemma complex_card (hb : Bornology.IsBounded φ.realization) :
    (complex φ hb).faces.ncard ≤ 3 * φ.complexity := by
  change (simplices φ : Set (Finset (RSpace 1))).ncard ≤ _
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _a ∈ lefts φ, 3 := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]
      have ha : (edge φ a).card ≤ 2 := Finset.card_le_two
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      omega
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 3 (lefts_card φ)

end SemialgebraicTriangulation.Intervals
