import Triang.ChamberComplex

/-! Every point of a bounded affine realization lies in the hull of a
chain of sign conditions. Extend a ray until it gains a weak inequality,
and recurse in the resulting smaller chamber. -/
noncomputable section
open Set Filter Topology Geometry Classical
namespace SemialgebraicTriangulation.AffineCover
open SignConditions

variable {k : ℕ} {φ : ClosedFormula k} {a x : RSpace k}

def ray (a x : RSpace k) (t : ℝ) : RSpace k := (1-t) • a + t • x

lemma ray_value (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (i : Labels φ)
    (a x : RSpace k) (t : ℝ) :
    value φ i (ray a x t) = (1-t)*value φ i a + t*value φ i x :=
  value_combo h i a x (sub_add_cancel _ _)

lemma ray_bounded (hb : Bornology.IsBounded φ.realization) (hx : x ∈ φ.realization)
    (hne : x ≠ a) : BddAbove {t | signs φ x ⊆ signs φ (ray a x t)} := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ a j := Function.ne_iff.mp hne
  let f := fun z : RSpace k ↦ (z j - a j)/(x j - a j)
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩
  have hf : Continuous f := ((continuous_apply j).sub continuous_const).div_const _
  apply (hc.image hf).bddAbove.mono
  intro t ht
  refine ⟨ray a x t,realize_mono hx ht,?_⟩
  simp only [f,ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [div_eq_iff (sub_ne_zero.mpr hj)]
  ring

lemma ray_interior (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) (ha : signs φ a = signs φ x)
    {m : ℝ} (hm : signs φ (ray a x m) ⊆ signs φ x) :
    {t | signs φ x ⊆ signs φ (ray a x t)} ∈ 𝓝 m := by
  change ∀ᶠ t in 𝓝 m, ∀ i ∈ signs φ x, i ∈ signs φ (ray a x t)
  refine (eventually_all_finset _).mpr fun i hi ↦ ?_
  simp only [mem_pattern,ray_value h]
  rcases (mem_pattern.mp hi).eq_or_lt with he|hp
  · have haz := le_antisymm (weak_neg ha.symm.subset i he.ge)
      (weak ha.symm.subset i he.le)
    simp [haz,← he]
  · have hv : 0 < value φ i (ray a x m) :=
      lt_of_not_ge fun hn ↦ hp.not_ge (weak_neg hm i hn)
    rw [ray_value h] at hv
    have hc : Continuous (fun t : ℝ ↦ (1-t)*value φ i a + t*value φ i x) := by fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt hv).mono fun _ ht ↦ ht.le

lemma extend_ray (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hb : Bornology.IsBounded φ.realization) (hx : x ∈ φ.realization)
    (ha : signs φ a = signs φ x) (hne : x ≠ a) :
    ∃ y, signs φ x ⊂ signs φ y ∧ x ∈ segment ℝ a y := by
  let R := {t | signs φ x ⊆ signs φ (ray a x t)}
  have hr : 1 ∈ R := by simp [R,ray]
  have hc : IsClosed R := by
    have he : R = ⋂ i ∈ signs φ x, {t : ℝ | 0 ≤ (1-t)*value φ i a + t*value φ i x} := by
      ext t
      simp only [R,mem_ofPred_eq,mem_iInter,Finset.subset_iff,mem_pattern,ray_value h]
    rw [he]
    exact isClosed_biInter fun _ _ ↦ isClosed_le continuous_const (by fun_prop)
  have hB := ray_bounded hb hx hne
  let m := sSup R
  have hm : m ∈ R := hc.csSup_mem ⟨_,hr⟩ hB
  have hm1 : 1 ≤ m := le_csSup hB hr
  refine ⟨ray a x m,⟨hm,?_⟩,?_⟩
  · intro he
    obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ray_interior h ha he)
    obtain ⟨t,hmt,htu⟩ := exists_between hu
    exact hmt.not_ge (le_csSup hB (hlu ⟨hl.trans hmt,htu⟩))
  · have hp : 0 < m := zero_lt_one.trans_le hm1
    refine ⟨1 - 1/m,1/m,sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa)),
      by positivity,sub_add_cancel _ _,?_⟩
    funext i
    simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

lemma covered {x : RSpace k} (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hb : Bornology.IsBounded φ.realization) (hx : x ∈ φ.realization) :
    ∃ s, Face φ s ∧ x ∈ convexHull ℝ (s : Set (RSpace k)) ∧
      ∀ v ∈ s, signs φ x ⊆ signs φ v := by
  let a := center φ (signs φ x)
  have hf : signs φ x ∈ family φ := mem_patterns.mpr ⟨x,hx,rfl⟩
  have ha : signs φ a = signs φ x := (center_spec hf).2
  have hv : a ∈ vertices φ := Finset.mem_image_of_mem _ hf
  by_cases he : x = a
  · have he' : x ∈ vertices φ := he.symm ▸ hv
    exact ⟨{x},⟨by simp,by simpa,by simp⟩,by simp,by simp⟩
  obtain ⟨y,hy,hseg⟩ := extend_ray h hb hx ha he
  obtain ⟨s,hs,hy',hle⟩ := covered h hb (realize_mono hx hy.1)
  have ham (v) (hv : v ∈ s) : signs φ x ⊆ signs φ v := hy.1.trans (hle v hv)
  refine ⟨insert a s,⟨by simp, Finset.insert_subset hv hs.subset,?_⟩,?_,?_⟩
  · intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inl (ha.symm ▸ ham _ hv)
    · exact Or.inr (ha.symm ▸ ham _ hu)
    · exact hs.ordered _ hu _ hv
  · exact (convex_convexHull _ _).segment_subset
      (subset_convexHull _ _ (Finset.mem_insert_self _ _))
      (convexHull_mono (show (s : Set (RSpace k)) ⊆ ↑(insert a s : Finset _) from
        Finset.subset_insert _ _) hy') hseg
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact ha.symm.subset
    · exact ham v hv
termination_by Fintype.card (Labels φ) - (signs φ x).card
decreasing_by
  have hlt := Finset.card_lt_card hy
  have := Finset.card_le_univ (signs φ y)
  omega

lemma complex_space (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hb : Bornology.IsBounded φ.realization) : (complex φ h).space = φ.realization := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s,hs,hx⟩
    exact Face.hull hs h hx
  · intro hx
    obtain ⟨s,hs,hx',_⟩ := covered h hb hx
    exact ⟨s,hs,hx'⟩

end SemialgebraicTriangulation.AffineCover
