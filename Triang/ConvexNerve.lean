import Triang.Statements
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Finite closed convex covers with the same nonempty intersections have
homotopy equivalent unions. We build the maps directly using distance weights,
so no simplices of a possibly large nerve need to be counted.

See also Bauer, Kerber, Roll and Rolle, *A unified view on the functorial
nerve theorem and its variations*, §3, for the general nerve theorem. -/
noncomputable section
open Classical Set ContinuousMap
namespace SemialgebraicTriangulation.ConvexNerve
variable {k l M : ℕ} {A : Fin M → Set (RSpace k)} {B : Fin M → Set (RSpace l)}

lemma weight {S : Set (RSpace l)} (hs : IsClosed S) :
    ∃ w : RSpace l → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧ ∀ x, 0 < w x ↔ x ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · exact ⟨fun _ ↦ 1, continuous_const, fun _ ↦ zero_le_one,by simp⟩
  · exact ⟨fun x ↦ Metric.infDist x S, Metric.continuous_infDist_pt _,
      fun _ ↦ Metric.infDist_nonneg, fun _ ↦ (hs.notMem_iff_infDist_pos hn).symm⟩

/-- Each input point is sent into all the target pieces whose labels are
active at that point. The map extends continuously to the whole ambient space. -/
theorem selection (ha : ∀ i, Convex ℝ (A i)) (hb : ∀ i, IsClosed (B i))
    (hn : ∀ J : Finset (Fin M), (⋂ i ∈ J, B i).Nonempty → (⋂ i ∈ J, A i).Nonempty) :
    ∃ f : RSpace l → RSpace k, Continuous f ∧ ∀ i, MapsTo f (B i) (A i) := by
  let T := {J : Finset (Fin M) // (⋂ i ∈ J, B i).Nonempty}
  let S (J : T) := ⋃ i ∈ {i | i ∉ J.val}, B i
  have hs (J : T) : IsClosed (S J) := (Set.toFinite _).isClosed_biUnion fun i _ ↦ hb i
  choose w hw hw₀ hw' using fun J ↦ weight (hs J)
  choose z hz using fun J : T ↦ hn J.val J.property
  let d (x : RSpace l) := ∑ J : T, w J x
  have hd (x : RSpace l) : 0 < d x := by
    let I := Finset.univ.filter fun i ↦ x ∈ B i
    have hI : (⋂ i ∈ I, B i).Nonempty :=
      ⟨x,mem_iInter₂.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2⟩
    refine Finset.sum_pos' (fun J _ ↦ hw₀ J x) ⟨⟨I,hI⟩,Finset.mem_univ _,(hw' _ _).mpr ?_⟩
    intro hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
  let u (x : RSpace l) (J : T) := w J x / d x
  refine ⟨fun x ↦ ∑ J : T, u x J • z J, ?_, ?_⟩
  · have hc : Continuous d := continuous_finsetSum _ fun J _ ↦ hw J
    exact continuous_finsetSum _ fun J _ ↦
      ((hw J).div hc fun x ↦ (hd x).ne').smul continuous_const
  · intro i x hx
    have h1 : ∑ᶠ J : T, u x J = 1 := by
      rw [finsum_eq_sum_of_fintype]
      unfold u
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (hd x).ne'
    change (∑ J : T, u x J • z J) ∈ A i
    rw [← finsum_eq_sum_of_fintype]
    apply (ha i).finsum_mem (fun J ↦ div_nonneg (hw₀ J x) (hd x).le) h1
    intro J hJ
    apply mem_iInter₂.mp (hz J) i
    by_contra h
    have hx' : x ∈ S J := mem_iUnion₂.mpr ⟨i,h,hx⟩
    have he : w J x = 0 := le_antisymm (not_lt.mp fun hp ↦ (hw' _ _).mp hp hx') (hw₀ _ _)
    exact hJ (by simp [he])

lemma homotopic_id (ha : ∀ i, Convex ℝ (A i))
    (f : C(↥(⋃ i, A i), ↥(⋃ i, A i)))
    (hf : ∀ x i, x.val ∈ A i → (f x).val ∈ A i) :
    f.Homotopic (ContinuousMap.id _) := by
  let F (p : unitInterval × ↥(⋃ i, A i)) :=
    (1-p.1.val) • (f p.2).val + p.1.val • p.2.val
  have hF (p) : F p ∈ ⋃ i, A i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp p.2.property
    exact mem_iUnion.mpr ⟨i,ha i (hf _ _ hi) hi (sub_nonneg.mpr p.1.property.2)
      p.1.property.1 (sub_add_cancel _ _)⟩
  have hc : Continuous F := by unfold F; fun_prop
  refine ⟨⟨⟨fun p ↦ ⟨F p,hF p⟩, hc.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change F (0,x) = _
    simp [F]
  · intro x
    apply Subtype.ext
    change F (1,x) = _
    simp [F]

/-- A direct comparison between the unions, with no bound on overlap. -/
theorem equivalence (ha : ∀ i, Convex ℝ (A i)) (ha' : ∀ i, IsClosed (A i))
    (hb : ∀ i, Convex ℝ (B i)) (hb' : ∀ i, IsClosed (B i))
    (hn : ∀ J : Finset (Fin M), (⋂ i ∈ J, A i).Nonempty ↔ (⋂ i ∈ J, B i).Nonempty) :
    Nonempty (HomotopyEquiv ↥(⋃ i, A i) ↥(⋃ i, B i)) := by
  obtain ⟨f,hf,hf'⟩ := selection hb ha' fun J ↦ (hn J).mp
  obtain ⟨g,hg,hg'⟩ := selection ha hb' fun J ↦ (hn J).mpr
  have hF : MapsTo f (⋃ i, A i) (⋃ i, B i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hf' i hi⟩
  have hG : MapsTo g (⋃ i, B i) (⋃ i, A i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hg' i hi⟩
  let F : C(↥(⋃ i, A i),↥(⋃ i, B i)) :=
    ⟨fun x ↦ ⟨_,hF x.property⟩,(hf.comp continuous_subtype_val).subtype_mk _⟩
  let G : C(↥(⋃ i, B i),↥(⋃ i, A i)) :=
    ⟨fun x ↦ ⟨_,hG x.property⟩,(hg.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨⟨F,G,homotopic_id ha _ (fun _ i h ↦ hg' i (hf' i h)),
    homotopic_id hb _ (fun _ i h ↦ hf' i (hg' i h))⟩⟩

end SemialgebraicTriangulation.ConvexNerve
