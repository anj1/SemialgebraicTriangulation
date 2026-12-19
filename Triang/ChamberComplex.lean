import Triang.Chambers

/-! The chains of weak sign conditions form a finite geometric complex. -/
noncomputable section
open Geometry Classical
namespace SemialgebraicTriangulation.AffineCover

variable {k : ℕ} {φ : ClosedFormula k} {s t : Finset (RSpace k)} {x : RSpace k}

lemma Face.linearIndependent (hs : Face φ s) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    LinearIndependent ℝ (fun i : s ↦ coord i.val) := by
  rw [linearIndependent_iff']
  intro u g hg
  exact no_relation h (v := Subtype.val) Subtype.val_injective hs hs
    (fun i _ _ ↦ i.property) (fun i _ _ ↦ i.property) hg

lemma Face.card_le (hs : Face φ s) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    s.card ≤ k + 1 := by
  simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_option,
    Fintype.card_fin] using (hs.linearIndependent h).fintype_card_le_finrank

lemma Face.indep (hs : Face φ s) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    AffineIndependent ℝ (fun i : s ↦ i.val) := by
  rw [affineIndependent_iff]
  intro u w hsum hw
  apply (linearIndependent_iff'.mp (hs.linearIndependent h)) u w
  funext i
  cases i with
  | none => simpa [Finset.sum_apply,coord] using hsum
  | some i => simpa [Finset.sum_apply,coord] using congrFun hw i

lemma extend_weights {u : Finset (RSpace k)} (hs : s ⊆ u) (w : RSpace k → ℝ)
    (hsum : ∑ b ∈ s, w b = 1) (hx : ∑ b ∈ s, w b • b = x) :
    ∑ b ∈ u, (if b ∈ s then w b else 0) • coord b = coord x := by
  simp only [ite_smul,zero_smul,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hs]
  funext i
  cases i with
  | none => simpa [Finset.sum_apply,coord] using hsum
  | some i => simpa [Finset.sum_apply,coord] using congrFun hx i

lemma Face.inter (hs : Face φ s) (ht : Face φ t) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    (hx : x ∈ convexHull ℝ (s : Set (RSpace k)))
    (hy : x ∈ convexHull ℝ (t : Set (RSpace k))) :
    x ∈ convexHull ℝ ((s : Set (RSpace k)) ∩ ↑t) := by
  obtain ⟨w,hw,hw',hwx⟩ := Finset.mem_convexHull'.mp hx
  obtain ⟨v,hv,hv',hvx⟩ := Finset.mem_convexHull'.mp hy
  let g := fun b ↦ (if b ∈ s then w b else 0) - (if b ∈ t then v b else 0)
  have hz : ∑ b ∈ s ∪ t, g b • coord b = 0 := by
    simp only [g,sub_smul,Finset.sum_sub_distrib,
      extend_weights Finset.subset_union_left w hw' hwx,
      extend_weights Finset.subset_union_right v hv' hvx,sub_self]
  have he : ∀ b ∈ s ∪ t, g b = 0 := by
    refine no_relation h (v := id) Function.injective_id hs ht ?_ ?_ hz
    · intro b hb hp
      change b ∈ s
      by_contra hn
      have ht' := (Finset.mem_union.mp hb).resolve_left hn
      simp [g,hn,ht'] at hp
      exact hp.not_ge (hv b ht')
    · intro b hb hn
      change b ∈ t
      by_contra hp
      have hs' := (Finset.mem_union.mp hb).resolve_right hp
      simp [g,hp,hs'] at hn
      exact hn.not_ge (hw b hs')
  have hzero (b) (hb : b ∈ s) (hne : b ∉ s ∩ t) : w b = 0 := by
    have ht' : b ∉ t := fun ht' ↦ hne (Finset.mem_inter.mpr ⟨hb,ht'⟩)
    simpa [g,hb,ht'] using he b (Finset.mem_union_left _ hb)
  rw [← Finset.coe_inter]
  refine Finset.mem_convexHull'.mpr ⟨w,fun b hb ↦ hw b (Finset.mem_inter.mp hb).1,
    (Finset.sum_subset Finset.inter_subset_left hzero).trans hw',?_⟩
  exact (Finset.sum_subset Finset.inter_subset_left
    (fun b hb hn ↦ by rw [hzero b hb hn,zero_smul])).trans hwx

def complex (φ : ClosedFormula k) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    SimplicialComplex ℝ (RSpace k) where
  faces := {s | Face φ s}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.nonempty,fun _ ht hn ↦ hs.mono ht hn⟩
  indep := fun hs ↦ Face.indep hs h
  inter_subset_convexHull := fun hs ht _ hx ↦ Face.inter hs ht h hx.1 hx.2

lemma complex_count (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    (complex φ h).faces.Finite ∧ (complex φ h).faces.ncard ≤ ((vertices φ).card+1)^(k+1) := by
  let A := (Finset.univ : Finset (Finset ↥(vertices φ))).filter (fun t ↦ t.card ≤ k+1)
  let e := Function.Embedding.subtype (fun x ↦ x ∈ vertices φ)
  let F := A.image (fun t ↦ t.map e)
  have hf : (complex φ h).faces ⊆ ↑F := by
    intro s hs
    change Face φ s at hs
    let t := s.subtype (fun x ↦ x ∈ vertices φ)
    have he : t.map e = s := Finset.subtype_map_of_mem (fun _ hx ↦ hs.subset hx)
    refine Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    rw [← Finset.card_map (f := e),he]
    exact hs.card_le h
  refine ⟨F.finite_toSet.subset hf,(Set.ncard_le_ncard hf F.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  apply Finset.card_image_le.trans
  simpa only [Fintype.card_coe] using SignConditions.family_bound A (k+1)
    (fun _ ht ↦ (Finset.mem_filter.mp ht).2)

end SemialgebraicTriangulation.AffineCover
