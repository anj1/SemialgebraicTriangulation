import Triang.Reduction

/-! Ordered simplices and the uniqueness of a top chain in a single face
with prescribed boundary. This is the rigidity needed for subdivision. -/
noncomputable section
open Geometry Geometry.SimplicialComplex Classical
namespace SemialgebraicTriangulation.Chains.Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E} {m n : ℕ} {s : Finset K.space} {t : Finset E}
  {v : K.space} {σ : Simplex K.space n}

/-- The underlying closed simplex in the space of the complex. -/
def patch (K : SimplicialComplex ℝ E) (t : Finset E) : Set K.space :=
  Subtype.val ⁻¹' convexHull ℝ (t : Set E)

omit [TopologicalSpace E] in
lemma patch_path (ht : t ∈ K.faces) (hv : v.val ∈ t) {x : K.space} (hx : x ∈ patch K t)
    (a : unitInterval) :
    (fan v).path a x ∈ patch K t ∧ ((fan v).path a x).val = line v a x := by
  have hy := line_hull hv (x := x) hx a
  simp only [fan, dite_eq_left (convexHull_subset_space ht hy)]
  exact ⟨hy, trivial⟩

lemma patch_cone (ht : t ∈ K.faces) (hv : v.val ∈ t) (hg : (fan v).Good σ)
    (hσ : Inside (patch K t) σ) : Inside (patch K t) ((fan v).cone σ) :=
  (fan v).cone_range (p := (· ∈ patch K t)) hg (subset_convexHull ℝ (t : Set E) hv)
    fun a x ↦ (patch_path ht hv (hσ x) a).1

lemma flag_inside (h : (fans K).Flag σ s) (ht : t ∈ K.faces)
    (hs : ∀ x ∈ s, x.val ∈ t) : Inside (patch K t) σ := by
  let : DecidableEq K.space := fun _ _ ↦ Classical.propDecidable _
  induction h with
  | empty => exact fun x ↦ isEmptyElim x
  | cons v h hg hv ih =>
    exact patch_cone ht (hs v (Finset.mem_insert_self ..)) hg
      (ih fun _ hx ↦ hs _ (Finset.mem_insert_of_mem hx))

lemma flag_vertices (h : (fans K).Flag σ s) {p : Set K.space} (hi : Inside p σ) :
    ∀ x ∈ s, x ∈ p := by
  let : DecidableEq K.space := fun _ _ ↦ Classical.propDecidable _
  induction h with
  | empty => simp
  | @cons n τ u v h hg hv ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simpa [Fans.apex] using hi (.single 0)
    · have hu : Inside p τ := by
        rw [← Fan.cone_base _ hg]
        exact fun y ↦ hi (δ 0 y)
      exact ih hu _ hx

lemma ordered_in_patch (h : (fans K).Flag σ s) (ht : s.image Subtype.val ∈ K.faces)
    {τ : Simplex K.space n} (ho : Ordered τ)
    (hi : Inside (patch K (s.image Subtype.val)) τ) : τ = σ := by
  obtain ⟨u,hu,hu'⟩ := ho
  have hsub : u ⊆ s := by
    intro x hx
    have hv : x.val ∈ K.vertices := K.down_closed hu'
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hx)) (Finset.singleton_nonempty _)
    have hm := (vertex_mem_convexHull_iff hv ht).mp (flag_vertices hu hi _ hx)
    simpa using hm
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [h.card, hu.card])
  subst u
  exact hu.unique h

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma patch_good (ht : t ∈ K.faces) (hv : v.val ∈ t) (hσ : Inside (patch K t) σ) :
    (fan v).Good σ := by
  unfold Fan.Good
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have he : (fun p : unitInterval × D n ↦ ((fan v).path p.1 (σ p.2)).val) =
      (fun p ↦ line v p.1 (σ p.2)) := funext fun p ↦ (patch_path ht hv (hσ _) _).2
  rw [show Subtype.val ∘ _ = _ from he]
  unfold line
  fun_prop

lemma patch_normCone (ht : t ∈ K.faces) (hv : v.val ∈ t) (hσ : Inside (patch K t) σ) :
    On (Inside (patch K t)) ((fans K).normCone v _ (pt σ)) := by
  have hc := On.atom (patch_cone ht hv (patch_good ht hv hσ) hσ)
  cases n with
  | zero => rw [Fans.normCone, Fan.lift_pt]; exact hc
  | succ n =>
    rw [Fans.normCone_pt]
    split
    · exact On.zero
    · exact hc

lemma patch_project (ht : t ∈ K.faces) (hσ : Inside (patch K t) σ) (hs : Small star σ) :
    On (Inside (patch K t)) (project K n (pt σ)) := by
  induction n with
  | zero => rw [project]; exact On.atom hσ
  | succ n ih =>
    have hp := pick_mem hs (.single 0) _ ht (hσ (.single 0))
    rw [project_pt]
    have hd : On (Inside (patch K t)) (project K n (d (pt σ))) := by
      refine On.map (p := fun τ ↦ ∃ i, τ = σ.comp (δ i)) (on_d σ fun i ↦ ⟨_,rfl⟩) _ ?_
      rintro _ ⟨i,rfl⟩
      exact ih (fun x ↦ hσ (δ i x)) (hs.face i)
    exact hd.map _ fun _ ↦ patch_normCone ht hp

/-- On a single ordered simplex coning its boundary from its first vertex
recovers the simplex, since coning the simplex itself is zero. -/
lemma Ordered.recover {σ : Simplex K.space (n+1)} (ho : Ordered σ) :
    (fans K).normCone (σ (.single 0)) _ (d (pt σ)) = pt σ := by
  let : DecidableEq K.space := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨s,hs,ht⟩ := ho
  have htop : ∀ x ∈ s, ¬ WellOrderingRel (σ (.single 0)) x := by
    cases hs with
    | cons v h hg hv =>
      rw [Fan.cone_head, Fans.apex]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact irrefl_of _ _
      · exact asymm_of _ (hv _ hx)
  have hi := flag_inside hs ht fun _ hx ↦ Finset.mem_image_of_mem _ hx
  have hg := patch_good ht (v := σ (.single 0)) (Finset.mem_image_of_mem _ hs.head) hi
  have he := hs.d_normCone htop hg
  rw [hs.normCone_zero htop hs.head, map_zero, eq_comm, sub_eq_zero] at he
  exact he.symm

lemma Ordered.unique_chain {σ : Simplex K.space (n+1)} (ho : Ordered σ)
    {z : Ch K.space (n+1)} (hz : On (· = σ) z) (hd : d z = d (pt σ)) : z = pt σ := by
  have hr : (fans K).normCone (σ (.single 0)) _ (d z) = z := by
    rw [expand z]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [hz τ hτ, ho.recover]
  rw [hd, ho.recover] at hr
  exact hr.symm

end SemialgebraicTriangulation.Chains.Stars
