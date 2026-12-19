import Triang.FaceChains

/-! A subdivision can be chosen to give a retraction onto ordered chains
in any specified degree, while also meeting an arbitrary mesh bound. -/
noncomputable section
open Geometry Filter Topology Classical
namespace SemialgebraicTriangulation.Chains
variable {X : Type} [TopologicalSpace X] {n : ℕ} {ι : Type} {W : ι → Set X}

lemma small_act (ho : ∀ i, IsOpen (W i)) (hc : ∀ x, ∃ i, x ∈ W i) (z : Ch X (n+1)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ T : Ch (D (n+1)) (n+1), On (Mesh r) T →
      On (Small W) (act T z) := by
  have hf := (eventually_all_finset z.support (l := 𝓝[>] (0 : ℝ))
    (p := fun σ r ↦ ∀ τ : Simplex (D (n+1)) (n+1), Mesh r τ → Small W (σ.comp τ))).mpr
      fun σ _ ↦ small_mesh W ho hc σ
  filter_upwards [hf] with r hr
  intro T ht
  refine On.map (p := fun σ ↦ σ ∈ z.support) (fun _ hσ ↦ hσ) _ ?_
  intro σ hσ
  rw [act_pt]
  refine ht.map _ ?_
  intro τ hτ
  rw [push_pt]
  exact On.atom (hr σ hσ τ hτ)

lemma small_cycle (ho : ∀ i, IsOpen (W i)) (hc : ∀ x, ∃ i, x ∈ W i)
    {z : Ch X (n+1)} (hz : d z = 0) :
    ∃ (w : Ch X (n+1)) (q : Ch X (n+2)), On (Small W) w ∧ d w = 0 ∧ d q = z - w := by
  obtain ⟨r,hr,hs⟩ := (eventually_mem_nhdsWithin.and (small_act ho hc z)).exists
  obtain ⟨T,U,h,hm⟩ := subdivision (n+1) (show 0 < r from hr)
  exact ⟨_,_,hs T hm,h _ _ hz⟩

namespace Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {K : SimplicialComplex ℝ E}

lemma ordered_step {T : Ch (D n) n} {S : Ch (D (n+1)) (n+1)}
    (hs : d S = act T (d (fundamental (n+1))))
    (hi : ∀ σ : Simplex K.space n, n = 0 ∨ Ordered σ → project K n (act T (pt σ)) = pt σ)
    {σ : Simplex K.space (n+1)} (h : Ordered σ) (hm : On (Small star) (act S (pt σ))) :
    project K _ (act S (pt σ)) = pt σ := by
  apply h.unique_chain
  · obtain ⟨s,hf,ht⟩ := h
    have hh := flag_inside hf ht fun _ hx ↦ Finset.mem_image_of_mem _ hx
    have h' : On (Inside (patch K (s.image Subtype.val))) (act S (pt σ)) := by
      rw [act_pt]
      refine On.map (p := fun _ ↦ True) (fun _ _ ↦ trivial) _ ?_
      intro τ _
      rw [push_pt]
      exact On.atom (fun x ↦ hh (τ x))
    have hi' : On (Inside (patch K (s.image Subtype.val))) (project K _ (act S (pt σ))) := by
      refine On.map (p := fun τ ↦ τ ∈ (act S (pt σ)).support) (fun _ hτ ↦ hτ) _ ?_
      exact fun τ hτ ↦ patch_project ht (h' τ hτ) (hm τ hτ)
    exact fun τ hτ ↦ ordered_in_patch hf ht (ordered_project hm τ hτ) (hi' τ hτ)
  · rw [project_d hm, act_d hs, d_pt, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, hi]
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr (h.face i)

variable [T2Space E]

lemma retract_subdivision (hf : K.faces.Finite) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (T : Ch (D n) n) (U : Ch (D n) (n+1)), Compatible T U ∧ On (Mesh r) T ∧
      ∀ σ : Simplex K.space n, n = 0 ∨ Ordered σ → project K n (act T (pt σ)) = pt σ := by
  induction n generalizing r with
  | zero =>
    refine ⟨fundamental 0, 0, ?_, On.atom fun x ↦ isEmptyElim x, ?_⟩
    · intro X _ z _
      refine ⟨trivial, ?_⟩
      rw [expand z]
      simp only [map_sum, map_smul, act_pt, push_fund, map_zero, smul_zero,
        Finset.sum_const_zero, sub_self]
    · intro σ _
      rw [project, LinearMap.id_apply, act_pt, push_fund]
  | succ n ih =>
    have := (ordered_count hf (n+1)).1
    have hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : {σ : Simplex K.space (n+1) // Ordered σ},
        ∀ S : Ch (D (n+1)) (n+1), On (Mesh ε) S → On (Small star) (act S (pt σ.val)) :=
      eventually_all.mpr fun σ ↦ small_act (isOpen_star hf) (cover hf) _
    have hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
    obtain ⟨ε,he,he',hc⟩ := (eventually_mem_nhdsWithin.and (hlt.and hc)).exists
    change 0 < ε at he
    obtain ⟨T,U,h,hm,hi⟩ := ih (r := ε/4) (by positivity)
    obtain ⟨S,hs,hs'⟩ := refine_step (r := ε/4) (by positivity) h hm
    rw [show 4 * (ε/4) = ε by ring] at hs'
    obtain ⟨V,hv⟩ := compatible_step h hs
    refine ⟨S,V,hv,hs'.mono (fun _ hτ x y ↦ (hτ x y).mono he'.le),?_⟩
    intro σ hσ
    have ho := hσ.resolve_left (Nat.succ_ne_zero n)
    exact ordered_step hs hi ho (hc ⟨σ,ho⟩ S hs')

/-- An ordered cycle which bounds a singular chain also bounds an ordered chain. -/
theorem ordered_filling (hf : K.faces.Finite) {z : Ch K.space (n+1)}
    (hz : On Ordered z) {b : Ch K.space (n+2)} (hb : d b = z) :
    ∃ v : Ch K.space (n+2), On Ordered v ∧ d v = z := by
  obtain ⟨r,hr,hs⟩ := (eventually_mem_nhdsWithin.and
    (small_act (isOpen_star hf) (cover hf) b)).exists
  change 0 < r at hr
  obtain ⟨T,U,h,hm,hi⟩ := retract_subdivision hf (n+1) (r := r/4) (by positivity)
  obtain ⟨S,hS,hS'⟩ := refine_step (r := r/4) (by positivity) h hm
  rw [show 4 * (r/4) = r by ring] at hS'
  have hv := hs _ hS'
  refine ⟨_,ordered_project hv,?_⟩
  rw [project_d hv, act_d hS, hb, expand z]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hi _ (.inr (hz σ hσ))]

end Stars
end SemialgebraicTriangulation.Chains
