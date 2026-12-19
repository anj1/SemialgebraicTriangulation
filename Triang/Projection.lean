import Triang.Stars

/-! Project small chains onto ordered faces by recursively coning their
boundaries. The carrier argument proves that the projection preserves the
class of every small cycle. -/
noncomputable section
open Geometry Geometry.SimplicialComplex Classical
namespace SemialgebraicTriangulation.Chains.Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E} {m n : ℕ}

local infix:50 " ≺ " => WellOrderingRel

def project (K : SimplicialComplex ℝ E) :
    (n : ℕ) → Ch K.space n →ₗ[ℤ] Ch K.space n
  | 0 => LinearMap.id
  | n+1 => extend fun σ ↦ (fans K).normCone (pick σ) n (project K n (d (pt σ)))

lemma project_pt (σ : Simplex K.space (n+1)) :
    project K _ (pt σ) = (fans K).normCone (pick σ) n (project K n (d (pt σ))) := by
  rw [project, ext_pt]

/-- A flag in the carrier of a simplex, using only vertices less than or
equal to all the common star labels. -/
def Carried (σ : Simplex K.space n) (τ : Simplex K.space m) : Prop :=
  Inside (region σ) τ ∧ ∃ s, (fans K).Flag τ s ∧
    (∀ v, Inside (star v) σ → ∀ x ∈ s, ¬ v ≺ x) ∧
    (s = ∅ ∨ ∃ t, HoldsFace σ t ∧ ∀ x ∈ s, x.val ∈ t)

lemma carried_face {σ : Simplex K.space (n+1)} {i : Fin (n+1)} {τ : Simplex K.space m}
    (h : Carried (σ.comp (δ i)) τ) : Carried σ τ := by
  obtain ⟨hr,s,hf,hv,hs⟩ := h
  refine ⟨fun x ↦ region_mono (hr x),s,hf,fun v h ↦ hv v (fun x ↦ h (δ i x)), ?_⟩
  rcases hs with hs | ⟨t,ht,he⟩
  · exact Or.inl hs
  · exact Or.inr ⟨t,holds_mono ht,he⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma carried_cone {σ : Simplex K.space (n+1)} (h : Small star σ)
    {τ : Simplex K.space n} (ht : Carried σ τ) :
    On (Carried σ) ((fans K).normCone (pick σ) _ (pt τ)) := by
  let : DecidableEq K.space := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨hr,s,hf,hv,hs⟩ := ht
  have hp := pick_mem h
  by_cases hmem : pick σ ∈ s
  · rw [hf.normCone_zero (hv _ hp) hmem]; exact On.zero
  rw [hf.normCone_eq hmem, Fan.lift_pt]
  refine On.atom ⟨cone_inside hp hr, insert (pick σ) s,
    .cons (pick σ) hf (good hp hr) ?_, ?_, Or.inr ?_⟩
  · intro x hx
    exact (trichotomous_of WellOrderingRel x (pick σ)).resolve_right
      (not_or.mpr ⟨fun he ↦ hmem (he ▸ hx), hv _ hp x hx⟩)
  · intro v hvs x hx
    rcases Finset.mem_insert.mp hx with rfl|hm
    · exact pick_first hvs
    · exact hv _ hvs _ hm
  · obtain ⟨t,ht,he⟩ : ∃ t, HoldsFace σ t ∧ ∀ x ∈ s, x.val ∈ t := by
      rcases hs with rfl | he
      · obtain ⟨t,ht,_⟩ := region_self σ (.single 0)
        exact ⟨t,ht,by simp⟩
      · exact he
    refine ⟨t,ht,fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hm
    · exact ht.2 _ hp
    · exact he x hm

lemma project_carried (σ : Simplex K.space n) (h : Small star σ) :
    On (Carried σ) (project K _ (pt σ)) := by
  induction n with
  | zero =>
    rw [project, LinearMap.id_apply]
    exact On.atom ⟨region_self σ,∅,.empty _,by simp,Or.inl rfl⟩
  | succ n ih =>
    rw [project_pt]
    have hd : On (Carried σ) (project K n (d (pt σ))) := by
      refine On.map (p := fun τ ↦ ∃ i, τ = σ.comp (δ i)) (on_d σ fun i ↦ ⟨_,rfl⟩) _ ?_
      rintro _ ⟨i,rfl⟩
      exact (ih _ (h.face i)).mono fun _ ↦ carried_face
    exact hd.map _ fun _ ↦ carried_cone h

lemma project_d {z : Ch K.space (n+1)} (h : On (Small star) z) :
    d (project K _ z) = project K _ (d z) := by
  induction n with
  | _ =>
    suffices e : ∀ σ : Simplex K.space (_+1), Small star σ →
        d (project K _ (pt σ)) = project K _ (d (pt σ)) by
      rw [expand z]; simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [e σ (h _ hσ)]
    intro σ hσ
    rw [project_pt]
    apply Fans.normCone_fill
    · first
      | trivial
      | (rename_i n ih
         change d (project K _ (d (pt σ))) = 0
         rw [ih (on_d σ hσ.face), dd, map_zero])
    · refine On.map (p := fun τ ↦ ∃ i, τ = σ.comp (δ i)) (on_d σ fun i ↦ ⟨_,rfl⟩) _ ?_
      rintro _ ⟨i,rfl⟩
      refine (project_carried _ (hσ.face i)).mono ?_
      intro τ ht
      obtain ⟨hr,s,hf,hv,_⟩ := carried_face ht
      exact ⟨good (pick_mem hσ) hr,s,hf,hv _ (pick_mem hσ)⟩

lemma homologous {z : Ch K.space (n+1)} (h : On (Small star) z) (hz : d z = 0) :
    ∃ b : Ch K.space (n+2), d b = z - project K _ z := by
  let A (i) := LinearMap.id - project K i
  have hd {j : ℕ} (σ : Simplex K.space (j+1)) (hs : Small star σ) :
      d (A _ (pt σ)) = A _ (d (pt σ)) := by
    simp only [A,LinearMap.sub_apply,LinearMap.id_apply,map_sub,project_d (On.atom hs)]
  have ha {j : ℕ} (σ : Simplex K.space j) (hs : Small star σ) :
      On (Inside (region σ)) (A _ (pt σ)) := by
    exact (On.atom (region_self σ)).sub ((project_carried σ hs).mono fun _ hτ ↦ hτ.1)
  obtain ⟨H,_,he⟩ := (carrier K).homotopy A (by simp [A,project]) hd ha (n+1)
  exact ⟨H z, he _ h hz⟩

end SemialgebraicTriangulation.Chains.Stars
