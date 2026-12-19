import Triang.Mesh

/-! Compatible subdivisions of arbitrarily small mesh, constructed one
dimension at a time. A universal chain acts by postcomposition. -/
noncomputable section
open Convexity Filter Topology
namespace SemialgebraicTriangulation.Chains
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

def act (T : Ch (D n) m) : Ch X n →ₗ[ℤ] Ch X m :=
  extend fun σ ↦ push σ T

@[simp] lemma act_pt (T : Ch (D n) m) (σ : Simplex X n) :
    act T (pt σ) = push σ T := ext_pt _ _

lemma act_push (T : Ch (D n) m) (f : C(X,Y)) (z : Ch X n) :
    act T (push f z) = push f (act T z) := by
  rw [expand z]; simp only [map_sum, map_smul, push_pt, act_pt, push_comp]

def fundamental (n : ℕ) : Ch (D n) n := pt (ContinuousMap.id _)

@[simp] lemma push_fund (σ : Simplex X n) : push σ (fundamental n) = pt σ := by
  rw [fundamental, push_pt]; rfl

lemma act_d {T : Ch (D n) n} {S : Ch (D (n+1)) (n+1)}
    (h : d S = act T (d (fundamental (n+1)))) (z : Ch X (n+1)) :
    d (act S z) = act T (d z) := by
  have e (σ : Simplex X (n+1)) : d (act S (pt σ)) = act T (d (pt σ)) := by
    rw [act_pt, d_push, h, ← act_push, ← d_push, push_fund]
  rw [expand z]; simp only [map_sum, map_smul, e]

lemma act_h {S : Ch (D (n+1)) (n+1)} {V : Ch (D (n+1)) (n+2)} {U : Ch (D n) (n+1)}
    (h : d V = fundamental (n+1) - S - act U (d (fundamental (n+1)))) (z : Ch X (n+1)) :
    d (act V z) = z - act S z - act U (d z) := by
  have e (σ : Simplex X (n+1)) :
      d (act V (pt σ)) = pt σ - act S (pt σ) - act U (d (pt σ)) := by
    rw [act_pt, d_push, h, map_sub, map_sub, ← act_push, ← d_push, push_fund, act_pt]
  rw [expand z]
  simp only [map_sum, map_smul, e, smul_sub, Finset.sum_sub_distrib]

def Compatible (T : Ch (D n) n) (U : Ch (D n) (n+1)) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (z : Ch X n), Cycle z →
    Cycle (act T z) ∧ d (act U z) = z - act T z

lemma refine_step {r : ℝ} (hr : 0 < r) {T : Ch (D n) n} {U : Ch (D n) (n+1)}
    (h : Compatible T U) (ht : On (Mesh r) T) :
    ∃ S : Ch (D (n+1)) (n+1), d S = act T (d (fundamental (n+1))) ∧ On (Mesh (4*r)) S := by
  let b := d (fundamental (n+1))
  have hc := (h _ b (cycle_d _)).1
  have hm : On (Mesh r) (act T b) := by
    have hb : On (fun σ ↦ ∃ i, σ = δ i) b := on_d _ (fun i ↦ ⟨i,rfl⟩)
    refine hb.map _ ?_
    rintro _ ⟨i,rfl⟩
    rw [act_pt]
    refine ht.map _ ?_
    intro τ hτ
    rw [push_pt]
    exact On.atom fun x y ↦ (hτ x y).face hr.le _
  let a : D (n+1) := .single 0
  cases n with
  | succ n => exact small_fill a hr hm hc
  | zero =>
    refine ⟨(radial a).lift (act T b), Fan.d_lift_zero _ _, ?_⟩
    intro σ _ x y i
    rw [Subsingleton.elim x y, sub_self, abs_zero]
    positivity

lemma compatible_step {T : Ch (D n) n} {U : Ch (D n) (n+1)} (h : Compatible T U)
    {S : Ch (D (n+1)) (n+1)} (hs : d S = act T (d (fundamental (n+1)))) :
    ∃ V, Compatible S V := by
  let q := fundamental (n+1) - S - act U (d (fundamental (n+1)))
  have hq : d q = 0 := by
    dsimp [q]
    rw [map_sub, map_sub, hs, (h _ _ (cycle_d _)).2, sub_self]
  let F := radial (StdSimplex.single (0 : Fin (n+1)))
  have hv := F.fill (z := q) hq (fun _ _ ↦ radial_good _ _)
  refine ⟨F.lift q, ?_⟩
  intro X _ z hz
  change d z = 0 at hz
  change d (act S z) = 0 ∧ _
  rw [act_d hs, act_h (S := S) (U := U) hv, hz, map_zero, map_zero, sub_zero]
  exact ⟨rfl, rfl⟩

lemma subdivision (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (T : Ch (D n) n) (U : Ch (D n) (n+1)), Compatible T U ∧ On (Mesh r) T := by
  induction n generalizing r with
  | zero =>
    refine ⟨fundamental 0, 0, ?_, On.atom fun x ↦ isEmptyElim x⟩
    intro X _ z _
    refine ⟨trivial, ?_⟩
    rw [expand z]
    simp only [map_sum, map_smul, act_pt, push_fund, map_zero, smul_zero, Finset.sum_const_zero,
      sub_self]
  | succ n ih =>
    obtain ⟨T,U,h,ht⟩ := ih (r := r/4) (by positivity)
    obtain ⟨S, hs, hm⟩ := refine_step (r := r/4) (by positivity) h ht
    obtain ⟨V,hv⟩ := compatible_step h hs
    exact ⟨S,V,hv, by rwa [show 4 * (r/4) = r by ring] at hm⟩

variable {ι : Type} (W : ι → Set X)
def Small (σ : Simplex X n) : Prop := ∃ i, Inside (W i) σ

lemma Small.face {W : ι → Set X} {σ : Simplex X (n+1)} (h : Small W σ)
    (j : Fin (n+1)) : Small W (σ.comp (δ j)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, fun x ↦ hi (δ j x)⟩

variable (ho : ∀ i, IsOpen (W i)) (hc : ∀ x, ∃ i, x ∈ W i)
include ho hc in
lemma small_mesh (σ : Simplex X (n+1)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ τ : Simplex (D (n+1)) (n+1), Mesh r τ → Small W (σ.comp τ) := by
  let f := fun x : D (n+1) ↦ (x.weights : Fin (n+1) → ℝ)
  have hf : Topology.IsEmbedding f := StdSimplex.isEmbedding_toFun_comp_weights _ _
  choose V hV he using fun i ↦ hf.isInducing.isOpen_iff.mp ((ho i).preimage σ.continuous)
  have hv : Set.range f ⊆ ⋃ i, V i := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := hc (σ x)
    exact Set.mem_iUnion.mpr ⟨i, show x ∈ f ⁻¹' V i from by rw [he]; exact hi⟩
  obtain ⟨ε,hε,hb⟩ := lebesgue_number_lemma_of_metric (isCompact_range hf.continuous) hV hv
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with r (hr : 0 < r) (hre : r < ε)
  intro τ ht
  let a : D (n+1) := .single 0
  obtain ⟨i,hi⟩ := hb (f (τ a)) ⟨_, rfl⟩
  refine ⟨i, fun x ↦ ?_⟩
  change τ x ∈ σ ⁻¹' W i
  rw [← he]
  apply hi
  exact lt_of_le_of_lt ((dist_pi_le_iff hr.le).mpr fun j ↦ by
    rw [Real.dist_eq]; exact ht x a j) hre

include ho hc in
theorem small_relation {z : Ch X (n+1)} {b : Ch X (n+2)} {t : ℤ} (ht : t ≠ 0)
    (hz : d z = 0) (hb : d b = t • z) :
    ∃ (w : Ch X (n+1)) (v q : Ch X (n+2)), On (Small W) w ∧ On (Small W) v ∧
      d w = 0 ∧ d v = t • w ∧ d q = z - w := by
  have hf := (eventually_all_finset b.support (l := 𝓝[>] (0 : ℝ))
    (p := fun σ r ↦ ∀ τ : Simplex (D (n+2)) (n+2), Mesh r τ → Small W (σ.comp τ))).mpr
      fun σ _ ↦ small_mesh W ho hc σ
  obtain ⟨r, hr, hr'⟩ := (eventually_mem_nhdsWithin.and hf).exists
  change 0 < r at hr
  obtain ⟨T,U,h,hm⟩ := subdivision (n+1) (r := r/4) (by positivity)
  obtain ⟨S,hs,hs'⟩ := refine_step (r := r/4) (by positivity) h hm
  rw [show 4 * (r/4) = r by ring] at hs'
  have hv : On (Small W) (act S b) := by
    refine On.map (p := fun σ ↦ σ ∈ b.support) (fun _ hσ ↦ hσ) _ ?_
    intro σ hσ
    rw [act_pt]
    refine hs'.map _ ?_
    intro τ hτ
    rw [push_pt]
    exact On.atom (hr' σ hσ τ hτ)
  have hd : d (act S b) = t • act T z := by rw [act_d hs, hb, map_smul]
  have hw : On (Small W) (d (act S b)) :=
    hv.map d fun σ hσ ↦ on_d σ hσ.face
  rw [hd, On, Finsupp.support_smul_eq ht] at hw
  exact ⟨_,_,_,hw,hv,(h _ z hz).1, hd, (h _ z hz).2⟩

end SemialgebraicTriangulation.Chains
