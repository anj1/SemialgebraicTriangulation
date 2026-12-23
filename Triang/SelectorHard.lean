import Triang.Statements
import Triang.SelectorTopology

/-! Recover all tests at the equator by a limit along the selected circle. -/
noncomputable section
open Classical Set Filter Topology
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic
variable {k r : ℕ} {L : Table k r} {b : Bool}

def Pole (p : Space b L) := time p = 0 ∧ p.val.2.1 = 0 ∧ p.val.2.2.1 = 0

lemma Pole.eq {p : Space b L} (hp : Pole p) :
    p.val = (baseX p,0,0,0,0,0) := by
  simpa only [hp.2.1,hp.2.2] using main_eq p hp.1

lemma Pole.energy_eq {p : Space b L} (hp : Pole p) : energy (baseX p) = 1 := by
  simpa [hp.2.1,hp.2.2] using (info p).1

variable [NeZero k]

lemma test_image (u : Motion (Space b L)) (s : ℝ) {p : Space b L} (hp : Pole p)
    (l : Label r) (hl : Test L (baseX p) l) :
    Pole (u.act s p) ∧ Test L (baseX (u.act s p)) l := by
  let T (a : ℝ) := a^2 / (a^2+1)
  let Y (a : ℝ) := |a| / (a^2+1)
  have circ (a) : T a ^ 2 + Y a ^ 2 = T a := by
    unfold T Y; field_simp; rw [sq_abs]; ring
  let γ (a : ℝ) : Space b L := ⟨_,side_mem L _ l hp.energy_eq hl (T a) (Y a) (circ a),
    fun _ ↦ ⟨le_rfl,show 0 ≤ Y a by unfold Y; positivity⟩⟩
  have cg : Continuous γ := by
    apply Continuous.subtype_mk
    have ct : Continuous T := by unfold T; fun_prop (disch := intro; positivity)
    have cy : Continuous Y := by unfold Y; fun_prop (disch := intro; positivity)
    have cu : Continuous fun a ↦ tag (T a) l :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by unfold tag; split <;> fun_prop
    exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (ct.prodMk (cy.prodMk cu))))
  have g0 : γ 0 = p := by
    apply Subtype.ext
    refine Eq.trans ?_ hp.eq.symm
    simp [γ,T,Y,show tag (0:ℝ) l = 0 by funext i j; simp [tag]]
  let S : Set (Space b L) :=
    {q | q.val.2.1 = 0 ∧ q.val.2.2.1 = 0 ∧ Test L (baseX q) l}
  have cs : IsClosed S := by
    unfold S Test Mark G baseX
    simp only [ofPred_and]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
  have ev : ∀ᶠ a in 𝓝[>] (0:ℝ), u.act s (γ a) ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hn : time (γ a) ≠ 0 := by
      change 0 < a at ha
      change T a ≠ 0; unfold T; positivity
    have hn' (b) := off (u.act b) _ hn
    have hc := stable (fun b ↦ u.act b (γ a)) (u.ct _) hn' l (by rw [u.start]; rfl) s
    obtain ⟨hz,hw,_⟩ := side _ (hn' s)
    have he := (info (u.act s (γ a))).2.2.2.2.2
    rw [hc,check_tag] at he
    exact ⟨hz,hw,he.resolve_left (hn' s)⟩
  have h := cs.mem_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds ((u.act s).continuous.comp cg |>.tendsto' 0
      (u.act s p) (by simp [g0]))) ev
  exact ⟨⟨preserve_main _ _ hp.1,h.1,h.2.1⟩,h.2.2⟩

def Full (L : Table k r) := ∀ i, ∃ a b, L a b = i

lemma transfer (h : Full L) (u : Motion (Space b L)) (s : ℝ) {p : Space b L} (hp : Pole p)
    (a j0 c d) (hm : Mark (baseX p) a j0 c d) :
    Pole (u.act s p) ∧ Mark (baseX (u.act s p)) a j0 c d := by
  choose i j hij using h
  let f : Fin 4 → Fin k := ![a,j0,c,d]
  let l : Label r := fun z ↦ if z.2 then j (f z.1) else i (f z.1)
  have hi (v) : index L l v = f v := hij _
  have eq (x) : Test L x l ↔ Mark x a j0 c d := by
    simp only [Test,hi]; rfl
  exact (and_congr_right' (eq _)).mp (test_image u s hp l ((eq _).mpr hm))

lemma pole_image (h : Full L) (u : Motion (Space b L)) (s : ℝ) {p : Space b L} (hp : Pole p) :
    Pole (u.act s p) :=
  (transfer h u s hp 0 0 0 0 (by unfold Mark G; ring)).1

def lift (b : Bool) (L : Table k r) (x : RSpace k) : Space b L :=
  let y := if x = 0 then (1 : RSpace k) else x
  have hy : y ≠ 0 := by unfold y; split <;> simp_all
  ⟨_,main_mem L (unit y) 0 0 (by simp [unit_energy hy]),fun _ ↦ ⟨le_rfl,le_rfl⟩⟩

lemma lift_eq (L : Table k r) {x : RSpace k} (hx : x ≠ 0) :
    (lift b L x).val = (unit x,0,0,0,0,0) := by simp [lift,hx]

lemma lift_ct (L : Table k r) {x : RSpace k} (hx : x ≠ 0) :
    ContinuousAt (lift b L) x := by
  rw [ContinuousAt,tendsto_subtype_rng,lift_eq L hx]
  have ct : ContinuousAt (fun z ↦ ((unit z,0,0,0,0,0) : State k r)) x :=
    (unit_cont hx).prodMk_nhds continuousAt_const
  exact ct.tendsto.congr' (by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx] with z hz
    exact (lift_eq L hz).symm)

def induced (e : Space b L ≃ₜ Space b L) := baseX ∘ e ∘ lift b L

lemma respects (h : Full L) (u : Motion (Space b L)) (s : ℝ) :
    Respect (induced (u.act s)) := by
  have hp (x) : Pole (lift b L x) := ⟨rfl,rfl,rfl⟩
  refine ⟨fun x hx ↦ base_ct.continuousAt.comp
    ((u.act s).continuous.continuousAt.comp (lift_ct L hx)),
    fun x _ ↦ energy_ne (pole_image h u s (hp x)).energy_eq,?_⟩
  intro x hx a j0 c d
  have he : baseX (lift b L x) = unit x := congrArg Prod.fst (lift_eq L hx)
  rw [← unit_mark hx,← he]
  constructor
  · intro hm; exact (transfer h u s (hp x) _ _ _ _ hm).2
  intro hm
  have ht := (transfer h u.reverse s (pole_image h u s (hp x)) a j0 c d hm).2
  simpa only [Motion.reverse,Homeomorph.symm_apply_apply] using ht

theorem hard (b : Bool) (h : Full L) (n : ℕ) (hk : 3+3*n ≤ k)
    {N : ℕ} (K : Geometry.SimplicialComplex ℝ (RSpace N)) (hf : K.faces.Finite)
    (e : K.space ≃ₜ Space b L) : 2^(3^n) ≤ K.vertices.ncard := by
  obtain ⟨S,hs,hc,he,hm⟩ := forced n k hk
  have eq (x) (hx : x ∈ S) : (lift b L x).val = (x,0,0,0,0,0) := by
    rw [lift_eq L (energy_ne (he x hx)),unit_self (he x hx)]
  have inj : InjOn (lift b L) S := by
    intro x hx y hy hxy
    have hh := congrArg Subtype.val hxy
    rw [eq x hx,eq y hy] at hh
    exact congrArg Prod.fst hh
  rw [← inj.ncard_image] at hc
  refine hc.trans (motion_bound hf e _ (hs.image _) ?_)
  rintro u s _ ⟨x,hx,rfl⟩
  have hp (y) : Pole (lift b L y) := ⟨rfl,rfl,rfl⟩
  have hg := hm _ (respects h u s) (fun y _ ↦ (pole_image h u s (hp y)).energy_eq) hx
  exact ⟨_,hg,Subtype.ext ((eq _ hg).trans (pole_image h u s (hp x)).eq.symm)⟩

end SemialgebraicTriangulation.Lower.Triple
