import Triang.Statements
import Triang.Quartic

/-! Tripling by two intermediate ratios sharing one denominator.
Work on the punctured vector space, so normalization can be postponed. -/
noncomputable section
open Classical Set Filter Topology
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic
variable {k : ℕ}

def G (a b c d : ℝ) := (a^2+a^2-b^2)*d-c*b^2

def Mark (x : RSpace k) (a b c d : Fin k) := G (x a) (x b) (x c) (x d) = 0

lemma graph {x : RSpace k} {a b c d : Fin k} (hb : x b ≠ 0) (hd : x d ≠ 0) :
    Mark x a b c d ↔ f (x a / x b) = x c / x d := by
  unfold Mark G f
  field_simp
  constructor <;> intro h <;> linarith

lemma uniform (x : RSpace k) : (∀ a b c d, Mark x a b c d) ↔ ∀ c d, x c = x d := by
  constructor
  · intro h c d
    by_cases hx : ∀ i, x i = 0
    · rw [hx,hx]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    have e := h i i c d
    unfold Mark G at e
    apply mul_right_cancel₀ (pow_ne_zero 2 hi)
    linear_combination -e
  · intro h a b c d
    unfold Mark G
    rw [h a b,h c b,h d b]; ring

structure Respect (g : RSpace k → RSpace k) : Prop where
  cont : ∀ x, x ≠ 0 → ContinuousAt g x
  nonzero : ∀ x, x ≠ 0 → g x ≠ 0
  test : ∀ x, x ≠ 0 → ∀ a b c d, Mark x a b c d ↔ Mark (g x) a b c d

variable {g : RSpace k → RSpace k}

lemma Respect.zero (h : Respect g) {x} (hx : x ≠ 0) (i) : x i = 0 ↔ g x i = 0 := by
  have crit (y : RSpace k) (hy : y ≠ 0) :
      y i = 0 ↔ (∀ c d, Mark y i i c d) ∧ ¬ ∀ a b c d, Mark y a b c d := by
    constructor
    · intro hi
      refine ⟨fun c d ↦ by simp [Mark,G,hi],fun hm ↦ hy ?_⟩
      funext j
      exact ((uniform y).mp hm j i).trans hi
    rintro ⟨he,hn⟩
    by_contra hi
    apply hn
    apply (uniform y).mpr
    intro c d
    have e := he c d
    unfold Mark G at e
    apply mul_right_cancel₀ (pow_ne_zero 2 hi)
    linear_combination -e
  simp only [crit x hx,crit (g x) (h.nonzero x hx),h.test x hx]

lemma triple (n : ℕ) : 3^(n+1) = 3^n + (3^n + 3^n) := by ring

theorem Respect.iter (h : Respect g) (n l : ℕ) (hl : l + 3*n ≤ k)
    (x : RSpace k) (hz : ∀ i : Fin k, l ≤ i.val → x i = 0)
    (a b c d : Fin k) (ha : a.val < l) (hb : b.val < l) (hc : c.val < l) (hd : d.val < l)
    (hb' : x b ≠ 0) (hd' : x d ≠ 0)
    (he : f^[3^n] (x a / x b) = x c / x d) :
    f^[3^n] (g x a / g x b) = g x c / g x d := by
  induction n generalizing l x a b c d with
  | zero =>
    have hx : x ≠ 0 := fun e ↦ hb' (congrFun e b)
    exact (graph (mt (h.zero hx b).mpr hb') (mt (h.zero hx d).mpr hd')).mp
      ((h.test x hx a b c d).mp ((graph hb' hd').mpr he))
  | succ n ih =>
    have hx : x ≠ 0 := fun e ↦ hb' (congrFun e b)
    let u : Fin k := ⟨l,by omega⟩
    let v : Fin k := ⟨l+1,by omega⟩
    let w : Fin k := ⟨l+2,by omega⟩
    let z := f^[3^n] (x a / x b)
    let z' := f^[3^n] z
    let y (t : ℝ) (i : Fin k) :=
      if i.val = l then t*z else if i.val = l+1 then t*z' else if i.val = l+2 then t else x i
    have yu (t) : y t u = t*z := by simp [y,u]
    have yv (t) : y t v = t*z' := by simp [y,v]
    have yw (t) : y t w = t := by simp [y,w]
    have old (i : Fin k) (hi : i.val < l) (t) : y t i = x i := by
      unfold y; split_ifs <;> first | rfl | omega
    have cy : Continuous y := continuous_pi fun i ↦ by
      unfold y; split_ifs <;> fun_prop
    have cy0 : y 0 = x := by
      funext i
      unfold y
      split_ifs <;> first | rfl | simp [hz i (by omega)]
    have ty : Tendsto y (𝓝[>] 0) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds (cy.tendsto' 0 x cy0)
    have te := tendsto_pi_nhds.mp ((h.cont x hx).tendsto.comp ty)
    refine tendsto_nhds_unique_of_eventuallyEq
      (((show Continuous f by unfold f; fun_prop).iterate (3^(n+1))).continuousAt.tendsto.comp
        ((te a).div (te b) (mt (h.zero hx b).mpr hb')))
      ((te c).div (te d) (mt (h.zero hx d).mpr hd')) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have tn : t ≠ 0 := (show 0 < t from ht).ne'
    have yb : y t b ≠ 0 := by rwa [old b hb]
    have yd : y t d ≠ 0 := by rwa [old d hd]
    have yn : y t w ≠ 0 := by rwa [yw]
    have yt : ∀ i : Fin k, l+3 ≤ i.val → y t i = 0 := by
      intro i hi
      unfold y; split_ifs <;> first | omega | exact hz _ (by omega)
    have e1 : y t u / y t w = z := by rw [yu,yw]; field_simp
    have e2 : y t v / y t w = z' := by rw [yv,yw]; field_simp
    rw [triple,Function.iterate_add_apply,Function.iterate_add_apply] at he
    change f^[3^(n+1)] (g (y t) a / g (y t) b) = g (y t) c / g (y t) d
    rw [triple,Function.iterate_add_apply,Function.iterate_add_apply]
    have step := ih (l+3) (by omega) (y t) yt
    have hu : u.val < l+3 := by simp [u]
    have hv : v.val < l+3 := by simp [v]
    have hw : w.val < l+3 := by simp [w]
    rw [step a b u w (by omega) (by omega) hu hw yb yn (by rw [old a ha,old b hb,e1]),
        step u w v w hu hw hv hw yn yn (by rw [e1,e2])]
    exact step v w c d hv hw (by omega) (by omega) yn yd (by rw [e2,old c hc,old d hd]; exact he)

def unit (x : RSpace k) := (Real.sqrt (energy x))⁻¹ • x

lemma unit_energy {x : RSpace k} (h : x ≠ 0) : energy (unit x) = 1 := by
  have hp := energy_pos h
  rw [unit,energy_scale,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma unit_self {x : RSpace k} (h : energy x = 1) : unit x = x := by
  simp [unit,h]

lemma energy_ne {x : RSpace k} (hx : energy x = 1) : x ≠ 0 := by
  rintro rfl
  simp [energy] at hx

lemma unit_cont {x : RSpace k} (h : x ≠ 0) : ContinuousAt unit x :=
  ((energy_ct _).continuousAt.sqrt.inv₀ (Real.sqrt_pos.mpr (energy_pos h)).ne').smul
    continuousAt_id

lemma unit_mark {x : RSpace k} (hx : x ≠ 0) (a b c d) :
    Mark (unit x) a b c d ↔ Mark x a b c d := by
  let s := (Real.sqrt (energy x))⁻¹
  have hs : s ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (energy_pos hx))).ne'
  have he : G (s*x a) (s*x b) (s*x c) (s*x d) = s^3 * G (x a) (x b) (x c) (x d) := by
    unfold G; ring
  change G (s*x a) (s*x b) (s*x c) (s*x d) = 0 ↔ _
  rw [he,mul_eq_zero,or_iff_right (pow_ne_zero 3 hs)]
  rfl

theorem forced (n k : ℕ) (hk : 3+3*n ≤ k) :
    ∃ S : Set (RSpace k), S.Finite ∧ 2^(3^n) ≤ S.ncard ∧ (∀ x ∈ S, energy x = 1) ∧
      ∀ g, Respect g → (∀ x, x ≠ 0 → energy (g x) = 1) → MapsTo g S S := by
  obtain ⟨A,hA,h⟩ := roots (3^n) 0 ⟨by norm_num,by norm_num⟩
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  let S := {x : RSpace k | energy x = 1 ∧ x b ≠ 0 ∧
    (∀ i : Fin k, 2 ≤ i.val → x i = 0) ∧ f^[3^n] (x a / x b) = 0}
  have interior : ∀ m : ℕ, ∀ z, f^[m] z = 0 → z ∈ Ioo (-1:ℝ) 1 := by
    intro m
    induction m with
    | zero => intro z hz; change z = 0 at hz; subst z; norm_num
    | succ m ih =>
      intro z hz
      rw [Function.iterate_succ_apply] at hz
      have hlt := (ih _ hz).2
      unfold f at hlt
      constructor <;> nlinarith
  have sf : S.Finite := by
    let p (z : ℝ) := unit (point k z)
    refine ((A.finite_toSet.image p).union (A.finite_toSet.image (fun z ↦ -p z))).subset ?_
    intro x hx
    obtain ⟨he,hb,hz,hr⟩ := hx
    let z := x a / x b
    have hm : z ∈ (A : Set ℝ) := (h z).mpr ⟨hr,interior _ _ hr⟩
    have eq : point k z = (x b)⁻¹ • x := by
      funext i
      by_cases hi : i.val = 0
      · have : i = a := Fin.ext hi
        subst i; simp [point,z,a,div_eq_mul_inv]; exact mul_comm _ _
      by_cases hj : i.val = 1
      · have : i = b := Fin.ext hj
        subst i; simp [point,b,show x ⟨1,by omega⟩ ≠ 0 from hb]
      simp [point,hi,hj,hz i (by omega)]
    have ep : p z = |(x b)⁻¹|⁻¹ • (x b)⁻¹ • x := by
      simp only [p,unit,eq,energy_scale,he,mul_one,Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hb with hn|hp
    · right; exact ⟨z,hm,by change -p z = x; rw [ep,abs_of_neg (inv_lt_zero.mpr hn),inv_neg,neg_smul,
        neg_neg,inv_smul_smul₀ (inv_ne_zero hb)]⟩
    · left; exact ⟨z,hm,by rw [ep,abs_of_pos (inv_pos.mpr hp),inv_smul_smul₀ (inv_ne_zero hb)]⟩
  refine ⟨S,sf,?_,fun _ hx ↦ hx.1,?_⟩
  · have sub : (A : Set ℝ) ⊆ (fun x : RSpace k ↦ x a / x b) '' S := by
      intro z hz
      have hb : point k z b = 1 := by simp [point,b]
      have hn : point k z ≠ 0 := fun e ↦ one_ne_zero (hb.symm.trans (congrFun e b))
      have hp := (inv_pos.mpr (Real.sqrt_pos.mpr (energy_pos hn))).ne'
      have er : unit (point k z) a / unit (point k z) b = z := by
        have ha : point k z a = z := by simp [point,a]
        simp only [unit,Pi.smul_apply,smul_eq_mul,ha,hb,mul_one]
        exact mul_div_cancel_left₀ _ hp
      refine ⟨_,⟨unit_energy hn,by simpa [unit,hb] using hp,?_,by rw [er]; exact ((h z).mp hz).1⟩,er⟩
      intro i hi
      simp [unit,point,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
    rw [← hA,← ncard_coe_finset]
    exact (ncard_le_ncard sub (sf.image _)).trans (ncard_image_le sf)
  intro g hg eg x hx
  obtain ⟨he,hb,hz,hr⟩ := hx
  have hn := energy_ne he
  have gz (i : Fin k) (hi : 2 ≤ i.val) := (hg.zero hn i).mp (hz i hi)
  refine ⟨eg x hn,mt (hg.zero hn b).mpr hb,gz,?_⟩
  have ht := hg.iter n 3 hk x (fun i hi ↦ hz i (by omega)) a b c b
    (by simp [a]) (by simp [b]) (by simp [c]) (by simp [b]) hb hb
    (by rw [hz c le_rfl,zero_div,hr])
  rwa [gz c le_rfl,zero_div] at ht

end SemialgebraicTriangulation.Lower.Triple
