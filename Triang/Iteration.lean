import Triang.Statements
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Field
import Triang.PolynomialProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A finite set forced by preservation of cubic zero loci. Two unused
coordinates at the origin can represent *any* real intermediate value as
a ratio, arbitrarily close to the origin. This doubles the length of
the iterate whose graph is preserved on the lower-dimensional slice. -/
noncomputable section
open Set Classical Filter Topology MvPolynomial
namespace SemialgebraicTriangulation.Lower

def f (x : ℝ) := 2*x^2 - 1

lemma roots (m : ℕ) (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ∃ S : Finset ℝ, S.card = 2^m ∧ ∀ x, x ∈ S ↔ f^[m] x = y ∧ x ∈ Ioo (-1 : ℝ) 1 := by
  induction m generalizing y with
  | zero =>
    refine ⟨{y},by simp,fun x ↦ ?_⟩
    simp only [Finset.mem_singleton,Function.iterate_zero_apply]
    exact ⟨fun e ↦ ⟨e,e.symm ▸ hy⟩,And.left⟩
  | succ m ih =>
    let a := Real.sqrt ((y+1)/2)
    have hp : 0 < a := Real.sqrt_pos.mpr (by linarith [hy.1])
    have ha : a^2 = (y+1)/2 := Real.sq_sqrt (by linarith [hy.1])
    have hl : a < 1 := by nlinarith [hy.2]
    obtain ⟨S,hs,he⟩ := ih a ⟨by linarith,hl⟩
    obtain ⟨T,ht,hg⟩ := ih (-a) ⟨by linarith,by linarith⟩
    have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hx hx' ↦ by
      linarith [(he x).mp hx |>.1,(hg x).mp hx' |>.1]
    refine ⟨S ∪ T,by rw [Finset.card_union_of_disjoint hd,hs,ht,pow_succ,mul_two],fun x ↦ ?_⟩
    rw [Finset.mem_union,he,hg,← or_and_right,Function.iterate_succ_apply']
    apply and_congr_left'
    rw [← sq_eq_sq_iff_eq_or_eq_neg,ha,f]
    constructor <;> intro h <;> linarith

variable {k : ℕ}

def cube (k : ℕ) := {x : RSpace k | ∀ i, |x i| ≤ 1}

def graphTest (a b c d : Fin k) : Poly k :=
  (2 * X a ^ 2 - X b ^ 2) * X d - X c * X b ^ 2

def tests (k : ℕ) : Finset (Poly k) :=
  (Finset.univ.image X ∪ Finset.univ.image (fun i ↦ X i - 1)) ∪
    Finset.univ.image (fun u : (Fin k × Fin k) × Fin k × Fin k ↦
      graphTest u.1.1 u.1.2 u.2.1 u.2.2)

lemma tests_card (k : ℕ) : (tests k).card ≤ k+k+(k*k)*(k*k) := by
  unfold tests
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans ?_)
      (Finset.card_image_le.trans ?_))) (Finset.card_image_le.trans ?_)) <;> simp

lemma tests_degree (p : Poly k) (hp : p ∈ tests k) : p.totalDegree ≤ 3 := by
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    · simp
    · exact (totalDegree_sub _ _).trans (by simp)
  obtain ⟨⟨⟨a,b⟩,c,d⟩,_,rfl⟩ := Finset.mem_image.mp h
  have h2 : (2 : Poly k).totalDegree = 0 := by
    rw [← map_ofNat (C : ℝ →+* Poly k) 2,totalDegree_C]
  have hpow (i : Fin k) : (X i ^ 2 : Poly k).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by simp)
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_))
  · exact Nat.add_le_add ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by rw [h2,zero_add]; exact hpow a)) (hpow b)))
      (show (X d : Poly k).totalDegree ≤ 1 by simp)
  · exact Nat.add_le_add (show (X c : Poly k).totalDegree ≤ 1 by simp) (hpow b)

/-- Preservation in just one direction suffices for the iterated graphs. -/
structure Preserves (g : RSpace k → RSpace k) (ps : Finset (Poly k) := tests k) : Prop where
  cont : ContinuousOn g (cube k)
  maps : MapsTo g (cube k) (cube k)
  test : ∀ x ∈ cube k, ∀ p ∈ ps, eval x p = 0 ↔ eval (g x) p = 0

variable {g : RSpace k → RSpace k}

lemma Preserves.zero (h : Preserves g) {x} (hx : x ∈ cube k) (i) :
    x i = 0 ↔ g x i = 0 := by
  simpa using h.test x hx (X i) (by simp [tests])

lemma Preserves.one (h : Preserves g) {x} (hx : x ∈ cube k) (i) :
    x i = 1 ↔ g x i = 1 := by
  have ht := h.test x hx (X i - 1) (by
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  rw [map_sub,map_sub,eval_X,eval_X,map_one,map_one,sub_eq_zero,sub_eq_zero] at ht
  exact ht

lemma graph_iff (x : RSpace k) (a b c d : Fin k) (hb : x b ≠ 0) (hd : x d ≠ 0) :
    eval x (graphTest a b c d) = 0 ↔ f (x a / x b) = x c / x d := by
  simp only [graphTest,map_sub,map_mul,map_pow,map_ofNat,eval_X,f]
  field_simp
  constructor <;> intro h <;> linarith

theorem Preserves.iter (h : Preserves g) (n l : ℕ) (hl : l + 2*n ≤ k)
    (x : RSpace k) (hx : x ∈ cube k) (hz : ∀ i : Fin k, l ≤ i.val → x i = 0)
    (a b c d : Fin k) (ha : a.val < l) (hb : b.val < l) (hc : c.val < l) (hd : d.val < l)
    (hb' : x b ≠ 0) (hd' : x d ≠ 0)
    (he : f^[2^n] (x a / x b) = x c / x d) :
    f^[2^n] (g x a / g x b) = g x c / g x d := by
  have gb := mt (h.zero hx b).mpr hb'
  have gd := mt (h.zero hx d).mpr hd'
  induction n generalizing l x a b c d with
  | zero =>
    have ht : graphTest a b c d ∈ tests k :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((a,b),c,d),Finset.mem_univ _,rfl⟩)
    exact (graph_iff _ _ _ _ _ gb gd).mp
      ((h.test x hx _ ht).mp ((graph_iff _ _ _ _ _ hb' hd').mpr he))
  | succ n ih =>
    let u : Fin k := ⟨l,by omega⟩
    let v : Fin k := ⟨l+1,by omega⟩
    let z := f^[2^n] (x a / x b)
    let y (t : ℝ) (i : Fin k) := if i = u then t*z else if i = v then t else x i
    have uv : u ≠ v := by simp [u,v]
    have yu (t) : y t u = t*z := by simp [y]
    have yv (t) : y t v = t := by simp [y,uv.symm]
    have old (i : Fin k) (hi : i.val < l) (t) : y t i = x i := by
      simp [y,show i ≠ u by intro hiu; have : i.val = l := congrArg Fin.val hiu; omega,show i ≠ v by intro hiv; have : i.val = l+1 := congrArg Fin.val hiv; omega]
    have cy : Continuous y := continuous_pi fun i ↦ by
      unfold y; split_ifs <;> fun_prop
    have cy0 : y 0 = x := by
      funext i
      unfold y
      split_ifs with hi hj
      · subst i; rw [hz u le_rfl,zero_mul]
      · subst i; exact (hz v (Nat.le_succ _)).symm
      · rfl
    have ty : Tendsto y (𝓝[>] 0) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds (cy.tendsto' 0 x cy0)
    have ey : ∀ᶠ t in 𝓝[>] (0:ℝ), y t ∈ cube k := by
      refine eventually_all.mpr fun i ↦ ?_
      by_cases hi : i.val < l
      · exact Eventually.of_forall fun t ↦ (old i hi t).symm ▸ hx i
      have hi' : |x i| < 1 := by rw [hz i (by omega),abs_zero]; norm_num
      exact ((tendsto_pi_nhds.mp ty i).abs.eventually (gt_mem_nhds hi')).mono fun _ ht ↦ ht.le
    have tg := (h.cont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y ty ey)
    have te := tendsto_pi_nhds.mp tg
    refine tendsto_nhds_unique_of_eventuallyEq
      (((show Continuous f by unfold f; fun_prop).iterate (2^(n+1))).continuousAt.tendsto.comp
        ((te a).div (te b) gb)) ((te c).div (te d) gd) ?_
    filter_upwards [ey,self_mem_nhdsWithin] with t ht ht'
    have tn : t ≠ 0 := (show 0 < t from ht').ne'
    have yb : y t b ≠ 0 := by rwa [old b hb]
    have yd : y t d ≠ 0 := by rwa [old d hd]
    have yn : y t v ≠ 0 := by rwa [yv]
    have yt : ∀ i : Fin k, l+2 ≤ i.val → y t i = 0 := by
      intro i hi
      simp [y,show i ≠ u by intro hiu; have : i.val = l := congrArg Fin.val hiu; omega,show i ≠ v by intro hiv; have : i.val = l+1 := congrArg Fin.val hiv; omega,hz i (by omega)]
    have yt' : y t u / y t v = z := by rw [yu,yv]; field_simp
    rw [pow_succ,mul_two,Function.iterate_add_apply] at he
    change f^[2^(n+1)] (g (y t) a / g (y t) b) = g (y t) c / g (y t) d
    rw [pow_succ,mul_two,Function.iterate_add_apply]
    have step := ih (l+2) (by omega) (y t) ht yt
    have gn (i) (hn : y t i ≠ 0) := mt (h.zero ht i).mpr hn
    have e1 := step a b u v (by omega) (by omega) (show u.val < l+2 from Nat.lt_add_of_pos_right (by decide))
      (Nat.lt_succ_self _) yb yn (by rw [old a ha,old b hb,yt']) (gn b yb) (gn v yn)
    rw [e1]
    exact step u v c d (show u.val < l+2 from Nat.lt_add_of_pos_right (by decide)) (Nat.lt_succ_self _)
      (by omega) (by omega) yn yd (by rw [yt',old c hc,old d hd]; exact he) (gn v yn) (gn d yd)

def point (k : ℕ) (x : ℝ) : RSpace k := fun i ↦
  if i.val = 0 then x else if i.val = 1 then 1 else 0

theorem forced (n k : ℕ) (hk : 3+2*n ≤ k) :
    ∃ S : Finset (RSpace k), S.card = 2^(2^n) ∧ (∀ x ∈ S, x ∈ cube k) ∧
      ∀ g : RSpace k → RSpace k, Preserves g → ∀ x ∈ S, g x ∈ S := by
  obtain ⟨A,hA,h⟩ := roots (2^n) 0 ⟨by norm_num,by norm_num⟩
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  have hinj : Function.Injective (point k) := fun x y e ↦ by
    simpa [point,a] using congrFun e a
  have box (x) (hx : x ∈ A) : point k x ∈ cube k := by
    intro i
    have hh := ((h x).mp hx).2
    simp only [point]
    split_ifs <;> simp [abs_le,hh.1.le,hh.2.le]
  refine ⟨A.image (point k),by rw [Finset.card_image_of_injective _ hinj,hA],
    fun x hx ↦ ?_,fun g hg x hx ↦ ?_⟩
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact box y hy
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hc := box y hy
  have hb : point k y b = 1 := by simp [point,b]
  have hgb := (hg.one hc b).mp hb
  have hgc := (hg.zero hc c).mp (by simp [point,c])
  have ht := hg.iter n 3 hk _ hc (fun i hi ↦ by
    simp [point,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega])
    a b c b (by simp [a]) (by simp [b]) (by simp [c]) (by simp [b])
    (by rw [hb]; norm_num) (by rw [hb]; norm_num)
    (by simpa [point,a,b,c] using ((h y).mp hy).1)
  rw [hgb,hgc,div_one,div_one] at ht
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
  refine Finset.mem_image.mpr ⟨_,(h _).mpr ⟨ht,interior _ _ ht⟩,?_⟩
  funext i
  by_cases hi : i.val = 0
  · have : i = a := Fin.ext hi
    subst i; simp [point,a]
  by_cases hj : i.val = 1
  · have : i = b := Fin.ext hj
    subst i; simpa [point,b] using hgb.symm
  have hz := (hg.zero hc i).mp (by simp [point,hi,hj])
  rw [hz]; simp [point,hi,hj]

end SemialgebraicTriangulation.Lower
