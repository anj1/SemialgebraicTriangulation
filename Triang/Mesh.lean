import Triang.Carrier

/-! Small fillings in the standard simplex. Contract a cycle in short time
steps, keeping every prism in a convex region of controlled diameter. -/
noncomputable section
open Convexity
local notation "I" => unitInterval
namespace SemialgebraicTriangulation.Chains
variable {m n : ℕ}

def Near (r : ℝ) (x y : D m) := ∀ i, |x.weights i - y.weights i| ≤ r
def Mesh (r : ℝ) (σ : Simplex (D m) n) := ∀ x y, Near r (σ x) (σ y)

variable {r : ℝ} {x y z : D m}

lemma Near.symm (h : Near r x y) : Near r y x :=
  fun i ↦ by rw [abs_sub_comm]; exact h i

lemma Near.add {s : ℝ} (h : Near r x y) (h' : Near s y z) : Near (r+s) x z :=
  fun i ↦ (abs_sub_le _ (y.weights i) _).trans (add_le_add (h i) (h' i))

lemma Near.mono {s : ℝ} (h : Near r x y) (hrs : r ≤ s) : Near s x y :=
  fun i ↦ (h i).trans hrs

lemma Near.face (h : Near r x y) (hr : 0 ≤ r) (i : Fin (m+1)) :
    Near r (δ i x) (δ i y) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa [w_δ_self]
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [w_δ, w_δ]; exact h j

def radial (a : D m) : Fan (D m) where
  apex := a
  path t x := coords (fun i ↦ (1-t.val)*a.weights i + t.val*x.weights i)
    (fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (a.nonneg _))
      (mul_nonneg t.property.1 (x.nonneg _)))
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum])
  start x := by ext; simp
  stop x := by ext; simp

lemma w_radial (a : D m) (t : I) (x : D m) (i) :
    ((radial a).path t x).weights i = (1-t.val)*a.weights i + t.val*x.weights i := by
  simp [radial]

lemma radial_good (a : D m) (σ : Simplex (D m) n) : (radial a).Good σ := by
  unfold Fan.Good
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply, w_radial]
  fun_prop

lemma Near.path (h : Near r x z) (h' : Near r y z) (t : I) :
    Near r ((radial x).path t y) z := by
  intro i
  rw [w_radial, show (1-t.val)*x.weights i + t.val*y.weights i - z.weights i =
    (1-t.val)*(x.weights i-z.weights i) + t.val*(y.weights i-z.weights i) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg t.property.1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left (h' i) t.property.1)).trans_eq (by ring)

def shrink (a : D m) (t : I) : C(D m, D m) := by
  refine ⟨(radial a).path t, ?_⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply, w_radial]
  fun_prop

lemma Near.shrink_same (h : Near r x y) (a : D m) (t : I) :
    Near r (shrink a t x) (shrink a t y) := by
  intro i
  change |((radial a).path t x).weights i - ((radial a).path t y).weights i| ≤ _
  rw [w_radial, w_radial, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  apply le_trans _ (h i)
  exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg t.property.1]; exact t.property.2)

lemma near_time (a x : D m) {t u : I} (ht : |t.val-u.val| ≤ r) :
    Near r (shrink a t x) (shrink a u x) := by
  intro i
  change |((radial a).path t x).weights i - ((radial a).path u x).weights i| ≤ _
  rw [w_radial, w_radial, show (1-t.val)*a.weights i + t.val*x.weights i -
      ((1-u.val)*a.weights i + u.val*x.weights i) = (t.val-u.val)*(x.weights i-a.weights i)
    by ring, abs_mul]
  apply le_trans _ ht
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (a.nonneg i)).trans (x.weights_apply_le_one i),
     (sub_le_self _ (x.nonneg i)).trans (a.weights_apply_le_one i)⟩)

/-- Thicken a set by using all balls of radius r containing it, then doubling
their radii and intersecting. This is convex and monotone in the set. -/
def tube (a : D m) (t : I) (hr : 0 < r) : Carrier (D m) where
  allowed := Mesh r
  region σ := {y | ∀ b, (∀ x, Near r (shrink a t (σ x)) b) → Near (2*r) y b}
  face := by
    intro n σ h i
    exact ⟨fun x y ↦ h _ _, fun y hy b hb ↦ hy b (fun x ↦ hb (δ i x))⟩
  fan σ := radial (shrink a t (σ (.single 0)))
  contract := by
    intro n σ _
    let c := shrink a t (σ (.single 0))
    let p (y : D m) := ∀ b, (∀ x, Near r (shrink a t (σ x)) b) → Near (2*r) y b
    have hc : p c := fun b hb ↦ (hb (.single 0)).mono (by linarith)
    refine ⟨hc, fun τ hτ ↦ ⟨radial_good _ _, ?_⟩⟩
    exact (radial c).cone_range (p := p) (radial_good _ _) hc
      fun t x b hb ↦ (hc b hb).path (hτ x b hb) t

lemma push_zero_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X,Y)) :
    push f (n := 0) = push g := by
  apply LinearMap.ext
  intro z
  have e (σ : Simplex X 0) : f.comp σ = g.comp σ := by ext x; exact isEmptyElim x
  rw [expand z]; simp only [map_sum, map_smul, push_pt, e]

lemma step_fill (a : D m) (hr : 0 < r) {t u : I} (ht : |u.val-t.val| ≤ r)
    {z : Ch (D m) (n+1)} (hz : On (Mesh r) z) (hc : d z = 0) :
    ∃ w : Ch (D m) (n+2), d w = push (shrink a u) z - push (shrink a t) z ∧
      On (Mesh (4*r)) w := by
  let A := fun n ↦ push (n := n) (shrink a u) - push (shrink a t)
  let U := tube a t hr
  have h0 : A 0 = 0 := sub_eq_zero.mpr (push_zero_eq _ _)
  have hd {j : ℕ} (σ : Simplex (D m) (j+1)) (_ : U.allowed σ) :
      d (A _ (pt σ)) = A _ (d (pt σ)) := by
    simp only [A, LinearMap.sub_apply, map_sub, d_push]
  have ha {j : ℕ} (σ : Simplex (D m) j) (_ : U.allowed σ) :
      On (Inside (U.region σ)) (A _ (pt σ)) := by
    simp only [A, LinearMap.sub_apply, push_pt]
    refine On.sub (On.atom ?_) (On.atom ?_)
    · exact fun x b hb ↦ ((near_time a (σ x) ht).add (hb x)).mono (by linarith)
    · exact fun x b hb ↦ (hb x).mono (by linarith)
  obtain ⟨H, hH, he⟩ := U.homotopy A h0 hd ha (n+1)
  refine ⟨H z, he z hz hc, hz.map H ?_⟩
  intro σ hσ
  refine (hH σ hσ).mono ?_
  intro τ hτ x y
  have e (w) : Near (2*r) (τ w) (shrink a t (σ (.single 0))) :=
    hτ w _ (fun v ↦ (hσ v (.single 0)).shrink_same a t)
  exact ((e x).add (e y).symm).mono (by linarith)

lemma small_fill (a : D m) (hr : 0 < r) {z : Ch (D m) (n+1)} (hz : On (Mesh r) z)
    (hc : d z = 0) : ∃ w : Ch (D m) (n+2), d w = z ∧ On (Mesh (4*r)) w := by
  let T (k : ℕ) : I := ⟨min 1 (k*r), le_min zero_le_one (by positivity), min_le_left _ _⟩
  have aux (k : ℕ) : ∃ w : Ch (D m) (n+2), d w = push (shrink a (T k)) z ∧
      On (Mesh (4*r)) w := by
    induction k with
    | zero =>
      let q := push (shrink a (T 0)) z
      have hq : On (fun τ ↦ ∀ x, τ x = a) q := by
        refine hz.map _ ?_
        intro σ _
        rw [push_pt]
        refine On.atom fun x ↦ ?_
        rw [show T 0 = 0 from Subtype.ext (by simp [T])]
        exact (radial a).start _
      refine ⟨(radial a).lift q, ?_, hq.map _ ?_⟩
      · apply Fan.fill
        · change d (push _ z) = 0
          rw [d_push, hc, map_zero]
        · exact fun _ _ ↦ radial_good _ _
      · intro σ hs
        rw [Fan.lift_pt]
        have he : ∀ x, (radial a).cone σ x = a := by
          refine (radial a).cone_range (p := (· = a)) (radial_good _ _) rfl ?_
          intro t y
          rw [hs y]
          ext i; rw [w_radial]; ring
        refine On.atom fun x y i ↦ ?_
        rw [he, he, sub_self, abs_zero]; positivity
    | succ k ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      have ht : |(T (k+1)).val - (T k).val| ≤ r := by
        simp only [T, Nat.cast_add, Nat.cast_one, add_mul, one_mul, abs_le]
        constructor <;> simp only [min_def] <;> split_ifs <;> linarith
      obtain ⟨w,hw,hw'⟩ := step_fill a hr ht hz hc
      refine ⟨w - (-1 : ℤ) • v, ?_, hw'.sub (hv'.smul _)⟩
      simp [hw, hv]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  obtain ⟨w,hw,hw'⟩ := aux k
  have ht : T k = 1 := Subtype.ext (min_eq_left (le_of_lt ((div_lt_iff₀ hr).mp hk)))
  have e (σ : Simplex (D m) (n+1)) : (shrink a 1).comp σ = σ := by
    ext1 x; exact (radial a).stop _
  refine ⟨w, hw.trans ?_, hw'⟩
  rw [ht, expand z]; simp only [map_sum, map_smul, push_pt, e]

end SemialgebraicTriangulation.Chains
