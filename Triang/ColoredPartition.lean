import Triang.Statements
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.BigOperators.Field

/-! A partition of unity on `ℝᵏ` with `k+1` colors, subordinate to a finite
open cover of a compact set, such that at every point at most one cell of
each color carries weight. This is the Ostrand-type covering dimension
statement used to encode a union of clauses by `k+1` weighted choices.

The cells of color `c` are the open cubes of the grid of mesh `h` shifted by
`c·h/(k+1)` in every coordinate, shrunk away from the grid walls. A
coordinate is close to a wall for at most one shift, so at every point some
color is away from all walls. No triangulation is needed. -/
noncomputable section
open Classical Set Filter Topology
namespace SemialgebraicTriangulation.Colored

variable {k : ℕ}

/-- A continuous bump on `[0,1]` vanishing near both ends. -/
def bump (η f : ℝ) : ℝ := max 0 (min (f - η) (1 - η - f))

lemma bump_nonneg (η f : ℝ) : 0 ≤ bump η f := le_max_left _ _

lemma bump_pos {η f : ℝ} : 0 < bump η f ↔ η < f ∧ f < 1 - η := by
  unfold bump
  constructor
  · intro h
    rcases le_or_gt (min (f - η) (1 - η - f)) 0 with h'|h'
    · rw [max_eq_left h'] at h; exact absurd h (lt_irrefl 0)
    · exact ⟨by linarith [min_le_left (f - η) (1 - η - f)],
        by linarith [min_le_right (f - η) (1 - η - f)]⟩
  · rintro ⟨h1,h2⟩
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

lemma continuous_bump (η : ℝ) : Continuous (bump η) := by
  unfold bump; fun_prop

variable (k) in
/-- The margin. It is below `1/(2(k+1))`. -/
def η : ℝ := 1 / (4 * (k+1))

lemma η_pos : 0 < η k := by unfold η; positivity

/-- Coordinates of a point in the grid of color `c`. -/
def coord (h : ℝ) (c : Fin (k+1)) (x : RSpace k) (m : Fin k) : ℝ :=
  x m / h - (c : ℝ) / (k+1)

/-- The weight of color `c`. -/
def weight (h : ℝ) (c : Fin (k+1)) (x : RSpace k) : ℝ :=
  ∏ m, bump (η k) (Int.fract (coord h c x m))

/-- The cell of color `c` containing a point. -/
def cell (h : ℝ) (c : Fin (k+1)) (x : RSpace k) : Fin k → ℤ :=
  fun m ↦ ⌊coord h c x m⌋

lemma weight_nonneg (h : ℝ) (c : Fin (k+1)) (x : RSpace k) : 0 ≤ weight h c x :=
  Finset.prod_nonneg fun _ _ ↦ bump_nonneg _ _

lemma continuous_coord (h : ℝ) (c : Fin (k+1)) (m : Fin k) :
    Continuous fun x : RSpace k ↦ coord h c x m := by
  unfold coord; fun_prop

lemma continuous_weight (h : ℝ) (c : Fin (k+1)) : Continuous (weight h c) := by
  have hb : Continuous (bump (η k) ∘ Int.fract) := by
    refine ContinuousOn.comp_fract'' (continuous_bump _).continuousOn ?_
    simp [bump]
  unfold weight
  exact continuous_finsetProd _ fun m _ ↦ hb.comp (continuous_coord h c m)

lemma weight_pos {h : ℝ} {c : Fin (k+1)} {x : RSpace k} :
    0 < weight h c x ↔ ∀ m, η k < Int.fract (coord h c x m) ∧
      Int.fract (coord h c x m) < 1 - η k := by
  unfold weight
  constructor
  · intro hp m
    by_contra hn
    have h0 : bump (η k) (Int.fract (coord h c x m)) = 0 :=
      le_antisymm (not_lt.mp (mt bump_pos.mp hn)) (bump_nonneg _ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ m) h0] at hp
    exact lt_irrefl 0 hp
  · intro hm
    exact Finset.prod_pos fun m _ ↦ bump_pos.mpr (hm m)

/-- A point close to a wall is close to an integer. -/
lemma near_int {w : ℝ} {e : ℝ} (hw : ¬ (e < Int.fract w ∧ Int.fract w < 1 - e)) :
    ∃ n : ℤ, |w - n| ≤ e := by
  rw [not_and_or,not_lt,not_lt] at hw
  rcases hw with hw|hw
  · refine ⟨⌊w⌋,?_⟩
    rw [abs_le]
    have := Int.fract_nonneg w
    constructor <;> simp only [Int.fract] at hw this ⊢ <;> linarith
  · refine ⟨⌊w⌋+1,?_⟩
    rw [abs_le]
    have := Int.fract_lt_one w
    push_cast
    constructor <;> simp only [Int.fract] at hw this ⊢ <;> linarith

/-- A real number is close to a wall of at most one of the shifted grids. -/
lemma bad_unique (v : ℝ) {c c' : Fin (k+1)}
    (hc : ¬ (η k < Int.fract (v - (c : ℝ) / (k+1)) ∧
      Int.fract (v - (c : ℝ) / (k+1)) < 1 - η k))
    (hc' : ¬ (η k < Int.fract (v - (c' : ℝ) / (k+1)) ∧
      Int.fract (v - (c' : ℝ) / (k+1)) < 1 - η k)) : c = c' := by
  obtain ⟨n,hn⟩ := near_int hc
  obtain ⟨n',hn'⟩ := near_int hc'
  have hN : (0 : ℝ) < k+1 := by positivity
  have hsum : |((c' : ℝ) - c) / (k+1) - (n - n')| ≤ 2 * η k := by
    have : ((c' : ℝ) - c) / (k+1) - (n - n') =
        (v - (c : ℝ)/(k+1) - n) - (v - (c' : ℝ)/(k+1) - n') := by ring
    rw [this,two_mul]
    exact (abs_sub _ _).trans (add_le_add hn hn')
  have h2 : 2 * η k * (k+1) = 1/2 := by unfold η; field_simp; ring
  have hlt : |((c' : ℝ) - c) - (k+1) * (n - n')| < 1 := by
    have e : ((c' : ℝ) - c) - (k+1) * (n - n') = (k+1) * (((c' : ℝ) - c) / (k+1) - (n - n')) := by
      field_simp
    rw [e,abs_mul,abs_of_pos hN]
    calc (k+1) * |((c' : ℝ) - c) / (k+1) - (n - n')| ≤ (k+1) * (2 * η k) :=
          mul_le_mul_of_nonneg_left hsum hN.le
      _ = 1/2 := by rw [mul_comm]; exact h2
      _ < 1 := by norm_num
  have hz : ((c' : ℤ) - c) - (k+1) * (n - n') = 0 := by
    have : |(((c' : ℤ) - c) - (k+1) * (n - n') : ℤ)| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  have hc1 := c.isLt
  have hc2 := c'.isLt
  rcases lt_trichotomy (n - n') 0 with h|h|h
  · nlinarith
  · apply Fin.ext
    rw [h,mul_zero,sub_zero,sub_eq_zero] at hz
    exact_mod_cast hz.symm
  · nlinarith

/-- Some color is away from all walls at every point. -/
lemma exists_pos (h : ℝ) (x : RSpace k) : ∃ c, 0 < weight h c x := by
  by_contra hn
  push Not at hn
  have hbad (c : Fin (k+1)) : ∃ m, ¬ (η k < Int.fract (coord h c x m) ∧
      Int.fract (coord h c x m) < 1 - η k) := by
    by_contra hall
    push Not at hall
    exact absurd (weight_pos.mpr fun m ↦ ⟨(hall m).1,(hall m).2⟩) (not_lt.mpr (hn c))
  choose m hm using hbad
  have hinj : Function.Injective m := by
    intro c c' he
    refine bad_unique (x (m c) / h) (hm c) ?_
    rw [he]
    exact hm c'
  have := Fintype.card_le_of_injective m hinj
  simp at this

/-- The cell is locally constant where the weight is positive. -/
lemma cell_eventually {h : ℝ} {c : Fin (k+1)} {x : RSpace k} (hx : 0 < weight h c x) :
    ∀ᶠ y in 𝓝 x, cell h c y = cell h c x := by
  have hm := weight_pos.mp hx
  have he : ∀ m, ∀ᶠ y in 𝓝 x, coord h c y m ∈
      Ioo (⌊coord h c x m⌋ : ℝ) (⌊coord h c x m⌋ + 1) := by
    intro m
    apply (continuous_coord h c m).continuousAt.preimage_mem_nhds
    apply Ioo_mem_nhds
    · have := (hm m).1
      have := η_pos (k := k)
      simp only [Int.fract] at *
      linarith
    · exact Int.lt_floor_add_one _
  filter_upwards [eventually_all.mpr he] with y hy
  funext m
  exact Int.floor_eq_iff.mpr ⟨(hy m).1.le,(hy m).2⟩

/-- Points in the same cell are close. -/
lemma dist_lt {h : ℝ} (hh : 0 < h) {c : Fin (k+1)} {x y : RSpace k}
    (he : cell h c x = cell h c y) : dist x y < h := by
  rw [dist_pi_lt_iff hh]
  intro m
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun he m)
  unfold coord at h1
  rw [Real.dist_eq]
  have e : x m / h - (c : ℝ) / (k+1) - (y m / h - (c : ℝ) / (k+1)) = (x m - y m) / h := by
    ring
  rw [e,abs_div,abs_of_pos hh,div_lt_one hh] at h1
  exact h1

/-- **Colored partition of unity.** For a compact set covered by finitely many
open sets there are `k+1` continuous weights summing to one and a choice of
cover element for each color, such that the weighted choice
`t a · (index + 1)` is continuous and a positive weight forces membership in
the chosen cover element. -/
theorem partition {S : Set (RSpace k)} (hS : IsCompact S) {M : ℕ} (hM : 0 < M)
    (V : Fin M → Set (RSpace k)) (hV : ∀ i, IsOpen (V i)) (hc : S ⊆ ⋃ i, V i) :
    ∃ (t : Fin (k+1) → RSpace k → ℝ) (I : Fin (k+1) → RSpace k → Fin M),
      (∀ a, Continuous (t a)) ∧
      (∀ a, Continuous fun x ↦ t a x * ((I a x : ℝ) + 1)) ∧
      (∀ a x, 0 ≤ t a x) ∧ (∀ x, ∑ a, t a x = 1) ∧
      (∀ a, ∀ x ∈ S, 0 < t a x → x ∈ V (I a x)) := by
  obtain ⟨δ,hδ,hL⟩ := lebesgue_number_lemma_of_metric hS hV hc
  have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  choose! L hL using hL
  let W (x : RSpace k) := ∑ c, weight δ c x
  have hW (x) : 0 < W x := by
    obtain ⟨c,hc⟩ := exists_pos δ x
    exact Finset.sum_pos' (fun c _ ↦ weight_nonneg _ _ _) ⟨c,Finset.mem_univ _,hc⟩
  have hWc : Continuous W := continuous_finsetSum _ fun c _ ↦ continuous_weight δ c
  let t (a : Fin (k+1)) (x : RSpace k) := weight δ a x / W x
  let J (a : Fin (k+1)) (n : Fin k → ℤ) : Fin M :=
    if hn : ∃ y ∈ S, 0 < weight δ a y ∧ cell δ a y = n then L hn.choose else ⟨0,hM⟩
  let I (a : Fin (k+1)) (x : RSpace k) := J a (cell δ a x)
  have ht (a) : Continuous (t a) :=
    (continuous_weight δ a).div hWc fun x ↦ (hW x).ne'
  have htpos {a x} : 0 < t a x ↔ 0 < weight δ a x := by
    simp only [t]
    exact ⟨fun h ↦ (div_pos_iff_of_pos_right (hW x)).mp h,fun h ↦ div_pos h (hW x)⟩
  have htnn (a x) : 0 ≤ t a x := div_nonneg (weight_nonneg _ _ _) (hW x).le
  refine ⟨t,I,ht,fun a ↦ ?_,htnn,fun x ↦ ?_,fun a x hx hp ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    rcases (weight_nonneg δ a x).lt_or_eq with hp|hz
    · have hev : (fun y ↦ t a y * ((I a y : ℝ) + 1)) =ᶠ[𝓝 x]
          fun y ↦ t a y * ((I a x : ℝ) + 1) := by
        filter_upwards [cell_eventually hp] with y hy
        simp only [I,hy]
      exact ((ht a).continuousAt.mul continuousAt_const).congr hev.symm
    · have ht0 : t a x = 0 := by simp only [t,← hz,zero_div]
      have hlim : Tendsto (t a) (𝓝 x) (𝓝 0) := ht0 ▸ (ht a).continuousAt
      show Tendsto _ (𝓝 x) (𝓝 (t a x * _))
      rw [ht0,zero_mul]
      refine squeeze_zero (fun y ↦ mul_nonneg (htnn a y) (by positivity))
        (fun y ↦ mul_le_mul_of_nonneg_left (show (I a y : ℝ) + 1 ≤ M by
          have := (I a y).isLt
          have : ((I a y : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
          exact this) (htnn a y)) ?_
      simpa using hlim.mul_const (M : ℝ)
  · simp only [t]
    rw [← Finset.sum_div]
    exact div_self (hW x).ne'
  · have hw := htpos.mp hp
    have hn : ∃ y ∈ S, 0 < weight δ a y ∧ cell δ a y = cell δ a x := ⟨x,hx,hw,rfl⟩
    have hI : I a x = L hn.choose := by simp only [I,J,hn,↓reduceDIte]
    obtain ⟨hyS,-,hyc⟩ := hn.choose_spec
    rw [hI]
    apply hL _ hyS
    rw [Metric.mem_ball]
    exact dist_lt hδ hyc.symm

end SemialgebraicTriangulation.Colored
