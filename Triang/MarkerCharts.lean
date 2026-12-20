import Triang.Torus
import Triang.SharedSpheres
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Local dimensions for the shared sphere construction. In the half version
take the upper semicircle in each base factor and the half of each marker
containing its pole. Both versions use the same projection charts. -/
noncomputable section
open Classical Set MvPolynomial Filter Topology Metric
namespace SemialgebraicTriangulation.Lower.Quadratic

abbrev Raw (q l : ℕ) := (RSpace q × RSpace q) × RSpace l × RSpace (5*l)

variable {q l : ℕ}

def values (P : Fin l → Poly q) (z : RSpace q) : RSpace l :=
  fun i ↦ eval z (P i) / 4

def cut (b : Bool) (x : Raw q l) : Prop :=
  b = true → (∀ a, 0 ≤ x.1.2 a) ∧ ∀ i, x.2.1 i ≤ 1/2

def piece (b : Bool) (P : Fin l → Poly q) (i : Fin l) : Set (Raw q l) :=
  {x | x.1 ∈ torus q ∧ cut b x ∧ sphere i (values P x.1.1) x.2.1 x.2.2}

def space (b : Bool) (P : Fin l → Poly q) := ⋃ i, piece b P i

def Sparse (p : Poly q) : Prop :=
  ∃ F : Finset (Fin q), q ≤ F.card + 4 ∧
    ∀ x y : RSpace q, (∀ a ∉ F, x a = y a) → eval x p = eval y p

variable {b : Bool} {P : Fin l → Poly q}

lemma piece_closed (b : Bool) (P : Fin l → Poly q) (i : Fin l) :
    IsClosed (piece b P i) := by
  unfold piece torus cut sphere values
  simp only [mem_ofPred_eq]
  simp only [ofPred_and,ofPred_forall]
  repeat' first
    | apply IsClosed.inter
    | apply isClosed_iInter; intro _
    | apply isClosed_eq
    | apply isClosed_le
  all_goals first | exact ((P i).continuous_eval.comp (continuous_fst.comp continuous_fst)).div_const 4
                  | fun_prop

lemma insert_open {m : ℕ} {O : Set (RSpace m)} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ f : RSpace m → RSpace m, Continuous f ∧ Function.Injective f ∧ ∀ z, f z ∈ O := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hx
  let f (z : RSpace m) (a : Fin m) := x a + ε/2 * Layout.squash (z a)
  refine ⟨f,continuous_pi fun a ↦ ?_,fun z w h ↦ ?_,fun z ↦ he ?_⟩
  · unfold f Layout.squash
    fun_prop (disch := intro; positivity)
  · funext a
    exact Layout.squash_inj (mul_left_cancel₀ (by positivity : ε/2 ≠ 0)
      (add_left_cancel (congrFun h a)))
  apply (dist_pi_lt_iff hε).mpr
  intro a
  unfold f
  rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < ε/2)]
  nlinarith [Layout.squash_bound (z a)]

def energy {d : ℕ} (y : RSpace d) := ∑ j, y j ^ 2

lemma energy_scale {d : ℕ} (t : ℝ) (y : RSpace d) :
    energy (t • y) = t^2 * energy y := by
  simp [energy,Finset.mul_sum,mul_pow]

lemma energy_ct (d : ℕ) : Continuous (@energy d) := by unfold energy; fun_prop

lemma energy_pos {d : ℕ} {y : RSpace d} (h : y ≠ 0) : 0 < energy y := by
  have hn : 0 ≤ energy y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine hn.lt_of_ne fun e ↦ h ?_
  funext a
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg (y j))).mp e.symm a (Finset.mem_univ _))

def expand (i : Fin l) (v : RSpace (dim i)) : RSpace (5*l) :=
  fun j ↦ if h : j.val < dim i then v ⟨j.val,h⟩ else 0

def idx (i : Fin l) (j : Fin (dim i)) : Fin (5*l) :=
  j.castLE (by unfold dim; omega)

@[simp] lemma expand_idx (i : Fin l) (v) (j) : expand i v (idx i j) = v j :=
  dite_eq_left j.isLt

def stitch (F : Finset (Fin q)) (x : RSpace q) (v : RSpace F.card) : RSpace q :=
  fun a ↦ if h : a ∈ F then v (F.equivFin ⟨a,h⟩) else x a

@[simp] lemma stitch_free (F : Finset (Fin q)) (x v) (a : Fin F.card) :
    stitch F x v (F.equivFin.symm a).val = v a := by
  simp [stitch]

def front (F : Finset (Fin q)) (i : Fin l) (x : Raw q l)
    (v : RSpace (F.card + dim i)) : RSpace q :=
  stitch F x.1.1 (base _ _ v)

def tailY (F : Finset (Fin q)) (i : Fin l) (v : RSpace (F.card + dim i)) :=
  expand i fun j ↦ v (Fin.natAdd F.card j)

lemma front_ct (F : Finset (Fin q)) (i : Fin l) (x : Raw q l) :
    Continuous (front F i x) := by
  refine continuous_pi fun a ↦ ?_
  unfold front stitch base; split <;> fun_prop

lemma tailY_ct (F : Finset (Fin q)) (i : Fin l) : Continuous (tailY F i) := by
  refine continuous_pi fun a ↦ ?_
  unfold tailY expand; split <;> fun_prop

def branch (t : ℝ) (z : ℝ) := if t ≤ 0 then -Real.sqrt z else Real.sqrt z

lemma branch_sq (t : ℝ) : branch t (t^2) = t := by
  rw [branch,Real.sqrt_sq_eq_abs]
  split_ifs with h
  · rw [abs_of_nonpos h,neg_neg]
  · exact abs_of_pos (by linarith)

lemma sq_branch (t : ℝ) {z : ℝ} (hz : 0 ≤ z) : (branch t z)^2 = z := by
  unfold branch; split <;> simp [Real.sq_sqrt hz]

def chart (F : Finset (Fin q)) (i : Fin l) (x : Raw q l)
    (v : RSpace (F.card + dim i)) : Raw q l :=
  ((front F i x v, fun a ↦ -branch (-x.1.2 a) (1 - front F i x v a ^ 2)),
    (fun j ↦ if j = i then 1/2 + branch (x.2.1 i - 1/2) (1/4 - energy (tailY F i v)) else 0),
    tailY F i v)

lemma chart_ct (F : Finset (Fin q)) (i : Fin l) (x : Raw q l) :
    Continuous (chart F i x) := by
  have cf := front_ct F i x
  have cy := tailY_ct F i
  have ce := (energy_ct _).comp cy
  unfold chart
  refine (cf.prodMk (continuous_pi fun a ↦ ?_)).prodMk ((continuous_pi fun j ↦ ?_).prodMk cy)
  · unfold branch; split <;> fun_prop
  · unfold branch; split_ifs <;> fun_prop

lemma chart_inj (F : Finset (Fin q)) (i : Fin l) (x : Raw q l) :
    Function.Injective (chart F i x) := by
  intro v w h
  funext a
  cases a using Fin.addCases with
  | left a =>
    have he := congrArg (fun r : Raw q l ↦ r.1.1 (F.equivFin.symm a).val) h
    simpa only [chart,front,stitch_free,base] using he
  | right a =>
    have he := congrArg (fun r : Raw q l ↦ r.2.2 (idx i a)) h
    simpa only [chart,tailY,expand_idx] using he

def center (F : Finset (Fin q)) (i : Fin l) (x : Raw q l) : RSpace (F.card + dim i) :=
  Fin.append (fun a ↦ x.1.1 (F.equivFin.symm a).val) (fun a ↦ x.2.2 (idx i a))

variable {x : Raw q l} {i : Fin l}

lemma tail_center (F : Finset (Fin q)) (hx : x ∈ piece b P i) (t : ℝ) :
    tailY F i (t • center F i x) = t • x.2.2 := by
  funext a
  by_cases ha : a.val < dim i
  · simp only [tailY,expand,dite_eq_left ha,Pi.smul_apply,center,Fin.append_right]; rfl
  simp [tailY,expand,ha,hx.2.2.2.2.1 a (by omega)]

lemma chart_center (F : Finset (Fin q)) (hx : x ∈ piece b P i) :
    chart F i x (center F i x) = x := by
  have hf : front F i x (center F i x) = x.1.1 := by
    funext a
    unfold front stitch base center
    split <;> simp
  have hy : tailY F i (center F i x) = x.2.2 := by simpa using tail_center F hx 1
  have he : 1/4 - energy x.2.2 = (x.2.1 i - 1/2)^2 := by
    unfold energy; linarith [hx.2.2.2.2.2]
  unfold chart
  simp only [hf,hy,he,branch_sq]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
  · funext a
    have ha : 1 - x.1.1 a ^ 2 = (-x.1.2 a)^2 := by linarith [hx.1 a]
    simp only [ha,branch_sq,neg_neg]
  funext a
  by_cases ha : a = i
  · simp [ha]
  simp [ha,hx.2.2.2.1 a ha]

lemma chart_piece (F : Finset (Fin q)) (hx : x ∈ piece b P i)
    (hs : ∀ z w : RSpace q, (∀ a ∉ F, z a = w a) → eval z (P i) = eval w (P i))
    (v : RSpace (F.card + dim i)) (hv : ∀ a, |v (Fin.castAdd (dim i) a)| < 1)
    (hy : energy (tailY F i v) < 1/4) : chart F i x v ∈ piece b P i := by
  have hb (a) : 0 ≤ 1 - front F i x v a ^ 2 := by
    unfold front stitch base
    split_ifs with h
    · have hh := abs_lt.mp (hv (F.equivFin ⟨a,h⟩))
      nlinarith [hh.1,hh.2]
    nlinarith [hx.1 a,sq_nonneg (x.1.2 a)]
  have hp : values P (front F i x v) i = 0 := by
    unfold values
    rw [hs _ x.1.1 (fun a ha ↦ by simp [front,stitch,ha])]
    exact hx.2.2.1
  refine ⟨fun a ↦ ?_,fun h ↦ ⟨fun a ↦ ?_,fun j ↦ ?_⟩,hp,
    fun j hj ↦ by simp [chart,hj],fun j hj ↦ by simp [chart,tailY,expand,not_lt.mpr hj],?_⟩
  · simp only [chart,neg_sq,sq_branch _ (hb a)]
    ring
  · simp only [chart,branch,ite_eq_left (neg_nonpos.mpr ((hx.2.1 h).1 a))]
    simp
  · simp only [chart,branch,ite_eq_left (sub_nonpos.mpr ((hx.2.1 h).2 i))]
    split <;> linarith [Real.sqrt_nonneg (1/4-energy (tailY F i v))]
  simp only [chart,ite_true,add_sub_cancel_left,sq_branch _ (sub_nonneg.mpr hy.le)]
  unfold energy; ring

lemma patch (F : Finset (Fin q)) (hx : x ∈ piece b P i)
    (hs : ∀ z w : RSpace q, (∀ a ∉ F, z a = w a) → eval z (P i) = eval w (P i))
    {O : Set (Raw q l)} (ho : IsOpen O) (ho' : x ∈ O) :
    ∃ U : Set (RSpace (F.card + dim i)), IsOpen U ∧ U.Nonempty ∧
      ∀ v ∈ U, chart F i x v ∈ O ∩ piece b P i := by
  let U := chart F i x ⁻¹' O ∩
    {v : RSpace (F.card + dim i) | ∀ a, |v (Fin.castAdd (dim i) a)| < 1} ∩
    {v | energy (tailY F i v) < 1/4}
  refine ⟨U,IsOpen.inter ((ho.preimage (chart_ct F i x)).inter ?_)
    (isOpen_lt ((energy_ct _).comp (tailY_ct F i)) continuous_const),?_,
    fun v hv ↦ ⟨hv.1.1,chart_piece F hx hs v hv.1.2 hv.2⟩⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_lt (continuous_apply _).abs continuous_const
  have ct : Continuous (fun t : ℝ ↦ chart F i x (t • center F i x)) :=
    (chart_ct F i x).comp (continuous_id.smul continuous_const)
  have ev := (ct.tendsto' 1 x (by simpa using chart_center F hx)).eventually
    (ho.mem_nhds ho')
  obtain ⟨t,ht,h0,h1⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and
    ((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num) |>.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
  change t < 1 at h1
  refine ⟨t • center F i x,⟨ht,fun a ↦ ?_⟩,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,center,Fin.append_left,abs_mul,abs_of_pos h0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h0.le (proj_box ⟨_,hx.1⟩ _)) h1
  rw [mem_ofPred_eq,tail_center F hx,energy_scale]
  have he : energy x.2.2 ≤ 1/4 := by unfold energy; nlinarith [hx.2.2.2.2.2]
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

def part (b : Bool) (P : Fin l → Poly q) (i : Fin l) : Set (space b P) :=
  Subtype.val ⁻¹' piece b P i

lemma pure (hs : ∀ i, Sparse (P i)) (i : Fin l) (U : Set (space b P)) (ho : IsOpen U)
    (hn : (U ∩ part b P i).Nonempty) :
    ∃ V : Set (space b P), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ part b P i := by
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨x,hx,hi⟩ := hn
  obtain ⟨F,_,hf⟩ := hs i
  obtain ⟨W,hw,⟨v,hv⟩,hm⟩ := patch F (x := x.val) (P := P) (b := b) (i := i) hi hf hO hx
  let V := {z : space b P | z.val.2.1 i ≠ 0}
  have vo : IsOpen V := isOpen_ne_fun (by fun_prop) continuous_const
  refine ⟨_ ,ho.inter vo,?_,?_⟩
  · obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hw v hv
    let j : Fin (dim i) := ⟨0,by unfold dim; omega⟩
    let a := Fin.natAdd F.card j
    obtain ⟨w,hw',hp⟩ : ∃ w ∈ W, w a ≠ 0 := by
      by_cases he : v a = 0
      · refine ⟨fun r ↦ v r + ε/2,hball ?_,by simp [he,hε.ne']⟩
        apply (dist_pi_lt_iff hε).mpr
        intro r; rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]; linarith
      exact ⟨v,hv,he⟩
    obtain ⟨ho',ht⟩ := hm w hw'
    refine ⟨⟨_,mem_iUnion.mpr ⟨i,ht⟩⟩,ho',?_⟩
    change (chart F i x.val w).2.1 i ≠ 0
    intro hz
    have he := ht.2.2.2.2.2
    rw [hz] at he
    have hy : (chart F i x.val w).2.2 ≠ 0 := by
      intro e
      exact hp (by simpa only [chart,tailY,expand_idx,Pi.zero_apply] using congrFun e (idx i j))
    have := energy_pos hy
    unfold energy at this
    linarith
  rintro z ⟨hz,hv⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp z.property
  by_cases he : i = j
  · subst j; exact ⟨hz,hj⟩
  exact (hv (hj.2.2.2.1 i he)).elim

/-- A finite family of sign choices suffices to make the projection injective. -/
lemma signs {m : ℕ} {A : Type} [Finite A] (f : RSpace m → A → ℝ) (hf : Continuous f) :
    ∃ O : Set (RSpace m), IsOpen O ∧ O.Nonempty ∧
      ∀ v ∈ O, ∀ w ∈ O, ∀ a, (f v a)^2 = (f w a)^2 → f v a = f w a := by
  let C (s : A → Bool) := {v | ∀ a, f v a = if s a then |f v a| else -|f v a|}
  have hc (s) : IsClosed (C s) := by
    simp only [C,ofPred_forall]
    refine isClosed_iInter fun a ↦ isClosed_eq (by fun_prop) ?_
    split <;> fun_prop
  have hu : ⋃ s, C s = univ := by
    refine eq_univ_of_forall fun v ↦ mem_iUnion.mpr ⟨fun a ↦ decide (0 ≤ f v a),fun a ↦ ?_⟩
    simp only [decide_eq_true_eq]
    split_ifs with h
    · exact (abs_of_nonneg h).symm
    rw [abs_of_neg (lt_of_not_ge h),neg_neg]
  obtain ⟨s,hs⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  refine ⟨_,isOpen_interior,hs,fun v hv w hw a he ↦ ?_⟩
  exact (interior_subset hv a).trans (by
    rw [abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp he)]
    exact (interior_subset hw a).symm)

def read (i : Fin l) (x : Raw q l) : RSpace (q + dim i) :=
  Fin.append x.1.1 (fun j ↦ x.2.2 (idx i j))

def omitted (i : Fin l) (x : Raw q l) : Option (Fin q) → ℝ
  | none => x.2.1 i - 1/2
  | some a => x.1.2 a

lemma read_inj {x y : Raw q l} (hx : x ∈ piece b P i) (hy : y ∈ piece b P i)
    (hs : ∀ a, omitted i x a ^ 2 = omitted i y a ^ 2 → omitted i x a = omitted i y a)
    (hr : read i x = read i y) : x = y := by
  have h1 : x.1.1 = y.1.1 := by
    funext a; simpa only [read,Fin.append_left] using congrFun hr (Fin.castAdd _ a)
  have h2 : x.2.2 = y.2.2 := by
    funext a
    by_cases ha : a.val < dim i
    · simpa only [read,Fin.append_right,idx,Fin.castLE_mk,Fin.eta] using
        congrFun hr (Fin.natAdd q (⟨a.val,ha⟩ : Fin (dim i)))
    rw [hx.2.2.2.2.1 a (by omega),hy.2.2.2.2.1 a (by omega)]
  refine Prod.ext (Prod.ext h1 ?_) (Prod.ext ?_ h2)
  · funext a
    apply hs (some a)
    have he := hx.1 a
    rw [h1] at he
    simp only [omitted]; linarith [hy.1 a]
  funext a
  by_cases ha : a = i
  · subst a
    have he := hx.2.2.2.2.2
    rw [h2] at he
    have ht := hs none (by simp only [omitted]; linarith [hy.2.2.2.2.2])
    simpa [omitted] using ht
  rw [hx.2.2.2.1 a ha,hy.2.2.2.1 a ha]

lemma upper {m : ℕ} (g : RSpace m → Raw q l) (cg : Continuous g) (ig : Function.Injective g)
    (hg : ∀ z, g z ∈ piece b P i) : m ≤ q + dim i := by
  have cr : Continuous (fun x : Raw q l ↦ read i x) := by
    refine continuous_pi fun a ↦ ?_
    cases a using Fin.addCases <;> simp only [read,Fin.append_left,Fin.append_right] <;> fun_prop
  have co : Continuous (fun x : Raw q l ↦ omitted i x) := by
    refine continuous_pi fun a ↦ ?_
    cases a <;> simp only [omitted] <;> fun_prop
  obtain ⟨O,ho,hn,hs⟩ := signs _ (co.comp cg)
  obtain ⟨f,cf,hf,hm⟩ := insert_open ho hn
  exact dimension_le _ (cr.comp (cg.comp cf)) fun v w h ↦
    hf (ig (read_inj (hg _) (hg _) (hs _ (hm v) _ (hm w)) h))

lemma compare (hs : ∀ i, Sparse (P i)) (i j : Fin l) (e : space b P ≃ₜ space b P)
    (U : Set (space b P)) (ho : IsOpen U) (hn : U.Nonempty)
    (hi : U ⊆ part b P i) (hj : MapsTo e U (part b P j)) : i ≤ j := by
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨x,hx⟩ := hn
  obtain ⟨F,hF,hf⟩ := hs i
  obtain ⟨W,hw,hn',hm⟩ := patch F (x := x.val) (P := P) (b := b) (i := i) (hi hx) hf hO hx
  obtain ⟨f,cf,if',mf⟩ := insert_open hw hn'
  let g (v) : space b P := ⟨chart F i x.val (f v),mem_iUnion.mpr ⟨i,(hm _ (mf v)).2⟩⟩
  have cg : Continuous g := ((chart_ct _ _ _).comp cf).subtype_mk _
  have ig : Function.Injective g := fun _ _ h ↦
    if' (chart_inj _ _ _ (congrArg Subtype.val h))
  have hd := upper _ (continuous_subtype_val.comp (e.continuous.comp cg))
    (Subtype.val_injective.comp (e.injective.comp ig)) (P := P) (b := b) (i := j)
      (fun v ↦ hj (show g v ∈ _ from (hm _ (mf v)).1))
  unfold dim at hd
  omega

theorem preserved (hs : ∀ i, Sparse (P i)) (e : space b P ≃ₜ space b P)
    (i : Fin l) (x : space b P) : x ∈ part b P i ↔ e x ∈ part b P i := by
  have h := rigid (part b P) (fun a ↦ (piece_closed _ _ a).preimage continuous_subtype_val)
    (fun z ↦ by obtain ⟨i,hi⟩ := mem_iUnion.mp z.property; exact ⟨i,hi⟩) (pure hs) (compare hs)
  exact ⟨fun hx ↦ h e i hx,fun hx ↦ by simpa using h e.symm i hx⟩

end SemialgebraicTriangulation.Lower.Quadratic
