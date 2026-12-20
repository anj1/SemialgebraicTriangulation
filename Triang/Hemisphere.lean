import Triang.Quartic

/-! A contractible example with a single conjunction of weak quadratic
inequalities. The graph of the positive square root represents the cube. -/
noncomputable section
open Classical Set MvPolynomial ContinuousMap
namespace SemialgebraicTriangulation.Lower.Quadratic
variable {q k l p m : ℕ}

/-- Scale the horizontal coordinates by t and recover the vertical
coordinate on the half-sphere. This formula also fixes every idle tag. -/
def vertical (t u : ℝ) := 1/2 - Real.sqrt (1/4 - t^2 * (1/4 - (u-1/2)^2))

lemma quarter : Real.sqrt (1/4) = 1/2 := by
  rw [show (1:ℝ)/4 = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]

@[simp] lemma vertical_idle (t) : vertical t 0 = 0 := by
  unfold vertical
  rw [show (1:ℝ)/4 - (0-1/2)^2 = 0 by norm_num,mul_zero,sub_zero,quarter,sub_self]

lemma vertical_one {u} (hu : u ≤ 1/2) : vertical 1 u = u := by
  rw [vertical,one_pow,one_mul,sub_sub_cancel,Real.sqrt_sq_eq_abs,abs_of_nonpos (by linarith)]
  ring

def shrink (t : ℝ) (x : Raw q l) : Raw q l :=
  (x.1,fun j ↦ vertical t (x.2.1 j),t • x.2.2)

lemma shrink_mem {P : Fin l → Poly q} (x : space true P) (t : unitInterval) :
    shrink t.val x.val ∈ space true P := by
  obtain ⟨i,ht,hc,hr,hu,hy,he⟩ := mem_iUnion.mp x.property
  refine mem_iUnion.mpr ⟨i,ht,fun _ ↦ ⟨(hc rfl).1,fun a ↦ ?_⟩,hr,
    fun j hj ↦ by simp [shrink,hu j hj],fun a ha ↦ by simp [shrink,hy a ha],?_⟩
  · exact sub_le_self _ (Real.sqrt_nonneg _)
  change (vertical t.val (x.val.2.1 i) - 1/2)^2 + energy (t.val • x.val.2.2) = 1/4
  have he' : 1/4 - (x.val.2.1 i - 1/2)^2 = energy x.val.2.2 := by
    unfold energy; linarith
  have hsq : 0 ≤ 1/4 - t.val^2 * energy x.val.2.2 := by
    have hn : 0 ≤ energy x.val.2.2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [mul_le_of_le_one_left hn (show t.val^2 ≤ 1 by
      nlinarith [t.property.1,t.property.2]),sq_nonneg (x.val.2.1 i - 1/2)]
  rw [energy_scale,vertical,he',sub_right_comm,sub_self,zero_sub,neg_sq,Real.sq_sqrt hsq]
  ring

variable {P : Fin l → Poly (k+7)}

def ontoCube (P : Fin l → Poly (k+7)) : C(space true P, cube (k+7)) :=
  ⟨fun x ↦ ⟨x.val.1.1,proj_box ⟨_,(base_info x).1⟩⟩,by fun_prop⟩

def fromCube (h : Good P) : C(cube (k+7),space true P) :=
  ⟨sectionAt h true (fun _ ↦ true),sectionAt_ct _ _ _⟩

lemma shrink_zero (h : Good P) (x : space true P) :
    shrink 0 x.val = (fromCube h (ontoCube P x)).val := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
  · change x.val.1.2 = sheet (signsFor true (fun _ ↦ true)) x.val.1.1
    funext a
    have ha : 1 - x.val.1.1 a ^ 2 = x.val.1.2 a ^ 2 := by linarith [(base_info x).1 a]
    simp [sheet,signsFor,ha,Real.sqrt_sq_eq_abs,abs_of_nonneg (((base_info x).2 rfl).1 a)]
  · change (fun j ↦ vertical 0 (x.val.2.1 j)) = (0 : RSpace l)
    funext j; rw [vertical,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,quarter,sub_self]; rfl
  change (0:ℝ) • x.val.2.2 = 0
  exact zero_smul _ _

theorem half_contractible (h : Good P) : ContractibleSpace (space true P) := by
  have retract : (ContinuousMap.id (space true P)).Homotopic
      ((fromCube h).comp (ontoCube P)) := by
    let F (p : unitInterval × space true P) := shrink (unitInterval.symm p.1).val p.2.val
    have cf : Continuous F := by
      unfold F shrink vertical
      simp only [unitInterval.coe_symm_eq]; fun_prop
    refine ⟨⟨⟨fun p ↦ ⟨F p,shrink_mem _ _⟩,cf.subtype_mk _⟩,?_,?_⟩⟩
    · intro x
      apply Subtype.ext
      change shrink (1-0) x.val = x.val
      simp only [sub_zero,shrink,one_smul]
      exact Prod.ext rfl (Prod.ext (funext fun j ↦ vertical_one (((base_info x).2 rfl).2 j)) rfl)
    intro x
    apply Subtype.ext
    change shrink (1-1) x.val = _
    rw [sub_self]; exact shrink_zero h x
  have cv : Convex ℝ (cube (k+7)) := by
    have he : cube (k+7) = Icc (fun _ ↦ (-1:ℝ)) (fun _ ↦ 1) := by
      ext x
      exact ⟨fun hx ↦ ⟨fun i ↦ (abs_le.mp (hx i)).1,fun i ↦ (abs_le.mp (hx i)).2⟩,
        fun hx i ↦ abs_le.mpr ⟨hx.1 i,hx.2 i⟩⟩
    rw [he]; exact convex_Icc _ _
  have := cv.contractibleSpace ⟨0,fun i ↦ by simp⟩
  obtain ⟨z,hz⟩ := ((id_nullhomotopic (cube (k+7))).comp_left (ontoCube P)).comp_right (fromCube h)
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨z,retract.trans hz⟩

/-- One clause with two weak inequalities per equation, plus one
inequality for each base circle and one for each sphere. -/
abbrev Tests (q l p : ℕ) := Rows q l p ⊕ Rows q l p ⊕ Fin q ⊕ Fin l

def weak (E : Vars q l p ≃ Fin m) (P : Fin l → Poly q) : Tests q l p → Poly m
  | .inl i => system E P i
  | .inr (.inl i) => -system E P i
  | .inr (.inr (.inl a)) => X (W E a)
  | .inr (.inr (.inr i)) => C (1/2) - X (U E i)

def conjunction {A : Type} [Fintype A] (f : A → Poly m) : ClosedFormula m :=
  ⟨[Finset.univ.toList.map (fun a ↦ .ge (f a))]⟩

lemma conjunction_iff {A : Type} [Fintype A] (f : A → Poly m) (v) :
    v ∈ (conjunction f).realization ↔ ∀ a, 0 ≤ eval v (f a) := by
  simp [conjunction,ClosedFormula.realization,ClosedAtom.Holds]

lemma conjunction_bounds {A : Type} [Fintype A] (f : A → Poly m)
    (hd : ∀ a, (f a).totalDegree ≤ 2) :
    (conjunction f).size ≤ Fintype.card A * 2 + 2 ∧
    ∀ g ∈ (conjunction f).polys, g.totalDegree ≤ 2 := by
  have hs : (conjunction f).polys ⊆ Finset.univ.image f := by
    intro g hg
    simpa [conjunction,ClosedFormula.polys,ClosedAtom.poly,Function.comp_def] using hg
  have hg (g) (h : g ∈ (conjunction f).polys) : g.totalDegree ≤ 2 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (hs h)
    exact hd a
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul ((Finset.card_le_card hs).trans
    (Finset.card_image_le.trans (by simp))) (max_le (by decide) (Finset.sup_le_iff.mpr hg))) 2,hg⟩

lemma weak_degree (E : Vars (k+7) l p ≃ Fin m) (h : Good P) (a) :
    (weak E P a).totalDegree ≤ 2 := by
  rcases a with a|a|a|a <;> simp only [weak]
  · exact system_degree _ h.degree _
  · simpa using system_degree E h.degree a
  · simp
  exact (totalDegree_sub _ _).trans (by simp)

lemma weak_model (E : Vars q l p ≃ Fin m) (P : Fin l → Poly q) :
    (conjunction (weak E P)).realization = model E P true := by
  ext v
  rw [conjunction_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ le_antisymm ?_ (h (.inl i)),fun _ ↦ ⟨fun a ↦ ?_,fun i ↦ ?_⟩⟩
    · simpa only [weak,map_neg,neg_nonneg] using h (.inr (.inl i))
    · simpa only [decode,Function.comp_apply,weak,eval_X] using h (.inr (.inr (.inl a)))
    · simpa only [decode,Function.comp_apply,weak,map_sub,eval_C,eval_X,sub_nonneg] using h (.inr (.inr (.inr i)))
  rintro ⟨h,hc⟩ (i|i|a|i)
  · exact (h i).ge
  · simp only [weak,map_neg,neg_nonneg]; exact (h i).le
  · rw [weak,eval_X]; exact (hc rfl).1 a
  · rw [weak,map_sub,eval_C,eval_X,sub_nonneg]; exact (hc rfl).2 i

theorem contractible_inputs (n : ℕ) :
    ∃ φ : ClosedFormula (88*n+279), φ.clauses.length = 1 ∧ φ.size ≤ 420*n+1324 ∧
      (∀ g ∈ φ.polys, g.totalDegree ≤ 2) ∧ φ.realization ⊆ cube _ ∧
      IsCompact φ.realization ∧ ContractibleSpace φ.realization ∧ Hard n φ.realization := by
  obtain ⟨P,h⟩ := exists_good (3+2*n) (12*n+37) (by omega)
  let E := coordinates n 0
  obtain ⟨hs,hd⟩ := conjunction_bounds _ (weak_degree E h)
  have hb : (conjunction (weak E P)).realization ⊆ cube _ := by
    rw [weak_model]; exact model_box h
  refine ⟨conjunction (weak E P),rfl,hs.trans ?_,hd,hb,compact_of_box ?_ hb,?_⟩
  · simp only [Tests,Rows,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  · have he : (conjunction (weak E P)).realization =
        ⋂ a, {v | 0 ≤ eval v (weak E P a)} := by ext v; simp [conjunction_iff]
    rw [he]
    exact isClosed_iInter fun a ↦ isClosed_le continuous_const (weak E P a).continuous_eval
  rw [weak_model]
  exact ⟨(modelEquiv h E true).contractibleSpace_iff.mpr (half_contractible h),
    model_hard h n le_rfl⟩

end SemialgebraicTriangulation.Lower.Quadratic
