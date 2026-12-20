import Triang.MarkerCharts

/-! The finite invariant set on the shared markers. At the common pole,
project along any continuous section of the base. The half version uses
only the positive section. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Lower.Quadratic
variable {k q l : ℕ}

lemma sparse_of {p : Poly q} (A : Finset (Fin q)) (ha : A.card ≤ 4)
    (h : ∀ x y : RSpace q, (∀ a ∈ A, x a = y a) → eval x p = eval y p) :
    Sparse p := by
  refine ⟨Aᶜ,by rw [Finset.card_compl,Fintype.card_fin]; omega,fun x y he ↦
    h x y fun a ha ↦ he a (by simpa)⟩

lemma mark_sparse (p) (hp : p ∈ marks k) : Sparse p := by
  have four (a b c d : Fin (k+7)) : ({a,b,c,d} : Finset _).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h <;>
      exact sparse_of {i} (by simp) fun x y he ↦ by simp [he i (by simp)]
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨⟨a,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    let u := Fin.natAdd k (Fin.castAdd 3 a)
    let v := Fin.natAdd k (4 : Fin 7)
    let w := Fin.castAdd 7 j
    refine sparse_of _ (four u v w w) fun x y he ↦ ?_
    simp only [copyTest,aux,map_sub,map_mul,eval_X]
    rw [he u (by simp),he v (by simp),he w (by simp)]
  let r (a : Fin 7) := Fin.natAdd k a
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · refine sparse_of _ (four (r 5) (r 0) (r 0) (r 0)) fun x y he ↦ ?_
    simp only [squareA,aux,map_sub,map_pow,eval_X]
    rw [he (r 5) (by simp),he (r 0) (by simp)]
  · refine sparse_of _ (four (r 6) (r 1) (r 1) (r 1)) fun x y he ↦ ?_
    simp only [squareB,aux,map_sub,map_pow,eval_X]
    rw [he (r 6) (by simp),he (r 1) (by simp)]
  refine sparse_of _ (four (r 5) (r 6) (r 3) (r 2)) fun x y he ↦ ?_
  simp only [relation,aux,map_sub,map_mul,map_add,eval_X]
  rw [he (r 5) (by simp),he (r 6) (by simp),he (r 3) (by simp),he (r 2) (by simp)]

lemma mark_bound {x : RSpace (k+7)} (hx : x ∈ cube (k+7)) (p) (hp : p ∈ marks k) :
    |eval x p| ≤ 4 := by
  have prod (a b) : |x a * x b| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hx b)
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    · rw [eval_X]; linarith [hx i]
    rw [map_sub,eval_X,map_one]; exact (abs_sub _ _).trans (by simpa using (show |x i|+1 ≤ 4 by linarith [hx i]))
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    simp only [copyTest,aux,map_sub,map_mul,eval_X]
    exact (abs_sub _ _).trans ((add_le_add (hx _) (prod _ _)).trans (by norm_num))
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · simp only [squareA,aux,map_sub,map_mul,eval_X,sq]
    exact (abs_sub _ _).trans ((add_le_add (hx _) (prod _ _)).trans (by norm_num))
  · simp only [squareB,aux,map_sub,map_mul,eval_X,sq]
    exact (abs_sub _ _).trans ((add_le_add (hx _) (prod _ _)).trans (by norm_num))
  simp only [relation,aux,map_sub,map_mul,map_add,eval_X,sub_mul,add_mul]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (prod _ _) (prod _ _))) (prod _ _)))
      (prod _ _)).trans (by norm_num))

structure Good (P : Fin l → Poly (k+7)) : Prop where
  dummy : ∃ i j, i ≠ j ∧ P i = 0 ∧ P j = 0
  all : ∀ p ∈ marks k, ∃ i, P i = p
  only : ∀ i, P i = 0 ∨ P i ∈ marks k

lemma exists_good (k l : ℕ) (hl : 6*k + 19 ≤ l) : ∃ P : Fin l → Poly (k+7), Good P := by
  have h : (marks k).card + 2 ≤ l := by have := count k; omega
  let P (i : Fin l) := if hi : i.val < (marks k).card + 2 then
    labelsFor _ (marks k) ⟨i.val,hi⟩ else 0
  have he (i : Fin ((marks k).card+2)) : P (i.castLE h) = labelsFor _ (marks k) i :=
    dite_eq_left i.isLt
  have hc := completeFor _ (marks k)
  refine ⟨P,?_,?_,?_⟩
  · obtain ⟨i,j,hn,hi,hj⟩ := hc.dummy
    exact ⟨_,_,fun e ↦ hn (Fin.ext (congrArg (fun z : Fin l ↦ z.val) e : i.val = j.val)),(he i).trans hi,(he j).trans hj⟩
  · intro p hp
    obtain ⟨i,hi⟩ := hc.all p hp
    exact ⟨_,(he i).trans hi⟩
  intro i
  unfold P; split
  · suffices ∀ a, labelsFor _ (marks k) a = 0 ∨ labelsFor _ (marks k) a ∈ marks k from this _
    intro a
    cases a using Fin.cases with
    | zero => exact Or.inl rfl
    | succ a =>
      cases a using Fin.cases with
      | zero => exact Or.inl rfl
      | succ a =>
        simp only [labelsFor,Fin.cons_succ]
        exact Or.inr ((marks k).equivFin.symm a).property
  exact Or.inl rfl

variable {P : Fin l → Poly (k+7)} {b : Bool}

lemma Good.sparse (h : Good P) (i) : Sparse (P i) := by
  rcases h.only i with hi|hi
  · rw [hi]; exact sparse_of ∅ (by simp) fun _ _ _ ↦ by simp
  exact mark_sparse _ hi

lemma Good.degree (h : Good P) (i) : (P i).totalDegree ≤ 2 := by
  rcases h.only i with hi|hi
  · simp [hi]
  exact Quadratic.degree _ hi

lemma Good.box (h : Good P) {z} (hz : z ∈ cube (k+7)) : values P z ∈ cube l := by
  intro i
  simp only [values,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rcases h.only i with hi|hi
  · simp [hi]
  linarith [mark_bound hz _ hi]

def pole (x : Raw q l) := x.2.1 = 0 ∧ x.2.2 = 0

lemma pole_piece {P : Fin l → Poly q} {x : Raw q l} (hz : pole x) (ht : x.1 ∈ torus q)
    (hc : cut b x) (i : Fin l) : x ∈ piece b P i ↔ eval x.1.1 (P i) = 0 := by
  simp [piece,ht,hc,sphere,values,hz.1,hz.2]
  norm_num

lemma base_info {P : Fin l → Poly q} (x : space b P) : x.val.1 ∈ torus q ∧ cut b x.val := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  exact ⟨hi.1,hi.2.1⟩

lemma pole_image (h : Good P) (e : space b P ≃ₜ space b P) {x : space b P}
    (hx : pole x.val) : pole (e x).val := by
  obtain ⟨i,j,hij,hi,hj⟩ := h.dummy
  have hm (a : Fin l) (ha : P a = 0) : (e x).val ∈ piece b P a :=
    (preserved h.sparse e a x).mp ((pole_piece hx (base_info x).1 (base_info x).2 a).mpr
      (by rw [ha,map_zero]))
  exact common_pole hij (hm i hi).2.2 (hm j hj).2.2

def signsFor (b : Bool) (s : Fin q → Bool) (a : Fin q) := b || s a

def sectionAt (h : Good P) (b : Bool) (s : Fin (k+7) → Bool) (z : cube (k+7)) :
    space b P := by
  let p := lift (signsFor b s) z
  refine ⟨(p.val,0,0),?_⟩
  have hc : cut b (p.val, (0 : RSpace l), (0 : RSpace (5*l))) := by
    intro hb
    refine ⟨fun a ↦ ?_,fun i ↦ by simp⟩
    change 0 ≤ sheet (signsFor b s) z.val a
    simp [sheet,signsFor,hb,Real.sqrt_nonneg]
  obtain ⟨i,_,_,hi,_⟩ := h.dummy
  exact mem_iUnion.mpr ⟨i,(pole_piece ⟨rfl,rfl⟩ p.property hc i).mpr (by rw [hi,map_zero])⟩

lemma sectionAt_ct (h : Good P) (b s) : Continuous (sectionAt h b s) :=
  ((continuous_subtype_val.comp (lift_ct (signsFor b s))).prodMk
    (continuous_const.prodMk continuous_const)).subtype_mk _

lemma sectionAt_through (h : Good P) (x : space b P) (hx : pole x.val) :
    ∃ s, sectionAt h b s ⟨x.val.1.1,proj_box ⟨_,(base_info x).1⟩⟩ = x := by
  let s (a : Fin (k+7)) := decide (0 ≤ x.val.1.2 a)
  refine ⟨s,Subtype.ext (Prod.ext (Prod.ext rfl ?_) (Prod.ext hx.1.symm hx.2.symm))⟩
  change sheet (signsFor b s) x.val.1.1 = x.val.1.2
  have he : signsFor b s = s := by
    funext a
    by_cases hb : b = true
    · simp [signsFor,s,hb,((base_info x).2 hb).1 a]
    simp [signsFor,hb]
  rw [he]
  funext a
  have ha : 1 - x.val.1.1 a^2 = x.val.1.2 a^2 := by linarith [(base_info x).1 a]
  simp only [sheet,ha,Real.sqrt_sq_eq_abs,s,decide_eq_true_eq]
  split_ifs with ht
  · exact abs_of_nonneg ht
  rw [abs_of_neg (lt_of_not_ge ht),neg_neg]

def induced (h : Good P) (e : space b P ≃ₜ space b P) (s : Fin (k+7) → Bool)
    (z : RSpace (k+7)) :=
  if hz : z ∈ cube (k+7) then (e (sectionAt h b s ⟨z,hz⟩)).val.1.1 else 0

lemma induced_preserves (h : Good P) (e : space b P ≃ₜ space b P) (s) :
    Preserves (induced h e s) (marks k) := by
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    have ct : Continuous (fun x : space b P ↦ x.val.1.1) := by fun_prop
    exact (ct.comp (e.continuous.comp (sectionAt_ct h b s))).congr fun z ↦
      by simp [Set.domRestrict,induced,z.property]
  · intro z hz
    rw [induced,dite_eq_left hz]
    exact proj_box ⟨_,(base_info (e (sectionAt h b s ⟨z,hz⟩))).1⟩
  intro z hz p hp
  obtain ⟨i,rfl⟩ := h.all p hp
  let x := sectionAt h b s ⟨z,hz⟩
  have hx : pole x.val := ⟨rfl,rfl⟩
  rw [induced,dite_eq_left hz]
  exact (pole_piece hx (base_info x).1 (base_info x).2 i).symm.trans
    ((preserved h.sparse e i x).trans
      (pole_piece (pole_image h e hx) (base_info (e x)).1 (base_info (e x)).2 i))

def Hard (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
    (K.space ≃ₜ X) → 2^(2^n) ≤ K.vertices.ncard

theorem space_hard (h : Good P) (b : Bool) (n : ℕ) (hn : 3+2*n ≤ k) :
    Hard n (space b P) := by
  intro N K hf e
  obtain ⟨T,ht,hb,hg⟩ := forced_marks n hn
  let a (v : (Fin (k+7) → Bool) × T) := sectionAt h b v.1 ⟨v.2.val,hb _ v.2.property⟩
  let pr (x : space b P) := x.val.1.1
  have he : pr '' range a = (T : Set (RSpace (k+7))) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩; exact v.2.property
    intro z hz
    exact ⟨_,mem_range_self (f := a) (fun _ ↦ true,⟨z,hz⟩),rfl⟩
  have hl := ncard_image_le (f := pr) (finite_range a)
  rw [he,ncard_coe_finset,ht] at hl
  refine hl.trans (invariant_bound hf e _ (finite_range a) ?_)
  rintro g _ ⟨⟨s,z⟩,rfl⟩
  have hi (y) (hy : y ∈ cube (k+7)) :
      ∃ r, Preserves r (marks k) ∧ r (induced h g s y) = y := by
    let x := sectionAt h b s ⟨y,hy⟩
    obtain ⟨s',hs'⟩ := sectionAt_through h (g x) (pole_image h g (x := x) ⟨rfl,rfl⟩)
    refine ⟨_,induced_preserves h g.symm s',?_⟩
    have eq : induced h g s y = (g x).val.1.1 := dite_eq_left hy
    have hy' : (g x).val.1.1 ∈ cube (k+7) := proj_box ⟨_,(base_info (g x)).1⟩
    rw [eq,induced,dite_eq_left hy',hs',g.symm_apply_apply]
    rfl
  have hz := hg _ (induced_preserves h g s) hi z.val z.property
  rw [induced,dite_eq_left (hb z.val z.property)] at hz
  obtain ⟨t,ht'⟩ := sectionAt_through h (g (a (s,z))) (pole_image h g (x := a (s,z)) ⟨rfl,rfl⟩)
  exact ⟨(t,⟨_,hz⟩),ht'⟩

end SemialgebraicTriangulation.Lower.Quadratic
