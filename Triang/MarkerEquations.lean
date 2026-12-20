import Triang.LinearMarkers

/-! Polynomial coordinates for the shared markers. The last p coordinates
allow padding to an arbitrary ambient dimension. The graph coordinates r
keep the products uᵢ rᵢ quadratic. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Lower.Quadratic

abbrev Vars (q l p : ℕ) := Fin q ⊕ Fin q ⊕ Fin l ⊕ Fin l ⊕ Fin (5*l) ⊕ Fin p
abbrev Rows (q l p : ℕ) :=
  Fin q ⊕ Fin l ⊕ Fin l ⊕ Fin l ⊕ Fin (5*l) ⊕ Unit ⊕ Fin p

variable {q k l p m : ℕ}
open Sum

def Z (E : Vars q l p ≃ Fin m) (a : Fin q) := E (inl a)
def W (E : Vars q l p ≃ Fin m) (a : Fin q) := E (inr (inl a))
def R (E : Vars q l p ≃ Fin m) (i : Fin l) := E (inr (inr (inl i)))
def U (E : Vars q l p ≃ Fin m) (i : Fin l) := E (inr (inr (inr (inl i))))
def Y (E : Vars q l p ≃ Fin m) (j : Fin (5*l)) := E (inr (inr (inr (inr (inl j)))))
def extra (E : Vars q l p ≃ Fin m) (j : Fin p) := E (inr (inr (inr (inr (inr j)))))

variable (E : Vars q l p ≃ Fin m)

def system (P : Fin l → Poly q) : Rows q l p → Poly m
  | inl a => X (Z E a)^2 + X (W E a)^2 - 1
  | inr (inl i) => C 4 * X (R E i) - rename (Z E) (P i)
  | inr (inr (inl i)) => X (U E i) * X (R E i)
  | inr (inr (inr (inl i))) => X (U E i) * ((∑ a, X (U E a)) - X (U E i))
  | inr (inr (inr (inr (inl j)))) =>
      X (Y E j) * (∑ i : Fin l with dim i ≤ j.val, X (U E i))
  | inr (inr (inr (inr (inr (inl _))))) =>
      ((∑ j, X (Y E j)^2) + (∑ i, X (U E i)^2)) - (∑ i, X (U E i))
  | inr (inr (inr (inr (inr (inr j))))) => X (extra E j)

lemma system_degree {P : Fin l → Poly q} (hd : ∀ i, (P i).totalDegree ≤ 2)
    (a) : (system E P a).totalDegree ≤ 2 := by
  have h1 (i : Fin m) : (X i : Poly m).totalDegree ≤ 1 := by simp
  have h2 (i : Fin m) : (X i ^ 2 : Poly m).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by simp)
  have hu (s : Finset (Fin l)) : (∑ i ∈ s, X (U E i) : Poly m).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ h1 _
  rcases a with a|i|i|i|j|_|j <;> simp only [system]
  · exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (h2 _) (h2 _))) (by simp))
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_rename_le _ _).trans (hd _)))
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h1 _)
      ((totalDegree_sub _ _).trans (max_le (hu _) (h1 _))))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h1 _) (hu _))
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (totalDegree_finsetSum_le fun _ _ ↦ h2 _)
        (totalDegree_finsetSum_le fun _ _ ↦ h2 _))) ((hu _).trans (by decide)))
  simp

def decode (v : RSpace m) : Raw q l := ((v ∘ Z E,v ∘ W E),v ∘ U E,v ∘ Y E)

def encode (P : Fin l → Poly q) (x : Raw q l) : RSpace m :=
  Sum.elim x.1.1 (Sum.elim x.1.2 (Sum.elim (values P x.1.1)
    (Sum.elim x.2.1 (Sum.elim x.2.2 0)))) ∘ E.symm

lemma decode_encode (P) (x) : decode E (encode E P x) = x := by
  simp [decode,encode,Function.comp_def,Z,W,U,Y]

lemma encode_decode (P) (v) (hr : v ∘ R E = values P (v ∘ Z E))
    (hp : ∀ j, v (extra E j) = 0) : encode E P (decode E v) = v := by
  funext a
  obtain ⟨a,rfl⟩ := E.surjective a
  rcases a with a|a|i|i|j|j <;> simp only [encode,decode,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,← hr]
  all_goals first | rfl | exact (hp _).symm

lemma decode_ct : Continuous (decode E) := by
  unfold decode
  simp only [Function.comp_def]
  fun_prop

lemma encode_ct (P) : Continuous (encode E P) := by
  refine continuous_pi fun i ↦ ?_
  obtain ⟨a,rfl⟩ := E.surjective i
  rcases a with a|a|i|i|j|j <;> simp only [encode,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,values,Pi.zero_apply]
  all_goals first | exact ((P i).continuous_eval.comp (continuous_fst.comp continuous_fst)).div_const 4
                  | fun_prop

lemma system_iff (P) (v) :
    (∀ a, eval v (system E P a) = 0) ↔
    (decode E v).1 ∈ torus q ∧ v ∘ R E = values P (v ∘ Z E) ∧
    equations (v ∘ R E) (v ∘ U E) (v ∘ Y E) ∧ ∀ j, v (extra E j) = 0 := by
  simp only [Sum.forall,system,map_sub,map_one,map_add,map_mul,map_pow,eval_X,eval_C,
    eval_rename,map_sum,sub_eq_zero,forall_const,decode,torus,mem_ofPred_eq,equations,
    Function.comp_apply,values,funext_iff]
  have he (i) : 4 * v (R E i) = eval (v ∘ Z E) (P i) ↔
      v (R E i) = eval (v ∘ Z E) (P i) / 4 := by constructor <;> intro h <;> linarith
  simp only [he,and_assoc]

def model (P : Fin l → Poly q) (b : Bool) :=
  {v | (∀ a, eval v (system E P a) = 0) ∧ cut b (decode E v)}

variable {E : Vars (k+7) l p ≃ Fin m} {P : Fin l → Poly (k+7)} {b : Bool}

lemma model_iff (h : Good P) (v) :
    v ∈ model E P b ↔ decode E v ∈ space b P ∧ encode E P (decode E v) = v := by
  have dummy (z) : ∃ i, values P z i = 0 := by
    obtain ⟨i,_,_,hi,_⟩ := h.dummy
    exact ⟨i,by simp [values,hi]⟩
  rw [model,mem_ofPred_eq,system_iff]
  constructor
  · rintro ⟨⟨ht,hr,he,hp⟩,hc⟩
    rw [hr,equations_iff (dummy _)] at he
    obtain ⟨i,hi⟩ := he
    exact ⟨mem_iUnion.mpr ⟨i,ht,hc,hi⟩,encode_decode E P v hr hp⟩
  rintro ⟨hx,hv⟩
  obtain ⟨i,ht,hc,hi⟩ := mem_iUnion.mp hx
  have hr : v ∘ R E = values P (v ∘ Z E) := by
    funext a
    exact (congrFun hv (R E a)).symm.trans (by simp [encode,R,decode])
  refine ⟨⟨ht,hr,?_,fun j ↦ ?_⟩,hc⟩
  · rw [hr,equations_iff (dummy _)]
    exact ⟨i,hi⟩
  exact (congrFun hv (extra E j)).symm.trans (by simp [encode,extra])

def modelEquiv (h : Good P) (E : Vars (k+7) l p ≃ Fin m) (b : Bool) :
    model E P b ≃ₜ space b P where
  toFun x := ⟨_,((model_iff h _).mp x.property).1⟩
  invFun x := ⟨encode E P x.val,(model_iff h _).mpr (by rw [decode_encode]; exact ⟨x.property,rfl⟩)⟩
  left_inv x := Subtype.ext ((model_iff h _).mp x.property).2
  right_inv x := Subtype.ext (decode_encode _ _ _)
  continuous_toFun := ((decode_ct E).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((encode_ct E P).comp continuous_subtype_val).subtype_mk _

lemma model_box (h : Good P) : model E P b ⊆ cube m := by
  intro v hv a
  obtain ⟨⟨ht,hr,_,hp⟩,_⟩ := (and_congr_left' (system_iff E P v)).mp hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((model_iff h _).mp hv).1
  have hs : sphere i (values P (v ∘ Z E)) (v ∘ U E) (v ∘ Y E) := hi.2.2
  have hz : v ∘ Z E ∈ cube (k+7) := proj_box ⟨_,ht⟩
  have he := hs.2.2.2
  have hn : 0 ≤ ∑ a, (v ∘ Y E) a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨a,rfl⟩ := E.surjective a
  rcases a with a|a|j|j|j|j
  · exact hz a
  · change |(decode E v).1.2 a| ≤ 1
    rw [abs_le]; constructor <;> nlinarith [ht a,sq_nonneg ((decode E v).1.1 a)]
  · change |(v ∘ R E) j| ≤ 1
    rw [hr]; exact h.box hz j
  · change |(v ∘ U E) j| ≤ 1
    by_cases hj : j = i
    · rw [hj,abs_le]; constructor <;> nlinarith
    rw [hs.2.1 _ hj]; norm_num
  · change |(v ∘ Y E) j| ≤ 1
    have hj := Finset.single_le_sum (f := fun a ↦ (v ∘ Y E) a ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((v ∘ U E) i - 1/2)]
  change |v (extra E j)| ≤ 1
  rw [hp]; norm_num

lemma model_hard (h : Good P) (n) (hn : 3+2*n ≤ k) :
    Hard n (model E P b) :=
  fun N K hf f ↦ space_hard h b n hn N K hf (f.trans (modelEquiv h E b))

end SemialgebraicTriangulation.Lower.Quadratic
