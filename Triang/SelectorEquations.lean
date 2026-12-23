import Triang.Statements
import Triang.Selector

/-! Quadratic equations for the selector space, including the intermediate
row entries, readout scalars and squares needed to keep degree two. -/
noncomputable section
open Classical Set MvPolynomial Sum
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic

abbrev Coords (k r p : ℕ) := Fin k ⊕ Fin 4 ⊕ (Slot × Fin r) ⊕ (Fin 4 × Fin r) ⊕
  Fin 4 ⊕ Fin 2 ⊕ Fin p
abbrev Eqns (r p : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Slot ⊕ (Slot × Fin r) ⊕
  (Fin 4 × Fin r) ⊕ Fin 4 ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin p

variable {k r p m : ℕ} (E : Coords k r p ≃ Fin m) (L : Table k r)
def xi (i : Fin k) := E (inl i)
def zi (a : Fin 4) := E (inr (inl a))
def ui (s : Slot) (i : Fin r) := E (inr (inr (inl (s,i))))
def wi (a : Fin 4) (j : Fin r) := E (inr (inr (inr (inl (a,j)))))
def ai (a : Fin 4) := E (inr (inr (inr (inr (inl a)))))
def bi (a : Fin 2) := E (inr (inr (inr (inr (inr (inl a))))))
def pi' (i : Fin p) := E (inr (inr (inr (inr (inr (inr i))))))

def equations : Eqns r p → Poly m :=
  Sum.elim (fun _ ↦ (∑ i, X (xi E i)^2) + X (zi E 0)^2 + X (zi E 1)^2 - 1)
  (Sum.elim (fun _ ↦ X (zi E 2)^2 + X (zi E 3)^2 - X (zi E 2))
  (Sum.elim (fun _ ↦ X (zi E 2) * X (zi E 0))
  (Sum.elim (fun _ ↦ X (zi E 2) * X (zi E 1))
  (Sum.elim (fun s ↦ (∑ i, X (ui E s i)) - X (zi E 2))
  (Sum.elim (fun x ↦ X (ui E x.1 x.2) * (X (zi E 2) - X (ui E x.1 x.2)))
  (Sum.elim (fun x ↦ X (wi E x.1 x.2) - ∑ i, X (ui E (x.1,false) i) * X (xi E (L i x.2)))
  (Sum.elim (fun a ↦ X (ai E a) - ∑ j, X (ui E (a,true) j) * X (wi E a j))
  (Sum.elim (fun _ ↦ X (bi E 0) - X (ai E 0)^2)
  (Sum.elim (fun _ ↦ X (bi E 1) - X (ai E 1)^2)
  (Sum.elim (fun _ ↦ (X (bi E 0) + X (bi E 0) - X (bi E 1)) * X (ai E 3) -
    X (ai E 2) * X (bi E 1)) (fun i ↦ X (pi' E i))))))))))))

lemma degree (a : Eqns r p) : (equations E L a).totalDegree ≤ 2 := by
  have h1 (i : Fin m) : (X i : Poly m).totalDegree ≤ 1 := by simp
  have h2 (i : Fin m) : (X i ^ 2 : Poly m).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by simp)
  rcases a with _|_|_|_|s|x|x|a|_|_|_|i <;>
    simp only [equations,Sum.elim_inl,Sum.elim_inr]
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun _ _ ↦ h2 _) (h2 _)))
      (h2 _))) (by simp))
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (h2 _) (h2 _))) (by simp))
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun _ _ ↦ by simp)
      (by simp))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h1 _) ((totalDegree_sub _ _).trans
      (max_le (h1 _) (h1 _))))
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le
      fun _ _ ↦ (totalDegree_mul _ _).trans (by simp)))
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le
      fun _ _ ↦ (totalDegree_mul _ _).trans (by simp)))
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (h2 _))
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (h2 _))
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le (h1 _) (h1 _))) (h1 _))) (h1 _)))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

def unpack (v : RSpace m) : State k r :=
  (v ∘ xi E,v (zi E 0),v (zi E 1),v (zi E 2),v (zi E 3),fun s i ↦ v (ui E s i))

def pack (x : State k r) : RSpace m :=
  let u := x.2.2.2.2.2
  let A := readout L x.1 u
  (Sum.elim x.1 (Sum.elim ![x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1]
    (Sum.elim (fun s ↦ u s.1 s.2)
    (Sum.elim (fun a ↦ row L x.1 u a.1 a.2)
    (Sum.elim A (Sum.elim ![A 0 ^ 2,A 1 ^ 2] 0)))))) ∘ E.symm

lemma unpack_pack (x) : unpack E (pack E L x) = x := by
  simp [unpack,pack,xi,zi,ui,Function.comp_def]

lemma unpack_ct : Continuous (unpack E) := by
  unfold unpack Function.comp
  fun_prop

lemma pack_ct : Continuous (pack E L) := by
  refine continuous_pi fun i ↦ ?_
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|a|s|a|a|b|i <;>
    simp only [pack,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
      readout,row,Pi.zero_apply]
  · fun_prop
  · fin_cases a <;> simp <;> fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fin_cases b <;> simp <;> fun_prop
  · fun_prop

lemma system_iff (v : RSpace m) :
    v ∈ zeroSet (equations E L) ↔ unpack E v ∈ model L ∧ pack E L (unpack E v) = v := by
  let x := v ∘ xi E
  let u : Tags r := fun s i ↦ v (ui E s i)
  let A := readout L x u
  simp only [zeroSet,mem_ofPred_eq,Sum.forall,equations,Sum.elim_inl,Sum.elim_inr,
    map_sub,map_add,map_pow,map_one,map_mul,map_sum,eval_X,sub_eq_zero,forall_const,
    Prod.forall]
  constructor
  · rintro ⟨he,hc,hz,hw,hs,hu,hr,ha,hb,hd,hg,hp⟩
    have er (a j) : v (wi E a j) = row L x u a j := hr a j
    have ea (a) : v (ai E a) = A a := by rw [ha]; simp only [er]; rfl
    rw [ea] at hb hd
    rw [hb,hd,ea,ea] at hg
    refine ⟨⟨he,hc,hz,hw,⟨fun s ↦ hs s.1 s.2,fun s ↦ hu s.1 s.2⟩,sub_eq_zero.mpr hg⟩,?_⟩
    funext i
    obtain ⟨i,rfl⟩ := E.surjective i
    rcases i with i|a|⟨s,i⟩|⟨a,j⟩|a|b|i <;> simp only [pack,unpack,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · rfl
    · fin_cases a <;> rfl
    · rfl
    · exact (er a j).symm
    · exact (ea a).symm
    · fin_cases b
      · exact hb.symm
      · exact hd.symm
    · exact (hp i).symm
  rintro ⟨⟨he,hc,hz,hw,⟨hs,hu⟩,hg⟩,hv⟩
  have er (a j) : v (wi E a j) = row L x u a j :=
    (congrFun hv _).symm.trans (by simp [pack,wi,unpack,x,u])
  have ea (a) : v (ai E a) = A a :=
    (congrFun hv _).symm.trans (by simp [pack,ai,unpack,A,x,u])
  have eb : v (bi E 0) = A 0 ^ 2 :=
    (congrFun hv _).symm.trans (by simp [pack,bi,unpack,A,x,u])
  have ed : v (bi E 1) = A 1 ^ 2 :=
    (congrFun hv _).symm.trans (by simp [pack,bi,unpack,A,x,u])
  refine ⟨he,hc,hz,hw,fun a b ↦ hs (a,b),fun a b ↦ hu (a,b),er,fun a ↦ ?_,?_,?_,?_,fun i ↦ ?_⟩
  · simp only [ea,er]; rfl
  · rw [ea,eb]
  · rw [ea,ed]
  · rw [eb,ed,ea,ea]; exact sub_eq_zero.mp hg
  exact (congrFun hv _).symm.trans (by simp [pack,pi'])

def equiv : zeroSet (equations E L) ≃ₜ Space false L where
  toFun x := ⟨_,((system_iff E L _).mp x.property).1,by simp⟩
  invFun x := ⟨pack E L x.val,(system_iff E L _).mpr (by rw [unpack_pack]; exact ⟨x.property.1,rfl⟩)⟩
  left_inv x := Subtype.ext ((system_iff E L _).mp x.property).2
  right_inv x := Subtype.ext (unpack_pack _ _ _)
  continuous_toFun := ((unpack_ct E).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((pack_ct E L).comp continuous_subtype_val).subtype_mk _

end SemialgebraicTriangulation.Lower.Triple
