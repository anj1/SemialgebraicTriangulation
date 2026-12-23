import Triang.Statements
import Triang.TripleQuartic
import Triang.Hemisphere

/-! Two linear cuts give contractible examples at the same dimension.
First retract all the semicircles onto their poles, then shrink the
horizontal disk of the hemisphere. -/
noncomputable section
open Classical Set MvPolynomial ContinuousMap
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic
variable {k r p m : ℕ} {L : Table k r}

def arcs (a : ℝ) (v : State k r) : State k r :=
  let t := a*v.2.2.2.1
  (v.1,v.2.1,v.2.2.1,t,Real.sqrt (t-t^2),a • v.2.2.2.2.2)

def disk (a : ℝ) (v : State k r) : State k r :=
  let x := a • v.1
  let z := a*v.2.1
  (x,z,-Real.sqrt (1-energy x-z^2),0,0,0)

lemma arcs_mem (a : unitInterval) (v : Space true L) : arcs a.val v.val ∈ region true L := by
  refine ⟨?_,fun _ ↦ ⟨(v.property.2 rfl).1,Real.sqrt_nonneg _⟩⟩
  by_cases ht : time v = 0
  · have h := (info v).1
    rw [main_eq v ht]
    simpa [arcs] using main_mem L _ _ _ h
  obtain ⟨hz,hw,hx,l,hl,htest⟩ := side v ht
  have he := (info v).2.1
  have ht0 : 0 ≤ time v := by nlinarith
  have ha0 := mul_nonneg a.property.1 ht0
  have ha1 : a.val*time v ≤ 1 := (mul_le_of_le_one_left ht0 a.property.2).trans (by nlinarith)
  have hsq : 0 ≤ a.val*time v - (a.val*time v)^2 := by nlinarith
  have hs : a.val • codes v = tag (a.val*time v) l := by
    rw [hl]; funext i j; simp [tag,mul_ite]
  change (baseX v,v.val.2.1,v.val.2.2.1,a.val*time v,
    Real.sqrt (a.val*time v - (a.val*time v)^2),a.val • codes v) ∈ model L
  rw [hz,hw,hs]
  apply side_mem _ _ _ hx htest
  rw [Real.sq_sqrt hsq]; ring

lemma disk_mem_cut (a : unitInterval) (v : Space true L) : disk a.val v.val ∈ region true L := by
  refine ⟨?_,fun _ ↦ ⟨neg_nonpos.mpr (Real.sqrt_nonneg _),le_rfl⟩⟩
  apply main_mem
  have h := (info v).1
  have hs : a.val^2 ≤ 1 := by nlinarith [a.property.1,a.property.2]
  have en : 0 ≤ energy (baseX v) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : 0 ≤ 1-energy (a.val • v.val.1)-(a.val*v.val.2.1)^2 := by
    rw [energy_scale,mul_pow]
    unfold baseX at *
    nlinarith [mul_le_of_le_one_left en hs,mul_le_of_le_one_left (sq_nonneg v.val.2.1) hs]
  rw [neg_sq,Real.sq_sqrt hsq]; ring

lemma arcs_one (v : Space true L) : arcs 1 v.val = v.val := by
  have he : v.val.2.2.2.1 - v.val.2.2.2.1^2 = v.val.2.2.2.2.1^2 :=
    by have h := (info v).2.1; unfold time height at h; linarith
  simp [arcs,he,Real.sqrt_sq ((v.property.2 rfl).2)]

lemma disk_one (v : Space true L) : disk 1 v.val = arcs 0 v.val := by
  have he : 1-energy v.val.1-v.val.2.1^2 = v.val.2.2.1^2 :=
    by have h := (info v).1; unfold baseX at h; linarith
  simp [disk,arcs,he,Real.sqrt_sq_eq_abs,abs_of_nonpos (v.property.2 rfl).1]

lemma contractible (L : Table k r) : ContractibleSpace (Space true L) := by
  let middle : C(Space true L, Space true L) :=
    ⟨fun v ↦ ⟨arcs 0 v.val,arcs_mem 0 v⟩,by unfold arcs; fun_prop⟩
  have h : (ContinuousMap.id (Space true L)).Homotopic middle := by
    let F (p : unitInterval × Space true L) := arcs (unitInterval.symm p.1).val p.2.val
    have cf : Continuous F := by unfold F arcs; simp only [unitInterval.coe_symm_eq]; fun_prop
    refine ⟨⟨⟨fun p ↦ ⟨F p,arcs_mem _ _⟩,cf.subtype_mk _⟩,?_,?_⟩⟩
    · intro v; apply Subtype.ext; change arcs (1-0) v.val = v.val; rw [sub_zero,arcs_one]
    intro v; apply Subtype.ext; change arcs (1-1) v.val = arcs 0 v.val; rw [sub_self]
  let z : Space true L := ⟨(0,0,-1,0,0,0),main_mem _ _ _ _ (by simp [energy]),
    fun _ ↦ ⟨by norm_num,le_rfl⟩⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨z,h.trans ?_⟩
  let F (p : unitInterval × Space true L) := disk (unitInterval.symm p.1).val p.2.val
  have cf : Continuous F := by unfold F disk energy; simp only [unitInterval.coe_symm_eq]; fun_prop
  refine ⟨⟨⟨fun p ↦ ⟨F p,disk_mem_cut _ _⟩,cf.subtype_mk _⟩,?_,?_⟩⟩
  · intro v; apply Subtype.ext; change disk (1-0) v.val = arcs 0 v.val; rw [sub_zero,disk_one]
  intro v; apply Subtype.ext; change disk (1-1) v.val = z.val
  simp [z,disk,energy]

abbrev Cuts (r p : ℕ) := Eqns r p ⊕ Eqns r p ⊕ Unit ⊕ Unit

variable (E : Coords k r p ≃ Fin m) (L : Table k r)

def constraints : Cuts r p → Poly m
  | .inl i => equations E L i
  | .inr (.inl i) => -equations E L i
  | .inr (.inr (.inl _)) => -X (zi E 1)
  | .inr (.inr (.inr _)) => X (zi E 3)

lemma constraints_degree (a) : (constraints E L a).totalDegree ≤ 2 := by
  rcases a with a|a|a|a <;> simp only [constraints]
  · exact degree E L _
  · simpa using degree E L a
  · simp
  · simp

lemma constraints_iff (v) :
    v ∈ (conjunction (constraints E L)).realization ↔
      unpack E v ∈ region true L ∧ pack E L (unpack E v) = v := by
  rw [conjunction_iff]
  constructor
  · intro h
    have hm : v ∈ zeroSet (equations E L) := by
      intro a
      exact le_antisymm (by simpa only [constraints,map_neg,neg_nonneg] using h (.inr (.inl a)))
        (h (.inl a))
    obtain ⟨hv,hp⟩ := (system_iff E L v).mp hm
    refine ⟨⟨hv,fun _ ↦ ⟨?_,?_⟩⟩,hp⟩
    · simpa [constraints,unpack] using h (.inr (.inr (.inl ())))
    · simpa [constraints,unpack] using h (.inr (.inr (.inr ())))
  rintro ⟨⟨hv,hc⟩,hp⟩
  have hm := (system_iff E L v).mpr ⟨hv,hp⟩
  rintro (a|a|_|_)
  · exact (hm a).ge
  · rw [constraints,map_neg,neg_nonneg]; exact (hm a).le
  · rw [constraints,map_neg,eval_X,neg_nonneg]; exact (hc rfl).1
  · rw [constraints,eval_X]; exact (hc rfl).2

def cutEquiv : (conjunction (constraints E L)).realization ≃ₜ Space true L where
  toFun x := ⟨_,((constraints_iff E L _).mp x.property).1⟩
  invFun x := ⟨pack E L x.val,(constraints_iff E L _).mpr (by rw [unpack_pack]; exact ⟨x.property,rfl⟩)⟩
  left_inv x := Subtype.ext ((constraints_iff E L _).mp x.property).2
  right_inv x := Subtype.ext (unpack_pack _ _ _)
  continuous_toFun := ((unpack_ct E).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((pack_ct E L).comp continuous_subtype_val).subtype_mk _

theorem contractible_inputs (n : ℕ) :
    ∃ φ : ClosedFormula (budget n), φ.clauses.length = 1 ∧
      φ.size ≤ 48*(Nat.sqrt (3*n+2)+1)+82 ∧
      (∀ g ∈ φ.polys, g.totalDegree ≤ 2) ∧ φ.realization ⊆ cube _ ∧
      IsCompact φ.realization ∧ ContractibleSpace φ.realization ∧ Hard3 n φ.realization := by
  let k := 3*n+3
  let r := Nat.sqrt (3*n+2)+1
  have hk : 0 < k := by unfold k; omega
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨L,hL⟩ := table_exists hk (show k ≤ r*r from Nat.lt_succ_sqrt _)
  let E : Coords k r 0 ≃ Fin (budget n) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]; simp [Coords,Slot,k,r,budget]; omega)
  obtain ⟨hs,hd⟩ := conjunction_bounds _ (constraints_degree E L)
  have hb : (conjunction (constraints E L)).realization ⊆ cube _ := by
    intro v hv
    obtain ⟨hu,hp⟩ := (constraints_iff E L v).mp hv
    exact hp ▸ pack_box E L _ hu.1
  refine ⟨conjunction (constraints E L),rfl,hs.trans ?_,hd,hb,compact_of_box ?_ hb,
    (cutEquiv E L).contractibleSpace_iff.mpr (contractible L),
    fun _ K hf e ↦ hard true hL n (by unfold k; omega) K hf (e.trans (cutEquiv E L))⟩
  · simp [Cuts,Eqns,Slot,r]; omega
  have he : (conjunction (constraints E L)).realization =
      ⋂ a, {v | 0 ≤ eval v (constraints E L a)} := by ext v; simp [conjunction_iff]
  rw [he]
  exact isClosed_iInter fun a ↦ isClosed_le continuous_const (constraints E L a).continuous_eval

end SemialgebraicTriangulation.Lower.Triple
