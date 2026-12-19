import Triang.LabelChains
import Triang.LowDimension

/-! A torsion estimate using the number of labels instead of the number of
simplices. A label may occur at arbitrarily many vertices. -/
noncomputable section
open Classical Geometry
namespace SemialgebraicTriangulation.Chains
variable {n M : ℕ} {E L : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E}

lemma ordered_relation (hf : K.faces.Finite) (x : Tor K.space n) :
    ∃ (z : Ch K.space (n+1)) (b : Ch K.space (n+2)) (t : ℤ), rep x z ∧
      On Stars.Ordered z ∧ On Stars.Ordered b ∧ 0 < t ∧ d b = t • z := by
  obtain ⟨z,b,t,hz,ht,hb⟩ := rep_exists x
  have hc : d z = 0 := by
    apply (smul_eq_zero_iff_right ht.ne').mp
    rw [← map_smul,← hb,dd]
  obtain ⟨w,v,q,hw,hv,hw0,hv',hq⟩ :=
    small_relation Stars.star (Stars.isOpen_star hf) (Stars.cover hf) ht.ne' hc hb
  obtain ⟨p,hp⟩ := Stars.homologous hw hw0
  exact ⟨_,_,t,rep_sub (rep_sub hz hq) hp,Stars.ordered_project hw,Stars.ordered_project hv,ht,
    by rw [Stars.project_d hv,hv',map_smul]⟩

namespace Labels.Scheme
variable [Fintype L] (S : Scheme K.space L)
  (ho : ∀ {j} (σ : Simplex K.space (j+1)), Stars.Ordered σ → S.U.allowed σ)

include ho in
lemma bounded_representative (hf : K.faces.Finite)
    (hm : Fintype.card L ≤ M) (hm' : 2 ≤ M) (x : Tor K.space n) :
    ∃ y : V L (n+1), rep x (S.lift _ y) ∧ ∀ u, |y u| ≤ (↑(M^(n+2)) : ℤ)^2 := by
  obtain ⟨z,b,t,hz,hz',hb',ht,hb⟩ := ordered_relation hf x
  have hc : d z = 0 := by
    apply (smul_eq_zero_iff_right ht.ne').mp
    rw [← map_smul,← hb,dd]
  obtain ⟨p,hp⟩ := S.homologous (hz'.mono ho) hc
  have he : boundary (encode S.label b) = t • encode S.label z := by
    rw [boundary_encode,hb,map_smul]
  have hsize : (encode S.label b).support.card ≤ M^(n+2) := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left hm _
  have hn : n+2 ≤ M^(n+2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm' _)
  obtain ⟨q,hq,hbound⟩ := reduce_matrix boundary ht he hsize
    (fun u _ v ↦ (boundary_bound u v).trans (by exact_mod_cast hn))
  refine ⟨_,rep_sub (rep_sub hz hp) (b := S.lift _ q) ?_,hbound⟩
  rw [S.lift_boundary (hb'.mono ho) hq,map_sub,sub_sub_cancel]

include ho in
theorem torsion_count (hf : K.faces.Finite) (hm : Fintype.card L ≤ M) (hm' : 2 ≤ M) (n : ℕ) :
    Finite (Tor K.space n) ∧
      Nat.card (Tor K.space n) ≤ (2*(M^(n+2))^2+1)^(M^(n+2)) := by
  choose y hy hb using S.bounded_representative ho hf hm hm' (n := n)
  let m := M^(n+2)
  let B := ↥(Finset.Icc (-(m : ℤ)^2) ((m : ℤ)^2))
  let code (x : Tor K.space n) (u : Fin (n+1) → L) : B :=
    ⟨y x u,Finset.mem_Icc.mpr (abs_le.mp (hb x u))⟩
  have hi : Function.Injective code := by
    intro x w he
    have h : y x = y w := Finsupp.ext fun u ↦ congrArg Subtype.val (congrFun he u)
    exact rep_unique (hy x) (h.symm ▸ hy w)
  refine ⟨Finite.of_injective code hi,(Nat.card_le_card_of_injective code hi).trans ?_⟩
  rw [Nat.card_fun, show Nat.card B = _ from box_count m,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.pow_le_pow_left hm _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

include ho in
theorem torsion_bound {Y : Type} [TopologicalSpace Y] (hf : K.faces.Finite)
    (e : ContinuousMap.HomotopyEquiv K.space Y) (hm : Fintype.card L ≤ M) (hm' : 2 ≤ M)
    (n : ℕ) : Finite (Tor Y n) ∧
      Nat.log 2 (Nat.card (Tor Y n)) ≤ (2*(M^(n+2))^2+1)*(M^(n+2)) := by
  obtain ⟨f⟩ := torsion_injection e n
  obtain ⟨hfin,hcard⟩ := S.torsion_count ho hf hm hm' n
  refine ⟨Finite.of_injective f f.injective, ?_⟩
  have he := (Nat.card_le_card_of_injective f f.injective).trans hcard
  apply (Nat.log_mono_right he).trans
  apply (Nat.log_mono_right (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans
  rw [← pow_mul,Nat.log_pow (by decide : 1 < 2)]

end Labels.Scheme
end SemialgebraicTriangulation.Chains
