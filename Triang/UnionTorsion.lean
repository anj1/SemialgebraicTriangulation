import Triang.UnionReduction

/-! Singly exponential torsion for basic closed sets implies singly
exponential torsion for all closed formulas, assuming only that bounded
closed semialgebraic sets are neighbourhood retracts (a classical qualitative
fact: compact semialgebraic sets are triangulable, hence ENRs).

Arbitrary unions of clauses are removed without Mayer–Vietoris. The set is a
retract of one basic closed set in `ℝ^(3k+2)` of complexity `(sd)^O(k)`, and
integral homology of a retract is a direct summand. -/
noncomputable section
open Classical Set CategoryTheory
namespace SemialgebraicTriangulation
open Chains AffineCover UnionReduction

/-- Every bounded closed semialgebraic set is a retract of an open
neighbourhood. This holds classically and is qualitative. -/
def NeighborhoodRetracts : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ U : Set (RSpace k), IsOpen U ∧ ∃ hU : φ.realization ⊆ U,
      ∃ r : C(U, φ.realization), ∀ x : φ.realization, r ⟨x.val, hU x.property⟩ = x

/-- The torsion bound restricted to basic closed sets (at most one clause). -/
def BasicTorsionWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (ψ : ClosedFormula k), ψ.clauses.length ≤ 1 →
    Bornology.IsBounded ψ.realization → ∀ i,
      Finite (AddCommGroup.torsion (integralHomology ψ.realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion (integralHomology ψ.realization i)))
        ≤ B k ψ.size

/-- **Target.** Singly exponential torsion for bounded basic closed sets. -/
def SinglyExpBasicTorsion : Prop := ∃ C : ℕ, BasicTorsionWithin (singlyExp C)

namespace UnionReduction
variable {k M : ℕ}

lemma abs_le_of_sumsq {x : RSpace k} {R : ℝ} (h : ∑ m, x m ^ 2 ≤ R) (m : Fin k) :
    |x m| ≤ max 1 R := by
  have hm : x m ^ 2 ≤ R := (Finset.single_le_sum (f := fun m ↦ x m ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)).trans h
  rcases le_or_gt |x m| 1 with h|h
  · exact h.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have : |x m| ≤ |x m| ^ 2 := by nlinarith
    rw [sq_abs] at this
    linarith

lemma bounded_encode (cl : Fin M → List (ClosedAtom k)) (ε R : ℝ) :
    Bornology.IsBounded (encode cl ε R).realization := by
  refine (Metric.isBounded_closedBall (x := (0 : RSpace (dim k)))
    (r := max (max 1 R) M)).subset fun y hy ↦ ?_
  obtain ⟨hb,hs,hsel,-⟩ := mem_encode.mp hy
  have ht (a : Fin (k+1)) : 0 ≤ y (tv a) ∧ y (tv a) ≤ 1 :=
    ⟨(hsel a).1,hs ▸ Finset.single_le_sum (f := fun a ↦ y (tv a))
      (fun a _ ↦ (hsel a).1) (Finset.mem_univ a)⟩
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  refine Fin.addCases (fun j ↦ ?_) (fun a ↦ ?_) j
  · refine Fin.addCases (fun m ↦ ?_) (fun a ↦ ?_) j
    · exact (abs_le_of_sumsq hb m).trans (le_max_left _ _)
    · change |y (tv a)| ≤ _
      rw [abs_of_nonneg (ht a).1]
      exact (ht a).2.trans ((le_max_left _ _).trans (le_max_left _ _))
  · change |y (zv a)| ≤ _
    have hp := (hsel a).2
    rw [eval_sel,Finset.prod_eq_zero_iff] at hp
    obtain ⟨i,-,hi⟩ := hp
    have hz : y (zv a) = ((i : ℝ) + 1) * y (tv a) := by linarith
    have hiM : (i : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
    rw [hz,abs_mul,abs_of_nonneg (ht a).1,abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_max_right _ _)
    calc ((i : ℝ) + 1) * y (tv a) ≤ ((i : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left (ht a).2 (by positivity)
      _ ≤ M := by linarith

end UnionReduction

namespace Chains

/-- Torsion of a retract embeds. -/
lemma tor_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : C(X,Y)) (g : C(Y,X)) (h : ∀ x, g (s x) = x) (n : ℕ) :
    Nonempty (Tor X n ↪ Tor Y n) := by
  let G := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R
  have hc : TopCat.ofHom s ≫ TopCat.ofHom g = 𝟙 (TopCat.of X) := by
    ext x; exact h x
  have hg : G.map (TopCat.ofHom s) ≫ G.map (TopCat.ofHom g) = 𝟙 _ := by
    rw [← G.map_comp,hc,G.map_id]
  have hl : Function.LeftInverse (G.map (TopCat.ofHom g)).hom (G.map (TopCat.ofHom s)).hom :=
    fun y ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) y
  exact torEmbedding _ hl.injective

end Chains

/-! ### Arithmetic -/

lemma union_size_le {k c s M : ℕ} (hk : 1 ≤ k) (hs : s ≤ c) (hM : M ≤ (4*c+3)^k) :
    (2 + 2*(k+1) + 2*(k+1)*M*s) * (2*M + c + 2) + 2 ≤ (c+2)^(14*k) := by
  set σ := c + 2 with hσdef
  have hσ : 2 ≤ σ := by omega
  set P := σ^(2*k) with hPdef
  have hP1 : M ≤ P := by
    refine hM.trans ?_
    rw [hPdef,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hP2 : k+1 ≤ P :=
    (Nat.lt_two_pow_self (n := k)).trans_le ((Nat.pow_le_pow_left hσ k).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hP3 : σ ≤ P := Nat.le_self_pow (by omega) _
  have hP4 : 4 ≤ P := (by nlinarith : 4 ≤ σ^2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hcP : c ≤ P := by omega
  have hsP : s ≤ P := hs.trans hcP
  have h1 : 2 + 2*(k+1) + 2*(k+1)*M*s ≤ 3*P^3 := by
    have : (k+1)*M*s ≤ P*P*P := Nat.mul_le_mul (Nat.mul_le_mul hP2 hP1) hsP
    have hP3' : 16*P ≤ P^3 := by
      have : 16 ≤ P^2 := by nlinarith
      calc 16*P ≤ P^2*P := Nat.mul_le_mul_right _ this
        _ = P^3 := by ring
    have : 2*(k+1)*M*s ≤ 2*(P*P*P) := by
      have := Nat.mul_le_mul_left 2 this; simpa [mul_assoc] using this
    have : P*P*P = P^3 := by ring
    omega
  have h2 : 2*M + c + 2 ≤ 3*P := by omega
  have h64 : 64 ≤ P^3 := by
    calc 64 = 4^3 := by norm_num
      _ ≤ P^3 := Nat.pow_le_pow_left hP4 3
  calc (2 + 2*(k+1) + 2*(k+1)*M*s) * (2*M + c + 2) + 2 ≤ 3*P^3 * (3*P) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul h1 h2) _
    _ ≤ 10 * P^4 := by
        have : 1 ≤ P^4 := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ ≤ P^3 * P^4 := Nat.mul_le_mul_right _ (by omega)
    _ = σ^(14*k) := by rw [hPdef,← pow_add,← pow_mul]; ring_nf

lemma union_exp_le {k : ℕ} (C : ℕ) (hk : 1 ≤ k) :
    14*k*(3*(k+1))^C ≤ (k+1)^(3*C+5) := by
  have h2 : 2 ≤ k+1 := by omega
  rw [mul_pow]
  calc 14*k*(3^C*(k+1)^C) ≤ (2^4*(k+1))*(4^C*(k+1)^C) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = 2^(2*C+4)*(k+1)^(C+1) := by
        rw [show (4:ℕ) = 2^2 by norm_num,← pow_mul]; ring
    _ ≤ (k+1)^(2*C+4)*(k+1)^(C+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _)
    _ = (k+1)^(3*C+5) := by rw [← pow_add]; ring_nf

/-- **Union reduction for torsion.** Assuming neighbourhood retracts,
singly exponential torsion for basic closed sets gives singly exponential
torsion for all bounded closed formulas, in every degree. -/
theorem basicTorsion_implies_torsion (hr : NeighborhoodRetracts)
    (h : SinglyExpBasicTorsion) : SinglyExpTorsion := by
  obtain ⟨C,hC⟩ := h
  refine ⟨3*C+5,?_⟩
  intro k φ hb i _
  change Finite (Tor φ.realization i) ∧
    Nat.log 2 (Nat.card (Tor φ.realization i)) ≤ singlyExp (3*C+5) k φ.size
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have : Subsingleton φ.realization :=
      ⟨fun x y ↦ Subtype.ext (Subsingleton.elim (α := RSpace 0) _ _)⟩
    exact bound_of_subsingleton (torsion_trivial i) _
  obtain ⟨M,U,hM,hUc,hunion⟩ := small_clause_cover φ
  choose cl hcl hUeq using hUc
  have hS : φ.realization = ⋃ j, {x | ∀ u ∈ cl j, u.Holds x} := by
    rw [← hunion]
    refine iUnion_congr fun j ↦ ?_
    ext x
    rw [hUeq j,oneClause_mem]
    rfl
  rcases Nat.eq_zero_or_pos M with rfl|hM0
  · have : IsEmpty φ.realization := ⟨fun x ↦ by
      have hx : (x : RSpace k) ∈ ⋃ j, {x | ∀ u ∈ cl j, u.Holds x} := by
        rw [← hS]; exact x.property
      obtain ⟨j,-⟩ := mem_iUnion.mp hx
      exact j.elim0⟩
    exact bound_of_subsingleton (torsion_trivial i) _
  obtain ⟨V,hV,hsub,r,hr'⟩ := hr k φ hb
  have hcpt : IsCompact φ.realization :=
    Metric.isCompact_of_isClosed_isBounded φ.isClosed hb
  obtain ⟨ε,R,hproj,σ,hσc,hσS,hbase⟩ := section_projection cl hM0 hcpt hV hsub hS
  let ψ := encode cl ε R
  have hψ := hC (dim k) ψ (by simp [ψ,encode,oneClause]) (bounded_encode cl ε R) i
  change Finite (Tor ψ.realization i) ∧
    Nat.log 2 (Nat.card (Tor ψ.realization i)) ≤ singlyExp C (dim k) ψ.size at hψ
  obtain ⟨hfin,hlog⟩ := hψ
  let s : C(φ.realization, ψ.realization) :=
    ⟨fun x ↦ ⟨σ x,hσS x x.property⟩,(hσc.comp continuous_subtype_val).subtype_mk _⟩
  let π : C(ψ.realization, V) :=
    ⟨fun y ↦ ⟨base y.val,hproj y y.property⟩,
      (continuous_base.comp continuous_subtype_val).subtype_mk _⟩
  have hret (x : φ.realization) : (r.comp π) (s x) = x := by
    have e : π (s x) = ⟨x.val,hsub x.property⟩ := Subtype.ext (hbase x.val)
    change r (π (s x)) = x
    rw [e,hr']
  obtain ⟨f⟩ := tor_retract s (r.comp π) hret i
  refine ⟨Finite.of_injective f f.injective,?_⟩
  refine (Nat.log_mono_right (Nat.card_le_card_of_injective f f.injective)).trans
    (hlog.trans ?_)
  -- the arithmetic
  have hc := complexity_encode (φ := φ) cl hcl ε R
  have hsz : ψ.size ≤ φ.size^(14*k) := by
    unfold ClosedFormula.size
    exact (Nat.add_le_add_right hc 2).trans
      (union_size_le hk (ClosedFormula.card_le_complexity φ) hM)
  have hd : dim k + 1 = 3*(k+1) := by show k + (k+1) + (k+1) + 1 = _; ring
  unfold singlyExp
  rw [hd]
  have hφ : 1 ≤ φ.size := by unfold ClosedFormula.size; omega
  calc ψ.size ^ (3*(k+1))^C ≤ (φ.size^(14*k))^(3*(k+1))^C := Nat.pow_le_pow_left hsz _
    _ = φ.size^(14*k*(3*(k+1))^C) := by rw [← pow_mul]
    _ ≤ φ.size^((k+1)^(3*C+5)) := Nat.pow_le_pow_right hφ (union_exp_le C hk)

end SemialgebraicTriangulation
