import Triang.SmoothReduction
import Triang.CriticalPoints

/-! Eliminating semialgebraic Sard from the doubling reduction.

Replace `F = ∏ (g + ε)` by `P = F - η ∑ xᵢ^m` with `m > deg F` even and
`η > 0` small. At a critical point of `P`, `xᵢ^(m-1) = (η m)⁻¹ ∂ᵢF`. This is a
power system, so `P` has at most `(m-1)^n` critical points
(`PowerSystem.count`) and therefore finitely many critical values. Moreover
`{P ≥ 0}` is bounded because `η ∑ xᵢ^m` dominates `F`. So for a regular value
`δ > 0` the whole hypersurface `H = {y² = P(x) - δ}` is compact and smooth.
The doubled region `Z = H ∩ {g + ε ≥ 0}` is open and closed in `H`, since every
`g + ε` is nonzero on `H` (`F > η ∑ xᵢ^m ≥ 0` there). So a retract of `Z` is a
retract of `H`.

Result: `NeighborhoodRetracts → SinglyExpCompactSmoothTorsion → SinglyExpTorsion`.
The converse holds trivially, without hypotheses. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation
open Chains AffineCover UnionReduction

namespace Perturb
variable {n : ℕ}

/-- A crude bound for the size of a polynomial function. -/
lemma abs_eval_le (p : Poly n) {x : RSpace n} {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, |x i| ≤ T) :
    |eval x p| ≤ (∑ d ∈ p.support, |p.coeff d|) * T ^ p.totalDegree := by
  rw [eval_eq',Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  calc ∏ i, |x i ^ d i| ≤ ∏ i, T ^ d i :=
        Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = T ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ p.totalDegree := pow_le_pow_right₀ hT (by
          have := le_totalDegree hd
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this)

/-- Superlevel sets dominated by a pure even power sum are bounded. -/
lemma bounded_dominated (p : Poly n) {m : ℕ} (hm : Even m) (hd : p.totalDegree < m)
    {η : ℝ} (hη : 0 < η) :
    Bornology.IsBounded {x : RSpace n | η * ∑ i, x i ^ m ≤ eval x p} := by
  set A := ∑ d ∈ p.support, |p.coeff d|
  refine (Metric.isBounded_closedBall (x := (0 : RSpace n)) (r := max 1 (A/η))).subset
    fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖x‖ := (le_max_left _ _).trans_lt hlt
  have hA : A / η < ‖x‖ := (le_max_right _ _).trans_lt hlt
  -- the sup norm is attained
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have : ‖x‖ = 0 := by rw [Pi.norm_def,he,Finset.sup_empty]; rfl
    linarith
  obtain ⟨j,-,hj⟩ := Finset.exists_mem_eq_sup _ hne fun b ↦ ‖x b‖₊
  have hxj : ‖x‖ = |x j| := by
    rw [Pi.norm_def,hj,coe_nnnorm,Real.norm_eq_abs]
  have hcoord : ∀ i, |x i| ≤ ‖x‖ := fun i ↦ by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i
  have hev := abs_eval_le p h1.le hcoord
  have hsum : x j ^ m ≤ ∑ i, x i ^ m :=
    Finset.single_le_sum (f := fun i ↦ x i ^ m) (fun i _ ↦ hm.pow_nonneg _) (Finset.mem_univ j)
  have hpow : ‖x‖ ^ p.totalDegree ≤ ‖x‖ ^ (m-1) := pow_le_pow_right₀ h1.le (by omega)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have key : η * ‖x‖ ^ m ≤ A * ‖x‖ ^ (m-1) := by
    calc η * ‖x‖ ^ m = η * x j ^ m := by rw [hxj,hm.pow_abs]
      _ ≤ η * ∑ i, x i ^ m := mul_le_mul_of_nonneg_left hsum hη.le
      _ ≤ eval x p := hx
      _ ≤ |eval x p| := le_abs_self _
      _ ≤ A * ‖x‖ ^ p.totalDegree := hev
      _ ≤ A * ‖x‖ ^ (m-1) := mul_le_mul_of_nonneg_left hpow hA0
  have e : ‖x‖ ^ m = ‖x‖ ^ (m-1) * ‖x‖ := by rw [← pow_succ]; congr 1; omega
  rw [e] at key
  have hpos : 0 < ‖x‖ ^ (m-1) := by positivity
  have : η * ‖x‖ ≤ A := by nlinarith
  rw [div_lt_iff₀ hη] at hA
  linarith

/-- The perturbed polynomial `P = F - η ∑ xᵢ^(D+1)`, written with the
repository's `objective`. -/
abbrev pert (F : Poly n) (η : ℝ) (D : ℕ) : Poly n := CriticalPoints.objective F η D

/-- Critical points of the perturbation form a finite set. -/
lemma finite_critical (F : Poly n) {D : ℕ} (hd : F.totalDegree < D) {η : ℝ} (hη : 0 < η) :
    {x : RSpace n | ∀ i, eval x (pderiv i (pert F η D)) = 0}.Finite := by
  by_contra hinf
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (D^n + 1)
  have heq (x : RSpace n) (hx : ∀ i, eval x (pderiv i (pert F η D)) = 0) (i : Fin n) :
      x i ^ D = eval x (C ((η * ((D:ℝ)+1))⁻¹) * pderiv i F) := by
    have he := hx i
    rw [pert,CriticalPoints.objective,map_sub,pderiv_C_mul,map_sub,map_mul,eval_C,
      CriticalPoints.deriv_powers,sub_eq_zero] at he
    rw [map_mul,eval_C,he]
    field_simp
  have := PowerSystem.count (A := s) (x := fun a ↦ a.val) Subtype.val_injective
    (fun i ↦ C ((η * ((D:ℝ)+1))⁻¹) * pderiv i F)
    (fun i ↦ by
      apply (totalDegree_mul _ _).trans_lt
      rw [totalDegree_C,zero_add]
      exact (CriticalPoints.degree_deriv i F).trans_lt hd)
    (fun a i ↦ heq a.val (hs a.property) i)
  rw [Fintype.card_coe,hcard] at this
  omega

lemma finite_criticalValues (F : Poly n) {D : ℕ} (hd : F.totalDegree < D) {η : ℝ}
    (hη : 0 < η) : (criticalValues (pert F η D)).Finite := by
  refine ((finite_critical F hd hη).image fun x ↦ eval x (pert F η D)).subset ?_
  rintro c ⟨x,rfl,hx⟩
  exact ⟨x,hx,rfl⟩

end Perturb

/-! ### Statement -/

/-- The hypersurface `{G = 0}` as a closed formula. -/
def hyper {n : ℕ} (G : Poly n) : ClosedFormula n := smoothFormula G []

lemma mem_hyper {n : ℕ} {G : Poly n} {y : RSpace n} :
    y ∈ (hyper G).realization ↔ eval y G = 0 := by
  rw [hyper,mem_smoothFormula]; simp

lemma polys_hyper {n : ℕ} (G : Poly n) : (hyper G).polys = {G} := by
  ext p; simp [hyper,smoothFormula,oneClause,ClosedFormula.polys,ClosedAtom.poly]

lemma complexity_hyper {n : ℕ} (G : Poly n) :
    (hyper G).complexity = max 1 G.totalDegree := by
  simp [ClosedFormula.complexity,polys_hyper]

/-- Torsion bound for compact smooth algebraic hypersurfaces `{G = 0}`. -/
def CompactSmoothTorsionWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : Poly n), Bornology.IsBounded (hyper G).realization →
    (∀ y ∈ (hyper G).realization, ∃ i, eval y (pderiv i G) ≠ 0) → ∀ i,
      Finite (AddCommGroup.torsion (integralHomology (hyper G).realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion
        (integralHomology (hyper G).realization i))) ≤ B n (hyper G).size

/-- **Target.** Singly exponential torsion for compact smooth algebraic
hypersurfaces. -/
def SinglyExpCompactSmoothTorsion : Prop := ∃ C : ℕ, CompactSmoothTorsionWithin (singlyExp C)

/-- The converse direction is immediate: a hypersurface is a closed formula. -/
theorem torsion_implies_compactSmoothTorsion (h : SinglyExpTorsion) :
    SinglyExpCompactSmoothTorsion := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun n G hb _ i ↦ hC n (hyper G) hb i trivial⟩

/-! ### Perturbed doubling -/

namespace PDoubling
open Doubling Perturb
variable {n : ℕ}

/-- Exponent: the perturbation uses `∑ xᵢ^(D+1)` with `D + 1` even and `D > deg F`. -/
def D (c : List (ClosedAtom n)) (R ε : ℝ) : ℕ := 2 * (F c R ε).totalDegree + 1

lemma lt_D (c : List (ClosedAtom n)) (R ε : ℝ) : (F c R ε).totalDegree < D c R ε := by
  unfold D; omega

lemma even_D (c : List (ClosedAtom n)) (R ε : ℝ) : Even (D c R ε + 1) :=
  ⟨(F c R ε).totalDegree + 1,by unfold D; ring⟩

def P (c : List (ClosedAtom n)) (R ε η : ℝ) : Poly n := pert (F c R ε) η (D c R ε)

def G (c : List (ClosedAtom n)) (R ε η δ : ℝ) : Poly (n+1) :=
  X (Fin.last n) ^ 2 - up (P c R ε η) + C δ

lemma eval_P (c : List (ClosedAtom n)) (R ε η : ℝ) (x : RSpace n) :
    eval x (P c R ε η) = eval x (F c R ε) - η * ∑ i, x i ^ (D c R ε + 1) := by
  simp [P,pert,CriticalPoints.objective,CriticalPoints.eval_powers]

lemma mem_H {c : List (ClosedAtom n)} {R ε η δ : ℝ} {y : RSpace (n+1)} :
    y ∈ (hyper (G c R ε η δ)).realization ↔
      y (Fin.last n) ^ 2 - eval (init y) (P c R ε η) + δ = 0 := by
  rw [mem_hyper]; simp [G]

/-- Gluing over a set that is open with open complement. -/
lemma continuous_glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    (hA : IsOpen A) (hA' : IsOpen Aᶜ) (g : C(A,Y)) (y0 : Y) :
    Continuous fun x ↦ if h : x ∈ A then g ⟨x,h⟩ else y0 := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hon : ContinuousOn (fun x ↦ if h : x ∈ A then g ⟨x,h⟩ else y0) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      funext z
      simp [z.property]
    exact hon.continuousAt (hA.mem_nhds hx)
  · have hon : ContinuousOn (fun x ↦ if h : x ∈ A then g ⟨x,h⟩ else y0) Aᶜ :=
      (continuousOn_const (c := y0)).congr fun z hz ↦ by simp [show z ∉ A from hz]
    exact hon.continuousAt (hA'.mem_nhds hx)

theorem doubling (c : List (ClosedAtom n))
    (hS : IsCompact (oneClause c).realization) {U : Set (RSpace n)} (hU : IsOpen U)
    (hSU : (oneClause c).realization ⊆ U) :
    ∃ R ε η δ : ℝ,
      Bornology.IsBounded (hyper (G c R ε η δ)).realization ∧
      (∀ y ∈ (hyper (G c R ε η δ)).realization, ∃ i, eval y (pderiv i (G c R ε η δ)) ≠ 0) ∧
      ∃ O K : Set (RSpace (n+1)), IsOpen O ∧ IsClosed K ∧
        (∀ y ∈ (hyper (G c R ε η δ)).realization, y ∈ O ↔ y ∈ K) ∧
        (∀ y ∈ (hyper (G c R ε η δ)).realization, y ∈ K → init y ∈ U) ∧
        ∃ σ : RSpace n → RSpace (n+1), Continuous σ ∧
          (∀ x ∈ (oneClause c).realization,
            σ x ∈ (hyper (G c R ε η δ)).realization ∧ σ x ∈ K) ∧
          ∀ x, init (σ x) = x := by
  set S := (oneClause c).realization
  obtain ⟨R,hR⟩ := hS.bddAbove_image (f := fun x : RSpace n ↦ ∑ m, x m ^ 2)
    (by fun_prop : Continuous fun x : RSpace n ↦ ∑ m, x m ^ 2).continuousOn
  have hR' (x) (hx : x ∈ S) : ∑ m, x m ^ 2 ≤ R := hR ⟨x,hx,rfl⟩
  let Kb := {x : RSpace n | ∑ m, x m ^ 2 ≤ R + 1}
  have hKb : IsCompact Kb := isCompact_ballSet (R+1)
  -- choice of ε
  let cl : Fin 1 → List (ClosedAtom n) := fun _ ↦ (gs' c R).toList.map .ge
  have hrel (ε : ℝ) (x : RSpace n) :
      x ∈ relaxed (cl 0) ε ↔ ∀ g ∈ gs' c R, 0 ≤ eval x g + ε := by
    simp [relaxed,cl,eval_relax_ge]
  have hcl : ∀ i, {x | ∀ u ∈ cl i, u.Holds x} ⊆ S := by
    intro i x hx
    refine mem_clause.mpr fun g hg ↦ ?_
    exact hx (.ge g)
      (List.mem_map.mpr ⟨g,Finset.mem_toList.mpr (Finset.mem_insert_of_mem hg),rfl⟩)
  obtain ⟨ε0,hε0,hεU⟩ := exists_eps cl hU hSU hKb hcl
  set ε := min ε0 1
  have hε : 0 < ε := lt_min hε0 one_pos
  set L := (gs' c R).card
  have hFS (x) (hx : x ∈ S) : ε ^ L ≤ eval x (F c R ε) := by
    rw [eval_F,← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun g hg ↦ ?_
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rw [eval_bp]; linarith [hR' x hx]
    · linarith [mem_clause.mp hx g hg]
  -- choice of η
  set m := D c R ε + 1
  have hm : Even m := even_D c R ε
  obtain ⟨M,hM⟩ := hS.bddAbove_image (f := fun x : RSpace n ↦ ∑ i, x i ^ m)
    (by fun_prop : Continuous fun x : RSpace n ↦ ∑ i, x i ^ m).continuousOn
  set η := ε ^ L / (2 * (|M| + 1))
  have hη : 0 < η := by positivity
  have hPS (x) (hx : x ∈ S) : ε ^ L / 2 ≤ eval x (P c R ε η) := by
    rw [eval_P]
    have h1 : η * ∑ i, x i ^ m ≤ η * (|M| + 1) :=
      mul_le_mul_of_nonneg_left
        ((hM ⟨x,hx,rfl⟩).trans ((le_abs_self M).trans (by linarith))) hη.le
    have h2 : η * (|M| + 1) = ε ^ L / 2 := by
      simp only [η]; field_simp
    linarith [hFS x hx]
  -- choice of δ
  obtain ⟨δ,⟨hδ0,hδ1⟩,hδc⟩ :=
    (Ioo_infinite (by positivity : (0:ℝ) < ε ^ L / 2)).exists_notMem_finite
      (finite_criticalValues (F c R ε) (lt_D c R ε) hη)
  set H := (hyper (G c R ε η δ)).realization
  have hsum0 (x : RSpace n) : 0 ≤ ∑ i, x i ^ m :=
    Finset.sum_nonneg fun i _ ↦ hm.pow_nonneg _
  have hdom (y) (hy : y ∈ H) : η * ∑ i, init y i ^ m + δ ≤ eval (init y) (F c R ε) := by
    have := mem_H.mp hy
    rw [eval_P] at this
    nlinarith [sq_nonneg (y (Fin.last n))]
  have hFpos (y) (hy : y ∈ H) : 0 < eval (init y) (F c R ε) := by
    have := hdom y hy
    have := mul_nonneg hη.le (hsum0 (init y))
    linarith
  obtain ⟨r,hr⟩ := (bounded_dominated (F c R ε) hm ((lt_D c R ε).trans (Nat.lt_succ_self _)) hη).subset_closedBall 0
  obtain ⟨BF,hBF⟩ := (isCompact_closedBall (0 : RSpace n) r).bddAbove_image
    (f := fun x ↦ eval x (F c R ε)) (F c R ε).continuous_eval.continuousOn
  let K := {y : RSpace (n+1) | ∀ g ∈ gs' c R, 0 ≤ eval (init y) g + ε}
  let O := {y : RSpace (n+1) | ∀ g ∈ gs' c R, 0 < eval (init y) g + ε}
  refine ⟨R,ε,η,δ,?_,fun y hy ↦ ?_,O,K,?_,?_,fun y hy ↦ ⟨fun h g hg ↦ (h g hg).le,
    fun h g hg ↦ ?_⟩,fun y hy hyK ↦ ?_,?_⟩
  · -- boundedness of the whole hypersurface
    refine (Metric.isBounded_closedBall (x := (0 : RSpace (n+1)))
      (r := max (max 1 r) (max 1 BF))).subset fun y hy ↦ ?_
    have hd := hdom y hy
    have hyr : init y ∈ Metric.closedBall 0 r := hr (by
      change η * ∑ i, init y i ^ m ≤ eval (init y) (F c R ε)
      linarith)
    have hG := mem_H.mp hy
    rw [eval_P] at hG
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hsq : y (Fin.last n) ^ 2 ≤ BF := by
        have := hBF ⟨init y,hyr,rfl⟩
        have := mul_nonneg hη.le (hsum0 (init y))
        simp only at *
        linarith
      have := abs_le_of_sumsq (x := fun _ : Fin 1 ↦ y (Fin.last n)) (R := BF)
        (by simpa using hsq) 0
      exact this.trans (le_max_right _ _)
    · rw [mem_closedBall_zero_iff] at hyr
      have : |y (Fin.castSucc i)| ≤ r := by
        have := norm_le_pi_norm (init y) i
        rw [Real.norm_eq_abs] at this
        exact this.trans hyr
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · -- smoothness
    have hG := mem_H.mp hy
    by_cases hy0 : y (Fin.last n) = 0
    · have hPδ : eval (init y) (P c R ε η) = δ := by rw [hy0] at hG; linarith
      have : ¬ ∀ i, eval (init y) (pderiv i (P c R ε η)) = 0 :=
        fun hall ↦ hδc ⟨init y,hPδ,hall⟩
      push Not at this
      obtain ⟨i,hi⟩ := this
      refine ⟨Fin.castSucc i,?_⟩
      have hX : pderiv (Fin.castSucc i) (X (Fin.last n) ^ 2 : Poly (n+1)) = 0 := by
        rw [pderiv_pow,pderiv_X_of_ne (Fin.castSucc_lt_last i).ne',mul_zero]
      simp only [G,map_add,map_sub,hX,pderiv_up,pderiv_C,zero_sub,add_zero,map_neg,eval_up]
      exact neg_ne_zero.mpr hi
    · refine ⟨Fin.last n,?_⟩
      simp only [G,map_add,map_sub,pderiv_last_up,pderiv_C,sub_zero,add_zero,pderiv_pow,
        pderiv_X_self]
      simpa using hy0
  · -- `O` is open
    have e : O = ⋂ g ∈ gs' c R, {y : RSpace (n+1) | 0 < eval (init y) g + ε} := by
      ext y; simp [O]
    rw [e]
    exact isOpen_biInter_finset fun g _ ↦ isOpen_lt continuous_const
      ((g.continuous_eval.comp continuous_init).add continuous_const)
  · -- `K` is closed
    have e : K = ⋂ g ∈ gs' c R, {y : RSpace (n+1) | 0 ≤ eval (init y) g + ε} := by
      ext y; simp [K]
    rw [e]
    exact isClosed_biInter fun g _ ↦ isClosed_le continuous_const
      ((g.continuous_eval.comp continuous_init).add continuous_const)
  · -- on `H`, no factor vanishes
    rcases (h g hg).lt_or_eq with h'|h'
    · exact h'
    · have := hFpos y hy
      rw [eval_F,Finset.prod_eq_zero hg h'.symm] at this
      exact absurd this (lt_irrefl 0)
  · -- projection
    have hb := hyK (bp R) (Finset.mem_insert_self _ _)
    rw [eval_bp] at hb
    have hyK' : init y ∈ Kb := by
      change ∑ m, init y m ^ 2 ≤ R + 1
      linarith [min_le_right ε0 1]
    exact hεU 0 ⟨hyK',relaxed_mono _ (min_le_left ε0 1) ((hrel ε _).mpr hyK)⟩
  · -- section
    let σ (x : RSpace n) : RSpace (n+1) := lift x (Real.sqrt (eval x (P c R ε η) - δ))
    refine ⟨σ,continuous_lift continuous_id
      ((P c R ε η).continuous_eval.sub continuous_const).sqrt,fun x hx ↦ ⟨?_,?_⟩,
      fun x ↦ init_lift _ _⟩
    · rw [mem_H]
      simp only [σ,init_lift,lift_last]
      rw [Real.sq_sqrt (by linarith [hPS x hx])]; ring
    · intro g hg
      simp only [σ,init_lift]
      rcases Finset.mem_insert.mp hg with rfl|hg
      · rw [eval_bp]; linarith [hR' x hx]
      · linarith [mem_clause.mp hx g hg]

/-! ### Degree -/

lemma deg_powers (d : ℕ) : (CriticalPoints.powers n d).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun i _ ↦ (totalDegree_pow _ _).trans (by rw [totalDegree_X,mul_one])

lemma deg_G (c : List (ClosedAtom n)) (R ε η δ : ℝ) :
    (G c R ε η δ).totalDegree ≤ 6 + 4 * (oneClause c).complexity := by
  have hF := deg_F c R ε
  have hD : D c R ε + 1 ≤ 6 + 4 * (oneClause c).complexity := by unfold D; omega
  have hP : (P c R ε η).totalDegree ≤ D c R ε + 1 := by
    unfold P pert CriticalPoints.objective
    refine (totalDegree_sub _ _).trans (max_le (by have := lt_D c R ε; omega) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact deg_powers _
  unfold G
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_))
    (by rw [totalDegree_C]; exact Nat.zero_le _))
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega)
  · exact (totalDegree_rename_le _ _).trans (hP.trans hD)

end PDoubling

/-! ### Torsion -/

/-- **Doubling reduction without Sard.** With neighbourhood retracts,
singly exponential torsion for compact smooth hypersurfaces gives it for
basic closed sets. -/
theorem compactSmoothTorsion_implies_basicTorsion (hr : NeighborhoodRetracts)
    (h : SinglyExpCompactSmoothTorsion) : SinglyExpBasicTorsion := by
  obtain ⟨C,hC⟩ := h
  refine ⟨2*C+2,?_⟩
  intro k ψ hlen hb i
  change Finite (Tor ψ.realization i) ∧
    Nat.log 2 (Nat.card (Tor ψ.realization i)) ≤ singlyExp (2*C+2) k ψ.size
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have : Subsingleton ψ.realization :=
      ⟨fun x y ↦ Subtype.ext (Subsingleton.elim (α := RSpace 0) _ _)⟩
    exact bound_of_subsingleton (torsion_trivial i) _
  obtain ⟨cls⟩ := ψ
  match cls, hlen with
  | [], _ =>
    have : IsEmpty (ClosedFormula.realization ⟨[]⟩ : Set (RSpace k)) :=
      ⟨fun x ↦ by obtain ⟨c,hc,-⟩ := x.property; simp at hc⟩
    exact bound_of_subsingleton (torsion_trivial i) _
  | [c], _ =>
    change Finite (Tor (oneClause c).realization i) ∧
      Nat.log 2 (Nat.card (Tor (oneClause c).realization i)) ≤
        singlyExp (2*C+2) k (oneClause c).size
    rcases (oneClause c).realization.eq_empty_or_nonempty with he|⟨x0,hx0⟩
    · have : IsEmpty (oneClause c).realization := by rw [he]; infer_instance
      exact bound_of_subsingleton (torsion_trivial i) _
    obtain ⟨V,hV,hsub,r,hr'⟩ := hr k (oneClause c) hb
    have hcpt : IsCompact (oneClause c).realization :=
      Metric.isCompact_of_isClosed_isBounded (oneClause c).isClosed hb
    obtain ⟨R,ε,η,δ,hbd,hsm,O,K,hO,hK,hOK,hproj,σ,hσc,hσS,hbase⟩ :=
      PDoubling.doubling c hcpt hV hsub
    set Z := hyper (PDoubling.G c R ε η δ)
    have hψ := hC (k+1) _ hbd hsm i
    change Finite (Tor Z.realization i) ∧
      Nat.log 2 (Nat.card (Tor Z.realization i)) ≤ singlyExp C (k+1) Z.size at hψ
    obtain ⟨hfin,hlog⟩ := hψ
    let s : C((oneClause c).realization, Z.realization) :=
      ⟨fun x ↦ ⟨σ x,(hσS x x.property).1⟩,(hσc.comp continuous_subtype_val).subtype_mk _⟩
    -- the clopen piece of `Z` over `K`
    let A : Set Z.realization := {y | y.val ∈ K}
    have hA : IsOpen A := by
      have : A = Subtype.val ⁻¹' O := by
        ext y; exact (hOK y.val y.property).symm
      rw [this]; exact hO.preimage continuous_subtype_val
    have hA' : IsOpen Aᶜ := (hK.preimage continuous_subtype_val).isOpen_compl
    let g : C(A,(oneClause c).realization) :=
      r.comp ⟨fun y ↦ ⟨Doubling.init y.val.val,hproj y.val.val y.val.property y.property⟩,
        (Doubling.continuous_init.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
    let ρ : C(Z.realization,(oneClause c).realization) :=
      ⟨fun y ↦ if h : y ∈ A then g ⟨y,h⟩ else ⟨x0,hx0⟩,
        PDoubling.continuous_glue hA hA' g _⟩
    have hret (x : (oneClause c).realization) : ρ (s x) = x := by
      have hA : s x ∈ A := (hσS x x.property).2
      change (if h : s x ∈ A then g ⟨s x,h⟩ else ⟨x0,hx0⟩) = x
      rw [dite_eq_left_of_eq_true (eq_true hA)]
      exact (congrArg r (Subtype.ext (hbase x.val))).trans (hr' x)
    obtain ⟨f⟩ := tor_retract s ρ hret i
    refine ⟨Finite.of_injective f f.injective,?_⟩
    refine (Nat.log_mono_right (Nat.card_le_card_of_injective f f.injective)).trans
      (hlog.trans ?_)
    have hsz : Z.size ≤ (oneClause c).size^4 := by
      unfold ClosedFormula.size
      rw [complexity_hyper]
      have hd := PDoubling.deg_G c R ε η δ
      set c0 := (oneClause c).complexity
      have : max 1 (PDoubling.G c R ε η δ).totalDegree + 2 ≤ 8 + 4 * c0 := by omega
      have h1 : 2^3 ≤ (c0+2)^3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (c0+2)^4 = (c0+2)^3 * (c0+2) := by ring
      nlinarith
    have hφ : 1 ≤ (oneClause c).size := by unfold ClosedFormula.size; omega
    unfold singlyExp
    calc Z.size ^ (k+1+1)^C ≤ ((oneClause c).size^4)^(k+1+1)^C := Nat.pow_le_pow_left hsz _
      _ = (oneClause c).size^(4*(k+1+1)^C) := by rw [← pow_mul]
      _ ≤ (oneClause c).size^((k+1)^(2*C+2)) :=
          Nat.pow_le_pow_right hφ (smooth_exp_le C hk)

/-- **Reduction of the torsion conjecture to compact smooth hypersurfaces.**
Assuming only neighbourhood retracts, singly exponential torsion for compact
smooth algebraic hypersurfaces `{G = 0}` (with `∇G ≠ 0` on the zero set)
implies `SinglyExpTorsion`. -/
theorem compactSmoothTorsion_implies_torsion (hr : NeighborhoodRetracts)
    (h : SinglyExpCompactSmoothTorsion) : SinglyExpTorsion :=
  basicTorsion_implies_torsion hr (compactSmoothTorsion_implies_basicTorsion hr h)

/-- Modulo neighbourhood retracts, the torsion conjecture is equivalent to its
special case for compact smooth hypersurfaces. -/
theorem compactSmoothTorsion_iff_torsion (hr : NeighborhoodRetracts) :
    SinglyExpCompactSmoothTorsion ↔ SinglyExpTorsion :=
  ⟨compactSmoothTorsion_implies_torsion hr,torsion_implies_compactSmoothTorsion⟩

end SemialgebraicTriangulation
