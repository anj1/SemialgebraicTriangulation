import Triang.CompactSmoothReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Reduction to smooth hypersurfaces with Fermat leading form.

Change the doubling equation to `y^m + ∑ xᵢ^m - λ F(x) + δ = 0`, where `m > deg F`
is even and `λ` is large. Scaling `F` up, rather than the power sum down, means
no change of coordinates is needed: the defining polynomial is literally

    G = ∑_{i ≤ n} xᵢ^m + Q,      deg Q < m,

in `N = n + 1` variables, with `xₙ = y`. Every such zero set is compact
(`fermat_bounded`), and for a regular value `δ` it is smooth. The doubled region
`{g + ε ≥ 0}` is open and closed in it, and the section uses the nonnegative
`m`-th root.

Result: with neighbourhood retracts, `SinglyExpTorsion` is equivalent to its
special case for smooth hypersurfaces `{∑ xᵢ^m + Q = 0}`, `m` even, `deg Q < m`
(`fermatTorsion_iff_torsion`). Their complex projective closures are nonsingular
at infinity, because the leading form is Fermat. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation
open Chains AffineCover UnionReduction

/-- The Fermat-type polynomial `∑ xᵢ^m + Q`. -/
def fermat (N m : ℕ) (Q : Poly N) : Poly N := CriticalPoints.powers N m + Q

lemma eval_fermat {N m : ℕ} (Q : Poly N) (y : RSpace N) :
    eval y (fermat N m Q) = ∑ i, y i ^ m + eval y Q := by
  simp [fermat,CriticalPoints.eval_powers]

/-- Fermat-type zero sets are always bounded. -/
lemma fermat_bounded {N m : ℕ} {Q : Poly N} (hm : Even m) (hQ : Q.totalDegree < m) :
    Bornology.IsBounded (hyper (fermat N m Q)).realization := by
  refine (Perturb.bounded_dominated (-Q) hm (by rwa [totalDegree_neg]) one_pos).subset
    fun y hy ↦ ?_
  have := mem_hyper.mp hy
  rw [eval_fermat] at this
  change 1 * ∑ i, y i ^ m ≤ eval y (-Q)
  rw [map_neg]; linarith

/-- Torsion bound for smooth hypersurfaces with Fermat leading form. -/
def FermatTorsionWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m : ℕ) (Q : Poly N), Even m → Q.totalDegree < m →
    (∀ y ∈ (hyper (fermat N m Q)).realization, ∃ i, eval y (pderiv i (fermat N m Q)) ≠ 0) →
    ∀ i,
      Finite (AddCommGroup.torsion (integralHomology (hyper (fermat N m Q)).realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion
        (integralHomology (hyper (fermat N m Q)).realization i))) ≤
          B N (hyper (fermat N m Q)).size

/-- **Target.** Singly exponential torsion for smooth hypersurfaces
`{∑ xᵢ^m + Q = 0}`, `m` even, `deg Q < m`. -/
def SinglyExpFermatTorsion : Prop := ∃ C : ℕ, FermatTorsionWithin (singlyExp C)

theorem torsion_implies_fermatTorsion (h : SinglyExpTorsion) : SinglyExpFermatTorsion := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun N m Q hm hQ _ i ↦ hC N _ (fermat_bounded hm hQ) i trivial⟩

namespace FDoubling
open Doubling Perturb PDoubling
variable {n : ℕ}

lemma powers_succ (m : ℕ) :
    CriticalPoints.powers (n+1) m = X (Fin.last n) ^ m + up (CriticalPoints.powers n m) := by
  simp [CriticalPoints.powers,Fin.sum_univ_castSucc,up,map_sum,add_comm]

/-- The exponent `m = D + 1`. -/
abbrev m (c : List (ClosedAtom n)) (R ε : ℝ) : ℕ := D c R ε + 1

/-- `P = λ F - ∑ xᵢ^m`. -/
def P (c : List (ClosedAtom n)) (R ε l : ℝ) : Poly n := pert (C l * F c R ε) 1 (D c R ε)

def Q (c : List (ClosedAtom n)) (R ε l δ : ℝ) : Poly (n+1) := C δ - up (C l * F c R ε)

def G (c : List (ClosedAtom n)) (R ε l δ : ℝ) : Poly (n+1) := fermat (n+1) (m c R ε) (Q c R ε l δ)

lemma G_eq (c : List (ClosedAtom n)) (R ε l δ : ℝ) :
    G c R ε l δ = X (Fin.last n) ^ m c R ε - up (P c R ε l) + C δ := by
  simp only [G,fermat,powers_succ,Q,P,pert,CriticalPoints.objective,up,map_sub,map_mul,
    rename_C,map_one,one_mul]
  ring

lemma eval_P (c : List (ClosedAtom n)) (R ε l : ℝ) (x : RSpace n) :
    eval x (P c R ε l) = l * eval x (F c R ε) - ∑ i, x i ^ m c R ε := by
  simp [P,pert,CriticalPoints.objective,CriticalPoints.eval_powers]

lemma mem_H {c : List (ClosedAtom n)} {R ε l δ : ℝ} {y : RSpace (n+1)} :
    y ∈ (hyper (G c R ε l δ)).realization ↔
      y (Fin.last n) ^ m c R ε - eval (init y) (P c R ε l) + δ = 0 := by
  rw [mem_hyper,G_eq]; simp

lemma deg_CF (c : List (ClosedAtom n)) (R ε l : ℝ) :
    (C l * F c R ε).totalDegree < D c R ε :=
  ((totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add])).trans_lt (lt_D c R ε)

lemma deg_Q (c : List (ClosedAtom n)) (R ε l δ : ℝ) :
    (Q c R ε l δ).totalDegree < m c R ε := by
  unfold Q
  refine ((totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le _)
    ((totalDegree_rename_le _ _).trans (deg_CF c R ε l).le))).trans_lt (Nat.lt_succ_self _)

theorem doubling (c : List (ClosedAtom n))
    (hS : IsCompact (oneClause c).realization) {U : Set (RSpace n)} (hU : IsOpen U)
    (hSU : (oneClause c).realization ⊆ U) :
    ∃ R ε l δ : ℝ,
      (∀ y ∈ (hyper (G c R ε l δ)).realization, ∃ i, eval y (pderiv i (G c R ε l δ)) ≠ 0) ∧
      ∃ O K : Set (RSpace (n+1)), IsOpen O ∧ IsClosed K ∧
        (∀ y ∈ (hyper (G c R ε l δ)).realization, y ∈ O ↔ y ∈ K) ∧
        (∀ y ∈ (hyper (G c R ε l δ)).realization, y ∈ K → init y ∈ U) ∧
        ∃ σ : RSpace n → RSpace (n+1), Continuous σ ∧
          (∀ x ∈ (oneClause c).realization,
            σ x ∈ (hyper (G c R ε l δ)).realization ∧ σ x ∈ K) ∧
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
  -- choice of λ
  set mm := m c R ε
  have hm : Even mm := even_D c R ε
  have hm0 : mm ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨M,hM⟩ := hS.bddAbove_image (f := fun x : RSpace n ↦ ∑ i, x i ^ mm)
    (by fun_prop : Continuous fun x : RSpace n ↦ ∑ i, x i ^ mm).continuousOn
  have hεL : 0 < ε ^ L := pow_pos hε L
  set l := (|M| + 1) / ε ^ L
  have hl : 0 < l := by positivity
  have hPS (x) (hx : x ∈ S) : 1 ≤ eval x (P c R ε l) := by
    rw [eval_P]
    have h1 : l * ε ^ L ≤ l * eval x (F c R ε) := mul_le_mul_of_nonneg_left (hFS x hx) hl.le
    have h2 : l * ε ^ L = |M| + 1 := by simp only [l]; field_simp
    linarith [hM ⟨x,hx,rfl⟩,le_abs_self M]
  -- choice of δ
  obtain ⟨δ,⟨hδ0,hδ1⟩,hδc⟩ :=
    (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite
      (finite_criticalValues (C l * F c R ε) (deg_CF c R ε l) one_pos)
  set H := (hyper (G c R ε l δ)).realization
  have hsum0 (x : RSpace n) : 0 ≤ ∑ i, x i ^ mm :=
    Finset.sum_nonneg fun i _ ↦ hm.pow_nonneg _
  have hFpos (y) (hy : y ∈ H) : 0 < eval (init y) (F c R ε) := by
    have := mem_H.mp hy
    rw [eval_P] at this
    have := hm.pow_nonneg (y (Fin.last n))
    have := hsum0 (init y)
    have : 0 < l * eval (init y) (F c R ε) := by linarith
    exact pos_of_mul_pos_right this hl.le
  let K := {y : RSpace (n+1) | ∀ g ∈ gs' c R, 0 ≤ eval (init y) g + ε}
  let O := {y : RSpace (n+1) | ∀ g ∈ gs' c R, 0 < eval (init y) g + ε}
  refine ⟨R,ε,l,δ,fun y hy ↦ ?_,O,K,?_,?_,fun y hy ↦ ⟨fun h g hg ↦ (h g hg).le,
    fun h g hg ↦ ?_⟩,fun y hy hyK ↦ ?_,?_⟩
  · -- smoothness
    have hG := mem_H.mp hy
    by_cases hy0 : y (Fin.last n) = 0
    · have hPδ : eval (init y) (P c R ε l) = δ := by
        rw [hy0,zero_pow hm0] at hG; linarith
      have : ¬ ∀ i, eval (init y) (pderiv i (P c R ε l)) = 0 :=
        fun hall ↦ hδc ⟨init y,hPδ,hall⟩
      push Not at this
      obtain ⟨i,hi⟩ := this
      refine ⟨Fin.castSucc i,?_⟩
      have hX : pderiv (Fin.castSucc i) (X (Fin.last n) ^ m c R ε : Poly (n+1)) = 0 := by
        rw [pderiv_pow,pderiv_X_of_ne (Fin.castSucc_lt_last i).ne',mul_zero]
      rw [G_eq]
      simp only [map_add,map_sub,hX,pderiv_up,pderiv_C,zero_sub,add_zero,map_neg,eval_up]
      exact neg_ne_zero.mpr hi
    · refine ⟨Fin.last n,?_⟩
      rw [G_eq]
      simp only [map_add,map_sub,pderiv_last_up,pderiv_C,sub_zero,add_zero,pderiv_pow,
        pderiv_X_self]
      simp only [mul_one,map_mul,map_natCast,map_pow,eval_X]
      exact mul_ne_zero (by exact_mod_cast hm0) (pow_ne_zero _ hy0)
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
  · -- section, with the nonnegative `m`-th root
    let σ (x : RSpace n) : RSpace (n+1) :=
      lift x ((eval x (P c R ε l) - δ) ^ ((mm : ℝ)⁻¹))
    refine ⟨σ,continuous_lift continuous_id
      ((Real.continuous_rpow_const (by positivity)).comp
        ((P c R ε l).continuous_eval.sub continuous_const)),fun x hx ↦ ⟨?_,?_⟩,
      fun x ↦ init_lift _ _⟩
    · rw [mem_H]
      simp only [σ,init_lift,lift_last]
      rw [Real.rpow_inv_natCast_pow (by linarith [hPS x hx]) hm0]; ring
    · intro g hg
      simp only [σ,init_lift]
      rcases Finset.mem_insert.mp hg with rfl|hg
      · rw [eval_bp]; linarith [hR' x hx]
      · linarith [mem_clause.mp hx g hg]

lemma deg_G (c : List (ClosedAtom n)) (R ε l δ : ℝ) :
    (G c R ε l δ).totalDegree ≤ 6 + 4 * (oneClause c).complexity := by
  have hF := deg_F c R ε
  have hD : m c R ε ≤ 6 + 4 * (oneClause c).complexity := by unfold m PDoubling.D; omega
  unfold G fermat
  exact (totalDegree_add _ _).trans (max_le ((deg_powers _).trans hD)
    ((deg_Q c R ε l δ).le.trans hD))

end FDoubling

/-- **Doubling into Fermat-type hypersurfaces.** -/
theorem fermatTorsion_implies_basicTorsion (hr : NeighborhoodRetracts)
    (h : SinglyExpFermatTorsion) : SinglyExpBasicTorsion := by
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
    obtain ⟨R,ε,l,δ,hsm,O,K,hO,hK,hOK,hproj,σ,hσc,hσS,hbase⟩ :=
      FDoubling.doubling c hcpt hV hsub
    set Z := hyper (FDoubling.G c R ε l δ)
    have hψ := hC (k+1) _ _ (PDoubling.even_D c R ε) (FDoubling.deg_Q c R ε l δ) hsm i
    change Finite (Tor Z.realization i) ∧
      Nat.log 2 (Nat.card (Tor Z.realization i)) ≤ singlyExp C (k+1) Z.size at hψ
    obtain ⟨hfin,hlog⟩ := hψ
    let s : C((oneClause c).realization, Z.realization) :=
      ⟨fun x ↦ ⟨σ x,(hσS x x.property).1⟩,(hσc.comp continuous_subtype_val).subtype_mk _⟩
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
      have hd := FDoubling.deg_G c R ε l δ
      set c0 := (oneClause c).complexity
      have : max 1 (FDoubling.G c R ε l δ).totalDegree + 2 ≤ 8 + 4 * c0 := by omega
      refine this.trans ?_
      have h1 : 2^3 ≤ (c0+2)^3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (c0+2)^4 = (c0+2)^3 * (c0+2) := by ring
      nlinarith
    have hφ : 1 ≤ (oneClause c).size := by unfold ClosedFormula.size; omega
    unfold singlyExp
    calc Z.size ^ (k+1+1)^C ≤ ((oneClause c).size^4)^(k+1+1)^C := Nat.pow_le_pow_left hsz _
      _ = (oneClause c).size^(4*(k+1+1)^C) := by rw [← pow_mul]
      _ ≤ (oneClause c).size^((k+1)^(2*C+2)) :=
          Nat.pow_le_pow_right hφ (smooth_exp_le C hk)

/-- **Reduction of the torsion conjecture to Fermat-type smooth hypersurfaces.** -/
theorem fermatTorsion_implies_torsion (hr : NeighborhoodRetracts)
    (h : SinglyExpFermatTorsion) : SinglyExpTorsion :=
  basicTorsion_implies_torsion hr (fermatTorsion_implies_basicTorsion hr h)

/-- Modulo neighbourhood retracts, the torsion conjecture is equivalent to its
special case for smooth hypersurfaces `{∑ xᵢ^m + Q = 0}` with `m` even and
`deg Q < m`. -/
theorem fermatTorsion_iff_torsion (hr : NeighborhoodRetracts) :
    SinglyExpFermatTorsion ↔ SinglyExpTorsion :=
  ⟨fermatTorsion_implies_torsion hr,torsion_implies_fermatTorsion⟩

/-! ### Critical points of the height function

On `{∑ xᵢ^m + Q = 0}` the critical points of the last coordinate satisfy
`m xⱼ^(m-1) = -∂ⱼQ` for `j < n`. Multiplying by `xⱼ` gives
`xⱼ^m = -(xⱼ ∂ⱼQ)/m`, and substituting into the equation gives
`xₙ^m = ∑ⱼ (xⱼ ∂ⱼQ)/m - Q`. All right-hand sides have degree `< m`. So
`PowerSystem.count` bounds the number of critical points by `m^(n+1)`.
Mixed exponents would sharpen this to `m (m-1)^n`. -/

lemma deg_X_mul_pderiv {N : ℕ} (j : Fin N) (Q : Poly N) :
    (X j * pderiv j Q).totalDegree ≤ Q.totalDegree := by
  conv => lhs; rw [as_sum Q]
  rw [map_sum,Finset.mul_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [pderiv_monomial]
  by_cases h : s j = 0
  · simp [h]
  · have hle : Finsupp.single j 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
    rw [X,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hle]
    exact (PowerSystem.monomial_degree _ _).trans (PowerSystem.degree_mono hs)

/-- The number of critical points of the height `y ↦ y (Fin.last n)` on a
Fermat-type hypersurface is at most `m^(n+1)`. -/
theorem height_critical_count {n m : ℕ} {Q : Poly (n+1)} (hQ : Q.totalDegree < m)
    {A : Type} [Fintype A] {x : A → RSpace (n+1)} (hx : Function.Injective x)
    (hc : ∀ a, eval (x a) (fermat (n+1) m Q) = 0 ∧
      ∀ i : Fin n, eval (x a) (pderiv (Fin.castSucc i) (fermat (n+1) m Q)) = 0) :
    Fintype.card A ≤ m^(n+1) := by
  obtain ⟨D,rfl⟩ : ∃ D, m = D + 1 := ⟨m-1,by omega⟩
  let w (j : Fin (n+1)) : Poly (n+1) := C ((D:ℝ)+1)⁻¹ * (X j * pderiv j Q)
  have hw (j : Fin (n+1)) : (w j).totalDegree < D + 1 :=
    ((totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact deg_X_mul_pderiv j Q)
      ).trans_lt hQ
  let q (j : Fin (n+1)) : Poly (n+1) :=
    Fin.lastCases (∑ i : Fin n, w (Fin.castSucc i) - Q) (fun i ↦ -w (Fin.castSucc i)) j
  -- the equation at a single critical coordinate
  have hcrit (a : A) (i : Fin n) : x a (Fin.castSucc i) ^ (D+1) =
      eval (x a) (-w (Fin.castSucc i)) := by
    have h := (hc a).2 i
    rw [fermat,map_add,map_add,CriticalPoints.deriv_powers] at h
    simp only [w,map_neg,map_mul,eval_C,eval_X]
    have : eval (x a) (pderiv (Fin.castSucc i) Q) =
        -(((D:ℝ)+1) * x a (Fin.castSucc i) ^ D) := by linarith
    rw [this]
    field_simp
    ring
  refine PowerSystem.count hx q (fun j ↦ ?_) (fun a j ↦ ?_)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [q,Fin.lastCases_last]
      refine (totalDegree_sub _ _).trans_lt (max_lt ?_ hQ)
      exact (totalDegree_finsetSum _ _).trans_lt
        ((Finset.sup_lt_iff (Nat.zero_lt_succ D)).mpr fun i _ ↦ hw _)
    · simp only [q,Fin.lastCases_castSucc,totalDegree_neg]
      exact hw _
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [q,Fin.lastCases_last]
      have h := (hc a).1
      rw [eval_fermat,Fin.sum_univ_castSucc] at h
      rw [map_sub,map_sum]
      have : ∑ i : Fin n, x a (Fin.castSucc i) ^ (D+1) =
          -∑ i : Fin n, eval (x a) (w (Fin.castSucc i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hcrit a i,map_neg]
      linarith
    · simp only [q,Fin.lastCases_castSucc]
      exact hcrit a i

end SemialgebraicTriangulation
