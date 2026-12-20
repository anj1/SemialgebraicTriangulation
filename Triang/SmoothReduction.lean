import Triang.UnionTorsion
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Real.Sqrt

/-! Milnor's doubling, as a retraction onto a smooth hypersurface piece.

For a bounded basic closed set `S = {g ≥ 0 : g ∈ gs}` add a bounding
polynomial `b`, put `F = ∏ (g + ε)` and choose `0 < δ < ε^L` that is not a
critical value of `F`. Then

    Z = {(x,y) : y² - F(x) + δ = 0, g(x) + ε ≥ 0 ∀ g}

is a compact piece of the hypersurface `G = y² - F + δ = 0` on which `∇G`
never vanishes and every `g + ε` is strictly positive, so `Z` is open and
closed in `G = 0`. The map `x ↦ (x, √(F x - δ))` embeds `S` in `Z`, and the
projection of `Z` lies in any prescribed neighbourhood of `S` once `ε` is
small. With a neighbourhood retraction, `S` is a retract of `Z`.

The manifold with boundary `{F ≥ δ}` is never needed: only the retraction
and the smoothness of `Z` are used. Finiteness of critical values of a
polynomial (semialgebraic Sard) is assumed as a hypothesis. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation
open Chains AffineCover UnionReduction

/-- Critical values of a polynomial function. -/
def criticalValues {n : ℕ} (F : Poly n) : Set ℝ :=
  {c | ∃ x : RSpace n, eval x F = c ∧ ∀ i, eval x (pderiv i F) = 0}

/-- Semialgebraic Sard: a polynomial has finitely many critical values. -/
def FiniteCriticalValues : Prop := ∀ (n : ℕ) (F : Poly n), (criticalValues F).Finite

/-- The set `{G = 0, h ≥ 0 ∀ h ∈ hs}`. -/
def smoothFormula {n : ℕ} (G : Poly n) (hs : List (Poly n)) : ClosedFormula n :=
  oneClause ([.ge G, .le G] ++ hs.map .ge)

lemma mem_smoothFormula {n : ℕ} {G : Poly n} {hs : List (Poly n)} {y : RSpace n} :
    y ∈ (smoothFormula G hs).realization ↔ eval y G = 0 ∧ ∀ h ∈ hs, 0 ≤ eval y h := by
  rw [smoothFormula,oneClause_mem]
  simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false]
  constructor
  · intro h
    have h1 := h _ (Or.inl (Or.inl rfl))
    have h2 := h _ (Or.inl (Or.inr rfl))
    exact ⟨le_antisymm h2 h1,fun g hg ↦ h _ (Or.inr ⟨g,hg,rfl⟩)⟩
  · rintro ⟨hG,hh⟩ u (((rfl|rfl))|⟨g,hg,rfl⟩)
    · exact hG.ge
    · exact hG.le
    · exact hh g hg

/-- The torsion bound for compact pieces of smooth hypersurfaces: bounded sets
`{G = 0, h ≥ 0}` with every `h > 0` on the set (so the set is open and closed
in `G = 0`) and `∇G ≠ 0` on the set. -/
def SmoothTorsionWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : Poly n) (hs : List (Poly n)),
    Bornology.IsBounded (smoothFormula G hs).realization →
    (∀ y ∈ (smoothFormula G hs).realization,
      (∀ h ∈ hs, 0 < eval y h) ∧ ∃ i, eval y (pderiv i G) ≠ 0) → ∀ i,
      Finite (AddCommGroup.torsion (integralHomology (smoothFormula G hs).realization i)) ∧
      Nat.log 2 (Nat.card (AddCommGroup.torsion
        (integralHomology (smoothFormula G hs).realization i))) ≤ B n (smoothFormula G hs).size

/-- **Target.** Singly exponential torsion for compact smooth hypersurface
pieces. -/
def SinglyExpSmoothTorsion : Prop := ∃ C : ℕ, SmoothTorsionWithin (singlyExp C)

namespace Doubling
variable {n : ℕ}

def up (p : Poly n) : Poly (n+1) := rename Fin.castSucc p

def init (y : RSpace (n+1)) : RSpace n := fun i ↦ y (Fin.castSucc i)

def lift (x : RSpace n) (v : ℝ) : RSpace (n+1) := Fin.snoc (α := fun _ ↦ ℝ) x v

@[simp] lemma eval_up (y : RSpace (n+1)) (p : Poly n) : eval y (up p) = eval (init y) p := by
  simp [up,eval_rename,Function.comp_def]
  rfl

@[simp] lemma init_lift (x : RSpace n) (v : ℝ) : init (lift x v) = x := by
  funext i; simp [init,lift]

@[simp] lemma lift_last (x : RSpace n) (v : ℝ) : lift x v (Fin.last n) = v := by
  simp [lift]

lemma continuous_init : Continuous (init (n := n)) :=
  continuous_pi fun _ ↦ continuous_apply _

lemma continuous_lift {α : Type} [TopologicalSpace α] {f : α → RSpace n} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun w ↦ lift (f w) (g w) := by
  refine continuous_pi fun j ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa [lift] using hg
  · simp only [lift,Fin.snoc_castSucc]
    exact (continuous_apply i).comp hf

lemma pderiv_last_up (p : Poly n) : pderiv (Fin.last n) (up p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i,-,hi⟩ := mem_vars_rename _ _ h
  exact (Fin.castSucc_lt_last i).ne hi

lemma pderiv_up (i : Fin n) (p : Poly n) :
    pderiv (Fin.castSucc i) (up p) = up (pderiv i p) :=
  pderiv_rename (Fin.castSucc_injective n) i p

/-- Atoms as nonnegativity conditions. -/
def norm : ClosedAtom n → Poly n
  | .ge p => p
  | .le p => -p

lemma holds_iff (u : ClosedAtom n) (x : RSpace n) : u.Holds x ↔ 0 ≤ eval x (norm u) := by
  cases u with
  | ge p => rfl
  | le p => simp [norm,ClosedAtom.Holds]

def gs (c : List (ClosedAtom n)) : Finset (Poly n) := (c.map norm).toFinset

def bp (R : ℝ) : Poly n := C R - ∑ m : Fin n, X m ^ 2

def gs' (c : List (ClosedAtom n)) (R : ℝ) : Finset (Poly n) := insert (bp R) (gs c)

def F (c : List (ClosedAtom n)) (R ε : ℝ) : Poly n := ∏ g ∈ gs' c R, (g + C ε)

def G (c : List (ClosedAtom n)) (R ε δ : ℝ) : Poly (n+1) :=
  X (Fin.last n) ^ 2 - up (F c R ε) + C δ

def hs (c : List (ClosedAtom n)) (R ε : ℝ) : List (Poly (n+1)) :=
  (gs' c R).toList.map fun g ↦ up (g + C ε)

lemma mem_clause {c : List (ClosedAtom n)} {x : RSpace n} :
    x ∈ (oneClause c).realization ↔ ∀ g ∈ gs c, 0 ≤ eval x g := by
  rw [oneClause_mem]
  simp only [gs,List.mem_toFinset,List.mem_map]
  constructor
  · rintro h _ ⟨u,hu,rfl⟩; exact (holds_iff u x).mp (h u hu)
  · intro h u hu; exact (holds_iff u x).mpr (h _ ⟨u,hu,rfl⟩)

lemma eval_bp (R : ℝ) (x : RSpace n) : eval x (bp R) = R - ∑ m, x m ^ 2 := by simp [bp]

lemma eval_F (c : List (ClosedAtom n)) (R ε : ℝ) (x : RSpace n) :
    eval x (F c R ε) = ∏ g ∈ gs' c R, (eval x g + ε) := by simp [F]

lemma mem_Z {c : List (ClosedAtom n)} {R ε δ : ℝ} {y : RSpace (n+1)} :
    y ∈ (smoothFormula (G c R ε δ) (hs c R ε)).realization ↔
      y (Fin.last n) ^ 2 - eval (init y) (F c R ε) + δ = 0 ∧
      ∀ g ∈ gs' c R, 0 ≤ eval (init y) g + ε := by
  rw [mem_smoothFormula]
  simp [G,hs]

/-! ### The geometric reduction -/

theorem doubling (hcv : FiniteCriticalValues) (c : List (ClosedAtom n))
    (hS : IsCompact (oneClause c).realization) {U : Set (RSpace n)} (hU : IsOpen U)
    (hSU : (oneClause c).realization ⊆ U) :
    ∃ R ε δ : ℝ,
      Bornology.IsBounded (smoothFormula (G c R ε δ) (hs c R ε)).realization ∧
      (∀ y ∈ (smoothFormula (G c R ε δ) (hs c R ε)).realization,
        (∀ h ∈ hs c R ε, 0 < eval y h) ∧ ∃ i, eval y (pderiv i (G c R ε δ)) ≠ 0) ∧
      (∀ y ∈ (smoothFormula (G c R ε δ) (hs c R ε)).realization, init y ∈ U) ∧
      ∃ σ : RSpace n → RSpace (n+1), Continuous σ ∧
        (∀ x ∈ (oneClause c).realization,
          σ x ∈ (smoothFormula (G c R ε δ) (hs c R ε)).realization) ∧
        ∀ x, init (σ x) = x := by
  set S := (oneClause c).realization
  obtain ⟨R,hR⟩ := hS.bddAbove_image (f := fun x : RSpace n ↦ ∑ m, x m ^ 2)
    (by fun_prop : Continuous fun x : RSpace n ↦ ∑ m, x m ^ 2).continuousOn
  have hR' (x) (hx : x ∈ S) : ∑ m, x m ^ 2 ≤ R := hR ⟨x,hx,rfl⟩
  let K := {x : RSpace n | ∑ m, x m ^ 2 ≤ R + 1}
  have hK : IsCompact K := isCompact_ballSet (R+1)
  -- choice of ε
  let cl : Fin 1 → List (ClosedAtom n) := fun _ ↦ (gs' c R).toList.map .ge
  have hrel (ε : ℝ) (x : RSpace n) : x ∈ relaxed (cl 0) ε ↔ ∀ g ∈ gs' c R, 0 ≤ eval x g + ε := by
    simp [relaxed,cl,eval_relax_ge]
  have hcl : ∀ i, {x | ∀ u ∈ cl i, u.Holds x} ⊆ S := by
    intro i x hx
    refine mem_clause.mpr fun g hg ↦ ?_
    exact hx (.ge g) (List.mem_map.mpr ⟨g,Finset.mem_toList.mpr (Finset.mem_insert_of_mem hg),rfl⟩)
  obtain ⟨ε0,hε0,hεU⟩ := exists_eps cl hU hSU hK hcl
  set ε := min ε0 1
  have hε : 0 < ε := lt_min hε0 one_pos
  -- choice of δ
  set L := (gs' c R).card
  have hFS (x) (hx : x ∈ S) : ε ^ L ≤ eval x (F c R ε) := by
    rw [eval_F,← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun g hg ↦ ?_
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rw [eval_bp]; linarith [hR' x hx]
    · linarith [mem_clause.mp hx g hg]
  obtain ⟨δ,⟨hδ0,hδ1⟩,hδc⟩ :=
    (Ioo_infinite (pow_pos hε L)).exists_notMem_finite (hcv n (F c R ε))
  -- bound for F on K
  obtain ⟨BF,hBF⟩ := hK.bddAbove_image (f := fun x ↦ eval x (F c R ε))
    (F c R ε).continuous_eval.continuousOn
  refine ⟨R,ε,δ,?_,fun y hy ↦ ?_,fun y hy ↦ ?_,?_⟩
  · -- boundedness
    refine (Metric.isBounded_closedBall (x := (0 : RSpace (n+1)))
      (r := max (max 1 (R+1)) (max 1 BF))).subset fun y hy ↦ ?_
    obtain ⟨hG,hg⟩ := mem_Z.mp hy
    have hb := hg (bp R) (Finset.mem_insert_self _ _)
    rw [eval_bp] at hb
    have hyK : init y ∈ K := by
      change ∑ m, init y m ^ 2 ≤ R + 1
      linarith [min_le_right ε0 1]
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hsq : y (Fin.last n) ^ 2 ≤ BF := by
        have := hBF ⟨init y,hyK,rfl⟩
        linarith
      have := abs_le_of_sumsq (x := fun _ : Fin 1 ↦ y (Fin.last n)) (R := BF)
        (by simpa using hsq) 0
      exact this.trans (le_max_right _ _)
    · exact (abs_le_of_sumsq hyK i).trans (le_max_left _ _)
  · -- smoothness
    obtain ⟨hG,hg⟩ := mem_Z.mp hy
    have hFpos : 0 < eval (init y) (F c R ε) := by nlinarith [sq_nonneg (y (Fin.last n))]
    have hpos : ∀ g ∈ gs' c R, 0 < eval (init y) g + ε := by
      intro g hgm
      rcases (hg g hgm).lt_or_eq with h|h
      · exact h
      · rw [eval_F,Finset.prod_eq_zero hgm h.symm] at hFpos
        exact absurd hFpos (lt_irrefl 0)
    refine ⟨fun h hh ↦ ?_,?_⟩
    · obtain ⟨g,hgm,rfl⟩ := List.mem_map.mp hh
      simpa using hpos g (Finset.mem_toList.mp hgm)
    · by_cases hy0 : y (Fin.last n) = 0
      · have hFδ : eval (init y) (F c R ε) = δ := by rw [hy0] at hG; linarith
        have : ¬ ∀ i, eval (init y) (pderiv i (F c R ε)) = 0 :=
          fun hall ↦ hδc ⟨init y,hFδ,hall⟩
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
  · -- projection
    obtain ⟨-,hg⟩ := mem_Z.mp hy
    have hb := hg (bp R) (Finset.mem_insert_self _ _)
    rw [eval_bp] at hb
    have hyK : init y ∈ K := by
      change ∑ m, init y m ^ 2 ≤ R + 1
      linarith [min_le_right ε0 1]
    refine hεU 0 ⟨hyK,relaxed_mono _ (min_le_left ε0 1) ((hrel ε _).mpr hg)⟩
  · -- section
    let σ (x : RSpace n) : RSpace (n+1) := lift x (Real.sqrt (eval x (F c R ε) - δ))
    refine ⟨σ,continuous_lift continuous_id
      ((F c R ε).continuous_eval.sub continuous_const).sqrt,fun x hx ↦ ?_,
      fun x ↦ init_lift _ _⟩
    rw [mem_Z]
    simp only [σ,init_lift,lift_last]
    refine ⟨?_,fun g hg ↦ ?_⟩
    · rw [Real.sq_sqrt (by linarith [hFS x hx])]; ring
    · rcases Finset.mem_insert.mp hg with rfl|hg
      · rw [eval_bp]; linarith [hR' x hx]
      · linarith [mem_clause.mp hx g hg]

/-! ### Complexity -/

lemma deg_norm (u : ClosedAtom n) : (norm u).totalDegree = u.poly.totalDegree := by
  cases u with
  | ge p => rfl
  | le p => exact totalDegree_neg p

lemma gs_sub (c : List (ClosedAtom n)) : gs c ⊆
    ((oneClause c).polys ×ˢ (Finset.univ : Finset Bool)).image
      fun pb ↦ if pb.2 then pb.1 else -pb.1 := by
  intro g hg
  simp only [gs,List.mem_toFinset,List.mem_map] at hg
  obtain ⟨u,hu,rfl⟩ := hg
  have hp : u.poly ∈ (oneClause c).polys :=
    ClosedFormula.atom_mem (φ := oneClause c) (List.mem_singleton_self c) hu
  refine Finset.mem_image.mpr ?_
  cases u with
  | ge p => exact ⟨(p,true),Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,rfl⟩
  | le p => exact ⟨(p,false),Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,rfl⟩

lemma card_gs (c : List (ClosedAtom n)) : (gs c).card ≤ 2 * (oneClause c).polys.card := by
  refine (Finset.card_le_card (gs_sub c)).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,mul_comm]

lemma deg_gs {c : List (ClosedAtom n)} {g : Poly n} (hg : g ∈ gs c) :
    g.totalDegree ≤ (oneClause c).polys.sup totalDegree := by
  simp only [gs,List.mem_toFinset,List.mem_map] at hg
  obtain ⟨u,hu,rfl⟩ := hg
  rw [deg_norm]
  exact Finset.le_sup (f := totalDegree)
    (ClosedFormula.atom_mem (φ := oneClause c) (List.mem_singleton_self c) hu)

lemma sup_le_complexity (φ : ClosedFormula n) : φ.polys.sup totalDegree ≤ φ.complexity := by
  rcases Nat.eq_zero_or_pos φ.polys.card with h|h
  · rw [Finset.card_eq_zero.mp h,Finset.sup_empty]; exact Nat.zero_le _
  · exact (le_max_right 1 _).trans (Nat.le_mul_of_pos_left _ h)

lemma deg_bp (R : ℝ) : (bp (n := n) R).totalDegree ≤ 2 := by
  unfold bp
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
  exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])

lemma deg_addC (g : Poly n) (ε : ℝ) : (g + C ε).totalDegree ≤ g.totalDegree :=
  (totalDegree_add _ _).trans (max_le le_rfl (by rw [totalDegree_C]; exact Nat.zero_le _))

lemma deg_F (c : List (ClosedAtom n)) (R ε : ℝ) :
    (F c R ε).totalDegree ≤ 2 + 2 * (oneClause c).complexity := by
  set c0 := (oneClause c).complexity
  set d := (oneClause c).polys.sup totalDegree
  have hsd : (oneClause c).polys.card * d ≤ c0 :=
    Nat.mul_le_mul_left _ (le_max_right 1 _)
  unfold F
  refine (totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ g ∈ gs' c R, (g + C ε).totalDegree ≤ 2 + ∑ g ∈ gs c, g.totalDegree := by
    unfold gs'
    by_cases hb : bp R ∈ gs c
    · rw [Finset.insert_eq_of_mem hb]
      exact (Finset.sum_le_sum fun g _ ↦ deg_addC g ε).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hb]
      exact Nat.add_le_add ((deg_addC _ ε).trans (deg_bp R))
        (Finset.sum_le_sum fun g _ ↦ deg_addC g ε)
  have hgs : ∑ g ∈ gs c, g.totalDegree ≤ (gs c).card * d := by
    simpa using Finset.sum_le_sum fun g hg ↦ deg_gs (c := c) hg
  have := Nat.mul_le_mul_right d (card_gs c)
  have : 2 * (oneClause c).polys.card * d = 2 * ((oneClause c).polys.card * d) := by ring
  omega

theorem complexity_Z (c : List (ClosedAtom n)) (R ε δ : ℝ) :
    (smoothFormula (G c R ε δ) (hs c R ε)).complexity ≤
      (2 + 2 * (oneClause c).complexity) * (2 + 2 * (oneClause c).complexity) := by
  set c0 := (oneClause c).complexity
  set d := (oneClause c).polys.sup totalDegree
  have hd : d ≤ c0 := sup_le_complexity _
  have hsd : (oneClause c).polys.card * d ≤ c0 :=
    Nat.mul_le_mul_left _ (le_max_right 1 _)
  have hgdeg : ∀ g ∈ gs' c R, g.totalDegree ≤ 2 + 2 * c0 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · have := deg_bp (n := n) R; omega
    · have := deg_gs hg; omega
  have hF := deg_F c R ε
  have hpolys : (smoothFormula (G c R ε δ) (hs c R ε)).polys ⊆
      insert (G c R ε δ) ((gs' c R).image fun g ↦ up (g + C ε)) := by
    intro p hp
    simp only [smoothFormula,oneClause,ClosedFormula.polys,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.mem_toFinset,List.mem_map,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hp
    obtain ⟨v,hv,rfl⟩ := hp
    rcases hv with (rfl|rfl)|⟨h,hh,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hh
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,Finset.mem_toList.mp hg,rfl⟩)
  have hcard : (smoothFormula (G c R ε δ) (hs c R ε)).polys.card ≤ 2 + 2 * c0 := by
    refine (Finset.card_le_card hpolys).trans ((Finset.card_insert_le _ _).trans ?_)
    have h1 := (Finset.card_image_le (s := gs' c R) (f := fun g ↦ up (g + C ε)))
    have h2 : (gs' c R).card ≤ (gs c).card + 1 := Finset.card_insert_le _ _
    have h3 := card_gs c
    have h4 : (oneClause c).polys.card ≤ c0 := ClosedFormula.card_le_complexity _
    omega
  have hdeg : ∀ p ∈ (smoothFormula (G c R ε δ) (hs c R ε)).polys,
      p.totalDegree ≤ 2 + 2 * c0 := by
    intro p hp
    rcases Finset.mem_insert.mp (hpolys hp) with rfl|hp
    · unfold G
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_))
        (by rw [totalDegree_C]; exact Nat.zero_le _))
      · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega)
      · exact (totalDegree_rename_le _ _).trans hF
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
      exact ((totalDegree_rename_le _ _).trans (deg_addC g ε)).trans (hgdeg g hg)
  unfold ClosedFormula.complexity
  exact Nat.mul_le_mul hcard (max_le (by omega) (Finset.sup_le hdeg))

end Doubling

/-! ### Torsion -/

lemma smooth_exp_le {k : ℕ} (C : ℕ) (hk : 1 ≤ k) : 4 * (k+1+1)^C ≤ (k+1)^(2*C+2) := by
  have h2 : 2 ≤ k+1 := by omega
  calc 4 * (k+1+1)^C ≤ 2^2 * (2*(k+1))^C :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(C+2) * (k+1)^C := by rw [mul_pow]; ring
    _ ≤ (k+1)^(C+2) * (k+1)^C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _)
    _ = (k+1)^(2*C+2) := by rw [← pow_add]; ring_nf

/-- **Doubling reduction for torsion.** With neighbourhood retracts and
finitely many critical values for polynomials, singly exponential torsion for
compact smooth hypersurface pieces gives it for basic closed sets. -/
theorem smoothTorsion_implies_basicTorsion (hr : NeighborhoodRetracts)
    (hcv : FiniteCriticalValues) (h : SinglyExpSmoothTorsion) : SinglyExpBasicTorsion := by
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
    obtain ⟨V,hV,hsub,r,hr'⟩ := hr k (oneClause c) hb
    have hcpt : IsCompact (oneClause c).realization :=
      Metric.isCompact_of_isClosed_isBounded (oneClause c).isClosed hb
    obtain ⟨R,ε,δ,hbd,hsm,hproj,σ,hσc,hσS,hbase⟩ := Doubling.doubling hcv c hcpt hV hsub
    set Z := smoothFormula (Doubling.G c R ε δ) (Doubling.hs c R ε)
    have hψ := hC (k+1) _ _ hbd hsm i
    change Finite (Tor Z.realization i) ∧
      Nat.log 2 (Nat.card (Tor Z.realization i)) ≤ singlyExp C (k+1) Z.size at hψ
    obtain ⟨hfin,hlog⟩ := hψ
    let s : C((oneClause c).realization, Z.realization) :=
      ⟨fun x ↦ ⟨σ x,hσS x x.property⟩,(hσc.comp continuous_subtype_val).subtype_mk _⟩
    let π : C(Z.realization, V) :=
      ⟨fun y ↦ ⟨Doubling.init y.val,hproj y y.property⟩,
        (Doubling.continuous_init.comp continuous_subtype_val).subtype_mk _⟩
    have hret (x : (oneClause c).realization) : (r.comp π) (s x) = x := by
      have e : π (s x) = ⟨x.val,hsub x.property⟩ := Subtype.ext (hbase x.val)
      change r (π (s x)) = x
      rw [e,hr']
    obtain ⟨f⟩ := tor_retract s (r.comp π) hret i
    refine ⟨Finite.of_injective f f.injective,?_⟩
    refine (Nat.log_mono_right (Nat.card_le_card_of_injective f f.injective)).trans
      (hlog.trans ?_)
    have hc := Doubling.complexity_Z c R ε δ
    have hsz : Z.size ≤ (oneClause c).size^4 := by
      unfold ClosedFormula.size
      set c0 := (oneClause c).complexity
      have : (2 + 2*c0)*(2 + 2*c0) + 2 ≤ (c0+2)^4 := by
        have h1 : (2 + 2*c0)*(2 + 2*c0) ≤ 4*(c0+2)^2 := by nlinarith
        have h2 : 4 ≤ (c0+2)^2 := by nlinarith
        nlinarith
      exact (Nat.add_le_add_right hc 2).trans this
    have hφ : 1 ≤ (oneClause c).size := by unfold ClosedFormula.size; omega
    unfold singlyExp
    calc Z.size ^ (k+1+1)^C ≤ ((oneClause c).size^4)^(k+1+1)^C := Nat.pow_le_pow_left hsz _
      _ = (oneClause c).size^(4*(k+1+1)^C) := by rw [← pow_mul]
      _ ≤ (oneClause c).size^((k+1)^(2*C+2)) :=
          Nat.pow_le_pow_right hφ (smooth_exp_le C hk)

/-- **Reduction of the torsion conjecture to smooth hypersurfaces.** Assuming
neighbourhood retracts and finitely many critical values (both classical and
qualitative), singly exponential torsion for compact pieces of smooth
algebraic hypersurfaces implies `SinglyExpTorsion` for all closed formulas,
including arbitrary unions and singularities. -/
theorem smoothTorsion_implies_torsion (hr : NeighborhoodRetracts)
    (hcv : FiniteCriticalValues) (h : SinglyExpSmoothTorsion) : SinglyExpTorsion :=
  basicTorsion_implies_torsion hr (smoothTorsion_implies_basicTorsion hr hcv h)

end SemialgebraicTriangulation
