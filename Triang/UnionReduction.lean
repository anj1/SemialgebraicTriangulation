import Triang.ColoredPartition
import Triang.AffineCover
import Triang.Intervals
import Triang.DegreeZero
import Triang.Intersection
import Triang.Torsion

/-! Encoding a union of clauses as a retract of one basic closed set.

Let `S = ⋃ᵢ Sᵢ ⊆ ℝᵏ` be a bounded union of `M` clauses. Introduce `k+1`
pairs `(t_a, z_a)` with

* `t_a ≥ 0`, `∑ t_a = 1`, `∏ᵢ (z_a - (i+1) t_a) = 0`, and
* `t_a · qᵢ(x) · ∏_{ℓ ≠ i} (z_a - (ℓ+1) t_a)² ≥ 0` for every relaxed atom
  `qᵢ ≥ 0` of clause `i`.

When `t_a > 0` the pair selects one clause `i` by `z_a = (i+1) t_a`, and
the last constraint forces `x` into the relaxed clause `i`. The colored
partition of unity gives a continuous section `S → X`. The projection lands
in any prescribed neighbourhood of `S` once the relaxation is small. With a
neighbourhood retraction, `S` is a retract of the single basic closed set
`X ⊆ ℝ^(3k+2)`. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation
open AffineCover

namespace UnionReduction
variable {k M : ℕ}

/-- The ambient dimension `3k+2`: coordinates `x`, then `t`, then `z`. -/
abbrev dim (k : ℕ) := k + (k+1) + (k+1)

def xv (m : Fin k) : Fin (dim k) := Fin.castAdd _ (Fin.castAdd _ m)
def tv (a : Fin (k+1)) : Fin (dim k) := Fin.castAdd _ (Fin.natAdd k a)
def zv (a : Fin (k+1)) : Fin (dim k) := Fin.natAdd (k + (k+1)) a

/-- A point of `ℝ^(3k+2)` from its three blocks of coordinates. -/
def point (x : RSpace k) (t z : Fin (k+1) → ℝ) : RSpace (dim k) :=
  Fin.append (Fin.append x t) z

@[simp] lemma point_xv (x : RSpace k) (t z : Fin (k+1) → ℝ) (m : Fin k) :
    point x t z (xv m) = x m := by simp [point,xv]

@[simp] lemma point_tv (x : RSpace k) (t z : Fin (k+1) → ℝ) (a : Fin (k+1)) :
    point x t z (tv a) = t a := by simp [point,tv]

@[simp] lemma point_zv (x : RSpace k) (t z : Fin (k+1) → ℝ) (a : Fin (k+1)) :
    point x t z (zv a) = z a := by simp [point,zv]

lemma continuous_append {α : Type} [TopologicalSpace α] {m n : ℕ} {f : α → Fin m → ℝ}
    {g : α → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun w ↦ Fin.append (f w) (g w) := by
  refine continuous_pi fun j ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simp only [Fin.append_left]; exact (continuous_apply j).comp hf
  · simp only [Fin.append_right]; exact (continuous_apply j).comp hg

/-- The `x` block of a point. -/
def base (y : RSpace (dim k)) : RSpace k := fun m ↦ y (xv m)

lemma continuous_base : Continuous (base (k := k)) :=
  continuous_pi fun _ ↦ continuous_apply _

/-! ### Relaxed atoms -/

/-- The relaxed atom, written as a nonnegativity condition. -/
def relax (ε : ℝ) : ClosedAtom k → Poly k
  | .ge p => p + C ε
  | .le p => C ε - p

lemma eval_relax_ge (ε : ℝ) (p : Poly k) (x : RSpace k) :
    eval x (relax ε (.ge p)) = eval x p + ε := by simp [relax]

lemma eval_relax_le (ε : ℝ) (p : Poly k) (x : RSpace k) :
    eval x (relax ε (.le p)) = ε - eval x p := by simp [relax]

lemma relax_pos {ε : ℝ} (hε : 0 < ε) {u : ClosedAtom k} {x : RSpace k} (h : u.Holds x) :
    0 < eval x (relax ε u) := by
  cases u with
  | ge p => rw [eval_relax_ge]; change 0 ≤ eval x p at h; linarith
  | le p => rw [eval_relax_le]; change eval x p ≤ 0 at h; linarith

lemma relax_mono {ε ε' : ℝ} (h : ε ≤ ε') (u : ClosedAtom k) (x : RSpace k) :
    eval x (relax ε u) ≤ eval x (relax ε' u) := by
  cases u with
  | ge p => rw [eval_relax_ge,eval_relax_ge]; linarith
  | le p => rw [eval_relax_le,eval_relax_le]; linarith

lemma holds_of_relax {u : ClosedAtom k} {x : RSpace k}
    (h : ∀ n : ℕ, 0 ≤ eval x (relax (1/((n:ℝ)+1)) u)) : u.Holds x := by
  by_contra hn
  cases u with
  | ge p =>
    change ¬ 0 ≤ eval x p at hn
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (neg_pos.mpr (not_le.mp hn))
    have := h n
    rw [eval_relax_ge] at this
    linarith
  | le p =>
    change ¬ eval x p ≤ 0 at hn
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (not_le.mp hn)
    have := h n
    rw [eval_relax_le] at this
    linarith

/-! ### The basic closed set -/

/-- `z_a - (i+1) t_a`. -/
def lin (a : Fin (k+1)) (i : Fin M) : Poly (dim k) :=
  X (zv a) - C ((i : ℝ) + 1) * X (tv a)

/-- The selection polynomial `∏ᵢ (z_a - (i+1) t_a)`. -/
def sel (M : ℕ) (a : Fin (k+1)) : Poly (dim k) := ∏ i : Fin M, lin a i

/-- `∏_{ℓ ≠ i} (z_a - (ℓ+1) t_a)²`. -/
def others (a : Fin (k+1)) (i : Fin M) : Poly (dim k) :=
  ∏ ℓ ∈ Finset.univ.erase i, (lin a ℓ)^2

/-- `t_a · q(x) · ∏_{ℓ ≠ i} (z_a - (ℓ+1) t_a)²`. -/
def guard (a : Fin (k+1)) (i : Fin M) (q : Poly k) : Poly (dim k) :=
  X (tv a) * rename xv q * others a i

def ball (R : ℝ) : Poly (dim k) := C R - ∑ m : Fin k, X (xv m) ^ 2

def total (k : ℕ) : Poly (dim k) := ∑ a : Fin (k+1), X (tv a) - 1

/-- The atoms of the single clause. -/
def atoms (cl : Fin M → List (ClosedAtom k)) (ε R : ℝ) : List (ClosedAtom (dim k)) :=
  [.ge (ball R), .ge (total k), .le (total k)] ++
  (Finset.univ.toList.flatMap fun a : Fin (k+1) ↦
    [.ge (X (tv a)), .ge (sel M a), .le (sel M a)]) ++
  (Finset.univ.toList.flatMap fun a : Fin (k+1) ↦ Finset.univ.toList.flatMap fun i : Fin M ↦
    (cl i).map fun u ↦ .ge (guard a i (relax ε u)))

/-- The encoding basic closed formula in `ℝ^(3k+2)`. -/
def encode (cl : Fin M → List (ClosedAtom k)) (ε R : ℝ) : ClosedFormula (dim k) :=
  oneClause (atoms cl ε R)

section Eval
variable (y : RSpace (dim k))

@[simp] lemma eval_lin (a : Fin (k+1)) (i : Fin M) :
    eval y (lin a i) = y (zv a) - ((i : ℝ) + 1) * y (tv a) := by simp [lin]

lemma eval_sel (a : Fin (k+1)) : eval y (sel M a) = ∏ i : Fin M,
    (y (zv a) - ((i : ℝ) + 1) * y (tv a)) := by simp [sel]

lemma eval_guard (a : Fin (k+1)) (i : Fin M) (q : Poly k) :
    eval y (guard a i q) = y (tv a) * eval (base y) q *
      ∏ ℓ ∈ Finset.univ.erase i, (y (zv a) - ((ℓ : ℝ) + 1) * y (tv a))^2 := by
  simp only [guard,others,map_mul,eval_X,eval_rename,map_prod,map_pow,eval_lin]
  rfl

lemma eval_ball (R : ℝ) : eval y (ball R) = R - ∑ m : Fin k, base y m ^ 2 := by
  simp [ball,base]

lemma eval_total : eval y (total k) = ∑ a : Fin (k+1), y (tv a) - 1 := by simp [total]

end Eval

lemma mem_encode {cl : Fin M → List (ClosedAtom k)} {ε R : ℝ} {y : RSpace (dim k)} :
    y ∈ (encode cl ε R).realization ↔
      (∑ m : Fin k, base y m ^ 2 ≤ R) ∧ (∑ a : Fin (k+1), y (tv a) = 1) ∧
      (∀ a, 0 ≤ y (tv a) ∧ eval y (sel M a) = 0) ∧
      ∀ a i, ∀ u ∈ cl i, 0 ≤ eval y (guard a i (relax ε u)) := by
  rw [encode,oneClause_mem]
  simp only [atoms,List.mem_append,List.mem_cons,List.mem_flatMap,Finset.mem_toList,
    Finset.mem_univ,true_and,List.mem_map,List.not_mem_nil,or_false]
  constructor
  · intro h
    have hb := h _ (Or.inl (Or.inl (Or.inl rfl)))
    have ht1 := h _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    have ht2 := h _ (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
    simp only [ClosedAtom.Holds,eval_ball,eval_total] at hb ht1 ht2
    refine ⟨by linarith,by linarith,fun a ↦ ⟨?_,?_⟩,fun a i u hu ↦ ?_⟩
    · have := h _ (Or.inl (Or.inr ⟨a,Or.inl rfl⟩))
      simpa [ClosedAtom.Holds] using this
    · have h1 := h _ (Or.inl (Or.inr ⟨a,Or.inr (Or.inl rfl)⟩))
      have h2 := h _ (Or.inl (Or.inr ⟨a,Or.inr (Or.inr rfl)⟩))
      exact le_antisymm h2 h1
    · exact h _ (Or.inr ⟨a,i,u,hu,rfl⟩)
  · rintro ⟨hb,ht,hs,hg⟩ v hv
    rcases hv with ((rfl|rfl|rfl)|⟨a,rfl|rfl|rfl⟩)|⟨a,i,u,hu,rfl⟩
    · change 0 ≤ eval y (ball R); rw [eval_ball]; linarith
    · change 0 ≤ eval y (total k); rw [eval_total]; linarith
    · change eval y (total k) ≤ 0; rw [eval_total]; linarith
    · change 0 ≤ eval y (X (tv a)); simpa using (hs a).1
    · change 0 ≤ eval y (sel M a); rw [(hs a).2]
    · change eval y (sel M a) ≤ 0; rw [(hs a).2]
    · exact hg a i u hu

/-! ### Compactness: small relaxations stay in a neighbourhood -/

/-- The closed relaxed clause. -/
def relaxed (c : List (ClosedAtom k)) (ε : ℝ) : Set (RSpace k) :=
  {x | ∀ u ∈ c, 0 ≤ eval x (relax ε u)}

lemma isClosed_relaxed (c : List (ClosedAtom k)) (ε : ℝ) : IsClosed (relaxed c ε) := by
  have e : relaxed c ε = ⋂ u ∈ c, {x | 0 ≤ eval x (relax ε u)} := by
    ext x; simp [relaxed]
  rw [e]
  exact isClosed_biInter fun u _ ↦ isClosed_le continuous_const (relax ε u).continuous_eval

lemma relaxed_mono (c : List (ClosedAtom k)) {ε ε' : ℝ} (h : ε ≤ ε') :
    relaxed c ε ⊆ relaxed c ε' :=
  fun _ hx u hu ↦ (hx u hu).trans (relax_mono h u _)

lemma inv_succ_anti {a b : ℕ} (h : a ≤ b) : 1/((b:ℝ)+1) ≤ 1/((a:ℝ)+1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

lemma exists_eps (cl : Fin M → List (ClosedAtom k)) {S U K : Set (RSpace k)}
    (hU : IsOpen U) (hSU : S ⊆ U) (hK : IsCompact K)
    (hcl : ∀ i, {x | ∀ u ∈ cl i, u.Holds x} ⊆ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, K ∩ relaxed (cl i) ε ⊆ U := by
  have step (i : Fin M) : ∃ n : ℕ, Disjoint K (relaxed (cl i) (1/((n:ℝ)+1)) ∩ Uᶜ) := by
    refine hK.elim_directed_family_closed _
      (fun n ↦ (isClosed_relaxed _ _).inter hU.isClosed_compl) ?_ ?_
    · rw [Set.disjoint_iff]
      rintro x ⟨-,hx⟩
      simp only [mem_iInter,mem_inter_iff,mem_compl_iff] at hx
      exact (hx 0).2 (hSU (hcl i fun u hu ↦ holds_of_relax fun n ↦ (hx n).1 u hu))
    · intro n m
      have h (a b : ℕ) (hab : a ≤ b) : relaxed (cl i) (1/((b:ℝ)+1)) ∩ Uᶜ ⊆
          relaxed (cl i) (1/((a:ℝ)+1)) ∩ Uᶜ :=
        inter_subset_inter_left _ (relaxed_mono _ (inv_succ_anti hab))
      exact ⟨max n m,h _ _ (le_max_left _ _),h _ _ (le_max_right _ _)⟩
  choose n hn using step
  let N := Finset.univ.sup n
  refine ⟨1/((N:ℝ)+1),by positivity,fun i x ⟨hxK,hx⟩ ↦ ?_⟩
  by_contra hxU
  have hx' : x ∈ relaxed (cl i) (1/((n i : ℝ)+1)) :=
    relaxed_mono _ (inv_succ_anti (Finset.le_sup (Finset.mem_univ i))) hx
  exact Set.disjoint_left.mp (hn i) hxK ⟨hx',hxU⟩

lemma isCompact_ballSet (R : ℝ) : IsCompact {x : RSpace k | ∑ m, x m ^ 2 ≤ R} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : RSpace k)) (r := max 1 R)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
    intro m
    have hm : x m ^ 2 ≤ R := (Finset.single_le_sum (f := fun m ↦ x m ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)).trans hx
    rw [Real.norm_eq_abs]
    rcases le_or_gt |x m| 1 with h|h
    · exact h.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have : |x m| ≤ |x m| ^ 2 := by nlinarith
      rw [sq_abs] at this
      linarith

/-! ### Section and projection -/

/-- **Union reduction, geometric form.** A compact union of `M` clauses
admits a relaxation `ε` and a bound `R` such that the encoding basic closed set
projects into a given neighbourhood `U` and receives a continuous section
over `S`. -/
theorem section_projection (cl : Fin M → List (ClosedAtom k)) (hM : 0 < M)
    {S U : Set (RSpace k)} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hcl : S = ⋃ i, {x | ∀ u ∈ cl i, u.Holds x}) :
    ∃ ε R : ℝ, (∀ y ∈ (encode cl ε R).realization, base y ∈ U) ∧
      ∃ σ : RSpace k → RSpace (dim k), Continuous σ ∧
        (∀ x ∈ S, σ x ∈ (encode cl ε R).realization) ∧ ∀ x, base (σ x) = x := by
  obtain ⟨R,hR⟩ := hS.bddAbove_image (f := fun x : RSpace k ↦ ∑ m, x m ^ 2)
    (by fun_prop : Continuous fun x : RSpace k ↦ ∑ m, x m ^ 2).continuousOn
  have hR' (x) (hx : x ∈ S) : ∑ m, x m ^ 2 ≤ R := hR ⟨x,hx,rfl⟩
  have hsub (i : Fin M) : {x | ∀ u ∈ cl i, u.Holds x} ⊆ S :=
    fun x hx ↦ hcl ▸ mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨ε,hε,hεU⟩ := exists_eps cl hU hSU (isCompact_ballSet R) hsub
  let V (i : Fin M) : Set (RSpace k) := {x | ∀ u ∈ cl i, 0 < eval x (relax ε u)}
  have hV (i) : IsOpen (V i) := by
    have e : V i = ⋂ u ∈ (cl i).toFinset, {x | 0 < eval x (relax ε u)} := by
      ext x; simp [V]
    rw [e]
    exact isOpen_biInter_finset fun u _ ↦ isOpen_lt continuous_const (relax ε u).continuous_eval
  have hcov : S ⊆ ⋃ i, V i := by
    intro x hx
    rw [hcl] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,fun u hu ↦ relax_pos hε (hi u hu)⟩
  obtain ⟨t,I,ht,hz,htnn,hsum,hmem⟩ := Colored.partition hS hM V hV hcov
  refine ⟨ε,R,?_,?_⟩
  · intro y hy
    obtain ⟨hb,hs,hsel,hg⟩ := mem_encode.mp hy
    have : ∃ a, 0 < y (tv a) := by
      by_contra hn
      push Not at hn
      have : ∑ a : Fin (k+1), y (tv a) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ le_antisymm (hn a) (hsel a).1
      linarith
    obtain ⟨a,ha⟩ := this
    have hp := (hsel a).2
    rw [eval_sel,Finset.prod_eq_zero_iff] at hp
    obtain ⟨i,-,hi⟩ := hp
    have hz' : y (zv a) = ((i : ℝ) + 1) * y (tv a) := by linarith
    refine hεU i ⟨hb,fun u hu ↦ ?_⟩
    have h := hg a i u hu
    rw [eval_guard] at h
    have hP : 0 < ∏ ℓ ∈ Finset.univ.erase i, (y (zv a) - ((ℓ : ℝ) + 1) * y (tv a))^2 := by
      refine Finset.prod_pos fun ℓ hℓ ↦ ?_
      have hne : (i : ℝ) ≠ ℓ := by
        intro he
        exact (Finset.ne_of_mem_erase hℓ) (Fin.ext (by exact_mod_cast he.symm))
      have : y (zv a) - ((ℓ : ℝ) + 1) * y (tv a) = ((i : ℝ) - ℓ) * y (tv a) := by
        rw [hz']; ring
      rw [this]
      exact lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hne) ha.ne')))
    by_contra hq
    have : y (tv a) * eval (base y) (relax ε u) *
        ∏ ℓ ∈ Finset.univ.erase i, (y (zv a) - ((ℓ : ℝ) + 1) * y (tv a))^2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (not_le.mp hq)) hP
    linarith
  let σ (x : RSpace k) : RSpace (dim k) :=
    point x (fun a ↦ t a x) (fun a ↦ t a x * ((I a x : ℝ) + 1))
  have hbase (x) : base (σ x) = x := funext fun m ↦ point_xv _ _ _ m
  refine ⟨σ,?_,fun x hx ↦ ?_,hbase⟩
  · exact continuous_append (continuous_append continuous_id (continuous_pi ht))
      (continuous_pi hz)
  rw [mem_encode]
  refine ⟨by rw [hbase]; exact hR' x hx,?_,fun a ↦ ⟨?_,?_⟩,fun a i u hu ↦ ?_⟩
  · simpa [σ] using hsum x
  · simpa [σ] using htnn a x
  · rw [eval_sel]
    refine Finset.prod_eq_zero (Finset.mem_univ (I a x)) ?_
    simp [σ]; ring
  · rw [eval_guard,hbase]
    simp only [σ,point_tv,point_zv]
    rcases (htnn a x).lt_or_eq with hp|h0
    · by_cases hi : i = I a x
      · subst hi
        exact mul_nonneg (mul_nonneg (htnn a x) (hmem a x hx hp u hu).le)
          (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ _⟩)
          (by ring),mul_zero]
    · rw [← h0]; simp

/-! ### Complexity of the encoding -/

lemma deg_lin (a : Fin (k+1)) (i : Fin M) : (lin a i).totalDegree ≤ 1 := by
  unfold lin
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,totalDegree_X]

lemma deg_sel (a : Fin (k+1)) : (sel M a).totalDegree ≤ M := by
  unfold sel
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin M, (lin a i).totalDegree ≤ ∑ _i : Fin M, 1 :=
        Finset.sum_le_sum fun i _ ↦ deg_lin a i
    _ = M := by simp

lemma deg_others (a : Fin (k+1)) (i : Fin M) : (others a i).totalDegree ≤ 2 * M := by
  unfold others
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ ℓ ∈ Finset.univ.erase i, ((lin a ℓ)^2).totalDegree
        ≤ ∑ _ℓ ∈ Finset.univ.erase i, 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ (totalDegree_pow _ _).trans (by
          have := deg_lin a ℓ; omega)
    _ ≤ ∑ _ℓ : Fin M, 2 := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = 2 * M := by simp [mul_comm]

lemma deg_relax (ε : ℝ) (u : ClosedAtom k) : (relax ε u).totalDegree ≤ u.poly.totalDegree := by
  cases u with
  | ge p =>
    refine (totalDegree_add _ _).trans (max_le le_rfl ?_)
    rw [totalDegree_C]; exact Nat.zero_le _
  | le p =>
    refine (totalDegree_sub _ _).trans (max_le ?_ le_rfl)
    rw [totalDegree_C]; exact Nat.zero_le _

lemma deg_guard (a : Fin (k+1)) (i : Fin M) (q : Poly k) :
    (guard a i q).totalDegree ≤ 1 + q.totalDegree + 2 * M := by
  unfold guard
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (deg_others a i))
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le ?_)
  exact totalDegree_rename_le _ _

lemma deg_ball (R : ℝ) : (ball (k := k) R).totalDegree ≤ 2 := by
  unfold ball
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
  exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])

lemma deg_total : (total k).totalDegree ≤ 1 := by
  unfold total
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦ (totalDegree_X _).le)

/-- The atoms of a formula, as a finite set. -/
def atomSet (φ : ClosedFormula k) : Finset (ClosedAtom k) :=
  (φ.polys ×ˢ (Finset.univ : Finset Bool)).image fun pb ↦
    if pb.2 then .ge pb.1 else .le pb.1

lemma mem_atomSet {φ : ClosedFormula k} {u : ClosedAtom k} (h : u.poly ∈ φ.polys) :
    u ∈ atomSet φ := by
  cases u with
  | ge p => exact Finset.mem_image.mpr ⟨(p,true),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩
  | le p => exact Finset.mem_image.mpr ⟨(p,false),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩

lemma card_atomSet (φ : ClosedFormula k) : (atomSet φ).card ≤ 2 * φ.polys.card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,mul_comm]

/-- The encoding of clauses of `φ` has complexity
`≤ (2 + 2(k+1) + 2(k+1)·M·s) · (2M + c + 2)`. -/
theorem complexity_encode {φ : ClosedFormula k} (cl : Fin M → List (ClosedAtom k))
    (hcl : ∀ i, cl i ∈ φ.clauses) (ε R : ℝ) :
    (encode cl ε R).complexity ≤
      (2 + 2*(k+1) + 2*(k+1)*M*φ.polys.card) * (2*M + φ.complexity + 2) := by
  let A := atomSet φ
  let T : Finset (Poly (dim k)) :=
    {ball R, total k} ∪ Finset.univ.image (fun a : Fin (k+1) ↦ X (tv a)) ∪
      Finset.univ.image (sel M) ∪
      (Finset.univ ×ˢ Finset.univ ×ˢ A).image
        (fun x : Fin (k+1) × Fin M × ClosedAtom k ↦ guard x.1 x.2.1 (relax ε x.2.2))
  have hpolys : (encode cl ε R).polys ⊆ T := by
    intro p hp
    simp only [encode,oneClause,ClosedFormula.polys,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.mem_toFinset,List.mem_map] at hp
    obtain ⟨v,hv,rfl⟩ := hp
    simp only [atoms,List.mem_append,List.mem_cons,List.mem_flatMap,Finset.mem_toList,
      Finset.mem_univ,true_and,List.mem_map,List.not_mem_nil,or_false] at hv
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and,Finset.mem_product]
    rcases hv with ((rfl|rfl|rfl)|⟨a,rfl|rfl|rfl⟩)|⟨a,i,u,hu,rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inr ⟨a,rfl⟩))
    · exact Or.inl (Or.inr ⟨a,rfl⟩)
    · exact Or.inl (Or.inr ⟨a,rfl⟩)
    · exact Or.inr ⟨(a,i,u),mem_atomSet (ClosedFormula.atom_mem (hcl i) hu),rfl⟩
  have hcard : T.card ≤ 2 + 2*(k+1) + 2*(k+1)*M*φ.polys.card := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _).trans ?_
    have h1 : ({ball R, total k} : Finset (Poly (dim k))).card ≤ 2 := Finset.card_le_two
    have h2 : (Finset.univ.image (fun a : Fin (k+1) ↦ X (R := ℝ) (tv a))).card ≤ k+1 :=
      Finset.card_image_le.trans (by simp)
    have h3 : (Finset.univ.image (sel (k := k) M)).card ≤ k+1 :=
      Finset.card_image_le.trans (by simp)
    have h4 : ((Finset.univ ×ˢ Finset.univ ×ˢ A).image
        (fun x : Fin (k+1) × Fin M × ClosedAtom k ↦ guard x.1 x.2.1 (relax ε x.2.2))).card ≤
        (k+1)*M*(2*φ.polys.card) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product,Finset.card_product,Finset.card_univ,Finset.card_univ,
        Fintype.card_fin,Fintype.card_fin,← mul_assoc]
      exact Nat.mul_le_mul_left _ (card_atomSet φ)
    have : (k+1)*M*(2*φ.polys.card) = 2*(k+1)*M*φ.polys.card := by ring
    omega
  have hdeg : ∀ p ∈ (encode cl ε R).polys, p.totalDegree ≤ 2*M + φ.complexity + 2 := by
    intro p hp
    have hp' := hpolys hp
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and,Finset.mem_product] at hp'
    rcases hp' with (((rfl|rfl)|⟨a,rfl⟩)|⟨a,rfl⟩)|⟨⟨a,i,u⟩,hu,rfl⟩
    · have := deg_ball (k := k) R; omega
    · have := deg_total (k := k); omega
    · rw [totalDegree_X]; omega
    · have := deg_sel (k := k) (M := M) a; omega
    · dsimp only
      refine (deg_guard a i _).trans ?_
      have hu' : u.poly ∈ φ.polys := by
        change u ∈ A at hu
        obtain ⟨⟨q,b⟩,hq,rfl⟩ := Finset.mem_image.mp hu
        cases b <;> simpa [ClosedAtom.poly] using (Finset.mem_product.mp hq).1
      have := (deg_relax ε u).trans (ClosedFormula.degree_le_complexity hu')
      omega
  unfold ClosedFormula.complexity
  refine Nat.mul_le_mul ((Finset.card_le_card hpolys).trans hcard) (max_le (by omega) ?_)
  exact Finset.sup_le hdeg

end UnionReduction
end SemialgebraicTriangulation
