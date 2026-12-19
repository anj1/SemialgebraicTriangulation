import Triang.SignConditions
import Triang.DNF
import Triang.PatternRegions
import Mathlib.Analysis.Convex.Contractible

/-! Singly exponential Leray covers for convex clauses, in arbitrary dimension.
Choose one witness clause per realized sign pattern. Using all clauses would
not give a bound in terms of the number of distinct polynomials. -/
noncomputable section
open Classical MvPolynomial
namespace SemialgebraicTriangulation
namespace AffineCover
open SignConditions
variable {k : ℕ}

def exponent : Option (Fin k) → Fin k →₀ ℕ
  | none => 0
  | some i => Finsupp.single i 1

def coord (x : RSpace k) : Option (Fin k) → ℝ
  | none => 1
  | some i => x i

lemma support_affine {p : Poly k} (hp : p.totalDegree ≤ 1) :
    p.support ⊆ Finset.univ.image exponent := by
  intro m hm
  have hc : (Finsupp.toMultiset m).card ≤ 1 := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hm).trans hp
  have hi := Function.LeftInverse.injective
    (show Function.LeftInverse Multiset.toFinsupp (Finsupp.toMultiset (α := Fin k))
      from Finsupp.toMultiset_toFinsupp)
  apply Finset.mem_image.mpr
  rcases Nat.eq_zero_or_pos (Finsupp.toMultiset m).card with h|h
  · exact ⟨none,Finset.mem_univ _,hi (by simp [exponent,Multiset.card_eq_zero.mp h])⟩
  · obtain ⟨i,hi'⟩ := Multiset.card_eq_one.mp (hc.antisymm h)
    exact ⟨some i,Finset.mem_univ _,hi (by simp [exponent,hi'])⟩

lemma eval_eq {p : Poly k} (hp : p.totalDegree ≤ 1) (x : RSpace k) :
    eval x p = ∑ i, p.coeff (exponent i) * coord x i := by
  have hi : Function.Injective (exponent (k := k)) := by
    intro a b he
    cases a <;> cases b <;> simp [exponent,Finsupp.single_left_inj (by decide : 1 ≠ (0:ℕ))] at *
    · exact (Finsupp.single_ne_zero.mpr one_ne_zero) he.symm
    · assumption
  have he : p = ∑ m ∈ Finset.univ.image exponent, monomial m (p.coeff m) := by
    apply (as_sum p).trans
    exact Finset.sum_subset (support_affine hp) fun m _ hm ↦ by
      rw [notMem_support_iff.mp hm, map_zero]
  conv => lhs; rhs; rw [he]
  rw [Finset.sum_image hi.injOn, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> simp [eval_monomial,exponent,coord,Finsupp.prod_single_index]

lemma eval_combo {p : Poly k} (hp : p.totalDegree ≤ 1) (x y : RSpace k)
    {a b : ℝ} (hab : a+b=1) :
    eval (a • x + b • y) p = a * eval x p + b * eval y p := by
  rw [eval_eq hp, eval_eq hp, eval_eq hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : coord (a • x + b • y) i = a * coord x i + b * coord y i := by
    cases i <;> simp [coord,hab]
  rw [he]; ring

lemma convex_atom (u : ClosedAtom k) (h : u.poly.totalDegree ≤ 1) :
    Convex ℝ {x | u.Holds x} := by
  intro x hx y hy a b ha hb hab
  cases u with
  | ge p =>
    change 0 ≤ eval _ p
    rw [eval_combo (p := p) h x y hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  | le p =>
    change eval _ p ≤ 0
    rw [eval_combo (p := p) h x y hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

abbrev Labels (φ : ClosedFormula k) := ↥φ.polys × Bool

def value (φ : ClosedFormula k) (i : Labels φ) (x : RSpace k) : ℝ :=
  if i.2 then eval x i.1.val else -eval x i.1.val

def family (φ : ClosedFormula k) := patterns (value φ) φ.realization

variable {φ : ClosedFormula k}

lemma family_card (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    (family φ).card ≤ (φ.polys.card * 2 + 1) ^ (k+1) := by
  let c (i : Labels φ) (j : Option (Fin k)) :=
    if i.2 then i.1.val.coeff (exponent j) else -i.1.val.coeff (exponent j)
  have he (i : Labels φ) (x : RSpace k) : value φ i x = ∑ j, c i j * coord x j := by
    rw [value,eval_eq (h _ i.1.property)]
    cases hi : i.2 <;> simp [c,hi,Finset.sum_neg_distrib]
  simpa only [family, Labels,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    Fintype.card_fin,Fintype.card_coe] using count φ.realization c coord he

lemma same_truth {x y : RSpace k} (he : pattern (value φ) x = pattern (value φ) y)
    {u : ClosedAtom k} (hu : u.poly ∈ φ.polys) : u.Holds x → u.Holds y := by
  have hm (i : Labels φ) : 0 ≤ value φ i x ↔ 0 ≤ value φ i y := by
    rw [← mem_pattern, he, mem_pattern]
  cases u with
  | ge p => exact (hm (⟨p,hu⟩,true)).mp
  | le p => simpa [value,ClosedAtom.Holds] using (hm (⟨p,hu⟩,false)).mp

def oneClause (c : List (ClosedAtom k)) : ClosedFormula k := ⟨[c]⟩

lemma oneClause_mem {c : List (ClosedAtom k)} {x : RSpace k} :
    x ∈ (oneClause c).realization ↔ ∀ u ∈ c, u.Holds x := by
  simp [oneClause,ClosedFormula.realization]

lemma oneClause_size {c} (hc : c ∈ φ.clauses) : (oneClause c).complexity ≤ φ.complexity := by
  have hs : (oneClause c).polys ⊆ φ.polys := by
    intro p hp
    simp only [ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten,
      oneClause,List.mem_singleton] at hp
    obtain ⟨u,⟨_,rfl,hu⟩,rfl⟩ := hp
    exact ClosedFormula.atom_mem hc hu
  exact Nat.mul_le_mul (Finset.card_le_card hs) (max_le_max le_rfl (Finset.sup_mono hs))

lemma oneClause_convex (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1)
    {c} (hc : c ∈ φ.clauses) : Convex ℝ (oneClause c).realization := by
  intro x hx y hy a b ha hb hab
  refine oneClause_mem.mpr fun u hu ↦ ?_
  exact convex_atom u (h _ (ClosedFormula.atom_mem hc hu)) (oneClause_mem.mp hx u hu)
    (oneClause_mem.mp hy u hu) ha hb hab

lemma select (s : family φ) : ∃ c ∈ φ.clauses, ∀ y, pattern (value φ) y = s.val →
    y ∈ (oneClause c).realization := by
  obtain ⟨x,⟨c,hc,hx⟩,he⟩ := mem_patterns.mp s.property
  refine ⟨c,hc,fun y hy ↦ oneClause_mem.mpr fun u hu ↦ ?_⟩
  exact same_truth (he.trans hy.symm) (ClosedFormula.atom_mem hc hu) (hx u hu)

def signed (φ : ClosedFormula k) (i : Labels φ) : Poly k :=
  if i.2 then i.1.val else -i.1.val

lemma eval_signed (φ : ClosedFormula k) (i : Labels φ) (x : RSpace k) :
    eval x (signed φ i) = value φ i x := by
  cases hi : i.2 <;> simp [signed,value,hi]

lemma signed_degree (φ : ClosedFormula k) (i : Labels φ) :
    (signed φ i).totalDegree ≤ max 1 (φ.polys.sup totalDegree) := by
  have hd := (Finset.le_sup (f := totalDegree) i.1.property).trans (le_max_right 1 _)
  cases hi : i.2 <;> simpa [signed,hi,totalDegree_neg] using hd

lemma pattern_bound (φ : ClosedFormula k) : (family φ).card ≤ (4*φ.complexity+3)^k := by
  have he := PatternRegions.pattern_count (signed φ) (signed_degree φ) φ.realization
  simp only [eval_signed,Labels,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at he
  unfold family ClosedFormula.complexity
  exact he.trans_eq (congrArg (· ^ k) (by ring))

lemma absorb_count (φ : ClosedFormula k) : (4*φ.complexity+3)^k ≤ singlyExp 2 k φ.size := by
  calc
    _ ≤ (φ.size^2)^k := Nat.pow_le_pow_left (by unfold ClosedFormula.size; nlinarith) _
    _ ≤ _ := by
      rw [← pow_mul,singlyExp]
      exact Nat.pow_le_pow_right (by unfold ClosedFormula.size; omega) (by nlinarith)

end AffineCover
open AffineCover SignConditions

/-- Every closed formula can be covered by singly exponentially many of its
own clauses, even when neither the degree nor the initial length is fixed. -/
theorem small_clause_cover {k : ℕ} (φ : ClosedFormula k) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k), M ≤ (4*φ.complexity+3)^k ∧
      (∀ j, ∃ c ∈ φ.clauses, U j = oneClause c) ∧
      (⋃ j, (U j).realization) = φ.realization := by
  choose c hc cover using fun s : family φ ↦ select s
  let e := (family φ).equivFin.symm
  let U := fun i ↦ oneClause (c (e i))
  refine ⟨_,U,pattern_bound φ,fun i ↦ ⟨_,hc (e i),rfl⟩,?_⟩
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨_,hc (e i),oneClause_mem.mp hx⟩
    · intro hx
      let s : family φ := ⟨_,mem_patterns.mpr ⟨x,hx,rfl⟩⟩
      obtain ⟨i,hi⟩ := e.surjective s
      exact ⟨i, cover _ x (by rw [hi])⟩

/-- A sufficient geometric condition on the individual clauses. The
atoms defining a convex clause may have arbitrarily large degree. -/
theorem lerayCover_convex_clauses {k : ℕ} (φ : ClosedFormula k)
    (h : ∀ c ∈ φ.clauses, Convex ℝ (oneClause c).realization) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 2 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 2 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  obtain ⟨M,U,hM,hU,he⟩ := small_clause_cover φ
  refine ⟨M,U,hM.trans (absorb_count φ),?_,he,?_⟩
  · intro i
    obtain ⟨c,hc,hu⟩ := hU i
    rw [hu]
    exact (oneClause_size hc).trans
      ((show φ.complexity ≤ φ.size by unfold ClosedFormula.size; omega).trans
        (Nat.le_self_pow (by positivity) _))
  · intro J _ hJ
    have hv (i : Fin M) : Convex ℝ (U i).realization := by
      obtain ⟨c,hc,hu⟩ := hU i
      rw [hu]
      exact h c hc
    exact (convex_iInter fun i ↦ convex_iInter fun _ ↦ hv i).contractibleSpace hJ

/-- The Leray cover bound holds with C = 2 for all affine inputs. In fact
the proof does not require boundedness of the input set. -/
theorem lerayCover_affine {k : ℕ} (φ : ClosedFormula k)
    (h : ∀ p ∈ φ.polys, p.totalDegree ≤ 1) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 2 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 2 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  exact lerayCover_convex_clauses φ fun _ hc ↦ oneClause_convex h hc

end SemialgebraicTriangulation
