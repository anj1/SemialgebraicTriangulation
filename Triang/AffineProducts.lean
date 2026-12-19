import Triang.DNF
import Triang.Intervals
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Reducing products of affine and nowhere-zero factors to affine sign
conditions. This includes polynomials in any one affine form, with a
different form allowed for each factor. -/
noncomputable section
open Classical MvPolynomial
namespace SemialgebraicTriangulation
variable {k : ℕ} {p q : Poly k}

inductive AffineProduct : Poly k → Prop
  | affine {p : Poly k} (h : p.totalDegree ≤ 1) : AffineProduct p
  | nonvanishing {p : Poly k} (h : ∀ x : RSpace k, eval x p ≠ 0) : AffineProduct p
  | mul {p q : Poly k} (hp : AffineProduct p) (hq : AffineProduct q) : AffineProduct (p*q)

namespace AffineProduct

lemma univariate (hp : p.totalDegree ≤ 1) (f : Polynomial ℝ) :
    AffineProduct (Polynomial.aeval p f) := by
  by_cases hf : f = 0
  · rw [hf,map_zero]
    exact .affine (by simp)
  by_cases hr : ∃ a, f.IsRoot a
  · obtain ⟨a,ha⟩ := hr
    obtain ⟨g,hg⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hne : g ≠ 0 := fun he ↦ hf (by rw [hg,he,mul_zero])
    have hlt : g.natDegree < f.natDegree := by
      rw [hg,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne,
        Polynomial.natDegree_X_sub_C]
      omega
    rw [hg,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    exact .mul (.affine ((totalDegree_sub_C_le p a).trans hp)) (univariate hp g)
  · refine .nonvanishing fun x hx ↦ hr ⟨eval x p,?_⟩
    change f.eval (eval x p) = 0
    have he := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) p f
    exact he.trans hx
termination_by f.natDegree

abbrev Over (S : Finset (Poly k)) := DNF ClosedAtom.Holds (fun a ↦ a.poly ∈ S)

lemma enlarge {S T : Finset (Poly k)} {f} (hf : Over S f) (hst : S ⊆ T) : Over T f := by
  obtain ⟨l,hl,he⟩ := hf
  exact ⟨l,fun c hc a ha ↦ hst (hl c hc a ha),he⟩

lemma const {f : RSpace k → Prop} (h : ∀ x, f x ↔ f 0) : Over ∅ f := by
  by_cases h0 : f 0
  · exact ⟨[[]],by simp,fun x ↦ by simp [h x,h0]⟩
  · exact ⟨[],by simp,fun x ↦ by simp [h x,h0]⟩

def Signs (p : Poly k) : Prop :=
  ∃ S : Finset (Poly k), S.card ≤ p.totalDegree ∧ (∀ q ∈ S, q.totalDegree ≤ 1) ∧
    Over S (fun x ↦ 0 ≤ eval x p) ∧ Over S (fun x ↦ eval x p ≤ 0)

lemma signs_affine (h : p.totalDegree ≤ 1) : Signs p := by
  by_cases hd : p.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hd]
    exact ⟨∅,by simp,by simp,const (by simp),const (by simp)⟩
  exact ⟨{p},by simp; omega,by simp [h],DNF.atom (a := ClosedAtom.ge p) (by simp [ClosedAtom.poly]),
    DNF.atom (a := ClosedAtom.le p) (by simp [ClosedAtom.poly])⟩

lemma signs_nonvanishing (h : ∀ x : RSpace k, eval x p ≠ 0) : Signs p := by
  have hn (x y : RSpace k) (hx : eval x p ≤ 0) (hy : 0 ≤ eval y p) : False := by
    obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x)
      (Set.mem_univ y) p.continuous_eval.continuousOn (Set.mem_Icc.mpr ⟨hx,hy⟩)
    exact h z hz
  refine ⟨∅,by simp,by simp,const fun x ↦ ?_,const fun x ↦ ?_⟩
  · exact ⟨fun hx ↦ (lt_of_not_ge fun h0 ↦ hn 0 x h0 hx).le,
      fun h0 ↦ (lt_of_not_ge fun hx ↦ hn x 0 hx h0).le⟩
  · exact ⟨fun hx ↦ (lt_of_not_ge fun h0 ↦ hn x 0 hx h0).le,
      fun h0 ↦ (lt_of_not_ge fun hx ↦ hn 0 x h0 hx).le⟩

lemma signs_mul (hp : Signs p) (hq : Signs q) : Signs (p*q) := by
  by_cases h : p*q = 0
  · rw [h]
    exact signs_affine (by simp)
  obtain ⟨s,hs,ds,ps,ns⟩ := hp
  obtain ⟨t,ht,dt,pt,nt⟩ := hq
  have p1 : Over (s ∪ t) _ := enlarge ps Finset.subset_union_left
  have n1 : Over (s ∪ t) _ := enlarge ns Finset.subset_union_left
  have p2 : Over (s ∪ t) _ := enlarge pt Finset.subset_union_right
  have n2 : Over (s ∪ t) _ := enlarge nt Finset.subset_union_right
  refine ⟨s ∪ t,?_,fun u hu ↦ (Finset.mem_union.mp hu).elim (ds u) (dt u),?_,?_⟩
  · rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  · exact ((p1.and p2).or (n1.and n2)).congr fun _ ↦ by rw [map_mul,mul_nonneg_iff]
  · exact ((p1.and n2).or (n1.and p2)).congr fun _ ↦ by rw [map_mul,mul_nonpos_iff]

theorem signs (hp : AffineProduct p) : Signs p := by
  induction hp with
  | affine h => exact signs_affine h
  | nonvanishing h => exact signs_nonvanishing h
  | mul _ _ h h' => exact signs_mul h h'

/-- A closed formula in these products admits an affine closed formula
with no increase in algebraic complexity. -/
theorem linearize (φ : ClosedFormula k) (h : ∀ p ∈ φ.polys, AffineProduct p) :
    ∃ ψ : ClosedFormula k, ψ.realization = φ.realization ∧ ψ.size ≤ φ.size ∧
      ∀ q ∈ ψ.polys, q.totalDegree ≤ 1 := by
  choose! S hs hd hp hn using fun p h' ↦ (h p h').signs
  let B := φ.polys.biUnion S
  have hc : B.card ≤ φ.complexity := by
    apply Finset.card_biUnion_le.trans
    unfold ClosedFormula.complexity
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun p h' ↦
      (hs p h').trans ((Finset.le_sup h').trans (le_max_right _ _))
  have hB (q) (hq : q ∈ B) : q.totalDegree ≤ 1 := by
    obtain ⟨p,hm,hq⟩ := Finset.mem_biUnion.mp hq
    exact hd p hm q hq
  have ho : Over B (fun x ↦ x ∈ φ.realization) := by
    refine DNF.any (l := φ.clauses) (F := fun c x ↦ ∀ a ∈ c, a.Holds x) fun c hc ↦ ?_
    refine DNF.all (l := c) (F := ClosedAtom.Holds) fun a ha ↦ ?_
    have h' := ClosedFormula.atom_mem hc ha
    have hsub : S a.poly ⊆ B := fun _ hu ↦ Finset.mem_biUnion.mpr ⟨_,h',hu⟩
    cases a with
    | ge p => exact enlarge (hp p h') hsub
    | le p => exact enlarge (hn p h') hsub
  obtain ⟨l,hl,he⟩ := ho
  let ψ : ClosedFormula k := ⟨l⟩
  have hsub : ψ.polys ⊆ B := by
    intro p hp
    simp only [ψ,ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hp
    obtain ⟨a,⟨c,hc,ha⟩,rfl⟩ := hp
    exact hl c hc a ha
  have hd' : ∀ q ∈ ψ.polys, q.totalDegree ≤ 1 := fun q hq ↦ hB q (hsub hq)
  refine ⟨ψ,Set.ext he,Nat.add_le_add_right ?_ 2,hd'⟩
  rw [ClosedFormula.complexity,max_eq_left (Finset.sup_le_iff.mpr hd'),mul_one]
  exact (Finset.card_le_card hsub).trans hc

end AffineProduct
end SemialgebraicTriangulation
