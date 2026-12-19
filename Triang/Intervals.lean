import Triang.Statements
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial

/-! In one variable each connected component is a closed interval, possibly
a singleton. The left endpoints are among the roots of the nonzero input
polynomials, so there are at most s·d components. -/
noncomputable section
open Set MvPolynomial Classical Filter Topology
namespace SemialgebraicTriangulation

lemma ClosedFormula.isClosed {k : ℕ} (φ : ClosedFormula k) : IsClosed φ.realization := by
  have he : φ.realization = ⋃ c ∈ {c | c ∈ φ.clauses}, ⋂ a ∈ c, {x | a.Holds x} := by
    ext x
    simp [realization]
  rw [he]
  apply φ.clauses.finite_toSet.isClosed_biUnion
  intro c _
  refine isClosed_biInter fun a _ ↦ ?_
  cases a with
  | ge p => exact isClosed_le continuous_const p.continuous_eval
  | le p => exact isClosed_le p.continuous_eval continuous_const

namespace Intervals

def vec (x : ℝ) : RSpace 1 := fun _ ↦ x

@[simp] lemma vec_apply (x : ℝ) (i) : vec x i = x := rfl
@[simp] lemma vec_coord (x : RSpace 1) : vec (x 0) = x := by
  funext i; rw [vec_apply, Subsingleton.elim i 0]

def univPoly (p : Poly 1) : Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 0 p).map (eval (0 : RSpace 0))

lemma eval_vec (p : Poly 1) (x : ℝ) :
    eval (vec x) p = (univPoly p).eval x := by
  have he : vec x = (Fin.cons x (0 : RSpace 0) : RSpace 1) := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  rw [he, eval_eq_eval_mv_eval']; rfl

def roots (φ : ClosedFormula 1) : Finset ℝ :=
  φ.polys.biUnion fun p ↦ (univPoly p).roots.toFinset

lemma roots_card (φ : ClosedFormula 1) : (roots φ).card ≤ φ.complexity := by
  refine Finset.card_biUnion_le.trans ?_
  unfold ClosedFormula.complexity
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  apply (Multiset.toFinset_card_le _).trans
  apply (Polynomial.card_roots' (univPoly p)).trans
  refine Polynomial.natDegree_map_le.trans ?_
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree p _).trans
    ((Finset.le_sup (f := totalDegree) hp).trans (le_max_right _ _))

def locus (φ : ClosedFormula 1) := vec ⁻¹' φ.realization

variable {φ : ClosedFormula 1} {x : ℝ}

lemma compact (hb : Bornology.IsBounded φ.realization) : IsCompact (locus φ) := by
  have hk := Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩
  have he : locus φ = (fun v : RSpace 1 ↦ v 0) '' φ.realization := by
    ext x
    exact ⟨fun hx ↦ ⟨vec x,hx,rfl⟩, by rintro ⟨v,hv,rfl⟩; simpa [locus]⟩
  rw [he]
  exact hk.image (continuous_apply _)

lemma interior_of_not_root (hx : x ∈ locus φ) (hn : x ∉ roots φ) :
    locus φ ∈ 𝓝 x := by
  obtain ⟨c,hc,h⟩ := hx
  have hev (a : ClosedAtom 1) (ha : a ∈ c) : ∀ᶠ y in 𝓝 x, a.Holds (vec y) := by
    have hp : a.poly ∈ φ.polys := by
      simp only [ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten]
      exact ⟨a,⟨c,hc,ha⟩,rfl⟩
    have hn' : eval (vec x) a.poly = 0 → ∀ y, eval (vec y) a.poly = 0 := by
      intro he y
      rw [eval_vec] at he ⊢
      have hz : univPoly a.poly = 0 := by
        by_contra hne
        exact hn (Finset.mem_biUnion.mpr ⟨_,hp,Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hne).mpr he)⟩)
      rw [hz,Polynomial.eval_zero]
    have hv : ContinuousAt (fun y ↦ eval (vec y) a.poly) x :=
      (a.poly.continuous_eval.comp (continuous_pi (fun _ ↦ continuous_id))).continuousAt
    specialize h a ha
    cases a with
    | ge p =>
      change 0 ≤ eval (vec x) p at h
      rcases h.eq_or_lt with h|h
      · exact Eventually.of_forall fun y ↦ (hn' h.symm y).ge
      · exact (continuousAt_const.eventually_lt hv h).mono fun _ hy ↦ hy.le
    | le p =>
      change eval (vec x) p ≤ 0 at h
      rcases h.eq_or_lt with h|h
      · exact Eventually.of_forall fun y ↦ (hn' h y).le
      · exact (hv.eventually_lt continuousAt_const h).mono fun _ hy ↦ hy.le
  have hev' := (eventually_all_finite c.finite_toSet
    (p := fun a y ↦ a.Holds (vec y))).mpr hev
  exact hev'.mono fun _ hy ↦ ⟨c,hc,hy⟩

lemma component_compact (hb : Bornology.IsBounded φ.realization) (hx : x ∈ locus φ) :
    IsCompact (connectedComponentIn (locus φ) x) := by
  have : CompactSpace (locus φ) := isCompact_iff_compactSpace.mp (compact hb)
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- Use left endpoints as indices, with no choice of a representative required. -/
def lefts (φ : ClosedFormula 1) : Finset ℝ :=
  (roots φ).filter fun a ↦ a ∈ locus φ ∧ a = sInf (connectedComponentIn (locus φ) a)

def right (φ : ClosedFormula 1) (a : ℝ) := sSup (connectedComponentIn (locus φ) a)

lemma left_mem (hb : Bornology.IsBounded φ.realization) (hx : x ∈ locus φ) :
    sInf (connectedComponentIn (locus φ) x) ∈ lefts φ := by
  let S := connectedComponentIn (locus φ) x
  let a := sInf S
  have hs := component_compact hb hx
  have ha : a ∈ S := hs.sInf_mem (connectedComponentIn_nonempty_iff.mpr hx)
  have ha' : a ∈ locus φ := connectedComponentIn_subset _ _ ha
  have he : S = connectedComponentIn (locus φ) a := connectedComponentIn_eq ha
  refine Finset.mem_filter.mpr ⟨?_,ha',congrArg sInf he⟩
  change a ∈ roots φ
  by_contra hn
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (interior_of_not_root ha' hn)
  obtain ⟨b,hbl,hba⟩ := exists_between hl
  have hbs : b ∈ S := by
    rw [he]
    exact isPreconnected_Ioo.subset_connectedComponentIn ⟨hl,hu⟩ hlu ⟨hbl,hba.trans hu⟩
  exact hba.not_ge (csInf_le hs.bddBelow hbs)

lemma interval_eq (hb : Bornology.IsBounded φ.realization) {a} (ha : a ∈ lefts φ) :
    Icc a (right φ a) = connectedComponentIn (locus φ) a := by
  obtain ⟨_,ha,he⟩ := Finset.mem_filter.mp ha
  have h := component_compact hb ha
  refine Subset.antisymm (isPreconnected_connectedComponentIn.Icc_subset
    (mem_connectedComponentIn ha) (h.sSup_mem (connectedComponentIn_nonempty_iff.mpr ha))) ?_
  exact fun y hy ↦ ⟨he.le.trans (csInf_le h.bddBelow hy),le_csSup h.bddAbove hy⟩

lemma ordered (hb : Bornology.IsBounded φ.realization) {a} (ha : a ∈ lefts φ) :
    a ≤ right φ a :=
  (show a ∈ Icc a (right φ a) by
    rw [interval_eq hb ha]
    exact mem_connectedComponentIn (Finset.mem_filter.mp ha).2.1).2

lemma mem_iff (hb : Bornology.IsBounded φ.realization) :
    x ∈ locus φ ↔ ∃ a ∈ lefts φ, x ∈ Icc a (right φ a) := by
  constructor
  · intro hx
    have h := left_mem hb hx
    refine ⟨_,h,?_⟩
    rw [interval_eq hb h, ← connectedComponentIn_eq
      ((component_compact hb hx).sInf_mem (connectedComponentIn_nonempty_iff.mpr hx))]
    exact mem_connectedComponentIn hx
  · rintro ⟨a,ha,hx⟩
    rw [interval_eq hb ha] at hx
    exact connectedComponentIn_subset _ _ hx

lemma disjoint (hb : Bornology.IsBounded φ.realization) {a b} (ha : a ∈ lefts φ)
    (hb' : b ∈ lefts φ) (hxa : x ∈ Icc a (right φ a)) (hxb : x ∈ Icc b (right φ b)) :
    a = b := by
  rw [interval_eq hb ha] at hxa
  rw [interval_eq hb hb'] at hxb
  exact (Finset.mem_filter.mp ha).2.2.trans
    ((congrArg sInf ((connectedComponentIn_eq hxa).trans (connectedComponentIn_eq hxb).symm)).trans
      (Finset.mem_filter.mp hb').2.2.symm)

lemma lefts_card (φ : ClosedFormula 1) : (lefts φ).card ≤ φ.complexity :=
  (Finset.card_filter_le _ _).trans (roots_card _)

end Intervals
end SemialgebraicTriangulation
