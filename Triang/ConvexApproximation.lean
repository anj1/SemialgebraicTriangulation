import Triang.ConvexSeparation
import Triang.ConvexNerve

/-! Bounded polyhedral models for unions of compact convex sets, with an
explicit bound on the number of distinct affine polynomials. -/
noncomputable section
open Set Classical MvPolynomial
namespace SemialgebraicTriangulation.ConvexNerve
variable {k M : ℕ} {A : Fin M → Set (RSpace k)} {P : Finset (Poly k)}

lemma enlarge_closed (S : Set (RSpace k)) (P : Finset (Poly k)) : IsClosed (enlarge P S) := by
  have he : enlarge P S = ⋂ p ∈ P, ⋂ _ : S ⊆ half p, half p := by
    ext
    simp [enlarge]
  rw [he]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ half_closed _

lemma enlarge_convex (S : Set (RSpace k)) (h : ∀ p ∈ P, p.totalDegree ≤ 1) :
    Convex ℝ (enlarge P S) := by
  intro x hx y hy a b ha hb hab p hp hsub
  exact half_convex (h _ hp) (hx p hp hsub) (hy p hp hsub) ha hb hab

lemma enlarge_anti {Q : Finset (Poly k)} (h : P ⊆ Q) (S : Set (RSpace k)) :
    enlarge Q S ⊆ enlarge P S :=
  fun _ hx p hp ↦ hx p (h hp)

/-- Shared bounding box for an arbitrary bounded family. -/
lemma box (hb : Bornology.IsBounded (⋃ i, A i)) :
    ∃ Q : Finset (Poly k), Q.card ≤ 2*k ∧ (∀ p ∈ Q, p.totalDegree ≤ 1) ∧
      Bornology.IsBounded (⋃ i, enlarge Q (A i)) := by
  obtain ⟨R,hR,hr⟩ := hb.subset_closedBall_lt 0 (0 : RSpace k)
  let L := fun i : Fin k ↦ (C (-R) - X i : Poly k)
  let U := fun i : Fin k ↦ (X i - C R : Poly k)
  let Q := Finset.univ.image L ∪ Finset.univ.image U
  refine ⟨Q,?_,?_,?_⟩
  · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans ?_)
    simp [two_mul]
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    all_goals exact (totalDegree_sub _ _).trans (by simp)
  · have hL (i) (x) : x ∈ half (L i) ↔ -R ≤ x i := by simp [half,L]
    have hU (i) (x) : x ∈ half (U i) ↔ x i ≤ R := by simp [half,U]
    have hc (j) (x) (hx : x ∈ A j) (i) : -R ≤ x i ∧ x i ≤ R := by
      have hx' := Metric.mem_closedBall.mp (hr (mem_iUnion.mpr ⟨j,hx⟩))
      simpa [Real.dist_eq,abs_le] using (dist_pi_le_iff hR.le).mp hx' i
    refine (Metric.isBounded_iff_subset_closedBall (0 : RSpace k)).mpr ⟨R,?_⟩
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff hR.le).mpr
    intro i
    rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_le]
    exact ⟨(hL i x).mp (hj _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      fun y hy ↦ (hL i y).mpr (hc _ _ hy i).1),
      (hU i x).mp (hj _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      fun y hy ↦ (hU i y).mpr (hc _ _ hy i).2)⟩

lemma formula (P : Finset (Poly k)) (A : Fin M → Set (RSpace k)) :
    ∃ ψ : ClosedFormula k, ψ.realization = ⋃ i, enlarge P (A i) ∧ ψ.polys ⊆ P := by
  let c (i) := ((P.filter fun p ↦ A i ⊆ half p).toList.map ClosedAtom.le)
  let ψ : ClosedFormula k := ⟨Finset.univ.toList.map c⟩
  refine ⟨ψ,?_,?_⟩
  · ext x
    simp [ψ,c,ClosedFormula.realization,ClosedAtom.Holds,enlarge,half]
    apply exists_congr
    intro i
    exact ⟨fun h p hp hs ↦ h p (Finset.mem_filter.mpr ⟨hp,hs⟩),
      fun h p hp ↦ h p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2⟩
  · intro p hp
    simp only [ψ,c,ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten,
      Finset.mem_toList] at hp
    obtain ⟨u,⟨_,⟨i,_,rfl⟩,hu⟩,rfl⟩ := hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).1

/-- A polyhedral replacement in the same ambient dimension, with size
independent of the descriptions of the individual convex pieces. -/
theorem approximation (ha : ∀ i, Convex ℝ (A i)) (hc : ∀ i, IsClosed (A i))
    (hb : Bornology.IsBounded (⋃ i, A i)) :
    ∃ ψ : ClosedFormula k, Bornology.IsBounded ψ.realization ∧
      (∀ p ∈ ψ.polys, p.totalDegree ≤ 1) ∧ ψ.size ≤ (M+1)^(k+1)*(k+1)+2*k+2 ∧
      Nonempty (ContinuousMap.HomotopyEquiv ψ.realization ↥(⋃ i, A i)) := by
  have hcomp (i) : IsCompact (A i) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hc i,hb.subset (subset_iUnion A i)⟩
  obtain ⟨P,hP,hP',hcuts⟩ := cuts ha hcomp
  obtain ⟨Q,hQ,hQ',hbox⟩ := box hb
  let W := P ∪ Q
  let B := fun i ↦ enlarge W (A i)
  have hd : ∀ p ∈ W, p.totalDegree ≤ 1 :=
    fun p hp ↦ (Finset.mem_union.mp hp).elim (hP' _) (hQ' _)
  have hn (J : Finset (Fin M)) : (⋂ i ∈ J, B i).Nonempty ↔ (⋂ i ∈ J, A i).Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      exact hcuts J ⟨x,mem_iInter₂.mpr fun i hi ↦
        enlarge_anti Finset.subset_union_left _ (mem_iInter₂.mp hx i hi)⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,mem_iInter₂.mpr fun i hi ↦ subset_enlarge W _ (mem_iInter₂.mp hx i hi)⟩
  obtain ⟨ψ,he,hs⟩ := formula W A
  have hd' : ∀ p ∈ ψ.polys, p.totalDegree ≤ 1 := fun _ hp ↦ hd _ (hs hp)
  refine ⟨ψ,?_,hd',?_,?_⟩
  · rw [he]
    exact hbox.subset (iUnion_mono fun i ↦ enlarge_anti Finset.subset_union_right _)
  · unfold ClosedFormula.size ClosedFormula.complexity
    rw [max_eq_left (Finset.sup_le_iff.mpr hd'),mul_one]
    exact Nat.add_le_add_right ((Finset.card_le_card hs).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ))) _
  · rw [he]
    exact equivalence (fun i ↦ enlarge_convex (A i) hd) (fun i ↦ enlarge_closed _ _) ha hc hn

end SemialgebraicTriangulation.ConvexNerve
