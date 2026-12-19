import Triang.AffineCover
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.Separation

/-! A finite family of compact convex sets in ℝᵏ can be enlarged using
few affine inequalities while preserving every empty intersection.
For an empty subfamily intersection Helly supplies at most k+1 labels.
We separate one set at a time from the intersection of the remaining ones. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.ConvexNerve
variable {k M : ℕ} {A : Fin M → Set (RSpace k)}

def half (p : Poly k) : Set (RSpace k) := {x | eval x p ≤ 0}

lemma half_closed (p : Poly k) : IsClosed (half p) :=
  isClosed_le p.continuous_eval continuous_const

lemma half_convex {p : Poly k} (hp : p.totalDegree ≤ 1) : Convex ℝ (half p) :=
  AffineCover.convex_atom (.le p) hp

lemma linear_expression (f : StrongDual ℝ (RSpace k)) (u : ℝ) :
    ∃ p : Poly k, p.totalDegree ≤ 1 ∧ ∀ x, eval x p = f x - u := by
  refine ⟨(∑ i, X i * C (f (Pi.single i 1))) - C u,?_,?_⟩
  · apply (totalDegree_sub_C_le _ _).trans
    exact totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul _ _).trans (by simp)
  intro x
  have he : ∑ i, x i • (Pi.single i (1 : ℝ) : RSpace k) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hf := congrArg f he
  simp only [map_sum,map_smul,smul_eq_mul] at hf
  simp only [map_sub,map_sum,map_mul,eval_X,eval_C,hf]

lemma separating_cut {S T : Set (RSpace k)} (hs : Convex ℝ S) (hs' : IsCompact S)
    (ht : Convex ℝ T) (ht' : IsClosed T) (hd : Disjoint S T) :
    ∃ p : Poly k, p.totalDegree ≤ 1 ∧ S ⊆ half p ∧ Disjoint (half p) T := by
  obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_compact_closed hs hs' ht ht' hd
  obtain ⟨p,hp,he⟩ := linear_expression f u
  refine ⟨p,hp,?_,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    change eval x p ≤ 0
    rw [he]
    exact sub_nonpos.mpr (hf x hx).le
  · intro x hx hy
    change eval x p ≤ 0 at hx
    rw [he] at hx
    exact (hu.trans (hv x hy)).not_ge (sub_nonpos.mp hx)

/-- The set Y records the half-spaces already imposed. For each x in Y
some valid inequality of a member of J must exclude x. -/
lemma separate_family (ha : ∀ i, Convex ℝ (A i)) (hc : ∀ i, IsCompact (A i))
    (J : Finset (Fin M)) {Y : Set (RSpace k)} (hy : Convex ℝ Y) (hy' : IsClosed Y)
    (he : ∀ x ∈ Y, (∀ i ∈ J, x ∈ A i) → False) :
    ∃ P : Finset (Poly k), P.card ≤ J.card ∧ (∀ p ∈ P, p.totalDegree ≤ 1) ∧
      ∀ x ∈ Y, ∃ i ∈ J, ∃ p ∈ P, A i ⊆ half p ∧ x ∉ half p := by
  induction J using Finset.induction_on generalizing Y with
  | empty =>
    exact ⟨∅,le_rfl,by simp,fun x hx ↦ (he x hx (by simp)).elim⟩
  | @insert i J hi ih =>
    let T := Y ∩ ⋂ j ∈ J, A j
    have hT : Convex ℝ T := hy.inter (convex_iInter fun j ↦ convex_iInter fun _ ↦ ha j)
    have hT' : IsClosed T := hy'.inter (isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ (hc j).isClosed)
    have hd : Disjoint (A i) T := by
      refine Set.disjoint_left.mpr fun x hi' hx ↦ he x hx.1 ?_
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi'
      · exact mem_iInter₂.mp hx.2 _ hj
    obtain ⟨p,hp,hsub,hdis⟩ := separating_cut (ha i) (hc i) hT hT' hd
    obtain ⟨P,hP,hP',hsep⟩ := ih (hy.inter (half_convex hp)) (hy'.inter (half_closed p))
      (fun _ hx hm ↦ Set.disjoint_left.mp hdis hx.2 ⟨hx.1,mem_iInter₂.mpr hm⟩)
    refine ⟨insert p P,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hP _)
    · exact (Finset.forall_mem_insert _ _ _).mpr ⟨hp,hP'⟩
    · intro x hx
      by_cases h : x ∈ half p
      · obtain ⟨j,hj,q,hq,hj',hq'⟩ := hsep x ⟨hx,h⟩
        exact ⟨j,Finset.mem_insert_of_mem hj,q,Finset.mem_insert_of_mem hq,hj',hq'⟩
      · exact ⟨i,Finset.mem_insert_self ..,p,Finset.mem_insert_self ..,hsub,h⟩

/-- Use every selected inequality that contains the given set. -/
def enlarge (P : Finset (Poly k)) (S : Set (RSpace k)) : Set (RSpace k) :=
  {x | ∀ p ∈ P, S ⊆ half p → x ∈ half p}

lemma subset_enlarge (P : Finset (Poly k)) (S : Set (RSpace k)) : S ⊆ enlarge P S :=
  fun _ hx _ _ h ↦ h hx

lemma cuts (ha : ∀ i, Convex ℝ (A i)) (hc : ∀ i, IsCompact (A i)) :
    ∃ P : Finset (Poly k), P.card ≤ (M+1)^(k+1)*(k+1) ∧ (∀ p ∈ P, p.totalDegree ≤ 1) ∧
      ∀ J : Finset (Fin M), (⋂ i ∈ J, enlarge P (A i)).Nonempty → (⋂ i ∈ J, A i).Nonempty := by
  let F := Finset.univ.filter fun J : Finset (Fin M) ↦
    J.card ≤ k+1 ∧ ¬ (⋂ i ∈ J, A i).Nonempty
  have hF : F.card ≤ (M+1)^(k+1) := by
    simpa only [Fintype.card_fin] using SignConditions.family_bound F (k+1)
      (fun _ h ↦ (Finset.mem_filter.mp h).2.1)
  have hs (J : Finset (Fin M)) (hJ : J ∈ F) :
      ∃ P : Finset (Poly k), P.card ≤ k+1 ∧ (∀ p ∈ P, p.totalDegree ≤ 1) ∧
        ∀ x, ∃ i ∈ J, ∃ p ∈ P, A i ⊆ half p ∧ x ∉ half p := by
    obtain ⟨hsize,he⟩ := (Finset.mem_filter.mp hJ).2
    obtain ⟨P,hP,hP',hsep⟩ := separate_family ha hc J convex_univ isClosed_univ
      (fun x _ h ↦ he ⟨x,mem_iInter₂.mpr h⟩)
    exact ⟨P,hP.trans hsize,hP',fun x ↦ hsep x (mem_univ _)⟩
  choose! Q hQ hd he using hs
  let P := F.biUnion Q
  refine ⟨P,?_,?_,?_⟩
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hQ).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hF
  · intro p hp
    obtain ⟨J,hJ,hp⟩ := Finset.mem_biUnion.mp hp
    exact hd J hJ p hp
  · rintro J ⟨x,hx⟩
    apply Convex.helly_theorem' (fun i _ ↦ ha i)
    intro I hI hi
    by_contra h
    rw [Module.finrank_pi,Fintype.card_fin] at hi
    have hm : I ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,h⟩
    obtain ⟨i,hi,p,hp,hA,hn⟩ := he I hm x
    exact hn (mem_iInter₂.mp hx i (hI hi) p (Finset.mem_biUnion.mpr ⟨I,hm,hp⟩) hA)

end SemialgebraicTriangulation.ConvexNerve
