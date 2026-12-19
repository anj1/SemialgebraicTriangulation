import Triang.DNF

/-! Complexity of intersections of closed formulas, allowing different
degrees on different pieces. -/
open Classical MvPolynomial Set
namespace SemialgebraicTriangulation.ClosedFormula

variable {k : ℕ} {ι : Type}

lemma card_le_complexity (φ : ClosedFormula k) : φ.polys.card ≤ φ.complexity :=
  Nat.le_mul_of_pos_right _ (le_max_left 1 _)

lemma degree_le_complexity {φ : ClosedFormula k} {p : Poly k} (hp : p ∈ φ.polys) :
    p.totalDegree ≤ φ.complexity :=
  ((Finset.le_sup (f := totalDegree) hp).trans (le_max_right 1 _)).trans
    (Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨_,hp⟩))

lemma intersection (J : Finset ι) (U : ι → ClosedFormula k) :
    ∃ ψ : ClosedFormula k, ψ.realization = ⋂ j ∈ J, (U j).realization ∧
      ψ.polys ⊆ J.biUnion (fun j ↦ (U j).polys) := by
  let B := J.biUnion (fun j ↦ (U j).polys)
  have h (j) (hj : j ∈ J) : DNF ClosedAtom.Holds (fun a ↦ a.poly ∈ B)
      (fun x ↦ x ∈ (U j).realization) :=
    (U j).dnf fun _ hp ↦ Finset.mem_biUnion.mpr ⟨j,hj,hp⟩
  obtain ⟨l,hl,he⟩ := DNF.all_finset h
  refine ⟨⟨l⟩,Set.ext fun x ↦ ?_,?_⟩
  · simp only [Set.mem_iInter]
    exact he x
  · intro p hp
    simp only [polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hp
    obtain ⟨a,⟨c,hc,ha⟩,rfl⟩ := hp
    exact hl c hc a ha

/-- An intersection of M pieces of complexity at most B has a closed
description of complexity at most M·B², even for the empty family. -/
theorem intersection_complexity (J : Finset ι) (U : ι → ClosedFormula k)
    {B : ℕ} (hB : ∀ j ∈ J, (U j).complexity ≤ B) :
    ∃ ψ : ClosedFormula k, ψ.realization = ⋂ j ∈ J, (U j).realization ∧
      ψ.complexity ≤ J.card * B^2 := by
  obtain ⟨ψ,he,hp⟩ := intersection J U
  refine ⟨ψ,he,?_⟩
  have hc : ψ.polys.card ≤ J.card * B := by
    apply ((Finset.card_le_card hp).trans Finset.card_biUnion_le).trans
    simpa using Finset.sum_le_sum (s := J) (f := fun i ↦ (U i).polys.card)
      (g := fun _ ↦ B) (fun i hi ↦ (card_le_complexity _).trans (hB i hi))
  by_cases hb : B = 0
  · simp [hb] at hc
    simp [complexity,hc]
  rw [pow_two,← mul_assoc]
  refine Nat.mul_le_mul hc (max_le (by omega) (Finset.sup_le_iff.mpr ?_))
  intro p h
  obtain ⟨i,hi,hp'⟩ := Finset.mem_biUnion.mp (hp h)
  exact (degree_le_complexity hp').trans (hB i hi)

end SemialgebraicTriangulation.ClosedFormula
