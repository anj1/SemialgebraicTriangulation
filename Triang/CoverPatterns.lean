import Triang.AffineCover
import Triang.Intersection

/-! Counting cover membership patterns from the joint polynomial family.
The union formula uses each input clause unchanged. -/
noncomputable section
open Classical Set
namespace SemialgebraicTriangulation
open AffineCover SignConditions
variable {k M B : ℕ}

def ClosedFormula.union (U : Fin M → ClosedFormula k) : ClosedFormula k :=
  ⟨Finset.univ.toList.flatMap fun i ↦ (U i).clauses⟩

namespace ClosedFormula
variable (U : Fin M → ClosedFormula k)

lemma mem_union_clauses {c} : c ∈ (union U).clauses ↔ ∃ i, c ∈ (U i).clauses := by
  simp [union]

lemma union_realization : (union U).realization = ⋃ i, (U i).realization := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨c,hc,hx⟩
    obtain ⟨i,hi⟩ := (mem_union_clauses U).mp hc
    exact ⟨i,c,hi,hx⟩
  · rintro ⟨i,c,hc,hx⟩
    exact ⟨c,(mem_union_clauses U).mpr ⟨i,hc⟩,hx⟩

lemma union_complexity (hm : M ≤ B) (hb : 1 ≤ B) (hu : ∀ i, (U i).complexity ≤ B) :
    (union U).complexity ≤ B^3 := by
  have hp : (union U).polys ⊆ Finset.univ.biUnion fun i ↦ (U i).polys := by
    intro p hp
    simp only [polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hp
    obtain ⟨a,⟨c,hc,ha⟩,rfl⟩ := hp
    obtain ⟨i,hi⟩ := (mem_union_clauses U).mp hc
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,atom_mem hi ha⟩
  have hsize : (union U).polys.card ≤ B^2 := by
    apply ((Finset.card_le_card hp).trans Finset.card_biUnion_le).trans
    apply (Finset.sum_le_sum (g := fun _ ↦ B)
      (fun i _ ↦ (card_le_complexity (U i)).trans (hu i))).trans
    simpa [pow_two] using Nat.mul_le_mul_right B hm
  rw [pow_succ]
  apply Nat.mul_le_mul hsize
  refine max_le hb (Finset.sup_le_iff.mpr ?_)
  intro p h
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (hp h)
  exact (degree_le_complexity hi).trans (hu i)

end ClosedFormula

/-- A bounded alphabet recording all memberships simultaneously, without
enumerating arbitrary subsets of the cover. -/
theorem cover_labels {S : Set (RSpace k)} (U : Fin M → ClosedFormula k)
    (hm : M ≤ B) (hb : 1 ≤ B) (hu : ∀ i, (U i).complexity ≤ B)
    (he : (⋃ i, (U i).realization) = S) :
    ∃ (N : ℕ) (l : S → Fin N), N ≤ (4*B^3+3)^k ∧
      ∀ x y : S, l x = l y → ∀ i, x.val ∈ (U i).realization → y.val ∈ (U i).realization := by
  let ψ := ClosedFormula.union U
  have hψ : ψ.realization = S := (ClosedFormula.union_realization U).trans he
  let s : S → family ψ := fun x ↦
    ⟨pattern (value ψ) x.val,mem_patterns.mpr ⟨x.val,hψ.symm ▸ x.property,rfl⟩⟩
  refine ⟨_,fun x ↦ (family ψ).equivFin (s x),(pattern_bound ψ).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4
      (ClosedFormula.union_complexity U hm hb hu)) _) _),?_⟩
  rintro x y h i ⟨c,hc,hx⟩
  have hp : pattern (value ψ) x.val = pattern (value ψ) y.val :=
    congrArg Subtype.val ((family ψ).equivFin.injective h)
  have hc' := (ClosedFormula.mem_union_clauses U).mpr ⟨i,hc⟩
  exact ⟨c,hc,fun a ha ↦ same_truth hp (ClosedFormula.atom_mem hc' ha) (hx a ha)⟩

end SemialgebraicTriangulation
