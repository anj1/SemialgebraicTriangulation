import Triang.Torsion

/-! Explicit integer cycles and their classes in Mathlib's singular homology.
In degree zero we use ordinary (unreduced) homology. -/
noncomputable section
open CategoryTheory
namespace SemialgebraicTriangulation.Chains
variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A chain in ordinary degree zero has no cycle condition. -/
def IsCycle (z : Ch X (n+1)) : Prop := n = 0 ∨ d z = 0

lemma isCycle_iff (z : Ch X (n+1)) :
    IsCycle z ↔ ((CC X).d n ((ComplexShape.down ℕ).next n)).hom (realize z) = 0 := by
  cases n with
  | zero =>
    rw [ChainComplex.next_nat_zero, (CC X).shape 0 0 (by decide)]
    simp [IsCycle]
  | succ n =>
    rw [ChainComplex.next_nat_succ, ← realize_d]
    simp only [IsCycle, Nat.succ_ne_zero, false_or]
    exact ⟨fun h ↦ by rw [h,map_zero],fun h ↦ by rw [← read_realize (d z),h,map_zero]⟩

def cycles (X : Type) [TopologicalSpace X] (n : ℕ) : Submodule ℤ (Ch X (n+1)) :=
  LinearMap.ker (((CC X).d n ((ComplexShape.down ℕ).next n)).hom.comp realize)

lemma mem_cycles_iff {z : Ch X (n+1)} : z ∈ cycles X n ↔ IsCycle z :=
  (isCycle_iff z).symm

def cycleMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.of ℤ (cycles X n) ⟶ (CC X).X n :=
  ModuleCat.ofHom (realize.comp (cycles X n).subtype)

lemma cycleMap_d (X : Type) [TopologicalSpace X] (n : ℕ) :
    cycleMap X n ≫ (CC X).d n ((ComplexShape.down ℕ).next n) = 0 := by
  apply ModuleCat.hom_ext
  ext1 z
  exact z.property

def classOf (X : Type) [TopologicalSpace X] (n : ℕ) : cycles X n →ₗ[ℤ] H X n :=
  ((CC X).liftCycles (cycleMap X n) _ rfl (cycleMap_d X n) ≫ (CC X).homologyπ n).hom

lemma classOf_ι (z : cycles X n) :
    ((CC X).homologyι n).hom (classOf X n z) = ((CC X).pOpcycles n).hom (realize z.val) := by
  change (((CC X).liftCycles (cycleMap X n) _ rfl (cycleMap_d X n) ≫
    (CC X).homologyπ n) ≫ (CC X).homologyι n).hom z = _
  rw [Category.assoc,HomologicalComplex.homology_π_ι,← Category.assoc,
    HomologicalComplex.liftCycles_i]
  rfl

lemma classOf_surjective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (classOf X n) := by
  intro x
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective ((CC X).homologyπ n)).mp inferInstance x
  let a := ((CC X).iCycles n).hom c
  have ha : readCh.hom a ∈ cycles X n := by
    rw [mem_cycles_iff, isCycle_iff, realize_read]
    change ((CC X).iCycles n ≫ (CC X).d n _).hom c = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  refine ⟨⟨_,ha⟩,?_⟩
  apply (ModuleCat.mono_iff_injective ((CC X).homologyι n)).mp inferInstance
  rw [classOf_ι, ← hc]
  change ((CC X).pOpcycles n).hom (realize (readCh.hom a)) =
    ((CC X).homologyπ n ≫ (CC X).homologyι n).hom c
  rw [realize_read, HomologicalComplex.homology_π_ι]
  rfl

theorem classOf_zero (z : cycles X n) :
    classOf X n z = 0 ↔ ∃ b : Ch X (n+2), d b = z.val := by
  have hi := (ModuleCat.mono_iff_injective ((CC X).homologyι n)).mp inferInstance
  rw [← hi.eq_iff, classOf_ι, map_zero]
  refine (((CC X).sc n).moduleCat_pOpcycles_eq_zero_iff (realize z.val)).trans ?_
  change realize z.val ∈ ((CC X).d ((ComplexShape.down ℕ).prev n) n).hom.range ↔ _
  rw [ChainComplex.prev]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨readCh.hom b,?_⟩
    rw [← read_realize (d _), realize_d, realize_read, hb, read_realize]
  · rintro ⟨b,hb⟩
    exact ⟨realize b, by rw [← realize_d,hb]⟩

lemma classOf_eq (z w : cycles X n) :
    classOf X n z = classOf X n w ↔ ∃ b : Ch X (n+2), d b = z.val - w.val := by
  rw [← sub_eq_zero, ← map_sub, classOf_zero]
  rfl

end SemialgebraicTriangulation.Chains
