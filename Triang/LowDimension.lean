import Triang.DegreeZero
import Triang.LineDescription

/-! The quantitative problems through ambient dimension one. -/
noncomputable section
open Geometry Set Classical
namespace SemialgebraicTriangulation

namespace Intervals
variable {φ : ClosedFormula 1}

theorem effective (hb : Bornology.IsBounded φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ 3*φ.complexity ∧ T.DescribedWithin ((φ.complexity+1)*2) := by
  let T : Triangulation φ.realization :=
    ⟨1,complex φ hb, complex_finite hb, Homeomorph.setCongr (complex_space hb),
      description φ,description_graph hb⟩
  exact ⟨T,complex_card hb,show 1 ≤ _ by omega,description φ,description_graph hb,
    description_complexity φ⟩

theorem leray (hb : Bornology.IsBounded φ.realization) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula 1),
      M ≤ φ.complexity ∧ (∀ j, (U j).complexity ≤ 2) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace 1)) := by
  let e := (lefts φ).equivFin.symm
  let U := fun i ↦ piece φ (e i).val
  refine ⟨_,U,lefts_card φ, fun _ ↦ piece_complexity _, ?_, ?_⟩
  · ext x
    have he : x 0 ∈ locus φ ↔ x ∈ φ.realization := by simp [locus]
    rw [← he, mem_iff hb,mem_iUnion]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨_,(e i).property,(piece_mem hb (e i).property).mp hx⟩
    · rintro ⟨a,ha,hx⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      exact ⟨i,by unfold U; rw [hi]; exact (piece_mem hb ha).mpr hx⟩
  · intro J _ hJ
    exact (convex_iInter fun i ↦ convex_iInter fun _ ↦
      piece_convex hb (e i).property).contractibleSpace hJ

end Intervals

/-- The discrete complex on a finite point set has just the singleton faces. -/
def points {k : ℕ} (S : Set (RSpace k)) : SimplicialComplex ℝ (RSpace k) where
  faces := (fun x ↦ {x}) '' S
  isRelLowerSet_faces := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro t ht hn
    exact ⟨x,hx,((Finset.subset_singleton_iff.mp ht).resolve_left hn.ne_empty).symm⟩
  indep := by
    rintro _ ⟨x,_,rfl⟩
    have : Subsingleton (↥({x} : Finset (RSpace k))) := by
      constructor
      rintro ⟨a,ha⟩ ⟨b,hb⟩
      simp only [Finset.mem_singleton] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    exact affineIndependent_of_subsingleton _ _
  inter_subset_convexHull := by
    rintro _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩
    simp only [Finset.coe_singleton,convexHull_singleton]
    exact subset_convexHull _ _

lemma points_space {k : ℕ} (S : Set (RSpace k)) : (points S).space = S := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
    simp only [Finset.coe_singleton,convexHull_singleton,mem_singleton_iff] at hx
    rwa [hx]
  · exact fun hx ↦ ⟨{x},⟨_,hx,rfl⟩,by simp⟩

lemma effective_zero (φ : ClosedFormula 0) :
    ∃ T : Triangulation φ.realization, T.numSimplices ≤ 1 ∧ T.DescribedWithin 0 := by
  let S := φ.realization
  let e := Homeomorph.setCongr (points_space S)
  let ψ : Formula 0 := ⟨if S.Nonempty then [[]] else []⟩
  have he : ψ.realization = graph (A := (points S).space) (B := S) e := by
    ext z
    by_cases hs : S.Nonempty
    · have hh : (points S).space.Nonempty := by rwa [points_space]
      obtain ⟨x,hx⟩ := hh
      exact iff_of_true (by simp [ψ,Formula.realization,hs])
        ⟨⟨x,hx⟩,funext fun i ↦ Fin.elim0 i⟩
    · have hh : ¬ (points S).space.Nonempty := by rwa [points_space]
      exact iff_of_false (by simp [ψ,Formula.realization,hs]) (by
        rintro ⟨x,_⟩; exact hh ⟨_,x.property⟩)
  have hf : S.Finite := Set.toFinite _
  have hp : (points S).faces.Finite := hf.image _
  let T : Triangulation φ.realization := ⟨0,points S,hp,e,ψ,he⟩
  refine ⟨T,?_,le_rfl,ψ,he,?_⟩
  · change (points S).faces.ncard ≤ 1
    exact (Set.ncard_le_one hp).mpr (by
      rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
      rw [Subsingleton.elim x y])
  · by_cases hs : S.Nonempty <;> simp [ψ,Formula.complexity,Formula.polys,hs]

/-- In dimensions zero and one the effective conjecture holds with C = 1. -/
theorem effectiveTriangulation_le_one {k : ℕ} (hk : k ≤ 1) (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 1 k φ.size ∧ T.DescribedWithin (singlyExp 1 k φ.size) := by
  have h (M : ℕ) (T : Triangulation φ.realization) (ht : T.DescribedWithin M)
      (hm : M ≤ singlyExp 1 k φ.size) : T.DescribedWithin (singlyExp 1 k φ.size) := by
    obtain ⟨hN,ψ,he,hψ⟩ := ht
    exact ⟨hN.trans hm,ψ,he,hψ.trans hm⟩
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · obtain ⟨T,ht,hd⟩ := effective_zero φ
    exact ⟨T, ht.trans (by simp [singlyExp, ClosedFormula.size]), h _ T hd (Nat.zero_le _)⟩
  · obtain ⟨T,ht,hd⟩ := Intervals.effective hb
    refine ⟨T,ht.trans ?_,h _ T hd ?_⟩ <;>
      simp only [singlyExp, pow_one,ClosedFormula.size,show (1:ℕ)+1 = 2 from rfl] <;> nlinarith

theorem lerayCover_le_one {k : ℕ} (hk : k ≤ 1) (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) :
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ singlyExp 0 k φ.size ∧ (∀ j, (U j).complexity ≤ singlyExp 0 k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → (⋂ j ∈ J, (U j).realization).Nonempty →
        ContractibleSpace (⋂ j ∈ J, (U j).realization : Set (RSpace k)) := by
  simp only [singlyExp,pow_zero,pow_one,ClosedFormula.size]
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · refine ⟨1,fun _ ↦ φ, by omega, fun _ ↦ by dsimp; omega, Set.iUnion_const (ι := Fin 1) _, ?_⟩
    intro J _ hJ
    have hx : Convex ℝ (⋂ _j ∈ J, φ.realization) := by
      intro x hx y _ a b _ _ _
      rwa [Subsingleton.elim (a • x + b • y) x]
    exact hx.contractibleSpace hJ
  · obtain ⟨M,U,hM,hU,he,hc⟩ := Intervals.leray hb
    exact ⟨M,U,by omega,fun j ↦ (hU j).trans (by omega),he,hc⟩

end SemialgebraicTriangulation

namespace SemialgebraicTriangulation
open Chains

/-- The size and homotopy-model bounds also follow in dimensions zero and one. -/
theorem homotopyModel_le_one {k : ℕ} (hk : k ≤ 1) (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) :
    ∃ (N : ℕ) (K : SimplicialComplex ℝ (RSpace N)),
      K.faces.Finite ∧ K.faces.ncard ≤ singlyExp 1 k φ.size ∧
      Nonempty (ContinuousMap.HomotopyEquiv K.space φ.realization) := by
  obtain ⟨T,ht,_⟩ := effectiveTriangulation_le_one hk φ hb
  exact ⟨_,_,T.finite_faces,ht,⟨T.homeo.toHomotopyEquiv⟩⟩

/-- The top-dimensional integral homology of a finite complex has no torsion.
There are no ordered simplices in the next dimension to bound a multiple. -/
theorem Chains.torsion_top {N n : ℕ} {K : SimplicialComplex ℝ (RSpace N)}
    (hf : K.faces.Finite) (hd : ∀ s ∈ K.faces, s.card ≤ n+1) :
    Subsingleton (Tor K.space n) := by
  have hrep (x : Tor K.space n) : rep x 0 := by
    obtain ⟨z,b,t,hz,ht,hb⟩ := rep_exists x
    have hc : d z = 0 := by
      apply (smul_eq_zero_iff_right ht.ne').mp
      rw [← map_smul, ← hb, dd]
    obtain ⟨w,v,q,hw,hv,hw0,hv',hq⟩ :=
      small_relation Stars.star (Stars.isOpen_star hf) (Stars.cover hf) ht.ne' hc hb
    have he : Stars.project K _ v = 0 := by
      ext σ
      apply Finsupp.notMem_support_iff.mp
      intro hσ
      obtain ⟨s,hs,hs'⟩ := Stars.ordered_project hv σ hσ
      have hn := hd _ hs'
      let : DecidableEq (RSpace N) := fun _ _ ↦ Classical.propDecidable _
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card] at hn
      omega
    have hp : Stars.project K _ w = 0 := by
      apply (smul_eq_zero_iff_right ht.ne').mp
      rw [← map_smul, ← hv', ← Stars.project_d hv, he, map_zero]
    obtain ⟨p,hp'⟩ := Stars.homologous hw hw0
    exact rep_sub (rep_sub hz hq) (hp ▸ hp' : d p = w - 0)
  exact ⟨fun x y ↦ rep_unique (hrep x) (hrep y)⟩

theorem torsion_le_one {k : ℕ} (hk : k ≤ 1) (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) (i : ℕ) :
    Subsingleton (AddCommGroup.torsion (integralHomology φ.realization i)) := by
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · exact torsion_trivial (X := φ.realization) i
  cases i with
  | zero => exact torsion_zero φ.realization
  | succ n =>
    change Subsingleton (Tor φ.realization (n+1))
    rw [← Intervals.complex_space hb]
    refine torsion_top (Intervals.complex_finite hb) ?_
    intro s hs
    obtain ⟨_,a,_,h⟩ := Intervals.mem_simplices.mp hs
    have he : (Intervals.edge φ a).card ≤ 2 := Finset.card_le_two
    exact (Finset.card_le_card h).trans (he.trans (by omega))

end SemialgebraicTriangulation
