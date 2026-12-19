import Triang.CoverCarrier
import Triang.CoverPatterns
import Triang.HomotopyModel

/-! A reduction of the torsion conjecture to Leray covers and *qualitative*
compatible triangulation. The auxiliary triangulation can be arbitrarily
large. Its vertices are labelled by joint sign patterns of the cover. -/
noncomputable section
open Classical Set Geometry
namespace SemialgebraicTriangulation
open Chains
variable {k N M : ℕ} {φ : ClosedFormula k} {K : SimplicialComplex ℝ (RSpace N)}

namespace Leray

def pieces (U : Fin M → ClosedFormula k) (e : K.space ≃ₜ φ.realization) (i : Fin M) :
    Set K.space := {x | (e x).val ∈ (U i).realization}

lemma good_pieces (U : Fin M → ClosedFormula k)
    (he : (⋃ i, (U i).realization) = φ.realization)
    (hc : Labels.Good (fun i ↦ (U i).realization))
    (e : K.space ≃ₜ φ.realization) : Labels.Good (pieces U e) := by
  intro J hn hJ
  let f := fun x ↦ (e x).val
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have eq : f '' (⋂ i ∈ J, pieces U e i) = ⋂ i ∈ J, (U i).realization := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hx _ hi
    · intro hy
      obtain ⟨i,hi⟩ := hn
      have h : y ∈ φ.realization := he ▸ mem_iUnion.mpr ⟨i,mem_iInter₂.mp hy i hi⟩
      obtain ⟨x,hx⟩ := e.surjective ⟨y,h⟩
      have he' : f x = y := congrArg Subtype.val hx
      refine ⟨x,mem_iInter₂.mpr ?_,he'⟩
      intro j hj
      change f x ∈ (U j).realization
      rw [he']
      exact mem_iInter₂.mp hy _ hj
  apply (hf.homeomorphImage _).contractibleSpace_iff.mpr
  rw [eq]
  exact hc J hn (eq ▸ hJ.image f)

lemma label_size {B : ℕ} (h : 2 ≤ B) : 4*B^3+3 ≤ B^6 := by
  have h3 : 8 ≤ B^3 := by simpa using Nat.pow_le_pow_left h 3
  rw [show 6 = 3+3 from rfl,pow_add]
  nlinarith

lemma absorb_labels {C sd i : ℕ} (hk : 0 < k) (hs : 2 ≤ sd) (hi : i < k) :
    ((singlyExp C k sd ^ 6)^k)^(i+2) ≤ singlyExp (C+5) k sd := by
  unfold singlyExp
  rw [← pow_mul,← pow_mul,← pow_mul,pow_add]
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_left
  have h6 : 6 ≤ (k+1)^3 := (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (k+1)^3*((k+1)*(k+1)) := Nat.mul_le_mul h6
      (Nat.mul_le_mul (Nat.le_succ k) (by omega))
    _ = _ := by ring

/-- For a given compatible triangulation only its dimension enters the
estimate. A top-dimensional torsion class is already zero. -/
theorem torsion (U : Fin M → ClosedFormula k) {C : ℕ}
    (hm : M ≤ singlyExp C k φ.size) (hu : ∀ i, (U i).complexity ≤ singlyExp C k φ.size)
    (he : (⋃ i, (U i).realization) = φ.realization)
    (hc : Labels.Good (fun i ↦ (U i).realization))
    (hf : K.faces.Finite) (hd : ∀ s ∈ K.faces, s.card ≤ k+1)
    (e : K.space ≃ₜ φ.realization) (ha : Labels.FullCover K (pieces U e)) (i : ℕ) :
    Finite (Tor φ.realization i) ∧
      Nat.log 2 (Nat.card (Tor φ.realization i)) ≤ singlyExp (C+8) k φ.size := by
  rcases le_or_gt k i with hi|hi
  · have := torsion_top (n := i) hf fun s h ↦ (hd _ h).trans (Nat.add_le_add_right hi _)
    obtain ⟨f⟩ := torsion_injection e.toHomotopyEquiv i
    exact bound_of_subsingleton f.injective.subsingleton _
  rcases isEmpty_or_nonempty K.space with h|h
  · have := e.symm.injective.subsingleton
    exact bound_of_subsingleton (torsion_trivial (X := φ.realization) i) _
  let B := singlyExp C k φ.size
  have hk : 0 < k := by omega
  have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
  have hb : 2 ≤ B := hs.trans (Nat.le_self_pow (by positivity : (k+1)^C ≠ 0) _)
  obtain ⟨m,l,hl,hl'⟩ := cover_labels U hm (by omega) hu he
  let S := ha.scheme (good_pieces U he hc e) (fun x ↦ l (e x))
    (fun x y hxy ↦ hl' (e x) (e y) hxy)
  have hsize : Fintype.card (Fin m) ≤ (B^6)^k := by
    rw [Fintype.card_fin]
    exact hl.trans (Nat.pow_le_pow_left (label_size hb) _)
  have hsize' : 2 ≤ (B^6)^k :=
    (hb.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)).trans (Nat.le_self_pow hk.ne' _)
  obtain ⟨ht,ht'⟩ := S.torsion_bound (fun _ hσ ↦ Or.inr hσ) hf e.toHomotopyEquiv hsize hsize' i
  exact ⟨ht,ht'.trans (absorb_torsion_bound hk hs (absorb_labels hk hs hi))⟩

end Leray

/-- Qualitative triangulation compatible with the prescribed closed pieces,
with each piece a full subcomplex (the usual barycentric subdivision form).
No bound is required on the simplex count, the graph, or the number of vertices. -/
def CompatibleTriangulations : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∀ (M : ℕ) (U : Fin M → ClosedFormula k), (⋃ i, (U i).realization) = φ.realization →
      ∃ (N : ℕ) (K : SimplicialComplex ℝ (RSpace N)), K.faces.Finite ∧
        (∀ s ∈ K.faces, s.card ≤ k+1) ∧
        ∃ e : K.space ≃ₜ φ.realization, Labels.FullCover K (Leray.pieces U e)

/-- With qualitative compatible triangulation, the proposed Leray strategy
would give a uniform torsion bound in all degrees. -/
theorem lerayCover_implies_torsion_of_compatible
    (ht : CompatibleTriangulations) (hl : SinglyExpLerayCover) : SinglyExpTorsion := by
  obtain ⟨C,hC⟩ := hl
  refine ⟨C+8,?_⟩
  intro k φ hb i _
  obtain ⟨M,U,hm,hu,he,hc⟩ := hC k φ hb
  obtain ⟨N,K,hf,hd,e,ha⟩ := ht k φ hb M U he
  exact Leray.torsion U hm hu he hc hf hd e ha i

end SemialgebraicTriangulation
