import Triang.AcyclicCarrier
import Triang.ComponentTorsion

/-! The integral homological multinerve reduction. Each connected component
of each nonempty intersection of cover pieces only needs to be integrally
acyclic: path-connected with vanishing integral homology in positive
degrees. With qualitative compatible triangulation, singly exponential
covers of this kind give singly exponential torsion in every degree. -/
noncomputable section
open Classical Set Geometry
namespace SemialgebraicTriangulation

namespace Chains.Labels
variable {L E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E} {M : ℕ} {B : Fin M → Set K.space}
open Stars

/-- Every connected component of every nonempty intersection fills. -/
def FillingComponents (B : Fin M → Set K.space) : Prop :=
  ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ i ∈ J, B i,
    Fills (connectedComponentIn (⋂ i ∈ J, B i) x)

/-- The acyclic multinerve carrier. -/
def FullCover.acyclicCarrier (ha : FullCover K B) (hc : FillingComponents B) :
    ACarrier K.space where
  allowed := fun {n} σ ↦ n = 0 ∨ Ordered σ
  region := region B
  face := by
    intro n σ hs i
    refine ⟨?_,region_face _ _ _⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ((hs.resolve_left (Nat.succ_ne_zero _)).face i)
  fills := by
    intro n σ h
    obtain ⟨hn,hi⟩ := ha.support (h.resolve_left (Nat.succ_ne_zero _))
    rw [region_eq hi 0]
    exact hc _ hn _ (vertex_mem_cell B σ 0)

/-- The acyclic multinerve scheme. Fillings are chosen in regions recovered
from vertex labels. -/
def FullCover.acyclicScheme (ha : FullCover K B) (hc : FillingComponents B) (l : K.space → L)
    (hl : Joined B l) : AScheme K.space L where
  label := l
  U := ha.acyclicCarrier hc
  inside := by
    intro n σ h
    rcases h with rfl|h
    · exact fun x ↦ isEmptyElim x
    · exact region_inside (ha.support h).2
  region := fun u ↦ labelRegion (B := B) l u
  agree := fun σ _ ↦ labelRegion_eq hl σ

end Chains.Labels

open Chains

/-- Path-connected with vanishing integral homology in all positive degrees. -/
def IntegrallyAcyclic {k : ℕ} (C : Set (RSpace k)) : Prop :=
  PathConnectedSpace C ∧ ∀ i, Subsingleton (integralHomology C (i+1))

/-- Closed pieces such that every connected component of every nonempty
intersection is integrally acyclic. -/
def AcyclicComponentCoverWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ B k φ.size ∧ (∀ j, (U j).complexity ≤ B k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ j ∈ J, (U j).realization,
        IntegrallyAcyclic (connectedComponentIn (⋂ j ∈ J, (U j).realization) x)

/-- **Strategy target.** Singly exponential covers whose intersections have
integrally acyclic connected components. -/
def SinglyExpAcyclicComponentCover : Prop :=
  ∃ C : ℕ, AcyclicComponentCoverWithin (singlyExp C)

lemma IntegrallyAcyclic.of_contractible {k : ℕ} {C : Set (RSpace k)}
    (h : ContractibleSpace C) : IntegrallyAcyclic C :=
  ⟨inferInstance,fun i ↦ homology_contractible (Y := C) i⟩

theorem AcyclicComponentCoverWithin.of_components {B : ℕ → ℕ → ℕ}
    (h : ComponentCoverWithin B) : AcyclicComponentCoverWithin B := by
  intro k φ hb
  obtain ⟨M,U,hm,hu,he,hc⟩ := h k φ hb
  exact ⟨M,U,hm,hu,he,fun J hn x hx ↦ IntegrallyAcyclic.of_contractible (hc J hn x hx)⟩

theorem singlyExpComponentCover_implies_acyclic (h : SinglyExpComponentCover) :
    SinglyExpAcyclicComponentCover := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,AcyclicComponentCoverWithin.of_components hC⟩

theorem singlyExpLerayCover_implies_acyclicComponentCover (h : SinglyExpLerayCover) :
    SinglyExpAcyclicComponentCover :=
  singlyExpComponentCover_implies_acyclic (singlyExpLerayCover_implies_componentCover h)

namespace ComponentCover
variable {k M N : ℕ} {φ : ClosedFormula k} {K : SimplicialComplex ℝ (RSpace N)}

lemma fillingComponents (U : Fin M → ClosedFormula k)
    (he : (⋃ i, (U i).realization) = φ.realization)
    (hc : ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ j ∈ J, (U j).realization,
      IntegrallyAcyclic (connectedComponentIn (⋂ j ∈ J, (U j).realization) x))
    (e : K.space ≃ₜ φ.realization) : Labels.FillingComponents (Leray.pieces U e) := by
  intro J hn x hx
  obtain ⟨y,hy,⟨h⟩⟩ := component_homeomorph U he e hn hx
  obtain ⟨hp,hh⟩ := hc J hn y hy
  have : PathConnectedSpace (connectedComponentIn (⋂ i ∈ J, Leray.pieces U e i) x) :=
    h.symm.surjective.pathConnectedSpace h.symm.continuous
  refine fills_of_acyclic (R := connectedComponentIn (⋂ i ∈ J, Leray.pieces U e i) x)
    fun i ↦ ?_
  obtain ⟨f,hf⟩ := homology_injection h.symm.toHomotopyEquiv (i+1)
  have : Subsingleton (H (connectedComponentIn (⋂ j ∈ J, (U j).realization) y) (i+1)) :=
    hh i
  exact hf.subsingleton

/-- The integral homological multinerve analogue of `Leray.torsion`. -/
theorem acyclic_torsion (U : Fin M → ClosedFormula k) {C : ℕ}
    (hb : Bornology.IsBounded φ.realization)
    (hm : M ≤ singlyExp C k φ.size) (hu : ∀ i, (U i).complexity ≤ singlyExp C k φ.size)
    (he : (⋃ i, (U i).realization) = φ.realization)
    (hc : ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ j ∈ J, (U j).realization,
      IntegrallyAcyclic (connectedComponentIn (⋂ j ∈ J, (U j).realization) x))
    (hf : K.faces.Finite) (hd : ∀ s ∈ K.faces, s.card ≤ k+1)
    (e : K.space ≃ₜ φ.realization) (ha : Labels.FullCover K (Leray.pieces U e)) (i : ℕ) :
    Finite (Tor φ.realization i) ∧
      Nat.log 2 (Nat.card (Tor φ.realization i)) ≤ singlyExp (C+9) k φ.size := by
  rcases le_or_gt k i with hi|hi
  · have := torsion_top (n := i) hf fun s h ↦ (hd _ h).trans (Nat.add_le_add_right hi _)
    obtain ⟨f⟩ := torsion_injection e.toHomotopyEquiv i
    exact bound_of_subsingleton f.injective.subsingleton _
  let B := singlyExp C k φ.size
  have hk : 0 < k := by omega
  have hs : 2 ≤ φ.size := by unfold ClosedFormula.size; omega
  have hB : 2 ≤ B := hs.trans (Nat.le_self_pow (by positivity : (k+1)^C ≠ 0) _)
  obtain ⟨m,l,hl,hl'⟩ := component_labels hb U hm (by omega) hu he
  let S := ha.acyclicScheme (fillingComponents U he hc e) (fun x ↦ l (e x))
    (joined U he e l hl')
  have hsize : Fintype.card (Fin m) ≤ (B^12)^k := by
    rw [Fintype.card_fin]
    exact hl.trans (Nat.pow_le_pow_left (label_size hB) _)
  have hsize' : 2 ≤ (B^12)^k :=
    (hB.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)).trans (Nat.le_self_pow hk.ne' _)
  obtain ⟨ht,ht'⟩ := S.torsion_bound (fun _ hσ ↦ Or.inr hσ) hf e.toHomotopyEquiv hsize hsize' i
  exact ⟨ht,ht'.trans (absorb_torsion_bound hk hs (absorb_labels hk hs hi))⟩

end ComponentCover

/-- **Integral homological multinerve reduction.** With qualitative
compatible triangulation, singly exponential covers whose intersections have
integrally acyclic components give the uniform torsion bound in all degrees.
This strengthens `componentCover_implies_torsion_of_compatible` and
`lerayCover_implies_torsion_of_compatible`. -/
theorem acyclicComponentCover_implies_torsion_of_compatible
    (ht : CompatibleTriangulations) (hl : SinglyExpAcyclicComponentCover) :
    SinglyExpTorsion := by
  obtain ⟨C,hC⟩ := hl
  refine ⟨C+9,?_⟩
  intro k φ hb i _
  obtain ⟨M,U,hm,hu,he,hc⟩ := hC k φ hb
  obtain ⟨N,K,hf,hd,e,ha⟩ := ht k φ hb M U he
  exact ComponentCover.acyclic_torsion U hb hm hu he hc hf hd e ha i

end SemialgebraicTriangulation
