import Triang.Flags
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination

/-! Open vertex stars of a finite geometric complex and their carriers. -/
noncomputable section
open Geometry Geometry.SimplicialComplex Classical
namespace SemialgebraicTriangulation.Chains
namespace Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {K : SimplicialComplex ℝ E} {m n : ℕ}
local notation "I" => unitInterval

/-- A point is in the open star of v if every simplex containing it has v
as a vertex. This is empty for nonvertices. -/
def star (v : K.space) : Set K.space :=
  {x | ∀ s ∈ K.faces, x.val ∈ convexHull ℝ (s : Set E) → v.val ∈ s}

lemma isOpen_star [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] (hf : K.faces.Finite) (v : K.space) : IsOpen (star v) := by
  rw [← isClosed_compl_iff]
  have h : (star v)ᶜ = ⋃ s ∈ {s ∈ K.faces | v.val ∉ s},
      Subtype.val ⁻¹' convexHull ℝ (s : Set E) := by
    ext x
    simp only [Set.mem_compl_iff, star, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    push Not
    grind
  rw [h]
  exact (hf.sep _).isClosed_biUnion fun s _ ↦
    (s.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val

lemma cover (hf : K.faces.Finite) (x : K.space) : ∃ v, x ∈ star v := by
  let S := {s ∈ K.faces | x.val ∈ convexHull ℝ (s : Set E)}
  have hs : S.Nonempty := by simpa [S, Set.Nonempty] using mem_space_iff.mp x.property
  obtain ⟨s,⟨hK,hx⟩,hmin⟩ := Set.exists_min_image S Finset.card (hf.sep _) hs
  obtain ⟨v,hv⟩ := nonempty_of_mem_faces hK
  refine ⟨⟨v, SimplicialComplex.subset_space hK hv⟩, ?_⟩
  intro t ht hxt
  have hi : x.val ∈ convexHull ℝ (↑(s ∩ t) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hK ht ⟨hx,hxt⟩
  have hn := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_,hi⟩)
  have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
  have he := Finset.eq_of_subset_of_card_le hsub
    (hmin _ ⟨K.down_closed hK hsub hn,hi⟩)
  exact Finset.inter_subset_right (show v ∈ s ∩ t from he.symm ▸ hv)

def line (v : K.space) (t : I) (x : K.space) : E :=
  (1-t.val) • v.val + t.val • x.val

lemma line_hull {v x : K.space} {s : Finset E} (hv : v.val ∈ s)
    (hx : x.val ∈ convexHull ℝ (s : Set E)) (t : I) :
    line v t x ∈ convexHull ℝ (s : Set E) :=
  convex_convexHull ℝ _ (subset_convexHull ℝ _ hv) hx
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

variable [TopologicalSpace E]

def fan (v : K.space) : Fan K.space where
  apex := v
  path t x := if h : line v t x ∈ K.space then ⟨_, h⟩ else v
  start x := by split <;> simp [line]
  stop x := by
    have h : line v 1 x ∈ K.space := by simp [line]
    rw [dite_eq_left h]; simp [line]

def fans (K : SimplicialComplex ℝ E) : Fans K.space := ⟨fan, fun _ ↦ rfl⟩

def HoldsFace (σ : Simplex K.space n) (s : Finset E) : Prop :=
  s ∈ K.faces ∧ ∀ v : K.space, Inside (star v) σ → v.val ∈ s

def region (σ : Simplex K.space n) : Set K.space :=
  {x | ∃ s, HoldsFace σ s ∧ x.val ∈ convexHull ℝ (s : Set E)}

lemma holds_mono {σ : Simplex K.space (n+1)} {i} {s : Finset E}
    (h : HoldsFace (σ.comp (δ i)) s) : HoldsFace σ s :=
  ⟨h.1,fun v hv ↦ h.2 v fun x ↦ hv (δ i x)⟩

lemma region_mono {σ : Simplex K.space (n+1)} {i} :
    region (σ.comp (δ i)) ⊆ region σ := by
  rintro x ⟨s,hs,hx⟩
  exact ⟨s,holds_mono hs,hx⟩

lemma region_self (σ : Simplex K.space n) : Inside (region σ) σ := by
  intro x
  obtain ⟨s,hs,hx⟩ := mem_space_iff.mp (σ x).property
  exact ⟨s,⟨hs,fun v hv ↦ hv x _ hs hx⟩,hx⟩

variable {σ : Simplex K.space (n+1)} {v : K.space}

lemma apex_region (h : Inside (star v) σ) : v ∈ region σ := by
  obtain ⟨s,hs,_⟩ := region_self σ (.single 0)
  exact ⟨s,hs,subset_convexHull ℝ _ (hs.2 v h)⟩

lemma radial_region (h : Inside (star v) σ) {x : K.space} (hx : x ∈ region σ) (t : I) :
    (fan v).path t x ∈ region σ ∧ ((fan v).path t x).val = line v t x := by
  obtain ⟨s,hs,hx⟩ := hx
  have hy := line_hull (hs.2 _ h) hx t
  simp only [fan, dite_eq_left (convexHull_subset_space hs.1 hy)]
  exact ⟨⟨s,hs,hy⟩,trivial⟩

section
variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma good (h : Inside (star v) σ) {τ : Simplex K.space m} (ht : Inside (region σ) τ) :
    (fan v).Good τ := by
  unfold Fan.Good
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have he : (fun p : I × D m ↦ ((fan v).path p.1 (τ p.2)).val) =
      (fun p ↦ line v p.1 (τ p.2)) := funext fun p ↦ (radial_region h (ht _) _).2
  rw [show Subtype.val ∘ _ = _ from he]
  unfold line
  fun_prop

lemma cone_inside (h : Inside (star v) σ) {τ : Simplex K.space m} (ht : Inside (region σ) τ) :
    Inside (region σ) ((fan v).cone τ) :=
  (fan v).cone_range (p := (· ∈ region σ)) (good h ht) (apex_region h)
    fun t x ↦ (radial_region h (ht x) t).1

end

/-- Use the same ordering in all dimensions. A face can have more common
stars, so its chosen vertex can only decrease in this well order. -/
def pick (σ : Simplex K.space (n+1)) : K.space :=
  if h : Small star σ then
    IsWellOrder.wf (r := WellOrderingRel) |>.min {v | Inside (star v) σ} h
  else σ (.single 0)

lemma pick_mem (h : Small star σ) : Inside (star (pick σ)) σ := by
  rw [pick, dite_eq_left h]
  exact (IsWellOrder.wf (r := WellOrderingRel)).min_mem _ h

lemma pick_first (hv : Inside (star v) σ) : ¬ WellOrderingRel v (pick σ) := by
  rw [pick, dite_eq_left (show Small star σ from ⟨_,hv⟩)]
  exact (IsWellOrder.wf (r := WellOrderingRel)).not_lt_min {w | Inside (star w) σ} hv

def carrier [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (K : SimplicialComplex ℝ E) : Carrier K.space where
  allowed := Small star
  region := region
  face h i := ⟨h.face i,region_mono⟩
  fan σ := fan (pick σ)
  contract h := ⟨apex_region (pick_mem h), fun _ ht ↦
    ⟨good (pick_mem h) ht, cone_inside (pick_mem h) ht⟩⟩

end Stars
end SemialgebraicTriangulation.Chains
