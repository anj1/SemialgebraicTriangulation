import Triang.CoverCarrier
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-! A multinerve variant of the cover carrier. Intersections of pieces may be
disconnected; only their connected components are required to be
contractible. The carrier of an ordered simplex is the component of the
intersection of the pieces containing its vertices. A vertex label must
determine that component as well as the cover memberships. -/
noncomputable section
open Classical Geometry Set
namespace SemialgebraicTriangulation.Chains
namespace Labels
variable {X L : Type} [TopologicalSpace X] {n M : ℕ}

/-- Every connected component of every nonempty intersection is contractible.
This is the hypothesis of the multinerve theorem. -/
def GoodComponents (A : Fin M → Set X) : Prop :=
  ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ i ∈ J, A i,
    ContractibleSpace ↥(connectedComponentIn (⋂ i ∈ J, A i) x)

lemma GoodComponents.of_good {A : Fin M → Set X} (h : Good A) : GoodComponents A := by
  intro J hn x hx
  have hc := h J hn ⟨x,hx⟩
  have hp : IsPreconnected (⋂ i ∈ J, A i) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  rw [hp.connectedComponentIn hx]
  exact hc

/-- A label is admissible when equal labels are joined by a connected set that
lies in every piece containing the first point. -/
def Joined (A : Fin M → Set X) (l : X → L) : Prop :=
  ∀ x y, l x = l y → ∃ W : Set X, IsPreconnected W ∧ x ∈ W ∧ y ∈ W ∧
    ∀ i, x ∈ A i → W ⊆ A i

variable {A : Fin M → Set X} {l : X → L}

lemma Joined.mem (h : Joined A l) {x y : X} (he : l x = l y) {i : Fin M} (hx : x ∈ A i) :
    y ∈ A i := by
  obtain ⟨W,-,-,hy,hW⟩ := h x y he
  exact hW i hx hy

lemma Joined.component (h : Joined A l) {x y : X} (he : l x = l y) (J : Finset (Fin M))
    (hx : x ∈ ⋂ i ∈ J, A i) : y ∈ connectedComponentIn (⋂ i ∈ J, A i) x := by
  obtain ⟨W,hW,hxW,hyW,hs⟩ := h x y he
  refine hW.subset_connectedComponentIn hxW ?_ hyW
  exact subset_iInter₂ fun i hi ↦ hs i (mem_iInter₂.mp hx i hi)

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E} {B : Fin M → Set K.space}
open Stars

variable (B)

/-- The union of the components of the cell through the vertices. For an
ordered simplex this is a single component. -/
def region (σ : Simplex K.space n) : Set K.space :=
  ⋃ j, connectedComponentIn (cell B σ) (σ (.single j))

lemma vertex_mem_cell (σ : Simplex K.space n) (j : Fin n) : σ (.single j) ∈ cell B σ :=
  mem_iInter₂.mpr fun _ hi ↦ (mem_indices B).mp hi j

lemma region_face (σ : Simplex K.space (n+1)) (i : Fin (n+1)) :
    region B (σ.comp (δ i)) ⊆ region B σ := by
  refine iUnion_subset fun j ↦ ?_
  have hv : (σ.comp (δ i)) (.single j) = σ (.single (i.succAbove j)) := by
    change σ (Convexity.StdSimplex.map i.succAbove (.single j)) = _
    rw [Convexity.StdSimplex.map_single]
  rw [hv]
  exact (connectedComponentIn_mono _ (cell_face B σ i)).trans
    (subset_iUnion (fun j ↦ connectedComponentIn (cell B σ) (σ (.single j))) _)

variable {B}

lemma range_preconnected (σ : Simplex K.space n) (j : Fin n) : IsPreconnected (range σ) := by
  have : Nonempty (Fin n) := ⟨j⟩
  exact isPreconnected_range σ.continuous

lemma region_eq {σ : Simplex K.space n} (hi : Inside (cell B σ) σ) (j : Fin n) :
    region B σ = connectedComponentIn (cell B σ) (σ (.single j)) := by
  have hr : range σ ⊆ connectedComponentIn (cell B σ) (σ (.single j)) :=
    (range_preconnected σ j).subset_connectedComponentIn ⟨_,rfl⟩
      (range_subset_iff.mpr hi)
  refine (iUnion_subset fun m ↦ ?_).antisymm (subset_iUnion (fun m ↦
    connectedComponentIn (cell B σ) (σ (.single m))) j)
  rw [connectedComponentIn_eq (hr ⟨_,rfl⟩ : σ (.single m) ∈ _)]

lemma region_inside {σ : Simplex K.space n} (hi : Inside (cell B σ) σ) :
    Inside (region B σ) σ := by
  intro x
  cases n with
  | zero => exact isEmptyElim x
  | succ n =>
  rw [region_eq hi 0]
  exact (range_preconnected σ 0).subset_connectedComponentIn ⟨_,rfl⟩
    (range_subset_iff.mpr hi) ⟨x,rfl⟩


lemma FullCover.region_contractible (ha : FullCover K B) (hc : GoodComponents B)
    {σ : Simplex K.space (n+1)} (h : Ordered σ) : ContractibleSpace (region B σ) := by
  obtain ⟨hn,hi⟩ := ha.support h
  rw [region_eq hi 0]
  exact hc _ hn _ (vertex_mem_cell B σ 0)

/-- The cell recovered from vertex labels. -/
def labelCell (l : K.space → L) (u : Fin n → L) : Set K.space :=
  {x | ∀ i, (∀ j, ∀ y, l y = u j → y ∈ B i) → x ∈ B i}

/-- The region recovered from vertex labels. -/
def labelRegion (l : K.space → L) (u : Fin n → L) : Set K.space :=
  ⋃ j, ⋃ y ∈ {y | l y = u j}, connectedComponentIn (labelCell (B := B) l u) y

lemma labelCell_eq {l : K.space → L} (hl : Joined B l) (σ : Simplex K.space n) :
    labelCell (B := B) l (tuple l σ) = cell B σ := by
  ext x
  simp only [labelCell,cell,mem_ofPred_eq,mem_iInter,mem_indices]
  constructor
  · exact fun h i hi ↦ h i fun j y he ↦ hl.mem he.symm (hi j)
  · exact fun h i hi ↦ h i fun j ↦ hi j _ rfl

lemma labelRegion_eq {l : K.space → L} (hl : Joined B l) (σ : Simplex K.space n) :
    labelRegion (B := B) l (tuple l σ) = region B σ := by
  rw [labelRegion,labelCell_eq hl,region]
  refine iUnion_congr fun j ↦ ?_
  apply Subset.antisymm
  · refine iUnion₂_subset fun y hy ↦ ?_
    have hm : y ∈ connectedComponentIn (cell B σ) _ :=
      hl.component (Eq.symm hy) (indices B σ) (vertex_mem_cell B σ j)
    rw [connectedComponentIn_eq hm]
  · exact subset_iUnion₂_of_subset (σ (.single j)) (rfl : l _ = tuple l σ j) subset_rfl

variable [Nonempty K.space]

/-- The multinerve carrier: the regions are connected components of cells. -/
def FullCover.componentCarrier (ha : FullCover K B) (hc : GoodComponents B) :
    Carrier K.space where
  allowed := fun {n} σ ↦ n = 0 ∨ Ordered σ
  region := region B
  face := by
    intro n σ hs i
    refine ⟨?_,region_face _ _ _⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ((hs.resolve_left (Nat.succ_ne_zero _)).face i)
  fan := fun σ ↦ fanAt (region B σ)
  contract := by
    intro n σ h
    exact fanAt_spec (ha.region_contractible hc (h.resolve_left (Nat.succ_ne_zero _)))

/-- The multinerve scheme: cones are determined by labels that determine the
relevant components. -/
def FullCover.componentScheme (ha : FullCover K B) (hc : GoodComponents B) (l : K.space → L)
    (hl : Joined B l) : Scheme K.space L where
  label := l
  U := ha.componentCarrier hc
  inside := by
    intro n σ h
    rcases h with rfl|h
    · exact fun x ↦ isEmptyElim x
    · exact region_inside (ha.support h).2
  fan := fun u ↦ fanAt (labelRegion (B := B) l u)
  agree := by
    intro n σ _
    change fanAt _ = fanAt (region B σ)
    rw [labelRegion_eq hl]

end Labels
end SemialgebraicTriangulation.Chains
