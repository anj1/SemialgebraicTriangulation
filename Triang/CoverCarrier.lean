import Triang.LabelTorsion
import Triang.FaceChains

/-! A full subcomplex contains every simplex all of whose vertices it contains.
For a cover by such subcomplexes the intersection of the pieces containing all
the vertices gives a carrier. It depends only on the vertex memberships. -/
noncomputable section
open Classical Geometry Set
namespace SemialgebraicTriangulation.Chains
namespace Labels
variable {X L : Type} [TopologicalSpace X] {n : ℕ}

lemma fan_on (s : Set X) (h : ContractibleSpace s) :
    ∃ F : Fan X, F.apex ∈ s ∧ ∀ {m} (τ : Simplex X m), Inside s τ →
      F.Good τ ∧ Inside s (F.cone τ) := by
  obtain ⟨a,⟨H⟩⟩ := @id_nullhomotopic s _ h
  let p (t : unitInterval) (x : X) :=
    if hx : x ∈ s then (H.symm (t,⟨x,hx⟩)).val else if t = 0 then a.val else x
  let F : Fan X :=
    { apex := a.val
      path := p
      start := by intro x; simp [p]
      stop := by intro x; simp [p] }
  refine ⟨F,a.property,?_⟩
  intro m τ ht
  let f : C(D m,s) := ⟨fun y ↦ ⟨_,ht y⟩,τ.continuous.subtype_mk _⟩
  have he (t y) : F.path t (τ y) = (H.symm (t,f y)).val := by
    simp only [F,p,dite_eq_left (ht y)]
    rfl
  have hg : F.Good τ := by
    simp only [Fan.Good,he]
    fun_prop
  exact ⟨hg,F.cone_range (p := (· ∈ s)) hg a.property fun t y ↦ by
    rw [he]; exact (H.symm _).property⟩

/-- Contractible carriers are needed only for tuples coming from simplices. -/
def fanAt [Nonempty X] (s : Set X) : Fan X :=
  if h : ContractibleSpace s then (fan_on s h).choose
  else
    { apex := Classical.arbitrary X
      path := fun t x ↦ if t = 0 then Classical.arbitrary X else x
      start := by simp
      stop := by simp }

lemma fanAt_spec [Nonempty X] {s : Set X} (h : ContractibleSpace s) :
    (fanAt s).apex ∈ s ∧ ∀ {m} (τ : Simplex X m), Inside s τ →
      (fanAt s).Good τ ∧ Inside s ((fanAt s).cone τ) := by
  rw [fanAt,dite_eq_left h]
  exact (fan_on s h).choose_spec

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E} {M : ℕ}
open Stars

/-- The cover is subordinate to the complex and each piece is full.
Both conditions are qualitative and impose no bound on the number of faces. -/
structure FullCover (K : SimplicialComplex ℝ E) (A : Fin M → Set K.space) : Prop where
  covers : ∀ s ∈ K.faces, ∃ i, patch K s ⊆ A i
  full : ∀ s ∈ K.faces, ∀ i, (∀ x : K.space, x.val ∈ s → x ∈ A i) → patch K s ⊆ A i

lemma flag_vertex {s : Finset K.space} {σ : Simplex K.space n}
    (h : (fans K).Flag σ s) {v : K.space} (hv : v ∈ s) :
    ∃ j, σ (.single j) = v := by
  let : DecidableEq K.space := fun _ _ ↦ Classical.propDecidable _
  induction h with
  | empty => simp at hv
  | @cons n τ t w h hg hw ih =>
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact ⟨0,by rw [Fan.cone_head,Fans.apex]⟩
    · obtain ⟨j,hj⟩ := ih hv
      refine ⟨(0 : Fin (n+1)).succAbove j,?_⟩
      rw [← Convexity.StdSimplex.map_single]
      change (((fans K).atVertex w).cone τ).comp (δ 0) (.single j) = v
      rw [Fan.cone_base _ hg,hj]

variable (A : Fin M → Set K.space)

def indices (σ : Simplex K.space n) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ ∀ j, σ (.single j) ∈ A i

lemma mem_indices {σ : Simplex K.space n} {i : Fin M} :
    i ∈ indices A σ ↔ ∀ j, σ (.single j) ∈ A i := by simp [indices]

def cell (σ : Simplex K.space n) : Set K.space := ⋂ i ∈ indices A σ, A i

lemma cell_face (σ : Simplex K.space (n+1)) (i : Fin (n+1)) :
    cell A (σ.comp (δ i)) ⊆ cell A σ := by
  intro x hx
  refine mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hx _ ((mem_indices A).mpr ?_)
  intro a
  change σ (Convexity.StdSimplex.map i.succAbove (.single a)) ∈ _
  rw [Convexity.StdSimplex.map_single]
  exact (mem_indices A).mp hj _

variable {A}

lemma FullCover.support (ha : FullCover K A) {σ : Simplex K.space n} (h : Ordered σ) :
    (indices A σ).Nonempty ∧ Inside (cell A σ) σ := by
  obtain ⟨s,hs,ht⟩ := h
  have hi := flag_inside hs ht fun _ hx ↦ Finset.mem_image_of_mem _ hx
  obtain ⟨i,hi'⟩ := ha.covers _ ht
  refine ⟨⟨i,(mem_indices A).mpr fun j ↦ hi' (hi _)⟩, fun x ↦ mem_iInter₂.mpr ?_⟩
  intro j hj
  apply ha.full _ ht j _ (hi x)
  intro v hv
  have hv' : v ∈ s := by simpa using hv
  obtain ⟨m,hm⟩ := flag_vertex hs hv'
  rw [← hm]
  exact (mem_indices A).mp hj m

def Good (A : Fin M → Set X) : Prop :=
  ∀ J : Finset (Fin M), J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
    ContractibleSpace ↥(⋂ i ∈ J, A i)

variable [Nonempty K.space]

def FullCover.carrier (ha : FullCover K A) (hc : Good A) : Carrier K.space where
  allowed := fun {n} σ ↦ n = 0 ∨ Ordered σ
  region := cell A
  face := by
    intro n σ hs i
    refine ⟨?_,cell_face _ _ _⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ((hs.resolve_left (Nat.succ_ne_zero _)).face i)
  fan := fun σ ↦ fanAt (cell A σ)
  contract := by
    intro n σ h
    obtain ⟨hn,hi⟩ := ha.support (h.resolve_left (Nat.succ_ne_zero _))
    exact fanAt_spec (hc _ hn ⟨_,hi (.single 0)⟩)

/-- All that is needed of a label is that it determines cover membership. -/
def FullCover.scheme (ha : FullCover K A) (hc : Good A) (l : K.space → L)
    (hl : ∀ x y, l x = l y → ∀ i, x ∈ A i → y ∈ A i) :
    Scheme K.space L where
  label := l
  U := ha.carrier hc
  inside := by
    intro n σ h
    rcases h with rfl|h
    · exact fun x ↦ isEmptyElim x
    · exact (ha.support h).2
  fan := fun u ↦ fanAt {x | ∀ i, (∀ j, ∀ y, l y = u j → y ∈ A i) → x ∈ A i}
  agree := by
    intro n σ _
    change fanAt _ = fanAt (cell A σ)
    congr 1
    ext x
    simp only [mem_ofPred_eq,cell,mem_iInter,mem_indices]
    constructor
    · exact fun h i hi ↦ h i fun j y he ↦ hl _ y he.symm i (hi j)
    · exact fun h i hi ↦ h i fun j ↦ hi j _ rfl

end Labels
end SemialgebraicTriangulation.Chains
