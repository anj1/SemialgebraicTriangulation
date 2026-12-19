import Triang.Chambers
import Triang.Intervals

/-! A bound on the number of connected components, without assuming
triangulability or any local connectedness of a semialgebraic set. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Components
variable {X : Type} [TopologicalSpace X] [T2Space X] [NormalSpace X]
  {S : Set X} {A : Type}

omit [T2Space X] in
/-- Separate a clopen subset of a closed subspace from its complement by
disjoint closed neighborhoods in the ambient space. -/
lemma separate (hs : IsClosed S) {U : Set S} (hu : IsClopen U) :
    ∃ L : S → Set X, (∀ x, IsClosed (L x)) ∧ (∀ x, x.val ∈ L x) ∧
      (∀ x y : S, y.val ∈ L x → y.val ∈ interior (L x)) ∧
      ∀ x ∈ U, ∀ y ∉ U, Disjoint (L x) (L y) := by
  have h₁ := hs.isClosedMap_subtype_val U hu.isClosed
  have h₂ := hs.isClosedMap_subtype_val Uᶜ hu.compl.isClosed
  have hd : Subtype.val '' U ⊆ (Subtype.val '' Uᶜ)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy ((Subtype.ext he : y = x).symm ▸ hx)
  obtain ⟨V,hv,hV,hv'⟩ := normal_exists_closure_subset h₁ h₂.isOpen_compl hd
  have he : Subtype.val '' Uᶜ ⊆ (closure V)ᶜ := fun _ hy hz ↦ hv' hz hy
  obtain ⟨W,hw,hW,hw'⟩ := normal_exists_closure_subset h₂ isClosed_closure.isOpen_compl he
  have hx (x : S) (h : x ∈ U) : x.val ∈ interior (closure V) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hv.mem_nhds (hV (mem_image_of_mem _ h))) subset_closure)
  have hy (x : S) (h : x ∉ U) : x.val ∈ interior (closure W) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hw.mem_nhds (hW (mem_image_of_mem _ h))) subset_closure)
  refine ⟨fun x ↦ if x ∈ U then closure V else closure W,?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro x; split <;> exact isClosed_closure
  · intro x; split <;> exact interior_subset (by first | apply hx; assumption | apply hy; assumption)
  · intro x y
    split
    · exact fun h ↦ hx y (by by_contra hn; exact hv' h (mem_image_of_mem _ hn))
    · exact fun h ↦ hy y (fun hn ↦ hw' h (subset_closure (hV (mem_image_of_mem _ hn))))
  · intro x h y g
    simp only [h,g,↓reduceIte]
    exact Set.disjoint_left.mpr fun _ hx' hy' ↦ hw' hy' hx'

/-- Any finite collection of points in distinct components admits pairwise
disjoint closed neighborhoods whose boundaries miss the entire space. -/
lemma isolate [Fintype A] (hs : IsCompact S) (x : A → S)
    (hi : Function.Injective (fun a ↦ ConnectedComponents.mk (x a))) :
    ∃ K : A → Set X, (∀ a, IsClosed (K a)) ∧ (∀ a, (x a).val ∈ K a) ∧
      (∀ a, ∀ y ∈ K a, y ∈ S → y ∈ interior (K a)) ∧
      ∀ a b y, y ∈ K a → y ∈ K b → a = b := by
  have := isCompact_iff_compactSpace.mp hs
  have h (j : A × A) :
      ∃ U : Set S, IsClopen U ∧ x j.1 ∈ U ∧ (j.1 ≠ j.2 → x j.2 ∉ U) := by
    by_cases he : j.1 = j.2
    · exact ⟨univ,isClopen_univ,mem_univ _,fun hn ↦ (hn he).elim⟩
    have hn : x j.2 ∉ connectedComponent (x j.1) :=
      fun h ↦ he (hi (ConnectedComponents.coe_eq_coe'.mpr h).symm)
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hn
    obtain ⟨U,hu⟩ := Classical.not_forall.mp hn
    exact ⟨U.val,U.property.1,U.property.2,fun _ ↦ hu⟩
  choose U hu hx hn using h
  choose L hc hl ho hd using fun i ↦ separate hs.isClosed (hu i)
  refine ⟨fun a ↦ ⋂ i, L i (x a),fun _ ↦ isClosed_iInter fun i ↦ hc i _,
    fun _ ↦ mem_iInter.mpr fun i ↦ hl i _,?_,?_⟩
  · intro a y hy hys
    rw [interior_iInter_of_finite]
    exact mem_iInter.mpr fun i ↦ ho i _ ⟨y,hys⟩ (mem_iInter.mp hy i)
  · intro a b y ha hb
    by_contra hab
    exact disjoint_left.mp (hd (a,b) _ (hx _) _ (hn _ hab))
      (mem_iInter.mp ha (a,b)) (mem_iInter.mp hb (a,b))

open AffineCover SignConditions
variable {k : ℕ} {φ : ClosedFormula k}

lemma bound [Fintype A] (hb : Bornology.IsBounded φ.realization)
    (f : A → ConnectedComponents φ.realization) (hf : Function.Injective f) :
    Fintype.card A ≤ (4*φ.complexity+3)^k := by
  choose x he using fun a ↦ ConnectedComponents.surjective_coe (f a)
  obtain ⟨K,hc,hx,ho,hi⟩ := isolate
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩) x
    (by simpa only [he] using hf)
  have hz (a : A) (y : RSpace k) (hy : y ∈ K a)
      (h : y ∈ PatternRegions.zone (signed φ) (x a).val 0) : y ∈ interior (K a) := by
    refine ho a y hy (realize_mono (x a).property ?_)
    intro i hmem
    have hx' : 0 ≤ eval (x a).val (signed φ i) := by rw [eval_signed]; exact mem_pattern.mp hmem
    specialize h i
    rw [ite_eq_left hx'] at h
    exact mem_pattern.mpr (by simpa [PatternRegions.shifted,eval_signed] using h)
  have h := PatternRegions.count (signed φ) (signed_degree φ) (fun a ↦ (x a).val) K
    hc hx hz (fun a b y ha hb _ ↦ hi a b y ha hb)
  simp only [Labels,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  unfold ClosedFormula.complexity
  exact h.trans_eq (congrArg (· ^ k) (by ring))

end SemialgebraicTriangulation.Components

namespace SemialgebraicTriangulation

/-- A uniform bound for the connected components of every bounded closed
formula, in all degrees and dimensions. -/
theorem component_count {k : ℕ} (φ : ClosedFormula k) (hb : Bornology.IsBounded φ.realization) :
    Finite (ConnectedComponents φ.realization) ∧
      Nat.card (ConnectedComponents φ.realization) ≤ (4*φ.complexity+3)^k := by
  classical
  let Y := ConnectedComponents φ.realization
  let N := (4*φ.complexity+3)^k
  have hf : Finite Y := by
    by_contra hn
    have : Infinite Y := ⟨hn⟩
    let e : Fin (N+1) → Y := fun i ↦ Infinite.natEmbedding Y i.val
    have he : Function.Injective e := (Infinite.natEmbedding Y).injective.comp Fin.val_injective
    have hh : N+1 ≤ N := by simpa only [Fintype.card_fin] using Components.bound hb e he
    omega
  let := Fintype.ofFinite Y
  exact ⟨hf,by rw [Nat.card_eq_fintype_card]; exact Components.bound hb id Function.injective_id⟩

end SemialgebraicTriangulation
