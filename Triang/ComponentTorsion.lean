import Triang.ComponentCarrier
import Triang.LerayTorsion
import Triang.Components

/-! A multinerve weakening of the Leray cover strategy. Intersections of the
cover pieces may be disconnected; each of their connected components must be
contractible. With qualitative compatible triangulation this still gives
singly exponential torsion.

Vertex labels record the joint weak sign pattern of a point together with
the connected component of the corresponding weak sign region that contains
it. That region is a single closed clause in the polynomials of the cover, so
`component_count` bounds the number of its components. The component is
connected and lies in every piece containing the point, so it determines the
component of every intersection through the point. -/
noncomputable section
open Classical Set Geometry
namespace SemialgebraicTriangulation
open AffineCover SignConditions Chains

/-- Closed pieces, at most `B k sd` of them and each of complexity at most
`B k sd`, such that every connected component of every nonempty intersection
of pieces is contractible. Disconnected intersections are allowed. -/
def ComponentCoverWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ (M : ℕ) (U : Fin M → ClosedFormula k),
      M ≤ B k φ.size ∧ (∀ j, (U j).complexity ≤ B k φ.size) ∧
      (⋃ j, (U j).realization) = φ.realization ∧
      ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ j ∈ J, (U j).realization,
        ContractibleSpace ↥(connectedComponentIn (⋂ j ∈ J, (U j).realization) x)

/-- **Strategy target.** Singly exponential covers whose intersections have
contractible connected components (a multinerve version of
`SinglyExpLerayCover`). -/
def SinglyExpComponentCover : Prop :=
  ∃ C : ℕ, ComponentCoverWithin (singlyExp C)

variable {k M : ℕ}

namespace ComponentCover

/-! ### Weak sign regions -/

def weakAtom (ψ : ClosedFormula k) (i : AffineCover.Labels ψ) : ClosedAtom k :=
  if i.2 then .ge i.1.val else .le i.1.val

/-- Points at which every member of `s` is still nonnegative. -/
def weak (ψ : ClosedFormula k) (s : Finset (AffineCover.Labels ψ)) : ClosedFormula k :=
  ⟨[s.toList.map (weakAtom ψ)]⟩

variable {ψ : ClosedFormula k}

lemma weakAtom_holds (i : AffineCover.Labels ψ) (y : RSpace k) :
    (weakAtom ψ i).Holds y ↔ 0 ≤ value ψ i y := by
  obtain ⟨p,b⟩ := i
  cases b <;> simp [weakAtom,value,ClosedAtom.Holds]

lemma mem_weak {s : Finset (AffineCover.Labels ψ)} {y : RSpace k} :
    y ∈ (weak ψ s).realization ↔ ∀ i ∈ s, 0 ≤ value ψ i y := by
  constructor
  · rintro ⟨c,hc,h⟩ i hi
    have hc' : c = s.toList.map (weakAtom ψ) := List.mem_singleton.mp hc
    subst hc'
    exact (weakAtom_holds i y).mp (h _ (List.mem_map_of_mem (Finset.mem_toList.mpr hi)))
  · intro h
    refine ⟨_,List.mem_singleton_self _,fun a ha ↦ ?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (weakAtom_holds i y).mpr (h i (Finset.mem_toList.mp hi))

lemma weak_polys (s : Finset (AffineCover.Labels ψ)) : (weak ψ s).polys ⊆ ψ.polys := by
  intro p hp
  simp only [ClosedFormula.polys,weak,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.map_map,List.mem_toFinset,List.mem_map,Finset.mem_toList] at hp
  obtain ⟨⟨q,b⟩,-,rfl⟩ := hp
  cases b <;> simp [weakAtom,ClosedAtom.poly]

lemma weak_complexity (s : Finset (AffineCover.Labels ψ)) :
    (weak ψ s).complexity ≤ ψ.complexity :=
  Nat.mul_le_mul (Finset.card_le_card (weak_polys s))
    (max_le_max le_rfl (Finset.sup_mono (weak_polys s)))

lemma self_mem_weak (x : RSpace k) : x ∈ (weak ψ (pattern (value ψ) x)).realization :=
  mem_weak.mpr fun _ h ↦ mem_pattern.mp h

lemma pattern_le_of_weak {x y : RSpace k} (h : y ∈ (weak ψ (pattern (value ψ) x)).realization) :
    pattern (value ψ) x ⊆ pattern (value ψ) y :=
  fun i hi ↦ mem_pattern.mpr (mem_weak.mp h i hi)

lemma holds_of_pattern {x y : RSpace k} (h : pattern (value ψ) x ⊆ pattern (value ψ) y)
    {u : ClosedAtom k} (hu : u.poly ∈ ψ.polys) : u.Holds x → u.Holds y := by
  have hm (i : AffineCover.Labels ψ) : 0 ≤ value ψ i x → 0 ≤ value ψ i y := by
    rw [← mem_pattern, ← mem_pattern (f := value ψ)]
    exact fun hi ↦ h hi
  cases u with
  | ge p => exact hm (⟨p,hu⟩,true)
  | le p => simpa [value,ClosedAtom.Holds] using hm (⟨p,hu⟩,false)

/-- Membership in any formula over the polynomials of `ψ` passes to points
with a larger weak sign pattern. -/
lemma transfer {θ : ClosedFormula k} (hp : θ.polys ⊆ ψ.polys) {x y : RSpace k}
    (h : pattern (value ψ) x ⊆ pattern (value ψ) y) (hx : x ∈ θ.realization) :
    y ∈ θ.realization := by
  obtain ⟨c,hc,hx⟩ := hx
  exact ⟨c,hc,fun a ha ↦ holds_of_pattern h (hp (ClosedFormula.atom_mem hc ha)) (hx a ha)⟩

lemma polys_subset_union (U : Fin M → ClosedFormula k) (i : Fin M) :
    (U i).polys ⊆ (ClosedFormula.union U).polys := by
  intro p hp
  simp only [ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hp ⊢
  obtain ⟨a,⟨c,hc,ha⟩,rfl⟩ := hp
  exact ⟨a,⟨c,(ClosedFormula.mem_union_clauses U).mpr ⟨i,hc⟩,ha⟩,rfl⟩

/-! ### Labels determining components -/

/-- A bounded alphabet whose letters determine, for every intersection of
pieces through a point, the connected component containing that point. -/
theorem component_labels {S : Set (RSpace k)} (hS : Bornology.IsBounded S)
    (U : Fin M → ClosedFormula k) {B : ℕ} (hm : M ≤ B) (hb : 1 ≤ B)
    (hu : ∀ i, (U i).complexity ≤ B) (he : (⋃ i, (U i).realization) = S) :
    ∃ (N : ℕ) (l : S → Fin N), N ≤ ((4*B^3+3)*(4*B^3+3))^k ∧
      ∀ x y : S, l x = l y → ∃ W : Set (RSpace k), IsPreconnected W ∧ x.val ∈ W ∧
        y.val ∈ W ∧ ∀ i, x.val ∈ (U i).realization → W ⊆ (U i).realization := by
  let ψ := ClosedFormula.union U
  have hψ : ψ.realization = S := (ClosedFormula.union_realization U).trans he
  have hc : ψ.complexity ≤ B^3 := ClosedFormula.union_complexity U hm hb hu
  let R := (4*B^3+3)^k
  have hR : 0 < R := by positivity
  have hcomp (s : Finset (AffineCover.Labels ψ)) : ∃ c : (weak ψ s).realization → Fin R,
      s ∈ family ψ → ∀ a b, c a = c b → b ∈ connectedComponent a := by
    by_cases hs : s ∈ family ψ
    · obtain ⟨x,hx,rfl⟩ := mem_patterns.mp hs
      have hsub : (weak ψ (pattern (value ψ) x)).realization ⊆ ψ.realization :=
        fun y hy ↦ transfer subset_rfl (pattern_le_of_weak hy) hx
      obtain ⟨hfin,hcard⟩ := component_count _ ((hψ ▸ hS).subset hsub)
      have := Fintype.ofFinite (ConnectedComponents (weak ψ (pattern (value ψ) x)).realization)
      have hle : Fintype.card (ConnectedComponents
          (weak ψ (pattern (value ψ) x)).realization) ≤ R := by
        rw [← Nat.card_eq_fintype_card]
        refine hcard.trans (Nat.pow_le_pow_left ?_ _)
        have := weak_complexity (ψ := ψ) (pattern (value ψ) x)
        omega
      refine ⟨fun a ↦ Fin.castLE hle (Fintype.equivFin _ (ConnectedComponents.mk a)),
        fun _ a b hab ↦ ?_⟩
      have h := (Fintype.equivFin _).injective (Fin.castLE_injective hle hab)
      exact ConnectedComponents.coe_eq_coe'.mp h.symm
    · exact ⟨fun _ ↦ ⟨0,hR⟩,fun h ↦ absurd h hs⟩
  choose c hc using hcomp
  let cf (s : Finset (AffineCover.Labels ψ)) (y : RSpace k) : Fin R :=
    if h : y ∈ (weak ψ s).realization then c s ⟨y,h⟩ else ⟨0,hR⟩
  have hmem (x : S) : pattern (value ψ) x.val ∈ family ψ :=
    mem_patterns.mpr ⟨x.val,hψ.symm ▸ x.property,rfl⟩
  let p (x : S) : Fin (family ψ).card := (family ψ).equivFin ⟨_,hmem x⟩
  let e := finProdFinEquiv (m := (family ψ).card) (n := R)
  refine ⟨_,fun x ↦ e (p x,cf (pattern (value ψ) x.val) x.val),?_,?_⟩
  · rw [mul_pow]
    exact Nat.mul_le_mul_right _ ((pattern_bound ψ).trans
      (Nat.pow_le_pow_left (by omega) _))
  intro x y hxy
  have hxy' := Prod.ext_iff.mp (e.injective hxy)
  have hp : pattern (value ψ) x.val = pattern (value ψ) y.val :=
    congrArg Subtype.val ((family ψ).equivFin.injective hxy'.1)
  have hx := self_mem_weak (ψ := ψ) x.val
  have hy : y.val ∈ (weak ψ (pattern (value ψ) x.val)).realization :=
    hp ▸ self_mem_weak (ψ := ψ) y.val
  have h2 : cf (pattern (value ψ) x.val) x.val = cf (pattern (value ψ) x.val) y.val := by
    have := hxy'.2
    simp only at this
    rw [← hp] at this
    exact this
  simp only [cf,hx,hy,↓reduceDIte] at h2
  refine ⟨Subtype.val '' connectedComponent (⟨x.val,hx⟩ : (weak ψ _).realization),
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨_,mem_connectedComponent,rfl⟩,⟨⟨y.val,hy⟩,hc _ (hmem x) _ _ h2,rfl⟩,?_⟩
  rintro i hi _ ⟨z,-,rfl⟩
  exact transfer (polys_subset_union U i) (pattern_le_of_weak z.property) hi

/-! ### Transport to the triangulating complex -/

variable {φ : ClosedFormula k} {N : ℕ} {K : SimplicialComplex ℝ (RSpace N)}

lemma joined {L : Type} (U : Fin M → ClosedFormula k)
    (he : (⋃ i, (U i).realization) = φ.realization) (e : K.space ≃ₜ φ.realization)
    (l : φ.realization → L)
    (hl : ∀ x y : φ.realization, l x = l y → ∃ W : Set (RSpace k), IsPreconnected W ∧
      x.val ∈ W ∧ y.val ∈ W ∧ ∀ i, x.val ∈ (U i).realization → W ⊆ (U i).realization) :
    Labels.Joined (Leray.pieces U e) (fun z ↦ l (e z)) := by
  intro x y hxy
  obtain ⟨W,hW,hx,hy,hs⟩ := hl _ _ hxy
  let f := fun z : K.space ↦ (e z).val
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hx' : (e x).val ∈ ⋃ i, (U i).realization := by rw [he]; exact (e x).property
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  have hr : W ⊆ range f := by
    intro w hw
    have hw' : w ∈ φ.realization := he ▸ mem_iUnion.mpr ⟨i,hs i hi hw⟩
    exact ⟨e.symm ⟨w,hw'⟩,by simp [f]⟩
  refine ⟨f ⁻¹' W,?_,hx,hy,fun j hj z hz ↦ hs j hj hz⟩
  exact hf.isInducing.isPreconnected_image.mp (by rwa [image_preimage_eq_of_subset hr])

/-- Each component of an intersection of pulled-back pieces is homeomorphic
to a component of the corresponding intersection in `ℝᵏ`. -/
lemma component_homeomorph (U : Fin M → ClosedFormula k)
    (he : (⋃ i, (U i).realization) = φ.realization) (e : K.space ≃ₜ φ.realization)
    {J : Finset (Fin M)} (hn : J.Nonempty) {x : K.space}
    (hx : x ∈ ⋂ i ∈ J, Leray.pieces U e i) :
    ∃ y ∈ ⋂ j ∈ J, (U j).realization,
      Nonempty (↥(connectedComponentIn (⋂ i ∈ J, Leray.pieces U e i) x) ≃ₜ
        ↥(connectedComponentIn (⋂ j ∈ J, (U j).realization) y)) := by
  let f := fun z : K.space ↦ (e z).val
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  let T := ⋂ j ∈ J, (U j).realization
  have hP : (⋂ i ∈ J, Leray.pieces U e i) = f ⁻¹' T := by
    ext z
    simp [T,f,Leray.pieces]
  rw [hP] at hx ⊢
  obtain ⟨i,hi⟩ := hn
  have hr : T ⊆ range f := by
    intro w hw
    have hw' : w ∈ φ.realization := he ▸ mem_iUnion.mpr ⟨i,mem_iInter₂.mp hw i hi⟩
    exact ⟨e.symm ⟨w,hw'⟩,by simp [f]⟩
  have himage : f '' connectedComponentIn (f ⁻¹' T) x = connectedComponentIn T (f x) := by
    apply Subset.antisymm
    · exact (hf.continuous.continuousOn.image_connectedComponentIn_subset hx).trans
        (connectedComponentIn_mono _ (image_preimage_subset f T))
    · let C := connectedComponentIn T (f x)
      have hC : C ⊆ range f := (connectedComponentIn_subset _ _).trans hr
      have hpre : IsPreconnected (f ⁻¹' C) :=
        hf.isInducing.isPreconnected_image.mp (by
          rw [image_preimage_eq_of_subset hC]; exact isPreconnected_connectedComponentIn)
      have hsub : f ⁻¹' C ⊆ connectedComponentIn (f ⁻¹' T) x :=
        hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
          (preimage_mono (connectedComponentIn_subset _ _))
      calc C = f '' (f ⁻¹' C) := (image_preimage_eq_of_subset hC).symm
        _ ⊆ _ := image_mono hsub
  exact ⟨f x,hx,⟨(hf.homeomorphImage _).trans (Homeomorph.setCongr himage)⟩⟩

lemma goodComponents (U : Fin M → ClosedFormula k)
    (he : (⋃ i, (U i).realization) = φ.realization)
    (hc : ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ j ∈ J, (U j).realization,
      ContractibleSpace ↥(connectedComponentIn (⋂ j ∈ J, (U j).realization) x))
    (e : K.space ≃ₜ φ.realization) : Labels.GoodComponents (Leray.pieces U e) := by
  intro J hn x hx
  obtain ⟨y,hy,⟨h⟩⟩ := component_homeomorph U he e hn hx
  exact h.contractibleSpace_iff.mpr (hc J hn y hy)

/-! ### The torsion estimate -/

lemma label_size {B : ℕ} (h : 2 ≤ B) : (4*B^3+3)*(4*B^3+3) ≤ B^12 := by
  have h6 := Leray.label_size h
  calc _ ≤ B^6 * B^6 := Nat.mul_le_mul h6 h6
    _ = B^12 := by ring

lemma absorb_labels {C sd i : ℕ} (hk : 0 < k) (hs : 2 ≤ sd) (hi : i < k) :
    ((singlyExp C k sd ^ 12)^k)^(i+2) ≤ singlyExp (C+6) k sd := by
  unfold singlyExp
  rw [← pow_mul,← pow_mul,← pow_mul,pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have h12 : 12 ≤ (k+1)^4 :=
    (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left (by omega) _)
  have hk' : k*(i+2) ≤ (k+1)*(k+1) := Nat.mul_le_mul (Nat.le_succ k) (by omega)
  calc (k+1)^C*(12*(k*(i+2))) ≤ (k+1)^C*((k+1)^4*((k+1)*(k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h12 hk')
    _ = (k+1)^C*(k+1)^6 := by ring

/-- The multinerve analogue of `Leray.torsion`. -/
theorem torsion (U : Fin M → ClosedFormula k) {C : ℕ} (hb : Bornology.IsBounded φ.realization)
    (hm : M ≤ singlyExp C k φ.size) (hu : ∀ i, (U i).complexity ≤ singlyExp C k φ.size)
    (he : (⋃ i, (U i).realization) = φ.realization)
    (hc : ∀ J : Finset (Fin M), J.Nonempty → ∀ x ∈ ⋂ j ∈ J, (U j).realization,
      ContractibleSpace ↥(connectedComponentIn (⋂ j ∈ J, (U j).realization) x))
    (hf : K.faces.Finite) (hd : ∀ s ∈ K.faces, s.card ≤ k+1)
    (e : K.space ≃ₜ φ.realization) (ha : Labels.FullCover K (Leray.pieces U e)) (i : ℕ) :
    Finite (Tor φ.realization i) ∧
      Nat.log 2 (Nat.card (Tor φ.realization i)) ≤ singlyExp (C+9) k φ.size := by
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
  have hB : 2 ≤ B := hs.trans (Nat.le_self_pow (by positivity : (k+1)^C ≠ 0) _)
  obtain ⟨m,l,hl,hl'⟩ := component_labels hb U hm (by omega) hu he
  let S := ha.componentScheme (goodComponents U he hc e) (fun x ↦ l (e x))
    (joined U he e l hl')
  have hsize : Fintype.card (Fin m) ≤ (B^12)^k := by
    rw [Fintype.card_fin]
    exact hl.trans (Nat.pow_le_pow_left (label_size hB) _)
  have hsize' : 2 ≤ (B^12)^k :=
    (hB.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)).trans (Nat.le_self_pow hk.ne' _)
  obtain ⟨ht,ht'⟩ := S.torsion_bound (fun _ hσ ↦ Or.inr hσ) hf e.toHomotopyEquiv hsize hsize' i
  exact ⟨ht,ht'.trans (absorb_torsion_bound hk hs (absorb_labels hk hs hi))⟩

end ComponentCover

/-- A Leray cover is in particular a component cover: a contractible
intersection is connected, so it is its own unique component. -/
theorem ComponentCoverWithin.of_leray {B : ℕ → ℕ → ℕ} (h : LerayCoverWithin B) :
    ComponentCoverWithin B := by
  intro k φ hb
  obtain ⟨M,U,hm,hu,he,hc⟩ := h k φ hb
  refine ⟨M,U,hm,hu,he,fun J hn x hx ↦ ?_⟩
  have := Labels.GoodComponents.of_good (A := fun j ↦ (U j).realization) hc J hn x hx
  exact this

theorem singlyExpLerayCover_implies_componentCover (h : SinglyExpLerayCover) :
    SinglyExpComponentCover := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,ComponentCoverWithin.of_leray hC⟩

/-- With qualitative compatible triangulation, multinerve covers suffice for
the uniform torsion bound in all degrees. This strengthens
`lerayCover_implies_torsion_of_compatible`. -/
theorem componentCover_implies_torsion_of_compatible
    (ht : CompatibleTriangulations) (hl : SinglyExpComponentCover) : SinglyExpTorsion := by
  obtain ⟨C,hC⟩ := hl
  refine ⟨C+9,?_⟩
  intro k φ hb i _
  obtain ⟨M,U,hm,hu,he,hc⟩ := hC k φ hb
  obtain ⟨N,K,hf,hd,e,ha⟩ := ht k φ hb M U he
  exact ComponentCover.torsion U hb hm hu he hc hf hd e ha i

end SemialgebraicTriangulation
