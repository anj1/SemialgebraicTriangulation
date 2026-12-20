import Triang.HomologyBounds
import Triang.AffineTriangulation
/-! Homological dimension witnesses. The n-skeleton of a simplex on more
than 2n+1 vertices has more n-faces than (n-1)-faces. Its top boundary
cannot be injective and no nonzero ordered top cycle can bound. -/
noncomputable section
open Geometry Geometry.SimplicialComplex Classical Set
namespace SemialgebraicTriangulation.Lower
open Chains Chains.Stars
variable {m n : ℕ}

def unitVec (i : Fin m) : RSpace m := Pi.single i 1

lemma unit_inj : Function.Injective (@unitVec m) := by
  intro i j h
  by_contra hn
  simpa [unitVec,Pi.single_apply,hn] using congrFun h i

def verts (m : ℕ) : Finset (RSpace m) := Finset.univ.image unitVec

lemma coord {s : Finset (RSpace m)} (hs : s ⊆ verts m) {v} (hv : v ∈ s)
    (w : RSpace m → ℝ) : ∃ i : Fin m, v = unitVec i ∧ (∑ u ∈ s, w u • u) i = w v := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs hv)
  refine ⟨i,rfl,?_⟩
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem _ hv]
  · simp [unitVec]
  intro u hu hne
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hs hu)
  simp [unitVec,show i ≠ j from fun h ↦ hne (h ▸ rfl)]

lemma coord_zero {s : Finset (RSpace m)} (hs : s ⊆ verts m) {i} (hi : unitVec i ∉ s)
    {x} (hx : x ∈ convexHull ℝ (s : Set (RSpace m))) : x i = 0 := by
  obtain ⟨w,_,_,rfl⟩ := Finset.mem_convexHull'.mp hx
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hs hu)
  simp [unitVec,show i ≠ j from fun h ↦ hi (h.symm ▸ hu)]

def sk (m n : ℕ) : SimplicialComplex ℝ (RSpace m) where
  faces := {s | s.Nonempty ∧ s ⊆ verts m ∧ s.card ≤ n+1}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1,fun _ ht hn ↦
    ⟨hn,ht.trans hs.2.1,(Finset.card_le_card ht).trans hs.2.2⟩⟩
  indep := by
    intro s hs
    choose i _ he using fun v : s ↦ Finset.mem_image.mp (hs.2.1 v.property)
    have hi : Function.Injective i := fun v w h ↦ Subtype.ext
      ((he v).symm.trans ((congrArg unitVec h).trans (he w)))
    have hu : LinearIndependent ℝ (@unitVec m) := by
      simpa [unitVec,show (@unitVec m) = ⇑(Pi.basisFun ℝ (Fin m)) from
        funext fun j ↦ (Pi.basisFun_apply ℝ _ j).symm] using (Pi.basisFun ℝ (Fin m)).linearIndependent
    rw [show (Subtype.val : s → RSpace m) = unitVec ∘ i from funext fun v ↦ (he v).symm]
    exact (hu.comp i hi).affineIndependent ℝ
  inter_subset_convexHull := by
    intro s t hs ht x hx
    obtain ⟨w,hn,he,hw⟩ := Finset.mem_convexHull'.mp hx.1
    have hz (v) (hv : v ∈ s) (h : v ∉ s ∩ t) : w v = 0 := by
      obtain ⟨i,hi,hc⟩ := coord hs.2.1 hv w
      rw [hw] at hc
      exact hc.symm.trans (coord_zero ht.2.1 (fun h' ↦ h (Finset.mem_inter.mpr
        ⟨hv,hi.symm ▸ h'⟩)) hx.2)
    rw [← Finset.coe_inter]
    exact Finset.mem_convexHull'.mpr ⟨w,fun v h ↦ hn _ (Finset.mem_inter.mp h).1,
      (Finset.sum_subset Finset.inter_subset_left hz).trans he,
      (Finset.sum_subset Finset.inter_subset_left
        (fun v hv h ↦ by rw [hz v hv h,zero_smul])).trans hw⟩

lemma sk_finite (m n : ℕ) : (sk m n).faces.Finite :=
  (verts m).powerset.finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.2.1

lemma sk_compact (m n : ℕ) : IsCompact (sk m n).space :=
  (sk_finite m n).isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ

lemma sk_count {r : ℕ} (hr : 0 < r) (hl : r ≤ n+1) :
    Nat.card (Faces (sk m n) r) = m.choose r := by
  change Nat.card ↥{s | s ∈ (sk m n).faces ∧ s.card = r} = _
  rw [Nat.card_coe_set_eq]
  have he : {s | s ∈ (sk m n).faces ∧ s.card = r} =
      (↑((verts m).powersetCard r) : Set _) := by
    ext s
    rw [mem_ofPred_eq,Finset.mem_coe,Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨h.1.2.1,h.2⟩,fun h ↦
      ⟨⟨Finset.card_pos.mp (h.2.symm ▸ hr),h.1,h.2.le.trans hl⟩,h.2⟩⟩
  rw [he,Set.ncard_coe_finset,Finset.card_powersetCard,verts,Finset.card_image_of_injective _ unit_inj]
  simp

lemma sk_homology (hn : 0 < n) (hm : 2*n+1 < m) :
    ¬ Subsingleton (H (sk m n).space n) := by
  let K := sk m n
  have hf := sk_finite m n
  intro ht
  let B : orderedChains K (n+1) →ₗ[ℤ] orderedChains K n :=
    (d.comp (orderedChains K (n+1)).subtype).codRestrict _ (by
      intro w
      apply (Finsupp.mem_supported ℤ _).mpr
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ordered_d ((Finsupp.mem_supported ℤ _).mp w.property))
  have hinj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro w hw
    have hd : d w.val = 0 := congrArg Subtype.val hw
    let z : orderedCycles K n := ⟨⟨w.val,mem_cycles_iff.mpr (Or.inr hd)⟩,
      (Finsupp.mem_supported ℤ _).mp w.property⟩
    have hz : z ∈ orderedBoundaries K n := by
      rw [boundaries_eq_ker hf,LinearMap.mem_ker]
      exact ht.elim _ _
    obtain ⟨b,hb,he⟩ := hz
    have hb0 : b = 0 := by
      ext σ
      by_contra h
      obtain ⟨s,hs,hu⟩ := hb σ (Finsupp.mem_support_iff.mpr h)
      have hle := hu.2.2
      let : DecidableEq (RSpace m) := fun a b ↦ Classical.propDecidable (a=b)
      rw [Finset.card_image_of_injective _ Subtype.val_injective,hs.card] at hle
      omega
    exact Subtype.ext (show w.val = 0 from he.symm.trans (by rw [hb0,map_zero]))
  have : Finite K.faces := hf.to_subtype
  have fin (r) : Finite (Faces K r) :=
    Finite.of_injective (fun s : Faces K r ↦ (⟨s.val,s.property.1⟩ : K.faces))
      (fun x y h ↦ Subtype.ext (show x.val = y.val from congrArg (fun s : K.faces ↦ s.val) h))
  let := Fintype.ofFinite (Faces K n)
  let := Fintype.ofFinite (Faces K (n+1))
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := ((faceCoordinates K n).toLinearMap.comp (B.comp
      (faceCoordinates K (n+1)).symm.toLinearMap)))
    ((faceCoordinates K n).injective.comp (hinj.comp (faceCoordinates K (n+1)).symm.injective))
  rw [Module.finrank_finsupp_self,Module.finrank_finsupp_self,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,sk_count (by omega) le_rfl,sk_count hn (by omega)] at hle
  have hh := Nat.mul_le_mul_right (n+1) hle
  rw [Nat.choose_succ_right_eq] at hh
  exact (Nat.not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega)))

end SemialgebraicTriangulation.Lower
