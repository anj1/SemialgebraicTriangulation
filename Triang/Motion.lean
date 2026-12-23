import Triang.Statements
import Triang.InvariantVertices

/-! For a vertex bound it suffices to preserve a finite set along continuous
motions from the identity. Only pointwise continuity in the parameter is needed. -/
noncomputable section
open Classical Set Geometry Geometry.SimplicialComplex
namespace SemialgebraicTriangulation.Lower.Triple

structure Motion (X : Type) [TopologicalSpace X] where
  act : ℝ → X ≃ₜ X
  start : ∀ x, act 0 x = x
  ct : ∀ x, Continuous fun t ↦ act t x
  inv : ∀ x, Continuous fun t ↦ (act t).symm x

variable {X : Type} [TopologicalSpace X]

def Motion.reverse (u : Motion X) : Motion X where
  act t := (u.act t).symm
  start x := (u.act 0).symm_apply_eq.mpr (u.start x).symm
  ct := u.inv
  inv := u.ct

lemma constant_of_finite [T1Space X] {p : ℝ → X} (hp : Continuous p)
    {S : Set X} (hs : S.Finite) (h : ∀ t, p t ∈ S) (s t : ℝ) : p s = p t := by
  let q (u : ℝ) : S := ⟨_,h u⟩
  let : DiscreteTopology S := hs.isDiscrete.1
  have hc : Continuous q := hp.subtype_mk _
  exact congrArg Subtype.val ((isPreconnected_range hc).subsingleton
    (mem_range_self s) (mem_range_self t))

variable {k : ℕ} {K : SimplicialComplex ℝ (RSpace k)} {V : Finset (RSpace k)}

def stretch (i : RSpace k) (t : ℝ) (j : RSpace k) := if j = i then t^2+1 else 1

lemma stretch_pos (i t j) : 0 < stretch (k := k) i t j := by
  unfold stretch; split <;> positivity

lemma scale_ct (w : weights K V) {a : ℝ → RSpace k → ℝ}
    (ha : ∀ t i, 0 < a t i) (ca : ∀ i, Continuous fun t ↦ a t i) :
    Continuous (fun t ↦ scale (ha t) w) := by
  have cm : Continuous fun t ↦ mass (a t) w :=
    continuous_finsetSum _ fun i _ ↦ (ca i).mul continuous_const
  exact Continuous.subtype_mk (continuous_pi fun i ↦
    ((ca i).mul continuous_const).div cm fun t ↦ (mass_pos (ha t) w).ne') _

def move (i : RSpace k) (r : weights K V ≃ₜ X) : Motion X where
  act t := (r.symm.trans (scaling (stretch_pos i t))).trans r
  start x := by
    have he : scale (stretch_pos i 0) (r.symm x) = r.symm x := by
      apply Subtype.ext; funext j
      simp [scale,stretch,mass,(r.symm x).property.2.1]
    exact (congrArg r he).trans (r.apply_symm_apply x)
  ct x := r.continuous.comp (scale_ct (r.symm x) (stretch_pos i)
    fun j ↦ by unfold stretch; split <;> fun_prop)
  inv x := r.continuous.comp (scale_ct (r.symm x)
    (a := fun t j ↦ (stretch i t j)⁻¹) (fun t j ↦ inv_pos.mpr (stretch_pos i t j))
    fun j ↦ by unfold stretch; split <;> fun_prop (disch := intro; positivity))

theorem motion_bound [T1Space X] (hf : K.faces.Finite)
    (e : K.space ≃ₜ X) (P : Set X) (hp : P.Finite)
    (hi : ∀ u : Motion X, ∀ t, MapsTo (u.act t) P P) :
    P.ncard ≤ K.vertices.ncard := by
  let V := hf.toFinset.biUnion id
  have hv (s) (hs : s ∈ K.faces) : s ⊆ V :=
    fun _ hx ↦ Finset.mem_biUnion.mpr ⟨s,hf.mem_toFinset.mpr hs,hx⟩
  obtain ⟨b,hb⟩ := barycentric hf hv
  let r := b.trans e
  refine Set.ncard_le_ncard_of_injOn (fun x ↦ (e.symm x).val) ?_ ?_
    (Chains.Stars.vertices_finite hf)
  · intro x hx
    let w := r.symm x
    obtain ⟨i,hi',hip⟩ := positive_index w
    let u := move i r
    have hfix := (constant_of_finite (u.ct x) hp (fun t ↦ hi u t hx) 1 0).trans (u.start x)
    have eq : scale (stretch_pos i 1) w = w :=
      r.injective (hfix.trans (r.apply_symm_apply x).symm)
    have hm (j) : stretch i 1 j * w.val j = w.val j * mass (stretch i 1) w :=
      (div_eq_iff (mass_pos (stretch_pos i 1) w).ne').mp (congrFun (congrArg Subtype.val eq) j)
    have em : mass (stretch i 1) w = 2 := by
      apply mul_right_cancel₀ hip.ne'
      rw [mul_comm,← hm]; norm_num [stretch]
    have hs (j) (hj : j ≠ i) : w.val j = 0 := by
      have h := hm j
      rw [em,stretch,ite_eq_right hj] at h
      linarith
    have he : w.val i = 1 := (Finset.sum_eq_single_of_mem i hi'
      (fun j _ hj ↦ hs j hj)).symm.trans w.property.2.1
    have hei : (e.symm x).val = i := by
      have hh : e.symm x = b w := (b.apply_symm_apply _).symm
      rw [hh,hb,centerOf,Finset.sum_eq_single_of_mem i hi'
        (fun j _ hj ↦ by rw [hs j hj,zero_smul]),he,one_smul]
    obtain ⟨s,hs',hu⟩ := w.property.2.2
    have hmem : i ∈ s := Classical.byContradiction fun h ↦ hip.ne' (hu i h)
    rw [hei]
    exact K.down_closed hs' (Finset.singleton_subset_iff.mpr hmem) (Finset.singleton_nonempty _)
  · exact fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h)

end SemialgebraicTriangulation.Lower.Triple
