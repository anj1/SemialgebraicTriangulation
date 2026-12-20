import Triang.Statements
import Triang.VertexBounds
import Mathlib.Analysis.Convex.Combination
/-! A finite invariant set in a polyhedron consists of vertices.
Use global barycentric coordinates, with zero weights off the carrying face. -/
noncomputable section
open Classical Set Geometry Geometry.SimplicialComplex
namespace SemialgebraicTriangulation.Lower
variable {k : ℕ} {K : SimplicialComplex ℝ (RSpace k)}


def supportedOn (s : Finset (RSpace k)) : Set (RSpace k → ℝ) := {w | ∀ i, i ∉ s → w i = 0}

def weights (K : SimplicialComplex ℝ (RSpace k)) (V : Finset (RSpace k)) : Set (RSpace k → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i ∈ V, w i = 1 ∧ ∃ s ∈ K.faces, w ∈ supportedOn s}

variable {V : Finset (RSpace k)}

lemma compact_weights (hf : K.faces.Finite) (hv : ∀ s ∈ K.faces, s ⊆ V) :
    IsCompact (weights K V) := by
  have hs : IsClosed (⋃ s ∈ K.faces, supportedOn s) := by
    refine hf.isClosed_biUnion fun s _ ↦ ?_
    simp only [supportedOn, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply _) continuous_const
  have hw : weights K V = Icc (0 : RSpace k → ℝ) 1 ∩
      ({w : RSpace k → ℝ | ∑ i ∈ V, w i = 1} ∩ ⋃ s ∈ K.faces, supportedOn s) := by
    ext w
    simp only [weights,mem_ofPred_eq,mem_inter_iff,mem_iUnion,exists_prop,mem_Icc]
    constructor
    · rintro ⟨hn,he,s,hf',hs'⟩
      refine ⟨⟨hn,fun i ↦ ?_⟩,he,s,hf',hs'⟩
      change w i ≤ 1
      by_cases hi : i ∈ V
      · exact (Finset.single_le_sum (fun j _ ↦ hn j) hi).trans_eq he
      rw [hs' i (fun hm ↦ hi (hv s hf' hm))]
      norm_num
    · exact fun h ↦ ⟨h.1.1,h.2⟩
  rw [hw]
  exact isCompact_Icc.inter_right ((isClosed_eq (by fun_prop) continuous_const).inter hs)

def centerOf (V : Finset (RSpace k)) (w : RSpace k → ℝ) := ∑ i ∈ V, w i • i

lemma weight_exists {s : Finset (RSpace k)} (hs : s ∈ K.faces) (hv : s ⊆ V)
    {x} (hx : x ∈ convexHull ℝ (s : Set (RSpace k))) :
    ∃ w ∈ weights K V, w ∈ supportedOn s ∧ centerOf V w = x := by
  obtain ⟨w,hn,he,hx⟩ := Finset.mem_convexHull'.mp hx
  let u (i) := if i ∈ s then w i else 0
  have hu : u ∈ supportedOn s := fun i hi ↦ ite_eq_right hi
  refine ⟨u,⟨fun i ↦ ?_,?_,s,hs,hu⟩,hu,?_⟩
  · unfold u; split <;> [exact hn i (by assumption); exact le_rfl]
  · simpa only [u,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hv]
  · simpa only [centerOf,u,ite_smul,zero_smul,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hv]

lemma weight_hull {s : Finset (RSpace k)} (hs : s ⊆ V) {w} (hw : w ∈ weights K V)
    (hu : w ∈ supportedOn s) : centerOf V w ∈ convexHull ℝ (s : Set (RSpace k)) := by
  refine Finset.mem_convexHull'.mpr ⟨w,fun i _ ↦ hw.1 i,?_,?_⟩
  · exact (Finset.sum_subset hs fun i _ h ↦ hu i h).trans hw.2.1
  · exact Finset.sum_subset hs fun i _ h ↦ by rw [hu i h,zero_smul]

lemma weight_unique {s : Finset (RSpace k)} (hs : s ∈ K.faces) (hv : s ⊆ V)
    {w u} (hw : w ∈ weights K V) (hu : u ∈ weights K V)
    (ws : w ∈ supportedOn s) (us : u ∈ supportedOn s)
    (he : centerOf V w = centerOf V u) : w = u := by
  let f (i : RSpace k) := w i - u i
  have hf (i) (hi : i ∉ s) : f i = 0 := by simp [f,ws i hi,us i hi]
  have hsum : ∑ i ∈ s, f i = 0 := by
    rw [Finset.sum_subset hv (fun i _ hi ↦ hf i hi)]
    simp [f,Finset.sum_sub_distrib,hw.2.1,hu.2.1]
  have hvec : ∑ i ∈ s, f i • i = 0 := by
    rw [Finset.sum_subset (f := fun i ↦ f i • i) hv (fun i _ hi ↦ by rw [hf i hi,zero_smul])]
    simpa only [centerOf,f,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] using he
  have hz := (affineIndependent_iff.mp (K.indep hs)) Finset.univ (fun i ↦ f i.val)
    (by rw [Finset.sum_coe_sort]; exact hsum)
    (by simpa only [← Finset.sum_coe_sort s (fun i ↦ f i • i)] using hvec)
  funext i
  apply sub_eq_zero.mp
  by_cases hi : i ∈ s
  · exact hz ⟨i,hi⟩ (Finset.mem_univ _)
  exact hf i hi

theorem barycentric (hf : K.faces.Finite) (hv : ∀ s ∈ K.faces, s ⊆ V) :
    ∃ e : weights K V ≃ₜ K.space, ∀ w, (e w).val = centerOf V w.val := by
  let := isCompact_iff_compactSpace.mp (compact_weights hf hv)
  have mem (w : weights K V) : centerOf V w.val ∈ K.space := by
    obtain ⟨s,hs,hw⟩ := w.property.2.2
    exact convexHull_subset_space hs (weight_hull (hv s hs) w.property hw)
  let g (w : weights K V) : K.space := ⟨_,mem w⟩
  have hg : Continuous g := (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).subtype_mk _
  have bij : Function.Bijective g := by
    constructor
    · intro w u he
      obtain ⟨s,hs,hw⟩ := w.property.2.2
      obtain ⟨t,ht,hu⟩ := u.property.2.2
      have eq : centerOf V w.val = centerOf V u.val := congrArg Subtype.val he
      have hi : centerOf V w.val ∈ convexHull ℝ (↑(s ∩ t) : Set (RSpace k)) := by
        rw [Finset.coe_inter]
        exact K.inter_subset_convexHull hs ht
          ⟨weight_hull (hv s hs) w.property hw,eq.symm ▸ weight_hull (hv t ht) u.property hu⟩
      have hn := convexHull_nonempty_iff.mp (nonempty_of_mem hi)
      have hm := K.down_closed hs Finset.inter_subset_left (Finset.coe_nonempty.mp hn)
      obtain ⟨r,hr,hsr,er⟩ := weight_exists hm (hv _ hm) hi
      exact Subtype.ext ((weight_unique hs (hv s hs) w.property hr hw
        (fun i hi ↦ hsr i (fun h ↦ hi (Finset.mem_inter.mp h).1)) er.symm).trans
        (weight_unique ht (hv t ht) hr u.property
          (fun i hi ↦ hsr i (fun h ↦ hi (Finset.mem_inter.mp h).2)) hu (er.trans eq)))
    · intro x
      obtain ⟨s,hs,hx⟩ := mem_space_iff.mp x.property
      obtain ⟨w,hw,_,he⟩ := weight_exists hs (hv s hs) hx
      exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  exact ⟨(show Continuous (Equiv.ofBijective g bij) from hg).homeoOfEquivCompactToT2,fun _ ↦ rfl⟩


section
variable {a : RSpace k → ℝ}

def mass (a : RSpace k → ℝ) (w : weights K V) := ∑ i ∈ V, a i * w.val i

lemma positive_index (w : weights K V) : ∃ i ∈ V, 0 < w.val i := by
  by_contra! h
  have he := Finset.sum_nonpos h
  rw [w.property.2.1] at he
  norm_num at he

lemma mass_pos (ha : ∀ i, 0 < a i) (w : weights K V) : 0 < mass a w := by
  obtain ⟨i,hi,hp⟩ := positive_index w
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (ha j).le (w.property.1 j))
    ⟨i,hi,mul_pos (ha i) hp⟩

def scale (ha : ∀ i, 0 < a i) (w : weights K V) : weights K V :=
  ⟨fun i ↦ a i * w.val i / mass a w, by
    obtain ⟨s,hs,hw⟩ := w.property.2.2
    refine ⟨fun i ↦ div_nonneg (mul_nonneg (ha i).le (w.property.1 i)) (mass_pos ha w).le,
      ?_,s,hs,fun i hi ↦ ?_⟩
    · simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ (mass_pos ha w).ne'
    · simp only [hw i hi,mul_zero,zero_div]⟩

lemma undo {b : RSpace k → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : ∀ i, b i * a i = 1) (w : weights K V) : scale hb (scale ha w) = w := by
  have hm : mass b (scale ha w) = 1 / mass a w := by
    unfold mass scale
    simp only [← mul_assoc,h,one_mul,div_eq_mul_inv,← Finset.sum_mul,w.property.2.1]
    rfl
  apply Subtype.ext
  funext i
  change b i * (a i * w.val i / mass a w) / mass b (scale ha w) = _
  rw [hm,← mul_div_assoc,← mul_assoc,h,one_mul,div_div_div_cancel_right₀ (mass_pos ha w).ne',div_one]

def scaling (ha : ∀ i, 0 < a i) : weights K V ≃ₜ weights K V :=
  let hb := fun i ↦ inv_pos.mpr (ha i)
  have ct {b : RSpace k → ℝ} (h : ∀ i, 0 < b i) :
      Continuous (scale (K := K) (V := V) h) := by
    have cm : Continuous (mass (K := K) (V := V) b) := by
      exact continuous_finsetSum V fun j _ ↦ continuous_const.mul
        ((continuous_apply j).comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (show Continuous (fun w : weights K V ↦ b i * w.val i)
      from continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).div cm (fun x ↦ (mass_pos h x).ne')
  ⟨⟨scale ha, scale hb, undo ha hb (fun i ↦ inv_mul_cancel₀ (ha i).ne'),
    undo hb ha (fun i ↦ mul_inv_cancel₀ (ha i).ne')⟩,ct ha,ct hb⟩

lemma fixed_support {P : Set (weights K V)} (hp : P.Finite)
    (hi : ∀ e : weights K V ≃ₜ weights K V, MapsTo e P P)
    (w : weights K V) (hw : w ∈ P) (i : RSpace k) (hip : 0 < w.val i)
    (j : RSpace k) (hj : j ≠ i) : w.val j = 0 := by
  by_contra hn
  let b (n : ℕ) (v : RSpace k) : ℝ := if v = i then n+1 else 1
  have hb (n) (v) : 0 < b n v := by unfold b; split <;> positivity
  let g (n : ℕ) : P := ⟨scaling (hb n) w,hi _ hw⟩
  have hinj : Function.Injective g := by
    intro n m he
    have eq (v) : b n v * w.val v / mass (b n) w = b m v * w.val v / mass (b m) w :=
      congrFun (congrArg Subtype.val (congrArg Subtype.val he)) v
    have e := eq j
    rw [div_eq_div_iff (mass_pos (hb n) w).ne' (mass_pos (hb m) w).ne'] at e
    have em : mass (b m) w = mass (b n) w := by
      apply mul_left_cancel₀ hn
      simpa only [b,ite_eq_right hj,one_mul] using e
    have e' := eq i
    rw [em,div_left_inj' (mass_pos (hb n) w).ne',mul_left_inj' hip.ne'] at e'
    simpa [b] using e'
  have := hp.to_subtype
  have := Finite.of_injective _ hinj
  exact not_finite ℕ
end

/-- Finite sets preserved by all self-homeomorphisms can only occupy vertices. -/
theorem invariant_bound {X : Type} [TopologicalSpace X] (hf : K.faces.Finite)
    (e : K.space ≃ₜ X) (P : Set X) (hp : P.Finite) (hi : ∀ g : X ≃ₜ X, MapsTo g P P) :
    P.ncard ≤ K.vertices.ncard := by
  let V := hf.toFinset.biUnion id
  have hv (s) (hs : s ∈ K.faces) : s ⊆ V :=
    fun _ hx ↦ Finset.mem_biUnion.mpr ⟨s,hf.mem_toFinset.mpr hs,hx⟩
  obtain ⟨b,hb⟩ := barycentric hf hv
  let r := b.trans e
  have hpre := hp.preimage r.injective.injOn
  have hm (g : weights K V ≃ₜ weights K V) : MapsTo g (r ⁻¹' P) (r ⁻¹' P) := by
    intro w hw
    have h := hi ((r.symm.trans g).trans r) hw
    change r (g (r.symm (r w))) ∈ P at h
    rwa [r.symm_apply_apply] at h
  refine Set.ncard_le_ncard_of_injOn (fun x ↦ (e.symm x).val) ?_ ?_
    (Chains.Stars.vertices_finite hf)
  · intro x hx
    let w := r.symm x
    obtain ⟨i,hi',hip⟩ := positive_index w
    have hw : w ∈ r ⁻¹' P := by simpa [w] using hx
    have hs := fixed_support hpre hm w hw i hip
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

end SemialgebraicTriangulation.Lower
