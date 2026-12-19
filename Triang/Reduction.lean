import Triang.Projection

/-! Bounding a representative of a torsion class by reducing a bounding chain
modulo its order. We need only coarse polynomial bounds on the coefficients. -/
noncomputable section
open Geometry Geometry.SimplicialComplex Classical
namespace SemialgebraicTriangulation.Chains
variable {X : Type} [TopologicalSpace X] {n : ℕ}

lemma column_bound (σ : Simplex X (n+1)) (τ : Simplex X n) :
    |d (pt σ) τ| ≤ (↑(n+1 : ℕ) : ℤ) := by
  rw [d_pt, Finsupp.finsetSum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin (n+1), (1 : ℤ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp [pt, Finsupp.single_apply]
      split <;> simp
    _ = _ := by simp

/-- Reduce a bounding vector modulo the torsion order. Only the size of
its support and the entries of the relevant columns matter. -/
lemma reduce_matrix {A B : Type} (d : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) {M : ℕ} {t : ℤ} (ht : 0 < t) {v : A →₀ ℤ} {w : B →₀ ℤ}
    (hv : d v = t • w) (hsize : v.support.card ≤ M)
    (hcols : ∀ σ ∈ v.support, ∀ τ, |d (pt σ) τ| ≤ (M : ℤ)) :
    ∃ q : A →₀ ℤ, On (fun σ ↦ σ ∈ v.support) q ∧
      ∀ τ, |(w - d q) τ| ≤ (↑M : ℤ)^2 := by
  let q := v.mapRange (fun a ↦ a / t) (by simp)
  have hq : On (fun σ ↦ σ ∈ v.support) q := fun _ hx ↦ Finsupp.support_mapRange hx
  refine ⟨q, hq, ?_⟩
  let r := v - t • q
  have hr : On (fun σ ↦ σ ∈ v.support) r :=
    On.sub (fun _ hx ↦ hx) (hq.smul _)
  have hr' (σ) : |r σ| ≤ t := by
    simp only [r,q,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.mapRange_apply,
      ← Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ ht.ne')]
    exact (Int.emod_lt_of_pos _ ht).le
  have he : d r = t • (w - d q) := by
    rw [show r = _ from (rfl : r = v - t • q), map_sub, map_smul,hv,smul_sub]
  intro τ
  apply le_of_mul_le_mul_left _ ht
  conv => lhs; lhs; rw [← abs_of_pos ht]
  rw [← abs_mul, ← smul_eq_mul, ← Finsupp.smul_apply, ← he]
  rw [expand r, map_sum, Finsupp.finsetSum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ ∈ r.support, t * (M : ℤ) := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [map_smul,Finsupp.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul (hr' σ) (hcols σ (hr σ hσ) τ) (abs_nonneg _) ht.le
    _ ≤ _ := by
      have hm : (r.support.card : ℤ) ≤ M := by
        exact_mod_cast (Finset.card_le_card (show r.support ⊆ v.support from fun _ h ↦ hr _ h)).trans hsize
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℤ) ≤ t * M)).trans_eq (by ring)

lemma reduce {M : ℕ} {t : ℤ} (ht : 0 < t) {v : Ch X (n+1)} {w : Ch X n}
    (hv : d v = t • w) (hsize : v.support.card ≤ M)
    (hcols : ∀ σ ∈ v.support, n+1 ≤ M) :
    ∃ q : Ch X (n+1), On (fun σ ↦ σ ∈ v.support) q ∧
      ∀ τ, |(w - d q) τ| ≤ (↑M : ℤ)^2 := by
  apply reduce_matrix d ht hv hsize
  exact fun σ hσ τ ↦ (column_bound σ τ).trans (by exact_mod_cast hcols σ hσ)

namespace Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E}

def Ordered (σ : Simplex K.space n) : Prop :=
  ∃ s, (fans K).Flag σ s ∧ s.image Subtype.val ∈ K.faces

lemma ordered_count (hf : K.faces.Finite) (n : ℕ) :
    Finite {σ : Simplex K.space n // Ordered σ} ∧
      Nat.card {σ : Simplex K.space n // Ordered σ} ≤ K.faces.ncard := by
  have := hf.to_subtype
  let f : {σ : Simplex K.space n // Ordered σ} → K.faces :=
    fun σ ↦ ⟨_,σ.property.choose_spec.2⟩
  have hi : Function.Injective f := by
    intro σ τ h
    have he : σ.property.choose = τ.property.choose :=
      Finset.image_injective Subtype.val_injective (congrArg Subtype.val h)
    exact Subtype.ext (σ.property.choose_spec.1.unique (he.symm ▸ τ.property.choose_spec.1))
  exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans_eq
    (Nat.card_coe_set_eq _)⟩

lemma Ordered.size (hf : K.faces.Finite) {σ : Simplex K.space n} (h : Ordered σ) :
    n ≤ K.faces.ncard := by
  obtain ⟨s,hs,hf'⟩ := h
  have hn : (s.image Subtype.val : Set E).ncard = n := by
    rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ Subtype.val_injective,hs.card]
  rw [← hn]
  exact Set.ncard_le_ncard_of_injOn (fun x ↦ {x})
    (fun x hx ↦ K.down_closed hf' (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x))
    Finset.singleton_injective.injOn hf

lemma Ordered.face {σ : Simplex K.space (n+2)} (h : Ordered σ) (i : Fin (n+2)) :
    Ordered (σ.comp (δ i)) := by
  obtain ⟨s,hs,hf⟩ := h
  obtain ⟨t,ht,hg⟩ := hs.face i
  exact ⟨t,hg,K.down_closed hf (Finset.image_mono _ ht)
    (Finset.image_nonempty.mpr ⟨_,hg.head⟩)⟩

lemma ordered_d {v : Ch K.space (n+2)} (h : On Ordered v) : On Ordered (d v) :=
  h.map d fun σ hs ↦ on_d σ hs.face

abbrev Count (K : SimplicialComplex ℝ E) (n : ℕ) :=
  Nat.card {σ : Simplex K.space n // Ordered σ}

/-- Only ordered chains in the target and bounding degrees are counted. -/
structure Bounds (K : SimplicialComplex ℝ E) (n M : ℕ) : Prop where
  cycles : Count K (n+1) ≤ M
  bounds : Count K (n+2) ≤ M
  width : ∀ σ : Simplex K.space (n+2), Ordered σ → n+2 ≤ M

lemma face_bounds (hf : K.faces.Finite) (n : ℕ) : Bounds K n K.faces.ncard :=
  ⟨(ordered_count hf _).2,(ordered_count hf _).2,fun _ h ↦ h.size hf⟩

lemma ordered_size (hf : K.faces.Finite) {v : Ch K.space n} (h : On Ordered v) :
    v.support.card ≤ Count K n := by
  have hfin := (ordered_count hf n).1
  let f : v.support → {σ : Simplex K.space n // Ordered σ} := fun σ ↦ ⟨_,h _ σ.property⟩
  have hi : Function.Injective f := by
    intro x y e
    have he := congrArg Subtype.val e
    exact Subtype.ext he
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hi

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma ordered_project {z : Ch K.space (n+1)} (h : On (Small star) z) :
    On Ordered (project K _ z) := by
  refine h.map _ ?_
  intro σ hσ
  refine (project_carried σ hσ).mono ?_
  rintro τ ⟨_,s,hf,_,hs⟩
  have hn : s.Nonempty := ⟨_,hf.head⟩
  obtain ⟨t,ht,he⟩ := hs.resolve_left hn.ne_empty
  refine ⟨s,hf,K.down_closed ht.1 ?_ (Finset.image_nonempty.mpr hn)⟩
  exact Finset.image_subset_iff.mpr he

theorem representative [T2Space E] (hf : K.faces.Finite) {M : ℕ} (hM : Bounds K n M)
    {z : Ch K.space (n+1)}
    {b : Ch K.space (n+2)} {t : ℤ} (ht : 0 < t) (hb : d b = t • z) :
    ∃ y : Ch K.space (n+1), On Ordered y ∧ (∀ τ, |y τ| ≤ (↑M : ℤ)^2) ∧
      ∃ c : Ch K.space (n+2), d c = z - y := by
  have hz : d z = 0 := by
    apply (smul_eq_zero_iff_right ht.ne').mp
    rw [← map_smul, ← hb, dd]
  obtain ⟨w,v,q,hw,hv,hw0,hv',hq⟩ :=
    small_relation star (isOpen_star hf) (cover hf) ht.ne' hz hb
  obtain ⟨p,hp⟩ := homologous hw hw0
  have hV := ordered_project hv
  have he : d (project K _ v) = t • project K _ w := by rw [project_d hv, hv', map_smul]
  obtain ⟨a,ha,hbound⟩ := reduce ht he ((ordered_size hf hV).trans hM.bounds)
    (fun σ hσ ↦ hM.width _ (hV σ hσ))
  refine ⟨_, (ordered_project hw).sub (ordered_d (ha.mono hV)), hbound, q+p+a, ?_⟩
  rw [map_add,map_add,hq,hp]
  abel

end Stars
end SemialgebraicTriangulation.Chains
