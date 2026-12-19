import Triang.LineImage
import Triang.Graph
import Triang.Intersection

/-! Effective triangulations in all dimensions when a polynomial of
controlled degree separates the points of the input. -/
noncomputable section
open Classical Set Geometry MvPolynomial
namespace SemialgebraicTriangulation
variable {k : ℕ} {φ : ClosedFormula k}

lemma ClosedFormula.size_ge_two (φ : ClosedFormula k) : 2 ≤ φ.size :=
  Nat.le_add_left _ _

lemma ClosedFormula.degree_le_size {p : Poly k} (hp : p ∈ φ.polys) :
    p.totalDegree ≤ φ.size :=
  (ClosedFormula.degree_le_complexity hp).trans (Nat.le_add_right _ _)

lemma absorb_projection (φ : ClosedFormula k) (hk : 0 < k) :
    3 * ((4*φ.complexity+3)^k * 2) ≤ singlyExp 3 k φ.size ∧
    (2*φ.polys.card+1)*φ.size ≤ singlyExp 3 k φ.size := by
  have hs := φ.size_ge_two
  have he : φ.size ^ 3 * φ.size ^ (2*k) ≤ singlyExp 3 k φ.size := by
    rw [← pow_add,singlyExp]
    apply Nat.pow_le_pow_right (by omega)
    calc
      _ ≤ 2*(k+1)^2 := by nlinarith
      _ ≤ (k+1)^3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · rw [show ∀ n : ℕ, 3 * (n * 2) = 6 * n by intro n; ring]
    refine (Nat.mul_le_mul ((show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hs 3)) ?_).trans he
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by unfold ClosedFormula.size; nlinarith) _
  · refine le_trans (b := φ.size ^ 3) ?_ (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) he)
    rw [pow_succ _ 2]
    apply Nat.mul_le_mul_right
    have := φ.card_le_complexity
    unfold ClosedFormula.size
    nlinarith

lemma Intervals.homeo_of_image {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (f : Y → ℝ) (hf : Continuous f) (hi : Function.Injective f)
    {A : Set (RSpace 1)} (he : A = range (fun y ↦ Intervals.vec (f y))) :
    ∃ e : A ≃ₜ Y, ∀ x : A, f (e x) = x.val 0 := by
  subst A
  let v := fun y ↦ Intervals.vec (f y)
  have hv : Function.Injective v := fun _ _ h ↦ hi (congrFun h 0)
  let g := Equiv.ofInjective v hv
  have hg : Continuous g := (continuous_pi fun _ ↦ hf).subtype_mk _
  let e := hg.homeoOfEquivCompactToT2
  refine ⟨e.symm,fun x ↦ ?_⟩
  exact congrArg (fun z : range v ↦ z.val 0) (e.apply_symm_apply x)

/-- A polynomial of degree at most the input size which is one-to-one on
the realization gives an effective triangulation, even for curved sets. -/
theorem effectiveTriangulation_projection (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) (p : Poly k) (hp : p.totalDegree ≤ φ.size)
    (hi : Set.InjOn (fun x ↦ eval x p) φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 3 k φ.size ∧ T.DescribedWithin (singlyExp 3 k φ.size) := by
  by_cases hk : k = 0
  · subst k
    simpa [singlyExp] using effectiveTriangulation_le_one (by decide : 0 ≤ 1) φ hb
  have := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨φ.isClosed,hb⟩)
  obtain ⟨hfin,hcount⟩ := component_count φ hb
  let f := fun x : φ.realization ↦ eval x.val p
  have hf : Continuous f := p.continuous_eval.comp continuous_subtype_val
  obtain ⟨K,hK,he,hc⟩ := Intervals.image_complex f hf
  obtain ⟨e,he'⟩ := Intervals.homeo_of_image f hf
    (fun x y h ↦ Subtype.ext (hi x.property y.property h)) he
  have h1 : 1 ≤ φ.size := (by decide : 1 ≤ 2).trans φ.size_ge_two
  obtain ⟨ψ,hψ,hb'⟩ := polynomial_inverse_graph e (fun _ ↦ p)
    (fun x i ↦ by rw [Subsingleton.elim i 0]; exact he' x) h1
    (fun _ h ↦ ClosedFormula.degree_le_size h) (fun _ ↦ hp)
  obtain ⟨hm,hd⟩ := absorb_projection φ (by omega)
  let T : Triangulation φ.realization := ⟨1,K,hK,e,ψ,hψ⟩
  exact ⟨T,hc.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcount)).trans hm),
    h1.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*φ.polys.card+1)).trans hd),
    ψ,hψ,hb'.trans hd⟩

theorem effectiveTriangulation_coordinate (φ : ClosedFormula k)
    (hb : Bornology.IsBounded φ.realization) (j : Fin k)
    (hi : Set.InjOn (fun x ↦ x j) φ.realization) :
    ∃ T : Triangulation φ.realization,
      T.numSimplices ≤ singlyExp 3 k φ.size ∧ T.DescribedWithin (singlyExp 3 k φ.size) := by
  apply effectiveTriangulation_projection φ hb (X j)
  · rw [totalDegree_X]
    exact (by decide : 1 ≤ 2).trans φ.size_ge_two
  · simpa using hi

end SemialgebraicTriangulation
