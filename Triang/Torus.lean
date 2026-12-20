import Triang.Quadratic

/-! Transfer the quadratic forcing argument to a compact algebraic base.
The coordinate projection from a product of circles to a cube has a finite
family of continuous sections covering the source, including over its
branch locus. The projected map need not be independent of the section. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Lower.Quadratic

def torus (q : ℕ) : Set (RSpace q × RSpace q) :=
  {p | ∀ i, p.1 i ^ 2 + p.2 i ^ 2 = 1}

variable {q k : ℕ}

def proj (p : torus q) := p.val.1

lemma proj_box (p : torus q) : proj p ∈ cube q := by
  intro i
  unfold proj
  rw [abs_le]
  constructor <;> nlinarith [p.property i, sq_nonneg (p.val.2 i)]

def sheet (s : Fin q → Bool) (x : RSpace q) : RSpace q :=
  fun i ↦ if s i then Real.sqrt (1-x i^2) else -Real.sqrt (1-x i^2)

def lift (s : Fin q → Bool) (x : cube q) : torus q := by
  refine ⟨(x.val,sheet s x.val),fun i ↦ ?_⟩
  have hi := abs_le.mp (x.property i)
  have he := Real.sq_sqrt (show 0 ≤ 1-x.val i^2 by nlinarith [hi.1,hi.2])
  simp only [sheet]
  split <;> nlinarith

lemma lift_ct (s : Fin q → Bool) : Continuous (lift s) := by
  have ct : Continuous (sheet s) := by
    refine continuous_pi fun i ↦ ?_
    unfold sheet
    split <;> fun_prop
  exact (continuous_subtype_val.prodMk (ct.comp continuous_subtype_val)).subtype_mk _

lemma through (p : torus q) : ∃ s, lift s ⟨proj p,proj_box p⟩ = p := by
  refine ⟨fun i ↦ decide (0 ≤ p.val.2 i),Subtype.ext (Prod.ext rfl ?_)⟩
  change sheet _ (proj p) = p.val.2
  funext i
  have he : 1-p.val.1 i^2 = p.val.2 i^2 := by linarith [p.property i]
  simp only [sheet,proj,he,Real.sqrt_sq_eq_abs,decide_eq_true_eq]
  split_ifs with h
  · exact abs_of_nonneg h
  · rw [abs_of_neg (lt_of_not_ge h),neg_neg]

def marked (h : torus (k+7) ≃ₜ torus (k+7)) : Prop :=
  ∀ x, ∀ p ∈ marks k, eval (proj x) p = 0 ↔ eval (proj (h x)) p = 0

lemma marked.symm {h : torus (k+7) ≃ₜ torus (k+7)} (hh : marked h) : marked h.symm := by
  intro x p hp
  simpa using (hh (h.symm x) p hp).symm

def projectMap (h : torus q ≃ₜ torus q) (s : Fin q → Bool) (x : RSpace q) :=
  if hx : x ∈ cube q then proj (h (lift s ⟨x,hx⟩)) else 0

lemma project_preserves {h : torus (k+7) ≃ₜ torus (k+7)} (hh : marked h)
    (s : Fin (k+7) → Bool) : Preserves (projectMap h s) (marks k) := by
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    have ct : Continuous (@proj (k+7)) := continuous_fst.comp continuous_subtype_val
    exact (ct.comp (h.continuous.comp (lift_ct s))).congr fun x ↦
      by simp [Set.domRestrict,projectMap,x.property]
  · intro x hx
    rw [projectMap,dite_eq_left hx]
    exact proj_box _
  intro x hx p hp
  rw [projectMap,dite_eq_left hx]
  exact hh (lift s ⟨x,hx⟩) p hp

/-- The full inverse image of the forced set is finite and invariant. -/
theorem torus_forced (n : ℕ) (hk : 3+2*n ≤ k) :
    ∃ P : Set (torus (k+7)), P.Finite ∧ 2^(2^n) ≤ P.ncard ∧
      ∀ h, marked h → MapsTo h P P := by
  obtain ⟨T,ht,hb,hg⟩ := forced_marks n hk
  let P := proj ⁻¹' (T : Set (RSpace (k+7)))
  let a (x : T) : cube (k+7) := ⟨x.val,hb _ x.property⟩
  have hf : P.Finite := by
    let u (p : (Fin (k+7) → Bool) × T) := lift p.1 (a p.2)
    refine (finite_range u).subset fun x hx ↦ ?_
    obtain ⟨s,hs⟩ := through x
    exact ⟨(s,⟨proj x,hx⟩),hs⟩
  refine ⟨P,hf,?_,?_⟩
  · have he : proj '' P = (T : Set (RSpace (k+7))) := by
      refine Subset.antisymm (image_preimage_subset _ _) fun x hx ↦ ?_
      exact ⟨lift (fun _ ↦ true) ⟨x,hb _ hx⟩,hx,rfl⟩
    have hle := ncard_image_le (s := P) (f := proj) hf
    simpa [he,ht] using hle
  intro h hh x hx
  obtain ⟨s,hs⟩ := through x
  have inv (y) (hy : y ∈ cube (k+7)) :
      ∃ r, Preserves r (marks k) ∧ r (projectMap h s y) = y := by
    obtain ⟨s',hs'⟩ := through (h (lift s ⟨y,hy⟩))
    refine ⟨_,project_preserves hh.symm s',?_⟩
    have eq : projectMap h s y = proj (h (lift s ⟨y,hy⟩)) := dite_eq_left hy
    rw [eq,projectMap,dite_eq_left (proj_box _),hs',h.symm_apply_apply]
    rfl
  have hm := hg _ (project_preserves hh s) inv (proj x) hx
  rw [projectMap,dite_eq_left (proj_box x),hs] at hm
  exact hm

end SemialgebraicTriangulation.Lower.Quadratic
