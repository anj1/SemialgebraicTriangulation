import Triang.MarkerEquations

/-! Compact algebraic examples in linear ambient dimension. The equation
count includes repeated rows and the p optional padding equations. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Lower.Quadratic

variable {m q l p : ℕ}

def zeroSet {A : Type} (f : A → Poly m) : Set (RSpace m) :=
  {v | ∀ a, eval v (f a) = 0}

def locus (f : Poly m) : Set (RSpace m) := {v | eval v f = 0}

/-- Doubling the weight of a degree two row if needed lets us certify
degree exactly four without a general leading-form lemma for sums of squares. -/
lemma quartic_of_system {A : Type} [Fintype A] (f : A → Poly m)
    (hd : ∀ a, (f a).totalDegree ≤ 2) (j : A) (hj : (f j).totalDegree = 2) :
    ∃ g : Poly m, g.totalDegree = 4 ∧ locus g = zeroSet f := by
  let S := ∑ a, f a ^ 2
  have hS : S.totalDegree ≤ 4 :=
    totalDegree_finsetSum_le fun a _ ↦ (totalDegree_pow _ _).trans (by have := hd a; omega)
  have he (v) : eval v S = 0 ↔ v ∈ zeroSet f := by
    simp only [S,map_sum,map_pow,zeroSet,mem_ofPred_eq]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp
  rcases hS.eq_or_lt with h|h
  · exact ⟨S,h,Set.ext he⟩
  have hn : f j ≠ 0 := fun h ↦ by simp [h] at hj
  have h2 : (f j ^ 2).totalDegree = 4 := by
    rw [sq,totalDegree_mul_of_isDomain hn hn,hj]
  refine ⟨S + f j ^ 2,(totalDegree_add_eq_right_of_totalDegree_lt
    (show S.totalDegree < (f j ^ 2).totalDegree by omega)).trans h2,Set.ext fun v ↦ ?_⟩
  rw [locus,mem_ofPred_eq,map_add,map_pow]
  constructor
  · intro hz
    have hp : 0 ≤ eval v S := by
      simp only [S,map_sum,map_pow]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (he v).mp (by nlinarith [sq_nonneg (eval v (f j))])
  intro hv
  rw [(he v).mpr hv,hv j]
  norm_num

lemma compact_of_box {S : Set (RSpace m)} (hc : IsClosed S) (hb : S ⊆ cube m) :
    IsCompact S := by
  refine (isCompact_Icc (a := fun _ : Fin m ↦ (-1:ℝ)) (b := fun _ ↦ (1:ℝ))).of_isClosed_subset hc ?_
  exact fun x hx ↦ ⟨fun a ↦ (abs_le.mp (hb hx a)).1,fun a ↦ (abs_le.mp (hb hx a)).2⟩

def coordinates (n p : ℕ) :
    Vars (3+2*n+7) (12*n+37) p ≃ Fin (88*n+279+p) :=
  Fintype.equivOfCardEq (by simp only [Vars,Fintype.card_sum,Fintype.card_fin]; omega)

def rowIndex (n p : ℕ) :
    Rows (3+2*n+7) (12*n+37) p ≃ Fin (98*n+307+p) :=
  Fintype.equivOfCardEq (by
    simp only [Rows,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)

/-- One compact set, described both by a linear list of quadratics and
by a single quartic. Hard counts vertices for arbitrary homeomorphisms. -/
theorem algebraic_inputs (n p : ℕ) :
    ∃ (f : Fin (98*n+307+p) → Poly (88*n+279+p)) (g : Poly (88*n+279+p)),
      (∀ i, (f i).totalDegree ≤ 2) ∧ g.totalDegree = 4 ∧
      locus g = zeroSet f ∧ locus g ⊆ cube _ ∧ IsCompact (locus g) ∧ Hard n (locus g) := by
  obtain ⟨P,h⟩ := exists_good (3+2*n) (12*n+37) (by omega)
  let E := coordinates n p
  let D := rowIndex n p
  let f := system E P ∘ D.symm
  have hd (i) : (f i).totalDegree ≤ 2 := system_degree E h.degree _
  let j : Fin (12*n+37) := 0
  let a := D (.inr (.inr (.inl j)))
  have ha : (f a).totalDegree = 2 := by
    simp only [f,a,Function.comp_apply,Equiv.symm_apply_apply,system]
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _)]
    simp
  obtain ⟨g,hg,he⟩ := quartic_of_system f hd a ha
  have hs : locus g = model E P false := by
    rw [he]
    exact Set.ext fun v ↦ by
      simp only [zeroSet,model,mem_ofPred_eq,cut,Bool.false_eq_true,false_implies,and_true,
        f,Function.comp_apply]
      exact ⟨fun h a ↦ by simpa using h (D a),fun h i ↦ h _⟩
  refine ⟨f,g,hd,hg,he,hs.symm ▸ model_box h,?_,?_⟩
  · exact compact_of_box (isClosed_eq g.continuous_eval continuous_const)
      (hs.symm ▸ model_box h)
  rw [hs]
  exact model_hard h n le_rfl

theorem linear_quadratic_inputs (n : ℕ) :
    ∃ f : Fin (98*n+307) → Poly (88*n+279), (∀ i, (f i).totalDegree ≤ 2) ∧
      zeroSet f ⊆ cube _ ∧ IsCompact (zeroSet f) ∧ Hard n (zeroSet f) := by
  obtain ⟨f,g,hd,_,he,hb,hc,hl⟩ := algebraic_inputs n 0
  exact ⟨f,hd,he ▸ hb,he ▸ hc,he ▸ hl⟩

/-- The double logarithm of the vertex lower bound is linear in m,
for every m ≥ 279, even with one equation of degree exactly four. -/
theorem quartic_inputs (m : ℕ) (hm : 279 ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧ locus g ⊆ cube m ∧ IsCompact (locus g) ∧
      Hard ((m-279)/88) (locus g) := by
  suffices ∀ n p, ∃ g : Poly (88*n+279+p), g.totalDegree = 4 ∧
      locus g ⊆ cube _ ∧ IsCompact (locus g) ∧ Hard n (locus g) by
    have he : 88*((m-279)/88)+279+(m-279)%88 = m := by omega
    have h := this ((m-279)/88) ((m-279)%88)
    rw [he] at h
    exact h
  intro n p
  obtain ⟨_,g,_,hd,_,hb,hc,hl⟩ := algebraic_inputs n p
  exact ⟨g,hd,hb,hc,hl⟩

/-- In the original input language the single equality costs exactly six,
independently of the ambient dimension. -/
theorem quartic_formula (m : ℕ) (hm : 279 ≤ m) :
    ∃ φ : ClosedFormula m, φ.polys.card = 1 ∧ φ.size = 6 ∧
      (∀ g ∈ φ.polys, g.totalDegree = 4) ∧ IsCompact φ.realization ∧
      Hard ((m-279)/88) φ.realization := by
  obtain ⟨g,hd,_,hc,hh⟩ := quartic_inputs m hm
  let φ : ClosedFormula m := ⟨[[.ge g,.le g]]⟩
  have hp : φ.polys = {g} := by simp [φ,ClosedFormula.polys,ClosedAtom.poly]
  have he : φ.realization = locus g := by
    ext x
    simp [φ,ClosedFormula.realization,ClosedAtom.Holds,locus,le_antisymm_iff,and_comm]
  refine ⟨φ,by simp [hp],?_,by simp [hp,hd],he.symm ▸ hc,he.symm ▸ hh⟩
  simp [ClosedFormula.size,ClosedFormula.complexity,hp,hd]

end SemialgebraicTriangulation.Lower.Quadratic
