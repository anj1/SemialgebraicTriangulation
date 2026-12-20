import Triang

/-! Check the statements with the polynomial zero sets and the quantifiers
over triangulations written out, independently of the marker definitions. -/
open MvPolynomial
namespace SemialgebraicTriangulation
open Lower.Quadratic

example (n : ℕ) :
    ∃ f : Fin (98*n+307) → Poly (88*n+279),
      (∀ i, (f i).totalDegree ≤ 2) ∧
      let S := {x : RSpace (88*n+279) | ∀ i, eval x (f i) = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → 2^(2^n) ≤ K.vertices.ncard := by
  obtain ⟨f,hd,hb,hc,h⟩ := linear_quadratic_inputs n
  exact ⟨f,hd,fun _ hx ↦ hb hx,hc,h⟩

example (m : ℕ) (hm : 279 ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧
      let S := {x : RSpace m | eval x g = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → 2^(2^((m-279)/88)) ≤ K.vertices.ncard := by
  obtain ⟨g,hd,hb,hc,h⟩ := quartic_inputs m hm
  exact ⟨g,hd,fun _ hx ↦ hb hx,hc,h⟩

example (n : ℕ) :
    ∃ φ : ClosedFormula (88*n+279), φ.clauses.length = 1 ∧ φ.size ≤ 420*n+1324 ∧
      (∀ g ∈ φ.polys, g.totalDegree ≤ 2) ∧ IsCompact φ.realization ∧
      ContractibleSpace φ.realization ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ φ.realization) → 2^(2^n) ≤ K.vertices.ncard := by
  obtain ⟨φ,h1,hs,hd,_,hc,ht,h⟩ := contractible_inputs n
  exact ⟨φ,h1,hs,hd,hc,ht,h⟩

#print axioms algebraic_inputs
#print axioms linear_quadratic_inputs
#print axioms quartic_inputs
#print axioms quartic_formula
#print axioms contractible_inputs

end SemialgebraicTriangulation
