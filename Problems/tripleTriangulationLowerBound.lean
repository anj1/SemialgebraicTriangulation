import Triang

/-! Expanded checks independent of the selector and dimension-budget definitions. -/
open MvPolynomial Filter Real
namespace SemialgebraicTriangulation
open Lower.Triple

example (n m : ℕ) (h : 3*n+13+12*(Nat.sqrt (3*n+2)+1) ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧
      let S := {x : RSpace m | eval x g = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → 2^(3^n) ≤ K.vertices.ncard := by
  obtain ⟨g,hd,hb,hc,hh⟩ := quartic_inputs n m h
  exact ⟨g,hd,fun _ hx ↦ hb hx,hc,hh⟩

example (n : ℕ) :
    let r := Nat.sqrt (3*n+2)+1
    let m := 3*n+13+12*r
    ∃ F : Fin (12*r+19) → Poly m, (∀ i, (F i).totalDegree ≤ 2) ∧
      let S := {x : RSpace m | ∀ i, eval x (F i) = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → 2^(3^n) ≤ K.vertices.ncard := by
  obtain ⟨F,hd,hb,hc,hh⟩ := quadratic_inputs n
  exact ⟨F,hd,fun _ hx ↦ hb hx,hc,hh⟩

example (n : ℕ) :
    let r := Nat.sqrt (3*n+2)+1
    ∃ φ : ClosedFormula (3*n+13+12*r), φ.clauses.length = 1 ∧ φ.size ≤ 48*r+82 ∧
      (∀ g ∈ φ.polys, g.totalDegree ≤ 2) ∧ IsCompact φ.realization ∧
      ContractibleSpace φ.realization ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ φ.realization) → 2^(3^n) ≤ K.vertices.ncard := by
  obtain ⟨φ,h1,hs,hd,_,hc,ht,hh⟩ := contractible_inputs n
  exact ⟨φ,h1,hs,hd,hc,ht,hh⟩

example (c : ℝ) (hc : c < logb 2 3 / 3) :
    ∀ᶠ m : ℕ in atTop, ∃ g : Poly m, g.totalDegree = 4 ∧
      let S := {x : RSpace m | eval x g = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → c ≤ logb 2 (logb 2 K.vertices.ncard) / m :=
  lower_coefficient c hc

#print axioms algebraic_inputs
#print axioms quadratic_inputs
#print axioms quartic_inputs
#print axioms contractible_inputs
#print axioms face_bound
#print axioms lower_coefficient
end SemialgebraicTriangulation
