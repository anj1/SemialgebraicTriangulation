import Triang.MarkedFormula
import Mathlib.Analysis.SpecificLimits.Normed

/-! A super-singly-exponential lower bound for triangulations.
All predicates have degree at most three, and both the number of variables
and the input complexity are polynomial in the recursion depth. -/
noncomputable section
open Classical Set MvPolynomial Filter
namespace SemialgebraicTriangulation.Lower

def labelsFor (k : ℕ) (ps : Finset (Poly k)) : Fin (ps.card + 2) → Poly k :=
  Fin.cons 0 (Fin.cons 0 (fun i ↦ (ps.equivFin.symm i).val))

theorem completeFor (k : ℕ) (ps : Finset (Poly k)) :
    (layout (labelsFor k ps)).Complete ps := by
  constructor
  · exact ⟨0,Fin.succ 0,(Fin.succ_ne_zero _).symm,rfl,rfl⟩
  intro p hp
  let i := ps.equivFin ⟨p,hp⟩
  refine ⟨i.succ.succ,?_⟩
  change labelsFor k ps i.succ.succ = _
  simp only [labelsFor,Fin.cons_succ,i,Equiv.symm_apply_apply]

lemma labels_degree_of {k d : ℕ} {ps : Finset (Poly k)}
    (hd : ∀ p ∈ ps, p.totalDegree ≤ d) (i) : (labelsFor k ps i).totalDegree ≤ d := by
  cases i using Fin.cases with
  | zero => simp [labelsFor]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [labelsFor]
    | succ i =>
      simp only [labelsFor,Fin.cons_succ]
      exact hd _ (ps.equivFin.symm i).property

def labels (k : ℕ) := labelsFor k (tests k)

theorem complete (k : ℕ) : (layout (labels k)).Complete := completeFor k (tests k)

lemma labels_degree (k) (i) : (labels k i).totalDegree ≤ 3 :=
  labels_degree_of tests_degree i

lemma estimates {n k l : ℕ} (hn : 10 ≤ n) (hk : k = 3+2*n)
    (hl : l = (tests k).card + 2) :
    k + slots k l + 1 ≤ n^25 ∧
    ((k + slots k l)+(k + slots k l)+l)*3+2 ≤ n^25 := by
  have hk' : k+1 ≤ n^2 := by nlinarith
  have hn' : 0 < n := by omega
  have pow (a b : ℕ) (h : a ≤ b) := Nat.pow_le_pow_right hn' h
  have hkk : k*k*(k*k) ≤ n^8 := by
    rw [show n^8 = n^2*n^2*(n^2*n^2) by ring]
    have hs := Nat.mul_le_mul (show k ≤ n^2 by omega) (show k ≤ n^2 by omega)
    exact Nat.mul_le_mul hs hs
  have hl' : l ≤ n^10 := by
    have h := tests_card k
    have h2 := pow 2 8 (by decide)
    rw [show n^10 = n^8*n^2 by ring]
    have : 10*n^8 ≤ n^8*n^2 := by nlinarith [Nat.mul_le_mul_left (n^8) (show 10 ≤ n^2 by nlinarith)]
    omega
  have ht : slots k l ≤ n^22 := by
    rw [show n^22 = n^10*(n^2*n^10) by ring]
    exact Nat.mul_le_mul hl' (Nat.mul_le_mul hk' hl')
  have h1 := pow 2 22 (by decide)
  have h2 := pow 10 22 (by decide)
  have h3 : 100*n^22 ≤ n^25 := by
    rw [show n^25 = n^3*n^22 by ring]
    exact Nat.mul_le_mul_right _ ((show 100 ≤ 10^3 by decide).trans (Nat.pow_le_pow_left hn 3))
  constructor <;> omega

/-- A family of closed bounded inputs with a doubly exponential lower
bound in the depth parameter, for *every* triangulation. -/
theorem hard_inputs (n : ℕ) (hn : 10 ≤ n) :
    ∃ (m : ℕ) (φ : ClosedFormula m), Bornology.IsBounded φ.realization ∧
      m+1 ≤ n^25 ∧ φ.size ≤ n^25 ∧ (∀ p ∈ φ.polys, p.totalDegree ≤ 3) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ φ.realization) → 2^(2^n) ≤ K.vertices.ncard := by
  let k := 3+2*n
  let L := layout (labels k)
  obtain ⟨φ,he,hs,hd⟩ := L.description (labels_degree k)
  obtain ⟨hm,hc⟩ := estimates hn (k := k) rfl rfl
  refine ⟨_,φ,he.symm ▸ L.bounded,hm,hs.trans hc,hd,?_⟩
  rw [he]
  exact L.lower (complete k) n le_rfl

lemma beats (C : ℕ) : ∃ n : ℕ, 10 ≤ n ∧ n^(25*(C+1)) < 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (25*(C+1))
    (show (1:ℝ) < 2 by norm_num)).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 10).and h).exists
  refine ⟨n,hn,?_⟩
  have hh := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp he
  rw [one_mul] at hh
  exact_mod_cast hh

end SemialgebraicTriangulation.Lower

namespace SemialgebraicTriangulation
open Lower

/-- No uniform singly exponential bound on the number of faces exists. -/
theorem not_singlyExpTriangulation : ¬ SinglyExpTriangulation := by
  rintro ⟨C,h⟩
  obtain ⟨n,hn,he⟩ := beats C
  obtain ⟨m,φ,hb,hm,hs,_,hl⟩ := hard_inputs n hn
  obtain ⟨T,hT⟩ := h m φ hb
  have hv := hl T.N T.K T.finite_faces T.homeo
  have ht : 2^(2^n) ≤ T.numSimplices := hv.trans (Chains.Stars.vertices_le_faces T.finite_faces)
  apply Nat.not_lt_of_ge (ht.trans hT)
  unfold singlyExp
  calc
    _ ≤ (2^(n^25))^((m+1)^C) :=
      Nat.pow_le_pow_left (hs.trans Nat.lt_two_pow_self.le) _
    _ = 2^(n^25*((m+1)^C)) := by rw [pow_mul]
    _ ≤ 2^(n^25*((n^25)^C)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm C))
    _ = 2^(n^(25*(C+1))) := by rw [pow_mul n 25 (C+1),pow_succ' (n^25) C]
    _ < _ := Nat.pow_lt_pow_right (by decide) he

/-- The stronger bound including the graph description fails as well. -/
theorem not_singlyExpEffectiveTriangulation : ¬ SinglyExpEffectiveTriangulation :=
  fun h ↦ not_singlyExpTriangulation (singlyExpEffective_implies_singlyExp h)

end SemialgebraicTriangulation
