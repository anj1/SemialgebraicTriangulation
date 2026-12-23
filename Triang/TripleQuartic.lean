import Triang.Statements
import Triang.SelectorEquations
import Triang.SelectorHard
import Mathlib.Data.Nat.Sqrt

/-! Compact quartics forcing 2^(3^n) vertices in 3n + O(√n) dimensions. -/
noncomputable section
open Classical Set MvPolynomial Sum
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic
variable {k r p m : ℕ}

lemma pack_box (E : Coords k r p ≃ Fin m) (L : Table k r) (v : State k r)
    (hv : v ∈ model L) : pack E L v ∈ cube m := by
  obtain ⟨x,z,w,t,y,u⟩ := v
  change valid L x z w t y u at hv
  obtain ⟨he,hc,_,_,hu,_⟩ := hv
  have en : 0 ≤ energy x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb (i) : |x i| ≤ 1 := by
    have hi : x i ^ 2 ≤ energy x := Finset.single_le_sum (f := fun j ↦ x j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z,sq_nonneg w]
  have hz : |z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
  have hw : |w| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
  have ht : |t| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hy : |y| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t-1/2)]
  have htag (s i) : |u s i| ≤ 1 := by
    rcases mul_eq_zero.mp (hu.2 s i) with h|h
    · simp [h]
    · rwa [← sub_eq_zero.mp h]
  have bound_mul {a b : ℝ} (ha : a ≤ 1) (h0 : 0 ≤ b) (hb : b ≤ 1) : a*b ≤ 1 :=
    (mul_le_of_le_one_left h0 ha).trans hb
  have hr (a j) : |row L x u a j| ≤ 1 := by
    by_cases hn : t = 0
    · subst t; simp [hu.zero,row]
    obtain ⟨l,rfl⟩ := hu.exists_tag hn
    rw [row_tag,abs_mul]; exact bound_mul ht (abs_nonneg _) (hb _)
  have ha (a) : |readout L x u a| ≤ 1 := by
    by_cases hn : t = 0
    · subst t; simp [hu.zero,readout]
    obtain ⟨l,rfl⟩ := hu.exists_tag hn
    rw [read_tag,abs_mul,abs_pow,sq]
    exact bound_mul (bound_mul ht (abs_nonneg _) ht) (abs_nonneg _) (hb _)
  have hs (a) : |readout L x u a ^ 2| ≤ 1 := by
    rw [abs_pow,sq]; exact bound_mul (ha a) (abs_nonneg _) (ha a)
  intro i
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|a|s|a|a|b|i <;> simp only [pack,Function.comp_apply,Equiv.symm_apply_apply,
    Sum.elim_inl,Sum.elim_inr]
  · exact hb i
  · fin_cases a
    · exact hz
    · exact hw
    · exact ht
    · exact hy
  · exact htag _ _
  · exact hr _ _
  · exact ha _
  · fin_cases b
    · exact hs 0
    · exact hs 1
  · simp

lemma table_exists (hk : 0 < k) (hr : k ≤ r*r) : ∃ L : Table k r, Full L := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Fin r × Fin r) by simpa using hr)
  exact ⟨fun a b ↦ Function.invFun i (a,b), fun j ↦
    ⟨(i j).1,(i j).2,Function.leftInverse_invFun i.injective j⟩⟩

def Hard3 (n : ℕ) (S : Type) [TopologicalSpace S] :=
  ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
    (K.space ≃ₜ S) → 2^(3^n) ≤ K.vertices.ncard

/-- A single compact example given both by quadratics and by a quartic.
Padding by zero coordinates allows any larger ambient dimension. -/
theorem algebraic_inputs (n r p m : ℕ) (hr : 3*n+3 ≤ r*r)
    (hm : m = 3*n+13+12*r+p) :
    ∃ (F : Fin (12*r+19+p) → Poly m) (g : Poly m),
      (∀ i, (F i).totalDegree ≤ 2) ∧ g.totalDegree = 4 ∧
      locus g = zeroSet F ∧ locus g ⊆ cube m ∧ IsCompact (locus g) ∧ Hard3 n (locus g) := by
  let k := 3*n+3
  have hk : 0 < k := by unfold k; omega
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨L,hL⟩ := table_exists hk hr
  let E : Coords k r p ≃ Fin m := Fintype.equivOfCardEq (by
    simp [Coords,Slot,k]; omega)
  let D : Eqns r p ≃ Fin (12*r+19+p) := Fintype.equivOfCardEq (by
    simp [Eqns,Slot]; omega)
  let F := equations E L ∘ D.symm
  have hd (i) : (F i).totalDegree ≤ 2 := degree E L _
  let j := D (inr (inr (inl ())))
  have hj : (F j).totalDegree = 2 := by
    simp only [F,j,Function.comp_apply,Equiv.symm_apply_apply,equations,Sum.elim_inr,Sum.elim_inl]
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _)]
    simp
  obtain ⟨g,hg,he⟩ := quartic_of_system F hd j hj
  refine ⟨F,g,hd,hg,he,?_⟩
  have eq : locus g = zeroSet (equations E L) := by
    rw [he]; ext v
    exact ⟨fun h i ↦ by simpa only [F,Function.comp_apply,Equiv.symm_apply_apply] using h (D i),
      fun h i ↦ h (D.symm i)⟩
  have hb : locus g ⊆ cube m := by
    rw [eq]
    intro v hv
    obtain ⟨hu,hp⟩ := (system_iff E L v).mp hv
    exact hp ▸ pack_box E L _ hu
  refine ⟨hb,compact_of_box (isClosed_eq g.continuous_eval continuous_const) hb,?_⟩
  rw [eq]
  exact fun _ K hf e ↦ hard false hL n (by unfold k; omega) K hf (e.trans (equiv E L))

/-- The smallest integer r with r² ≥ 3n+3 is 1 + ⌊√(3n+2)⌋. -/
def budget (n : ℕ) := 3*n+13+12*(Nat.sqrt (3*n+2)+1)

theorem quartic_inputs (n m : ℕ) (hm : budget n ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧ locus g ⊆ cube m ∧ IsCompact (locus g) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ locus g) → 2^(3^n) ≤ K.vertices.ncard := by
  obtain ⟨_,g,_,hg,_,hb,hc,hh⟩ := algebraic_inputs n (Nat.sqrt (3*n+2)+1) (m-budget n) m
    (Nat.lt_succ_sqrt _) (by unfold budget at *; omega)
  exact ⟨g,hg,hb,hc,hh⟩

theorem quadratic_inputs (n : ℕ) :
    ∃ F : Fin (12*(Nat.sqrt (3*n+2)+1)+19) → Poly (budget n),
      (∀ i, (F i).totalDegree ≤ 2) ∧ zeroSet F ⊆ cube _ ∧
      IsCompact (zeroSet F) ∧ Hard3 n (zeroSet F) := by
  obtain ⟨F,_,hd,_,he,hb,hc,hh⟩ := algebraic_inputs n (Nat.sqrt (3*n+2)+1) 0 (budget n)
    (Nat.lt_succ_sqrt _) rfl
  exact ⟨F,hd,he ▸ hb,he ▸ hc,he ▸ hh⟩

end SemialgebraicTriangulation.Lower.Triple
