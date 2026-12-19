import Triang.LineComplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Explicit descriptions of the interval pieces and the graph of the
triangulation. The graph needs only one extra polynomial for the diagonal. -/
noncomputable section
open Classical MvPolynomial Set
namespace SemialgebraicTriangulation.Intervals
variable {φ : ClosedFormula 1} {n : ℕ}

def test (i : Fin n) (a b : ℝ) : Poly n := (X i - C a) * (C b - X i)

lemma test_nonneg (i : Fin n) {a b : ℝ} (hab : a ≤ b) (v : RSpace n) :
    0 ≤ eval v (test i a b) ↔ v i ∈ Icc a b := by
  simp only [test,map_mul,map_sub,eval_X,eval_C,mul_nonneg_iff,mem_Icc]
  constructor
  · rintro (⟨h,h'⟩|⟨h,h'⟩) <;> constructor <;> linarith
  · exact fun h ↦ Or.inl ⟨sub_nonneg.mpr h.1,sub_nonneg.mpr h.2⟩

lemma test_degree (i : Fin n) (a b : ℝ) : (test i a b).totalDegree ≤ 2 := by
  unfold test
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)
  all_goals exact (totalDegree_sub _ _).trans (by simp)

def piece (φ : ClosedFormula 1) (a : ℝ) : ClosedFormula 1 :=
  ⟨[[.ge (test 0 a (right φ a))]]⟩

lemma piece_mem (hb : Bornology.IsBounded φ.realization) {a} (ha : a ∈ lefts φ) {x} :
    x ∈ (piece φ a).realization ↔ x 0 ∈ Icc a (right φ a) := by
  simp [ClosedFormula.realization,piece,ClosedAtom.Holds,test_nonneg _ (ordered hb ha)]

lemma piece_complexity (a : ℝ) : (piece φ a).complexity ≤ 2 := by
  simp [ClosedFormula.complexity, ClosedFormula.polys, piece, ClosedAtom.poly, test_degree]

lemma piece_convex (hb : Bornology.IsBounded φ.realization) {a} (ha : a ∈ lefts φ) :
    Convex ℝ (piece φ a).realization := by
  have hs : (piece φ a).realization = (fun x : RSpace 1 ↦ x 0) ⁻¹' Icc a (right φ a) :=
    Set.ext fun _ ↦ piece_mem hb ha
  rw [hs]
  exact (convex_Icc _ _).linear_preimage (LinearMap.proj 0)

def diag : Poly 2 := X 1 - X 0

def description (φ : ClosedFormula 1) : Formula 2 :=
  ⟨(lefts φ).toList.flatMap fun a ↦
    [[.eq diag, .eq (test 0 a (right φ a))], [.eq diag, .pos (test 0 a (right φ a))]]⟩

lemma description_mem (hb : Bornology.IsBounded φ.realization) (z : RSpace 2) :
    z ∈ (description φ).realization ↔ z 1 = z 0 ∧ z 0 ∈ locus φ := by
  rw [mem_iff hb]
  simp only [Formula.realization,description,mem_ofPred,List.mem_flatMap, Finset.mem_toList,
    List.mem_cons,List.not_mem_nil, or_false]
  constructor
  · rintro ⟨c,⟨a,ha,rfl|rfl⟩,h⟩
    · have he : eval z diag = 0 := h (.eq diag) (by simp)
      have ht : eval z (test 0 a (right φ a)) = 0 := h (.eq (test 0 a (right φ a))) (by simp)
      exact ⟨by simpa [diag,sub_eq_zero] using he,a,ha,(test_nonneg 0 (ordered hb ha) z).mp ht.ge⟩
    · have he : eval z diag = 0 := h (.eq diag) (by simp)
      have ht : 0 < eval z (test 0 a (right φ a)) := h (.pos (test 0 a (right φ a))) (by simp)
      exact ⟨by simpa [diag,sub_eq_zero] using he,a,ha,(test_nonneg 0 (ordered hb ha) z).mp ht.le⟩
  · rintro ⟨he,a,ha,hx⟩
    have hd : eval z diag = 0 := by simp [diag,he]
    rcases ((test_nonneg 0 (ordered hb ha) z).mpr hx).eq_or_lt with h|h
    · refine ⟨_,⟨a,ha,Or.inl rfl⟩,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro b (rfl|rfl)
      · exact hd
      · exact h.symm
    · refine ⟨_,⟨a,ha,Or.inr rfl⟩,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro b (rfl|rfl)
      · exact hd
      · exact h

lemma description_graph (hb : Bornology.IsBounded φ.realization) :
    (description φ).realization =
      graph (A := (complex φ hb).space) (B := φ.realization)
        (Homeomorph.setCongr (complex_space hb)) := by
  ext z
  rw [description_mem hb]
  constructor
  · rintro ⟨he,hx⟩
    have hx' : vec (z 0) ∈ (complex φ hb).space := by rw [complex_space]; exact hx
    refine ⟨⟨_,hx'⟩,?_⟩
    change z = Fin.append (vec (z 0)) (vec (z 0))
    funext i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact (Fin.append_left (vec (z 0)) (vec (z 0)) 0).symm
    · exact he.trans (Fin.append_right (vec (z 0)) (vec (z 0)) 0).symm
  · rintro ⟨x,rfl⟩
    change Fin.append x.val x.val 1 = Fin.append x.val x.val 0 ∧
      Fin.append x.val x.val 0 ∈ locus φ
    have h0 : Fin.append x.val x.val 0 = x.val 0 := Fin.append_left _ _ 0
    have h1 : Fin.append x.val x.val 1 = x.val 0 := Fin.append_right _ _ 0
    rw [h0,h1,locus,Set.mem_preimage,vec_coord,← complex_space hb]
    exact ⟨rfl,x.property⟩

lemma description_polys (φ : ClosedFormula 1) :
    (description φ).polys ⊆ insert diag
      ((lefts φ).image fun a ↦ test (n := 2) 0 a (right φ a)) := by
  intro p hp
  simp only [Formula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten,description,
    List.mem_flatMap,Finset.mem_toList,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ⟨b,⟨c,⟨a,ha,rfl|rfl⟩,h⟩,rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;> rcases h with rfl|rfl
  all_goals first
    | exact Finset.mem_insert_self _ _
    | exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,ha,rfl⟩)

lemma description_complexity (φ : ClosedFormula 1) :
    (description φ).complexity ≤ (φ.complexity + 1) * 2 := by
  apply Nat.mul_le_mul
  · exact (Finset.card_le_card (description_polys φ)).trans
      ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (lefts_card _)) _))
  · refine max_le (by decide) (Finset.sup_le ?_)
    intro p hp
    rcases Finset.mem_insert.mp (description_polys _ hp) with rfl|h
    · exact (totalDegree_sub _ _).trans (by simp)
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact test_degree _ _ _

end SemialgebraicTriangulation.Intervals
