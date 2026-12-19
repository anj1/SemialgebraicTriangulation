import Triang.DNF
import Mathlib.Algebra.MvPolynomial.CommRing

/-! When the inverse triangulation map is polynomial, its graph uses at
most two polynomials per input polynomial and one per output coordinate. -/
noncomputable section
open Classical MvPolynomial
namespace SemialgebraicTriangulation

variable {k : ℕ} {φ : ClosedFormula k}

lemma DNF.toFormula {B : Finset (Poly k)} {S : Set (RSpace k)}
    (h : DNF Atom.Holds (fun a ↦ a.poly ∈ B) (fun x ↦ x ∈ S)) :
    ∃ ψ : Formula k, ψ.realization = S ∧ ψ.polys ⊆ B := by
  obtain ⟨l,hl,he⟩ := h
  refine ⟨⟨l⟩,Set.ext he,?_⟩
  intro p hp
  simp only [Formula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hp
  obtain ⟨a,⟨c,hc,ha⟩,rfl⟩ := hp
  exact hl c hc a ha

namespace Diagonal

variable {m : ℕ} (F : Fin m → Poly k)

def diff (i : Fin m) : Poly (m+k) :=
  X (Fin.castAdd k i) - rename (Fin.natAdd m) (F i)

def inputs (m : ℕ) (φ : ClosedFormula k) : Finset (Poly (m+k)) :=
  φ.polys.image (rename (Fin.natAdd m))

def polys (F : Fin m → Poly k) (φ : ClosedFormula k) :=
  inputs m φ ∪ (inputs m φ).image Neg.neg ∪ Finset.univ.image (diff F)

abbrev Over (F : Fin m → Poly k) (φ : ClosedFormula k) := DNF Atom.Holds (fun a ↦ a.poly ∈ polys F φ)

lemma nonneg {p : Poly (m+k)} (hp : p ∈ polys F φ) :
    Over F φ (fun z ↦ 0 ≤ eval z p) := by
  have he : Over F φ (Atom.Holds (.eq p)) := DNF.atom hp
  have hpos : Over F φ (Atom.Holds (.pos p)) := DNF.atom hp
  exact (he.or hpos).congr fun z ↦ by simp [Atom.Holds,le_iff_eq_or_lt,eq_comm]

lemma input : Over F φ (fun z ↦ z ∘ Fin.natAdd m ∈ φ.realization) := by
  refine DNF.any (l := φ.clauses)
    (F := fun c z ↦ ∀ a ∈ c, a.Holds (z ∘ Fin.natAdd m)) fun c hc ↦ ?_
  refine DNF.all (l := c) (F := fun a z ↦ a.Holds (z ∘ Fin.natAdd m)) fun a ha ↦ ?_
  have hp := ClosedFormula.atom_mem hc ha
  have hi : rename (Fin.natAdd m) a.poly ∈ inputs m φ := Finset.mem_image_of_mem _ hp
  cases a with
  | ge p =>
    have hg : rename (Fin.natAdd m) p ∈ polys F φ :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    exact (nonneg F hg).congr fun _ ↦ by simp [ClosedAtom.Holds,eval_rename]
  | le p =>
    have hl : -rename (Fin.natAdd m) p ∈ polys F φ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    exact (nonneg F hl).congr fun _ ↦ by simp [ClosedAtom.Holds,eval_rename]

lemma equations : Over F φ
    (fun z ↦ ∀ i, z (Fin.castAdd k i) = eval (z ∘ Fin.natAdd m) (F i)) := by
  have hd (i : Fin m) (_ : i ∈ Finset.univ) : Over F φ
      (fun z ↦ z (Fin.castAdd k i) = eval (z ∘ Fin.natAdd m) (F i)) := by
    have h : Over F φ (Atom.Holds (.eq (diff F i))) :=
      DNF.atom (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact h.congr fun _ ↦ by simp [Atom.Holds,diff,sub_eq_zero,eval_rename]
  simpa only [Finset.mem_univ,forall_true_left] using DNF.all_finset hd

lemma graph_dnf {A : Set (RSpace m)} (e : A ≃ₜ φ.realization)
    (he : ∀ x : A, ∀ i, eval (e x).val (F i) = x.val i) :
    Over F φ (fun z ↦ z ∈ graph (A := A) (B := φ.realization) e) := by
  apply ((input F (φ := φ)).and (equations F)).congr
  intro z
  constructor
  · rintro ⟨hy,hd⟩
    let y : φ.realization := ⟨z ∘ Fin.natAdd m,hy⟩
    obtain ⟨x,hx⟩ := e.surjective y
    refine ⟨x,?_⟩
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left,← he,hx]
      exact hd j
    · rw [Fin.append_right,hx]
      rfl
  · rintro ⟨x,rfl⟩
    have hr : Fin.append x.val (e x).val ∘ Fin.natAdd m = (e x).val :=
      funext (Fin.append_right _ _)
    simp [hr,he]

lemma count (φ : ClosedFormula k) : (polys F φ).card ≤ 2*φ.polys.card+m := by
  have hi : (inputs m φ).card ≤ φ.polys.card := Finset.card_image_le
  unfold polys
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hi (Finset.card_image_le.trans hi))
  · exact Finset.card_image_le.trans (by simp)

lemma degree {d : ℕ} (hd : 1 ≤ d) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ d)
    (hF : ∀ i, (F i).totalDegree ≤ d) {p} (hp : p ∈ polys F φ) : p.totalDegree ≤ d := by
  have hi {q} (hq : q ∈ inputs m φ) : q.totalDegree ≤ d := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_rename_le _ _).trans (h u hu)
  rcases Finset.mem_union.mp hp with hp|hp
  · rcases Finset.mem_union.mp hp with hp|hp
    · exact hi hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    rw [totalDegree_neg]
    exact hi hu
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (totalDegree_sub _ _).trans (max_le (by simpa) ((totalDegree_rename_le _ _).trans (hF i)))

end Diagonal

theorem polynomial_inverse_graph {m : ℕ} {A : Set (RSpace m)} (e : A ≃ₜ φ.realization)
    (F : Fin m → Poly k) (he : ∀ x : A, ∀ i, eval (e x).val (F i) = x.val i)
    {d : ℕ} (hd : 1 ≤ d) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ d)
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    ∃ ψ : Formula (m+k), ψ.realization = graph (A := A) (B := φ.realization) e ∧
      ψ.complexity ≤ (2*φ.polys.card+m)*d := by
  obtain ⟨ψ,hψ,hp⟩ := (Diagonal.graph_dnf F e he).toFormula
  refine ⟨ψ,hψ,Nat.mul_le_mul ((Finset.card_le_card hp).trans (Diagonal.count F φ)) ?_⟩
  exact max_le hd (Finset.sup_le_iff.mpr fun _ hu ↦ Diagonal.degree F hd h hF (hp hu))

/-- An identity graph description for any closed input formula, including
nonlinear inputs. The degree bound need only be at least one. -/
theorem identity_graph {A : Set (RSpace k)} (e : A = φ.realization)
    {d : ℕ} (hd : 1 ≤ d) (h : ∀ p ∈ φ.polys, p.totalDegree ≤ d) :
    ∃ ψ : Formula (k+k), ψ.realization =
      graph (A := A) (B := φ.realization) (Homeomorph.setCongr e) ∧
      ψ.complexity ≤ (2*φ.polys.card+k)*d := by
  exact polynomial_inverse_graph (Homeomorph.setCongr e) X (fun _ _ ↦ eval_X _)
    hd h (fun i ↦ by simpa)

end SemialgebraicTriangulation
