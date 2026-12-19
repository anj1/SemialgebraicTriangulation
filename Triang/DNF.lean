import Triang.Statements

/-! Closure of disjunctive normal forms over a fixed collection of atoms.
The same construction works for ordinary and closed formulas. -/
namespace SemialgebraicTriangulation
variable {α X : Type}

def DNF (H : α → X → Prop) (P : α → Prop) (f : X → Prop) : Prop :=
  ∃ l : List (List α), (∀ c ∈ l, ∀ a ∈ c, P a) ∧
    ∀ x, (∃ c ∈ l, ∀ a ∈ c, H a x) ↔ f x

namespace DNF
variable {H : α → X → Prop} {P : α → Prop} {f g : X → Prop}

lemma congr (hf : DNF H P f) (he : ∀ x, f x ↔ g x) : DNF H P g :=
  funext (fun x ↦ propext (he x)) ▸ hf

lemma atom {a : α} (ha : P a) : DNF H P (H a) :=
  ⟨[[a]],by simp [ha],by simp⟩

lemma and (hf : DNF H P f) (hg : DNF H P g) : DNF H P (fun x ↦ f x ∧ g x) := by
  obtain ⟨l,hl,hf⟩ := hf
  obtain ⟨m,hm,hg⟩ := hg
  refine ⟨l.flatMap (fun c ↦ m.map (c ++ ·)),?_,fun x ↦ ?_⟩
  · intro c hc a ha
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact (List.mem_append.mp ha).elim (hl u hu a) (hm v hv a)
  · simp only [← hf,← hg]
    simp only [List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,h⟩
      exact ⟨⟨u,hu,fun _ ha ↦ h _ (List.mem_append_left _ ha)⟩,
        ⟨v,hv,fun _ ha ↦ h _ (List.mem_append_right _ ha)⟩⟩
    · rintro ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩
      exact ⟨_,⟨u,hu,v,hv,rfl⟩,fun a ha ↦ (List.mem_append.mp ha).elim (hu' a) (hv' a)⟩

lemma or (hf : DNF H P f) (hg : DNF H P g) : DNF H P (fun x ↦ f x ∨ g x) := by
  obtain ⟨l,hl,hf⟩ := hf
  obtain ⟨m,hm,hg⟩ := hg
  refine ⟨l ++ m,fun c hc ↦ (List.mem_append.mp hc).elim (hl c) (hm c),fun x ↦ ?_⟩
  simp only [← hf,← hg]
  simp only [List.mem_append, or_and_right,exists_or]

variable {β : Type} {F : β → X → Prop}

lemma all {l : List β} (h : ∀ b ∈ l, DNF H P (F b)) :
    DNF H P (fun x ↦ ∀ b ∈ l, F b x) := by
  induction l with
  | nil => exact ⟨[[]],by simp,by simp⟩
  | cons a l ih =>
    exact ((h a (by simp)).and (ih fun b hb ↦ h b (by simp [hb]))).congr (by simp)

lemma any {l : List β} (h : ∀ b ∈ l, DNF H P (F b)) :
    DNF H P (fun x ↦ ∃ b ∈ l, F b x) := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a l ih =>
    exact ((h a (by simp)).or (ih fun b hb ↦ h b (by simp [hb]))).congr (by simp)

lemma all_finset {s : Finset β} (h : ∀ b ∈ s, DNF H P (F b)) :
    DNF H P (fun x ↦ ∀ b ∈ s, F b x) := by
  simpa only [Finset.mem_toList] using
    all (l := s.toList) (F := F) (H := H) (P := P) (by simpa)

end DNF

variable {k : ℕ} {φ : ClosedFormula k}

lemma ClosedFormula.atom_mem {u : ClosedAtom k} {c} (hc : c ∈ φ.clauses) (hu : u ∈ c) :
    u.poly ∈ φ.polys := by
  simp only [ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten]
  exact ⟨u,⟨c,hc,hu⟩,rfl⟩

lemma ClosedFormula.dnf {P : ClosedAtom k → Prop} (h : ∀ a, a.poly ∈ φ.polys → P a) :
    DNF ClosedAtom.Holds P (fun x ↦ x ∈ φ.realization) := by
  exact ⟨φ.clauses,fun _ hc a ha ↦ h a (ClosedFormula.atom_mem hc ha),fun _ ↦ Iff.rfl⟩

end SemialgebraicTriangulation
