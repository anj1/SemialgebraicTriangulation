import Triang.Subdivision

/-! Ordered nondegenerate simplices. A cone at the first vertex of an
ordered simplex is set to zero, so repetitions never enter the count. -/
noncomputable section
open Classical
namespace SemialgebraicTriangulation.Chains
variable {X : Type} [TopologicalSpace X] {m n : ℕ}

local infix:50 " ≺ " => WellOrderingRel

structure Fans (X : Type) where
  atVertex : X → Fan X
  apex : ∀ v, (atVertex v).apex = v

namespace Fans
variable (F : Fans X)
local notation "C₀" => F.atVertex

inductive Flag : ∀ {n : ℕ}, Simplex X n → Finset X → Prop
  | empty (σ : Simplex X 0) : Flag σ ∅
  | cons {n : ℕ} {σ : Simplex X n} {s : Finset X} (v : X)
      (h : Flag σ s) (hg : (C₀ v).Good σ) (hv : ∀ x ∈ s, x ≺ v) :
      Flag ((C₀ v).cone σ) (insert v s)

def normCone (v : X) : ∀ n, Ch X n →ₗ[ℤ] Ch X (n+1)
  | 0 => (C₀ v).lift
  | _+1 => extend fun σ ↦ if σ (.single 0) = v then 0 else pt ((C₀ v).cone σ)

lemma normCone_pt {v : X} (σ : Simplex X (n+1)) :
    F.normCone v _ (pt σ) =
      if σ (.single 0) = v then 0 else pt ((C₀ v).cone σ) := by
  rw [normCone, ext_pt]

lemma normCone_head (v : X) (σ : Simplex X n) :
    F.normCone v _ (pt ((C₀ v).cone σ)) = 0 := by
  simp only [normCone_pt, Fan.cone_head, F.apex, ↓reduceIte]

variable {F} {s : Finset X} {σ : Simplex X n}

lemma Flag.card (h : F.Flag σ s) : s.card = n := by
  induction h with
  | empty => rfl
  | cons v h hg hv ih =>
    rw [Finset.card_insert_of_notMem (fun hv' ↦ irrefl_of _ v (hv v hv')), ih]

lemma Flag.head {σ : Simplex X (n+1)} (h : F.Flag σ s) : σ (.single 0) ∈ s := by
  cases h with
  | cons => simp [F.apex]

lemma Flag.unique (h : F.Flag σ s) {τ : Simplex X n} (h' : F.Flag τ s) : σ = τ := by
  induction h with
  | empty => ext x; exact isEmptyElim x
  | @cons n σ s v h hg hv ih =>
    generalize he : insert v s = u at h'
    cases h' with
    | @cons _ τ t w ht hg' hw =>
      have ev : v = w := by
        have h1 : v ∈ insert w t := he ▸ Finset.mem_insert_self v s
        have h2 : w ∈ insert v s := he.symm ▸ Finset.mem_insert_self w t
        rcases Finset.mem_insert.mp h1 with h1|h1
        · exact h1
        rcases Finset.mem_insert.mp h2 with h2|h2
        · exact h2.symm
        exact (asymm_of _ (hv w h2) (hw v h1)).elim
      subst w
      have es : s = t := by
        have hs : v ∉ s := fun hh ↦ irrefl_of _ _ (hv _ hh)
        have ht' : v ∉ t := fun hh ↦ irrefl_of _ _ (hw _ hh)
        simpa [hs, ht'] using congrArg (fun u : Finset X ↦ u.erase v) he
      subst t
      rw [ih ht]

lemma Flag.face {σ : Simplex X (n+1)} (h : F.Flag σ s) (i : Fin (n+1)) :
    ∃ t ⊆ s, F.Flag (σ.comp (δ i)) t := by
  induction n generalizing s with
  | zero =>
    cases h with
    | cons v h hg hv =>
      rw [show i = 0 by omega, Fan.cone_base _ hg]
      exact ⟨_,Finset.subset_insert _ _,h⟩
  | succ n ih =>
    cases h with
    | @cons _ τ t v h hg hv =>
      cases i using Fin.cases with
      | zero =>
        rw [Fan.cone_base _ hg]
        exact ⟨_,Finset.subset_insert _ _,h⟩
      | succ i =>
        obtain ⟨u,hu,he⟩ := ih h i
        rw [Fan.cone_face _ hg]
        exact ⟨_, Finset.insert_subset_insert v hu, .cons v he (hg.face i) fun x hx ↦ hv x (hu hx)⟩

lemma Flag.normCone_eq (h : F.Flag σ s) {v : X} (hv : v ∉ s) :
    F.normCone v _ (pt σ) = (F.atVertex v).lift (pt σ) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [normCone_pt, ite_eq_right (show σ (.single 0) ≠ v from fun he ↦ hv (he ▸ h.head)), Fan.lift_pt]

lemma Flag.normCone_zero (h : F.Flag σ s) {v : X} (hv : ∀ x ∈ s, ¬ v ≺ x)
    (hmem : v ∈ s) : F.normCone v _ (pt σ) = 0 := by
  cases h with
  | empty => simp at hmem
  | cons w h hg hw =>
    obtain rfl : v = w := (Finset.mem_insert.mp hmem).resolve_right
      (fun hvt ↦ hv w (Finset.mem_insert_self ..) (hw v hvt))
    exact F.normCone_head _ _

lemma Flag.d_normCone {σ : Simplex X (n+1)} (h : F.Flag σ s)
    {v : X} (hv : ∀ x ∈ s, ¬ v ≺ x) (hg : (F.atVertex v).Good σ) :
    d (F.normCone v _ (pt σ)) = pt σ - F.normCone v _ (d (pt σ)) := by
  by_cases hmem : v ∈ s
  · cases h with
    | @cons _ τ t w h hg' hw =>
      obtain rfl : v = w := (Finset.mem_insert.mp hmem).resolve_right
        (fun hvt ↦ hv w (Finset.mem_insert_self ..) (hw v hvt))
      have hvt : v ∉ t := fun hv' ↦ irrefl_of _ v (hw _ hv')
      rw [F.normCone_head, map_zero]
      have he : F.normCone v _ (d (pt ((F.atVertex v).cone τ))) =
          pt ((F.atVertex v).cone τ) := by
        rw [← Fan.lift_pt]
        cases n with
        | zero => rw [Fan.d_lift_zero, h.normCone_eq hvt]
        | succ n =>
          rw [Fan.d_lift _ (On.atom hg'), map_sub, h.normCone_eq hvt]
          have hz : F.normCone v _ ((F.atVertex v).lift (d (pt τ))) = 0 := by
            rw [expand (d (pt τ))]
            simp only [map_sum, map_smul, Fan.lift_pt, normCone_head, smul_zero,
              Finset.sum_const_zero]
          rw [hz, sub_zero]
      rw [he, sub_self]
  · rw [h.normCone_eq hmem, Fan.d_lift _ (On.atom hg)]
    have he (i) : F.normCone v _ (pt (σ.comp (δ i))) =
        (F.atVertex v).lift (pt (σ.comp (δ i))) := by
      obtain ⟨t,ht,he⟩ := h.face i
      exact he.normCone_eq (fun hv' ↦ hmem (ht hv'))
    simp only [d_pt, map_sum, map_smul, he]

lemma normCone_fill (F : Fans X) (v : X) {z : Ch X n} (hz : Cycle z)
    (h : On (fun σ ↦ (F.atVertex v).Good σ ∧ ∃ s, F.Flag σ s ∧ ∀ x ∈ s, ¬ v ≺ x) z) :
    d (F.normCone v _ z) = z := by
  cases n with
  | zero => exact Fan.d_lift_zero _ _
  | succ n =>
    change d z = 0 at hz
    suffices d (F.normCone v _ z) = z - F.normCone v _ (d z) by simpa [hz] using this
    rw [expand z, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ hσ
    obtain ⟨hg, _, hflag, hv⟩ := h _ hσ
    simp only [map_smul, hflag.d_normCone hv hg, smul_sub]

end Fans
end SemialgebraicTriangulation.Chains
