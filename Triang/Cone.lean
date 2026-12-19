import Triang.Chains

/-! Cones on singular simplices. Continuity of the radial paths is needed only
over the particular simplex being coned. -/
noncomputable section
open Convexity
local notation "I" => unitInterval
namespace SemialgebraicTriangulation.Chains
variable {n : ℕ} {X : Type} [TopologicalSpace X]

def coords (f : Fin n → ℝ) (hp : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) : D n :=
  ⟨Finsupp.equivFunOnFinite.symm f, by simpa, by simpa [Finsupp.sum_fintype]⟩

@[simp] lemma w_coords (f : Fin n → ℝ) (hp hs i) :
    (coords f hp hs).weights i = f i := by simp [coords]

lemma w_δ (i : Fin (n+1)) (x : D n) (j : Fin n) :
    (δ i x).weights (i.succAbove j) = x.weights j :=
  Finsupp.mapDomain_apply_of_injective (f := i.succAbove) Fin.succAbove_right_injective x.weights _

lemma w_δ_self (i : Fin (n+1)) (x : D n) : (δ i x).weights i = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := i.succAbove) x.weights i (by simp)

def joinPt (t : I) (x : D n) : D (n+1) :=
  coords (Fin.cons (1-t.val) (fun i ↦ t.val * x.weights i))
    (by
      intro i; cases i using Fin.cases
      · simpa using sub_nonneg.mpr t.property.2
      · simp only [Fin.cons_succ]; exact mul_nonneg t.property.1 (x.nonneg _))
    (by simp [Fin.sum_univ_succ, ← Finset.mul_sum])

@[simp] lemma join_zero (t : I) (x : D n) :
    (joinPt t x).weights 0 = 1-t.val := by simp [joinPt]

@[simp] lemma join_succ (t : I) (x : D n) (i : Fin n) :
    (joinPt t x).weights i.succ = t.val * x.weights i := by simp [joinPt]

lemma join_base (x : D n) : joinPt 1 x = δ 0 x := by
  ext i
  cases i using Fin.cases with
  | zero => simp [w_δ_self]
  | succ i => simpa using (w_δ 0 x i).symm

lemma join_side (t : I) (i : Fin (n+1)) (x : D n) :
    joinPt t (δ i x) = δ i.succ (joinPt t x) := by
  ext j
  cases j using Fin.cases with
  | zero => simpa using (w_δ i.succ (joinPt t x) 0).symm
  | succ j =>
    by_cases h : j = i
    · subst j; simp [w_δ_self]
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    simpa [w_δ] using (w_δ i.succ (joinPt t x) j.succ).symm

def joinMap (n : ℕ) : C(I × D n, D (n+1)) := by
  refine ⟨fun p ↦ joinPt p.1 p.2, ?_⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp only [Function.comp_apply, join_zero, join_succ] <;> fun_prop

lemma join_surj [NeZero n] : Function.Surjective (joinMap n) := by
  intro x
  let t : I := ⟨1 - x.weights 0, sub_nonneg.mpr (x.weights_apply_le_one _),
    sub_le_self _ (x.nonneg _)⟩
  have ht : ∑ i : Fin n, x.weights i.succ = t.val := by
    have := x.total_of_fintype
    rw [Fin.sum_univ_succ] at this
    change _ = 1 - _
    linarith
  by_cases hz : t.val = 0
  · refine ⟨(t, .single 0), ?_⟩
    change joinPt t _ = _
    ext i
    cases i using Fin.cases with
    | zero => rw [join_zero]; exact sub_sub_cancel _ _
    | succ i =>
      rw [join_succ, hz, zero_mul]
      exact le_antisymm (x.nonneg _)
        ((Finset.single_le_sum (f := fun j : Fin n ↦ x.weights j.succ)
          (fun _ _ ↦ x.nonneg _) (Finset.mem_univ i)).trans_eq (ht.trans hz))
  · let y := coords (fun i : Fin n ↦ x.weights i.succ / t.val)
      (fun i ↦ div_nonneg (x.nonneg _) t.property.1)
      (by simp only [div_eq_mul_inv, ← Finset.sum_mul, ht, mul_inv_cancel₀ hz])
    refine ⟨(t,y), ?_⟩
    change joinPt t y = _
    ext i
    cases i using Fin.cases with
    | zero => rw [join_zero]; exact sub_sub_cancel _ _
    | succ i => simp [y, mul_div_cancel₀ _ hz]

structure Fan (X : Type) where
  apex : X
  path : I → X → X
  start : ∀ x, path 0 x = apex
  stop : ∀ x, path 1 x = x

namespace Fan
variable (F : Fan X) {σ : Simplex X n}

def Good (σ : Simplex X n) : Prop :=
  Continuous (fun p : I × D n ↦ F.path p.1 (σ p.2))

lemma Good.face {F : Fan X} {σ : Simplex X (n+1)} (h : F.Good σ) (i : Fin (n+1)) :
    F.Good (σ.comp (δ i)) :=
  h.comp (continuous_fst.prodMk ((δ i).continuous.comp continuous_snd))

lemma exists_cone (σ : Simplex X n) (h : F.Good σ) :
    ∃ τ : Simplex X (n+1), τ (.single 0) = F.apex ∧
      ∀ t x, τ (joinPt t x) = F.path t (σ x) := by
  cases n with
  | zero => exact ⟨ContinuousMap.const _ F.apex, rfl, fun _ x ↦ isEmptyElim x⟩
  | succ n =>
    let j := joinMap (n+1)
    let g : C(I × D (n+1), X) := ⟨_, h⟩
    have : T2Space (D (n+2)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    have hq := j.continuous.isClosedMap.isQuotientMap j.continuous join_surj
    obtain ⟨r, hr⟩ := hq.surjective.hasRightInverse
    have e : (g ∘ r) ∘ j = g := by
      funext p
      suffices H : ∀ a b, j a = j b → g a = g b from H _ _ (hr (j p))
      rintro ⟨t,x⟩ ⟨u,y⟩ he
      change joinPt t x = joinPt u y at he
      have htu := congrArg (fun z : D (n+2) ↦ z.weights 0) he
      simp only [join_zero, sub_right_inj] at htu
      obtain rfl : t = u := Subtype.ext htu
      change F.path t (σ x) = F.path t (σ y)
      by_cases ht : t.val = 0
      · rw [show t = 0 from Subtype.ext ht, F.start, F.start]
      · have hxy : x = y := by
          ext i
          apply mul_left_cancel₀ ht
          simpa using congrArg (fun z : D (n+2) ↦ z.weights i.succ) he
        rw [hxy]
    let τ : Simplex X (n+2) := ⟨_, hq.continuous_iff.mpr (e.symm ▸ g.continuous)⟩
    have hem (t x) : τ (joinPt t x) = F.path t (σ x) := congrFun e (t,x)
    refine ⟨τ, ?_, hem⟩
    have hzero : joinPt 0 (StdSimplex.single (0 : Fin (n+1))) = .single 0 := by
      ext i; cases i using Fin.cases <;> simp [Finsupp.single_apply]
    rw [← hzero, hem, F.start]

open Classical in
def cone (σ : Simplex X n) : Simplex X (n+1) :=
  if h : F.Good σ then (F.exists_cone σ h).choose else ContinuousMap.const _ F.apex

@[simp] lemma cone_head (σ : Simplex X n) : F.cone σ (.single 0) = F.apex := by
  unfold cone; split
  · exact (F.exists_cone σ ‹_›).choose_spec.1
  · rfl

lemma cone_join (h : F.Good σ) (t x) : F.cone σ (joinPt t x) = F.path t (σ x) := by
  rw [cone, dite_eq_left h]
  exact (F.exists_cone σ h).choose_spec.2 _ _

lemma cone_range {p : X → Prop} (h : F.Good σ) (ha : p F.apex)
    (hp : ∀ t x, p (F.path t (σ x))) : ∀ y, p (F.cone σ y) := by
  intro y
  cases n with
  | zero => rw [Subsingleton.elim y (.single 0), cone_head]; exact ha
  | succ n =>
    obtain ⟨⟨t,x⟩, rfl⟩ := join_surj y
    rw [show joinMap _ (t,x) = joinPt t x from rfl, cone_join F h]; exact hp t x

lemma cone_base (h : F.Good σ) : (F.cone σ).comp (δ 0) = σ := by
  ext x
  rw [ContinuousMap.comp_apply, ← join_base, F.cone_join h, F.stop]

lemma cone_face {σ : Simplex X (n+1)} (h : F.Good σ) (i : Fin (n+1)) :
    (F.cone σ).comp (δ i.succ) = F.cone (σ.comp (δ i)) := by
  ext x
  cases n with
  | zero =>
    rw [Subsingleton.elim x (.single 0), ContinuousMap.comp_apply, cone_head]
    change F.cone σ (StdSimplex.map _ (.single 0)) = _
    rw [StdSimplex.map_single, Fin.succ_succAbove_zero, cone_head]
  | succ n =>
    obtain ⟨⟨t,y⟩,rfl⟩ := join_surj x
    rw [show joinMap _ (t,y) = joinPt t y from rfl, ContinuousMap.comp_apply, ← join_side,
      F.cone_join h, F.cone_join (h.face i)]; rfl

def lift : Ch X n →ₗ[ℤ] Ch X (n+1) := extend fun σ ↦ pt (F.cone σ)

@[simp] lemma lift_pt (σ : Simplex X n) : F.lift (pt σ) = pt (F.cone σ) := ext_pt _ _

lemma d_lift {z : Ch X (n+1)} (h : On F.Good z) : d (F.lift z) = z - F.lift (d z) := by
  have e (σ : Simplex X (n+1)) (hs : F.Good σ) :
      d (F.lift (pt σ)) = pt σ - F.lift (d (pt σ)) := by
    rw [lift_pt, d_pt, Fin.sum_univ_succ, d_pt]
    simp only [F.cone_base hs, F.cone_face hs, Fin.val_zero, Fin.val_succ, pow_zero,
      one_smul, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, map_sum, map_smul,
      lift_pt, sub_eq_add_neg]
  rw [expand z, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a ha ↦ by simp only [map_smul, e a (h a ha), smul_sub]

lemma d_lift_zero (z : Ch X 0) : d (F.lift z) = z := by
  have e (σ : Simplex X 0) : d (F.lift (pt σ)) = pt σ := by
    have hs : F.Good σ := continuous_of_discreteTopology
    simp [d_pt, F.cone_base hs]
  rw [expand z]; simp only [map_sum, map_smul, e]
end Fan
end SemialgebraicTriangulation.Chains
