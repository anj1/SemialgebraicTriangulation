import Triang.CriticalPoints

/-! A quantitative bound for disjoint positive regions separated by
polynomial zero sets, using local maxima of a common perturbed polynomial. -/
noncomputable section
open Classical MvPolynomial Filter Topology Set
namespace SemialgebraicTriangulation.CriticalPoints
variable {k : ℕ} {A ι : Type} [Fintype A] [Fintype ι]

lemma small_positive {F : A → ℝ → Prop} (h : ∀ a, ∀ᶠ t in 𝓝 (0:ℝ), F a t) :
    ∃ t > (0:ℝ), ∀ a, F a t := by
  have he := (eventually_all.mpr h).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,ht,hp⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨t,hp,ht⟩

/-- Each compact set contains a positive point of p and is a neighborhood
of each of its positive points. Distinct sets may meet on the zero set. -/
lemma regions (p : Poly k) {b : ℕ} (hd : p.totalDegree ≤ 2*b)
    (S : A → Set (RSpace k)) (hc : ∀ a, IsCompact (S a))
    (hx : ∀ a, ∃ x ∈ S a, 0 < eval x p)
    (ho : ∀ a, ∀ x ∈ S a, 0 < eval x p → S a ∈ 𝓝 x)
    (hi : ∀ a b x, x ∈ S a → x ∈ S b → 0 < eval x p → a = b) :
    Fintype.card A ≤ (2*b+1)^k := by
  choose x hs hp using hx
  let D := 2*b+1
  have ht (a : A) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < eval (x a) (objective p t D) := by
    have h : Continuous (fun t : ℝ ↦ eval (x a) (objective p t D)) := by
      simp only [objective,map_sub,map_mul,eval_C]
      fun_prop
    exact continuousAt_const.eventually_lt h.continuousAt (by simpa [objective] using hp a)
  obtain ⟨t,ht0,htx⟩ := small_positive ht
  let q := objective p t D
  choose y hy hm using fun a ↦ (hc a).exists_isMaxOn ⟨_,hs a⟩ q.continuous_eval.continuousOn
  have hpos (a : A) : 0 < eval (y a) p := by
    have hq : 0 < eval (y a) q := (htx a).trans_le (hm a (hs a))
    have hn : 0 ≤ eval (y a) (powers k (D+1)) := by
      rw [eval_powers]
      apply Finset.sum_nonneg
      intro i _
      change 0 ≤ y a i ^ (2*b+1+1)
      rw [show 2*b+1+1 = 2*(b+1) by omega,pow_mul]
      positivity
    simp only [q,objective,map_sub,map_mul,eval_C] at hq
    exact (mul_nonneg ht0.le hn).trans_lt (sub_pos.mp hq)
  have hinj : Function.Injective y := by
    intro a b he
    exact hi a b (y a) (hy a) (he.symm ▸ hy b) (hpos a)
  exact count hinj (Nat.lt_succ_of_le hd) ht0
    (fun a ↦ (hm a).isLocalMax (ho a _ (hy a) (hpos a)))

def disk (k : ℕ) (r : ℝ) := {x : RSpace k | eval x (powers k 2) ≤ r}

lemma compact_disk (k : ℕ) (r : ℝ) : IsCompact (disk k r) := by
  refine (isCompact_Icc (a := fun _ ↦ -r-1) (b := fun _ ↦ r+1)).of_isClosed_subset
    (isClosed_le (powers k 2).continuous_eval continuous_const) ?_
  intro x hx
  have hb (i : Fin k) : x i ^ 2 ≤ r := by
    change eval x (powers k 2) ≤ r at hx
    rw [eval_powers] at hx
    exact (Finset.single_le_sum (f := fun j ↦ x j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hx
  exact ⟨fun i ↦ by dsimp; nlinarith [hb i],fun i ↦ by dsimp; nlinarith [hb i]⟩

lemma radius (x : A → RSpace k) :
    ∃ r : ℝ, ∀ a, eval (x a) (powers k 2) < r := by
  obtain ⟨r,hr⟩ := (Set.finite_range fun a ↦ eval (x a) (powers k 2)).bddAbove
  exact ⟨r+1,fun a ↦ lt_add_of_le_of_pos (hr (mem_range_self a)) zero_lt_one⟩

def barrier (p : ι → Poly k) (r : ℝ) :=
  (C r - powers k 2) * (∏ i, p i)^2

lemma barrier_degree (p : ι → Poly k) (r : ℝ) {d : ℕ} (hd : ∀ i, (p i).totalDegree ≤ d) :
    (barrier p r).totalDegree ≤ 2 * (Fintype.card ι * d + 1) := by
  have hb : (powers k 2).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun _ _ ↦ by simp
  have hp : (∏ i, p i).totalDegree ≤ Fintype.card ι * d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (p i).totalDegree) d (fun i _ ↦ hd i)
  unfold barrier
  apply (totalDegree_mul _ _).trans
  rw [Nat.mul_add,mul_one,add_comm (2 * _)]
  exact Nat.add_le_add ((totalDegree_sub _ _).trans (max_le (by simp) hb))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp))

lemma barrier_pos {p : ι → Poly k} {r : ℝ} {x : RSpace k} :
    0 < eval x (barrier p r) ↔ eval x (powers k 2) < r ∧ ∀ i, eval x (p i) ≠ 0 := by
  simp only [barrier,map_mul,map_sub,eval_C,map_pow,map_prod]
  rw [mul_pos_iff,sub_pos,sq_pos_iff,Finset.prod_ne_zero_iff]
  simp [not_lt_of_ge (sq_nonneg _)]

end SemialgebraicTriangulation.CriticalPoints
