import Triang.Regions

/-! Shift every weak sign test by the same small positive constant. This
preserves finitely many witness patterns and moves their witnesses off
the zero sets. A closed neighborhood may further isolate each witness. -/
noncomputable section
open Classical MvPolynomial Filter Topology Set
namespace SemialgebraicTriangulation.PatternRegions
open CriticalPoints
variable {k : ℕ} {ι A : Type} [Fintype ι] [Fintype A]

def shifted (p : ι → Poly k) (t : ℝ) (i : ι) := p i + C t

def zone (p : ι → Poly k) (x : RSpace k) (t : ℝ) : Set (RSpace k) :=
  {y | ∀ i, if 0 ≤ eval x (p i) then 0 ≤ eval y (shifted p t i)
    else eval y (shifted p t i) ≤ 0}

variable {p : ι → Poly k} {x y : RSpace k} {t : ℝ}

omit [Fintype ι] in
lemma zone_closed (p : ι → Poly k) (x : RSpace k) :
    IsClosed {z : ℝ × RSpace k | z.2 ∈ zone p x z.1} := by
  simp only [zone,mem_ofPred_eq,shifted,map_add,eval_C]
  rw [ofPred_forall]
  apply isClosed_iInter
  intro i
  split_ifs
  · exact isClosed_le continuous_const (((p i).continuous_eval.comp continuous_snd).add continuous_fst)
  · exact isClosed_le (((p i).continuous_eval.comp continuous_snd).add continuous_fst) continuous_const

lemma zone_nhds (hy : y ∈ zone p x t) (hn : ∀ i, eval y (shifted p t i) ≠ 0) :
    zone p x t ∈ 𝓝 y := by
  apply eventually_all.mpr
  intro i
  specialize hy i
  have hc := (shifted p t i).continuous_eval.continuousAt (x := y)
  split_ifs at hy ⊢
  · exact (continuousAt_const.eventually_lt hc (hy.lt_of_ne (hn i).symm)).mono fun _ h ↦ h.le
  · exact (hc.eventually_lt continuousAt_const (hy.lt_of_ne (hn i))).mono fun _ h ↦ h.le

omit [Fintype ι] in
lemma zone_pattern (hy : y ∈ zone p x t) (hn : ∀ i, eval y (shifted p t i) ≠ 0) (i : ι) :
    0 ≤ eval x (p i) ↔ 0 ≤ eval y (shifted p t i) := by
  specialize hy i
  split_ifs at hy with h
  · exact iff_of_true h hy
  · exact iff_of_false h (hy.lt_of_ne (hn i)).not_ge

lemma survives (p : ι → Poly k) (x : RSpace k) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → x ∈ zone p x t ∧ ∀ i, eval x (shifted p t i) ≠ 0 := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ¬ 0 ≤ eval x (p i) → eval x (p i) + t < 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases h : 0 ≤ eval x (p i)
    · simp [h]
    · have hc := (continuous_const.add continuous_id : Continuous (fun t : ℝ ↦ eval x (p i)+t))
      exact (hc.continuousAt.eventually_lt continuousAt_const
        (show eval x (p i)+0 < 0 by simpa using lt_of_not_ge h)).mono fun _ hl _ ↦ hl
  filter_upwards [ht] with t ht hp
  simp only [zone,mem_ofPred_eq,shifted,map_add,eval_C]
  constructor <;> intro i <;> by_cases h : 0 ≤ eval x (p i)
  · simpa [h] using (add_pos_of_nonneg_of_pos h hp).le
  · simpa [h] using (ht i h).le
  · exact (add_pos_of_nonneg_of_pos h hp).ne'
  · exact (ht i h).ne

omit [Fintype ι] in
lemma stays_inside {K L : Set (RSpace k)} (hc : IsCompact L)
    (h : ∀ y ∈ L, y ∈ zone p x 0 → y ∈ interior K) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ L, y ∈ zone p x t → y ∈ interior K := by
  apply hc.eventually_forall_of_forall_eventually
  intro y hy
  by_cases hv : y ∈ zone p x 0
  · have hi := (isOpen_interior (s := K)).preimage (continuous_snd (X := ℝ))
    exact eventually_of_mem (hi.mem_nhds (x := (0,y)) (h y hy hv)) fun _ hz _ ↦ hz
  · have he := (zone_closed p x).isOpen_compl.mem_nhds (x := (0,y)) hv
    exact (eventually_of_mem he fun _ hz h' ↦ (hz h').elim)

/-- Count isolated witnesses. The same sign pattern may occur more than
once if the corresponding compact neighborhoods are disjoint. -/
theorem count (p : ι → Poly k) {d : ℕ} (hd : ∀ i, (p i).totalDegree ≤ d)
    (x : A → RSpace k) (K : A → Set (RSpace k))
    (hc : ∀ a, IsClosed (K a)) (hx : ∀ a, x a ∈ K a)
    (ho : ∀ a, ∀ y ∈ K a, y ∈ zone p (x a) 0 → y ∈ interior (K a))
    (hi : ∀ a b y, y ∈ K a → y ∈ K b →
      (∀ i, 0 ≤ eval (x a) (p i) ↔ 0 ≤ eval (x b) (p i)) → a = b) :
    Fintype.card A ≤ (2*(Fintype.card ι * d + 1)+1)^k := by
  obtain ⟨r,hr⟩ := radius x
  obtain ⟨t,ht,h⟩ := small_positive fun a ↦
    (stays_inside ((compact_disk k r).inter_left (hc a)) (fun y hy ↦ ho a y hy.1)).and (survives p (x a))
  have hdeg (i : ι) : (shifted p t i).totalDegree ≤ d :=
    (totalDegree_add _ _).trans (max_le (hd i) (by simp))
  refine regions _ (barrier_degree _ r hdeg) (fun a ↦ (K a ∩ disk k r) ∩ zone p (x a) t)
    (fun a ↦ ((compact_disk k r).inter_left (hc a)).inter_right ?_) ?_ ?_ ?_
  · exact (zone_closed p (x a)).preimage
      (show Continuous (fun y : RSpace k ↦ (t,y)) by fun_prop)
  · intro a
    obtain ⟨hz,hn⟩ := (h a).2 ht
    exact ⟨x a,⟨⟨hx a,(hr a).le⟩,hz⟩,barrier_pos.mpr ⟨hr a,hn⟩⟩
  · rintro a y ⟨hy,hz⟩ hp
    have hdisk : disk k r ∈ 𝓝 y :=
      ((powers k 2).continuous_eval.continuousAt.eventually_lt continuousAt_const
        (barrier_pos.mp hp).1).mono fun _ h ↦ h.le
    exact inter_mem (inter_mem (mem_interior_iff_mem_nhds.mp ((h a).1 y hy hz)) hdisk)
      (zone_nhds hz (barrier_pos.mp hp).2)
  · rintro a b y ⟨ha,za⟩ ⟨hb,zb⟩ hp
    have hn := (barrier_pos.mp hp).2
    exact hi a b y ha.1 hb.1 fun i ↦ (zone_pattern za hn i).trans (zone_pattern zb hn i).symm

/-- Number of realized weak sign patterns of arbitrary real polynomials. -/
theorem pattern_count (p : ι → Poly k) {d : ℕ} (hd : ∀ i, (p i).totalDegree ≤ d)
    (S : Set (RSpace k)) :
    (SignConditions.patterns (fun i x ↦ eval x (p i)) S).card ≤
      (2*(Fintype.card ι * d + 1)+1)^k := by
  let A := SignConditions.patterns (fun i x ↦ eval x (p i)) S
  choose x hx he using fun a : A ↦ SignConditions.mem_patterns.mp a.property
  change A.card ≤ _
  rw [← Fintype.card_coe]
  refine count p hd x (fun _ ↦ univ) (fun _ ↦ isClosed_univ) (fun _ ↦ mem_univ _)
    (by simp) ?_
  intro a b _ _ _ h
  apply Subtype.ext
  rw [← he a,← he b]
  exact Finset.ext fun i ↦ by rw [SignConditions.mem_pattern,SignConditions.mem_pattern]; exact h i

end SemialgebraicTriangulation.PatternRegions
