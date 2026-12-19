import Triang.PowerSystem
import Triang.Intervals
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Bound the number of local maxima after subtracting a sum of sufficiently
high pure powers. The restriction to each coordinate line has a continuous
difference quotient at the origin given by the formal partial derivative. -/
noncomputable section
open Classical MvPolynomial Filter Topology
namespace SemialgebraicTriangulation.CriticalPoints
open PowerSystem
variable {k : ℕ}

lemma degree_deriv (i : Fin k) (p : Poly k) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  conv => lhs; rhs; rhs; rw [as_sum p]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [pderiv_monomial]
  exact (monomial_degree _ _).trans
    ((Finsupp.degree_mono tsub_le_self).trans (degree_mono hm))

def shift (i : Fin k) (x : RSpace k) (t : ℝ) : RSpace k :=
  fun j ↦ x j + t * (Pi.single i 1 : RSpace k) j

lemma difference (i : Fin k) (x : RSpace k) (p : Poly k) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = eval x (pderiv i p) ∧
      ∀ t, eval (shift i x t) p = eval x p + t * g t := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ ↦ 0,continuous_const,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨g,hg,hg0,he⟩ := hp
    obtain ⟨f,hf,hf0,he'⟩ := hq
    exact ⟨fun t ↦ g t + f t,hg.add hf,by simp [hg0,hf0],fun t ↦ by
      rw [map_add,map_add,he,he']; ring⟩
  | mul_X p j hp =>
    obtain ⟨g,hg,hg0,he⟩ := hp
    refine ⟨fun t ↦ g t * shift i x t j + eval x p * (Pi.single i 1 : RSpace k) j,
      by unfold shift; fun_prop,?_,fun t ↦ ?_⟩
    · simp only [pderiv_mul,map_add,map_mul,eval_X,hg0,shift,zero_mul,add_zero]
      by_cases h : j = i
      · simp [h]
      · simp [Pi.single_eq_of_ne h,pderiv_X_of_ne h]
    · rw [map_mul,map_mul,he,eval_X,eval_X]
      unfold shift; ring

lemma maximum {p : Poly k} {x : RSpace k} (h : IsLocalMax (fun y ↦ eval y p) x)
    (i : Fin k) : eval x (pderiv i p) = 0 := by
  obtain ⟨g,hg,hg0,he⟩ := difference i x p
  have hc : Continuous (shift i x) := by unfold shift; fun_prop
  have ht : Tendsto (shift i x) (𝓝 0) (𝓝 x) := by
    have hz : shift i x 0 = x := by ext; simp [shift]
    simpa only [hz] using (hc.tendsto 0)
  have hle : ∀ᶠ t in 𝓝 (0 : ℝ), t * g t ≤ 0 := by
    filter_upwards [ht.eventually (show ∀ᶠ y in 𝓝 x, eval y p ≤ eval x p from h)] with t h'
    rw [he t] at h'
    exact (add_le_iff_nonpos_right _).mp h'
  rw [← hg0]
  rcases lt_trichotomy (g 0) 0 with hn|hz|hp
  · have H := hle.and (hg.continuousAt.eventually_lt continuousAt_const hn)
    obtain ⟨t,⟨hle',hn'⟩,ht'⟩ := ((H.filter_mono (nhdsWithin_le_nhds
      (s := Set.Iio 0))).and self_mem_nhdsWithin).exists
    exact (hle'.not_gt (mul_pos_of_neg_of_neg ht' hn')).elim
  · exact hz
  · have H := hle.and (continuousAt_const.eventually_lt hg.continuousAt hp)
    obtain ⟨t,⟨hle',hp'⟩,ht'⟩ := ((H.filter_mono (nhdsWithin_le_nhds
      (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    exact (hle'.not_gt (mul_pos ht' hp')).elim

def powers (k d : ℕ) : Poly k := ∑ i : Fin k, (X i)^d

lemma eval_powers (x : RSpace k) (d : ℕ) :
    eval x (powers k d) = ∑ i, x i ^ d := by simp [powers]

lemma deriv_powers (x : RSpace k) (i : Fin k) (D : ℕ) :
    eval x (pderiv i (powers k (D+1))) = ((D:ℝ)+1) * x i ^ D := by
  unfold powers
  rw [map_sum,Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj ↦ by simp [pderiv_X_of_ne hj]
  · simp

def objective (p : Poly k) (c : ℝ) (D : ℕ) := p - C c * powers k (D+1)

lemma equation {p : Poly k} {x : RSpace k} {c : ℝ} {D : ℕ} (hc : 0 < c)
    (h : IsLocalMax (fun y ↦ eval y (objective p c D)) x) (i : Fin k) :
    x i ^ D = eval x (C ((c * ((D:ℝ)+1))⁻¹) * pderiv i p) := by
  have he := maximum h i
  rw [objective,map_sub,pderiv_C_mul,map_sub,map_mul,eval_C,deriv_powers,sub_eq_zero] at he
  rw [map_mul,eval_C,he]
  field_simp

theorem count {A : Type} [Fintype A] {x : A → RSpace k} (hx : Function.Injective x)
    {p : Poly k} {D : ℕ} (hd : p.totalDegree < D) {c : ℝ} (hc : 0 < c)
    (h : ∀ a, IsLocalMax (fun y ↦ eval y (objective p c D)) (x a)) :
    Fintype.card A ≤ D^k := by
  refine PowerSystem.count hx (fun i ↦ C ((c * ((D:ℝ)+1))⁻¹) * pderiv i p)
    (fun i ↦ ?_) (fun a ↦ equation hc (h a))
  apply (totalDegree_mul _ _).trans_lt
  rw [totalDegree_C,zero_add]
  exact (degree_deriv i p).trans_lt hd

end SemialgebraicTriangulation.CriticalPoints
