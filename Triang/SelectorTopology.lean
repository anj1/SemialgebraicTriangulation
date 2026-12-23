import Triang.Statements
import Triang.Selector

/-! Intrinsic recognition of the large sphere by local dimension. -/
noncomputable section
open Classical Set Filter Topology
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic
variable {k r : ℕ} {L : Table k r} {b : Bool}

/-- A continuous map into the open part has constant choices on any Euclidean source. -/
lemma fixed_choices {m : ℕ} (g : RSpace m → Space b L) (cg : Continuous g)
    (hn : ∀ v, time (g v) ≠ 0) : ∃ l, ∀ v, codes (g v) = tag (time (g v)) l := by
  obtain ⟨l,hl,_⟩ := (side _ (hn 0)).2.2.2
  refine ⟨l,fun v ↦ ?_⟩
  have h := stable (fun t : ℝ ↦ g (t • v)) (cg.comp (continuous_id.smul continuous_const))
    (fun _ ↦ hn _) l (by simpa using hl) 1
  simpa using h

lemma small [NeZero k] (g : RSpace (k+1) → Space b L) (cg : Continuous g)
    (ig : Function.Injective g) (hn : ∀ v, time (g v) ≠ 0) : False := by
  obtain ⟨l,hl⟩ := fixed_choices g cg hn
  let proj (p : Space b L) (i : Fin k) := if i = 0 then time p else baseX p i
  let om (p : Space b L) (i : Bool) := if i then baseX p 0 else height p
  have cp : Continuous proj := continuous_pi fun i ↦ by
    unfold proj; split
    · exact time_ct
    · exact (continuous_apply _).comp base_ct
  have co : Continuous om := continuous_pi fun i ↦ by
    unfold om; split
    · exact (continuous_apply _).comp base_ct
    · exact height_ct
  obtain ⟨O,ho,hn',hs⟩ := signs _ (co.comp cg)
  obtain ⟨a,ca,ia,ha⟩ := insert_open ho hn'
  suffices k+1 ≤ k by omega
  apply dimension_le _ (cp.comp (cg.comp ca))
  intro v w h
  apply ia; apply ig
  have he (i) : proj (g (a v)) i = proj (g (a w)) i := congrFun h i
  have ht : time (g (a v)) = time (g (a w)) := by simpa [proj] using he 0
  have hh := hs _ (ha v) _ (ha w)
  obtain ⟨z,w',hx,_⟩ := side _ (hn (a v))
  obtain ⟨z',w'',hx',_⟩ := side _ (hn (a w))
  have hy : height (g (a v)) = height (g (a w)) := by
    apply hh false
    have e := (info (g (a v))).2.1
    rw [ht] at e
    change height (g (a v)) ^ 2 = height (g (a w)) ^ 2
    linarith [(info (g (a w))).2.1]
  have hx0 (i) (hi : i ≠ 0) : baseX (g (a v)) i = baseX (g (a w)) i := by
    simpa [proj,hi] using he i
  have hxall : baseX (g (a v)) = baseX (g (a w)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      apply hh true
      change baseX (g (a v)) 0 ^ 2 = baseX (g (a w)) 0 ^ 2
      have hm : ∑ j ∈ Finset.univ.erase (0 : Fin k), baseX (g (a v)) j ^ 2 =
          ∑ j ∈ Finset.univ.erase (0 : Fin k), baseX (g (a w)) j ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hx0 j (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
          Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hm
      unfold energy at hx hx'
      linarith
    exact hx0 i hi
  have hu : codes (g (a v)) = codes (g (a w)) := by rw [hl,hl,ht]
  exact Subtype.ext (Prod.ext hxall (Prod.ext (z.trans z'.symm)
    (Prod.ext (w'.trans w''.symm) (Prod.ext ht (Prod.ext hy hu)))))

def diskMap (r : ℕ) (w : ℝ) (v : RSpace (k+1)) : State k r :=
  (Fin.tail v,v 0,branch w (1-energy v),0,0,0)

lemma disk_ct (r : ℕ) (w : ℝ) : Continuous (diskMap (k := k) r w) := by
  unfold diskMap branch Fin.tail
  unfold energy; split <;> fun_prop

lemma disk_inj (r : ℕ) (w : ℝ) : Function.Injective (diskMap (k := k) r w) := by
  intro v u h
  have he := congrArg Prod.fst h
  have h0 := congrArg (fun z : State k r ↦ z.2.1) h
  exact (Fin.cons_self_tail v).symm.trans
    ((congrArg₂ (fun a b ↦ (Fin.cons a b : RSpace (k+1))) h0 he).trans (Fin.cons_self_tail u))

lemma disk_mem (w : ℝ) (v : RSpace (k+1)) (hv : energy v < 1) : diskMap r w v ∈ model L := by
  apply main_mem
  rw [sq_branch w (sub_nonneg.mpr hv.le)]
  have he : energy v = v 0 ^ 2 + energy (Fin.tail v) := Fin.sum_univ_succ _
  linarith

lemma main_chart (p : Space b L) (hp : time p = 0) (O : Set (State k r))
    (ho : IsOpen O) (hm : p.val ∈ O) :
    ∃ g : RSpace (k+1) → Space b L, Continuous g ∧ Function.Injective g ∧ ∀ v, (g v).val ∈ O := by
  let w := p.val.2.2.1
  let v : RSpace (k+1) := Fin.cons p.val.2.1 (baseX p)
  have he : energy v + w^2 = 1 := by
    have hh := (info p).1
    unfold energy at *
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ,w]
    linarith
  have h0 : diskMap r w v = p.val := by
    rw [diskMap,show 1-energy v = w^2 by linarith,branch_sq]
    simpa only [v,Fin.tail_cons,Fin.cons_zero] using (main_eq p hp).symm
  let U := diskMap r w ⁻¹' O ∩ {u : RSpace (k+1) | energy u < 1}
  have hu : IsOpen U := (ho.preimage (disk_ct _ _)).inter (isOpen_lt (energy_ct _) continuous_const)
  have hn : U.Nonempty := by
    have ct : Continuous (fun t : ℝ ↦ diskMap r w (t • v)) :=
      (disk_ct _ _).comp (continuous_id.smul continuous_const)
    have ev := (ct.tendsto' 1 p.val (by simpa using h0)).eventually (ho.mem_nhds hm)
    obtain ⟨t,ht,hp',hl⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and
      ((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num) |>.filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    change t < 1 at hl
    refine ⟨t • v,ht,?_⟩
    rw [mem_ofPred_eq,energy_scale]
    nlinarith [mul_le_mul_of_nonneg_left (show energy v ≤ 1 by nlinarith) (sq_nonneg t)]
  obtain ⟨f,cf,if',mf⟩ := insert_open hu hn
  have cut (u) (hb : b = true) : (diskMap r w (f u)).2.2.1 ≤ 0 ∧
      0 ≤ (diskMap r w (f u)).2.2.2.2.1 := by
    have hw : w ≤ 0 := (p.property.2 hb).1
    simp [diskMap,branch,hw,Real.sqrt_nonneg]
  exact ⟨fun u ↦ ⟨_,disk_mem w (f u) (mf u).2,cut u⟩,((disk_ct _ _).comp cf).subtype_mk _,
    fun _ _ h ↦ if' (disk_inj _ _ (congrArg Subtype.val h)),fun u ↦ (mf u).1⟩

lemma preserve_main [NeZero k] (e : Space b L ≃ₜ Space b L) (p : Space b L)
    (h : time p = 0) : time (e p) = 0 := by
  by_contra hn
  have ho : IsOpen {q | time (e q) ≠ 0} := isOpen_ne_fun (time_ct.comp e.continuous) continuous_const
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp ho
  obtain ⟨g,cg,ig,hg⟩ := main_chart p h O hO (show p ∈ Subtype.val ⁻¹' O by rw [he]; exact hn)
  exact small _ (e.continuous.comp cg) (e.injective.comp ig) (fun v ↦
    show g v ∈ {q | time (e q) ≠ 0} from he ▸ (show g v ∈ Subtype.val ⁻¹' O from hg v))

lemma off [NeZero k] (e : Space b L ≃ₜ Space b L) (p : Space b L) (h : time p ≠ 0) :
    time (e p) ≠ 0 := fun hn ↦ h (by simpa using preserve_main e.symm _ hn)

end SemialgebraicTriangulation.Lower.Triple
