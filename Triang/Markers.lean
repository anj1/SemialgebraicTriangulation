import Triang.Dimension
import Triang.Iteration
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Rigid markers for zero sets in a cube. Attach a product with a
separate cube to each closed test locus. The dimensions of these cubes
are spaced by more than the dimension of the base. -/
noncomputable section
open Classical Set MvPolynomial Metric
namespace SemialgebraicTriangulation.Lower

/-- Each open set meeting the i-th closed piece contains an open subset
of that piece. Its Euclidean embedding dimension lies in a private interval. -/
lemma rigid {X : Type} [TopologicalSpace X] {l : ℕ} (T : Fin l → Set X)
    (hc : ∀ i, IsClosed (T i)) (cover : ∀ x, ∃ i, x ∈ T i)
    (pure : ∀ i, ∀ U : Set X, IsOpen U → (U ∩ T i).Nonempty →
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ T i)
    (compare : ∀ (i j : Fin l) (e : X ≃ₜ X) (U : Set X), IsOpen U → U.Nonempty →
      U ⊆ T i → MapsTo e U (T j) → i ≤ j)
    (e : X ≃ₜ X) (i : Fin l) : MapsTo e (T i) (T i) := by
  intro x hx
  by_contra hn
  obtain ⟨V,hv,⟨y,hy⟩,hs⟩ := pure i (e ⁻¹' (T i)ᶜ)
    ((hc i).isOpen_compl.preimage e.continuous) ⟨x,hn,hx⟩
  obtain ⟨j,hj⟩ := cover (e y)
  obtain ⟨W,hw,⟨z,hz⟩,ht⟩ := pure j (e '' V) (e.isOpenMap _ hv)
    ⟨_,mem_image_of_mem _ hy,hj⟩
  have sub : e ⁻¹' W ⊆ V := fun v h ↦ e.injective.mem_set_image.mp (ht h).1
  have ez : e.symm z ∈ e ⁻¹' W := by simpa
  have h1 := compare i j e (e ⁻¹' W) (hw.preimage e.continuous) ⟨_,ez⟩
    (fun _ h ↦ (hs (sub h)).2) (fun _ h ↦ (ht h).2)
  have h2 := compare j i e.symm W hw ⟨_,hz⟩ (fun _ h ↦ (ht h).2)
    (fun w h ↦ (hs (sub (show e.symm w ∈ e ⁻¹' W by simpa))).2)
  have eq := le_antisymm h1 h2
  subst j
  exact (hs (sub ez)).1 (by simpa using (ht hz).2)

variable {k t l : ℕ}

def base (k t : ℕ) (x : RSpace (k+t)) : RSpace k := fun i ↦ x (Fin.castAdd t i)

def pad (t : ℕ) (x : RSpace k) : RSpace (k+t) := Fin.append x 0

lemma pad_base (x : RSpace k) : base k t (pad t x) = x := by
  funext i; simp [base,pad]

lemma pad_ct (t k : ℕ) : Continuous (@pad k t) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.addCases <;> simp [pad] <;> fun_prop

lemma base_ct (k t : ℕ) : Continuous (base k t) :=
  continuous_pi fun _ ↦ continuous_apply _

structure Layout (k t l : ℕ) where
  P : Fin l → Poly k
  block : Fin l → Finset (Fin t)
  disj : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  large : ∀ i, k < (block i).card
  gap : ∀ i j, i < j → k + (block i).card < (block j).card

namespace Layout
variable (L : Layout k t l)

def piece (i : Fin l) : Set (RSpace (k+t)) :=
  {x | x ∈ cube (k+t) ∧ eval (base k t x) (L.P i) = 0 ∧
    ∀ j ∉ L.block i, x (Fin.natAdd k j) = 0}

def space := ⋃ i, L.piece i

def part (i : Fin l) : Set L.space := Subtype.val ⁻¹' L.piece i

lemma part_closed (i) : IsClosed (L.part i) := by
  apply IsClosed.preimage continuous_subtype_val
  unfold piece cube
  simp only [ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun j ↦
    isClosed_le (continuous_apply j).abs continuous_const) ?_
  exact IsClosed.inter (isClosed_eq ((L.P i).continuous_eval.comp (base_ct k t)) continuous_const)
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _) continuous_const)

lemma exclusive {i j : Fin l} (hne : i ≠ j) {x : RSpace (k+t)}
    (hi : x ∈ L.piece i) (hj : x ∈ L.piece j) : pad t (base k t x) = x := by
  funext b
  cases b using Fin.addCases with
  | left a => simp [base,pad]
  | right a =>
    simp only [pad,Fin.append_right,Pi.zero_apply]
    by_cases ha : a ∈ L.block i
    · exact (hj.2.2 a (Finset.disjoint_left.mp (L.disj i j hne) ha)).symm
    · exact (hi.2.2 a ha).symm

lemma pad_mem (i) {x : RSpace k} (hx : x ∈ cube k) :
    pad t x ∈ L.piece i ↔ eval x (L.P i) = 0 := by
  refine ⟨fun h ↦ by simpa only [pad_base] using h.2.1,fun h ↦
    ⟨?_,by rwa [pad_base],fun _ _ ↦ by simp [pad]⟩⟩
  intro b
  cases b using Fin.addCases with
  | left a => simpa only [pad,Fin.append_left] using hx a
  | right a => simp [pad]

def readBlock (i : Fin l) (x : L.space) : RSpace (L.block i).card :=
  fun a ↦ x.val (Fin.natAdd k ((L.block i).equivFin.symm a).val)

lemma read_ct (i) : Continuous (L.readBlock i) :=
  continuous_pi fun _ ↦ (continuous_apply _).comp continuous_subtype_val

lemma read_inj (i) (x y : L.space) (hx : x ∈ L.part i) (hy : y ∈ L.part i)
    (hb : base k t x.val = base k t y.val) (hr : L.readBlock i x = L.readBlock i y) : x = y := by
  apply Subtype.ext
  funext b
  cases b using Fin.addCases with
  | left a => exact congrFun hb a
  | right a =>
    by_cases ha : a ∈ L.block i
    · simpa only [readBlock,Equiv.symm_apply_apply] using
        congrFun hr ((L.block i).equivFin ⟨a,ha⟩)
    · exact (hx.2.2 a ha).trans (hy.2.2 a ha).symm

def squash (x : ℝ) := 1 / (1 + Real.exp x)

lemma squash_bound (x) : |squash x| ≤ 1 := by
  unfold squash
  rw [abs_of_pos (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_pos x])

lemma squash_inj : Function.Injective squash := by
  intro x y h
  simp only [squash,one_div,inv_inj,add_right_inj] at h
  exact Real.exp_injective h

/-- Insert a small copy of Euclidean space in a fibre, even at a corner. -/
lemma insert_block (i : Fin l) {U : Set L.space} (ho : IsOpen U)
    (hne : (U ∩ L.part i).Nonempty) :
    ∃ g : RSpace (L.block i).card → L.space, Continuous g ∧ Function.Injective g ∧
      (∀ z, g z ∈ U ∩ L.part i) ∧ ∀ z w, base k t (g z).val = base k t (g w).val := by
  obtain ⟨x,hx,hi⟩ := hne
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hx
  let δ := min (ε/3) (1/2)
  have hp : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hl : 2*δ < ε := by unfold δ; linarith [min_le_left (ε/3) (1/2)]
  let v (z : RSpace (L.block i).card) (a : Fin t) :=
    if h : a ∈ L.block i then squash (z ((L.block i).equivFin ⟨a,h⟩)) else 0
  let y (z : RSpace (L.block i).card) : RSpace (k+t) :=
    Fin.append (base k t x.val) (fun a ↦ (1-δ) * x.val (Fin.natAdd k a) + δ * v z a)
  have yb (z) : base k t (y z) = base k t x.val := by funext a; simp [base,y]
  have cy : Continuous y := by
    refine continuous_pi fun a ↦ ?_
    cases a using Fin.addCases with
    | left a => simp only [y,Fin.append_left]; exact continuous_const
    | right a =>
      simp only [y,Fin.append_right,v,squash]
      split <;> fun_prop (disch := intro; positivity)
  have vb (z a) : |v z a| ≤ 1 := by
    unfold v; split
    · exact squash_bound _
    · norm_num
  have ym (z) : y z ∈ L.piece i := by
    refine ⟨?_,by rw [yb]; exact hi.2.1,fun a ha ↦ ?_⟩
    · intro a
      cases a using Fin.addCases with
      | left a => simpa only [base,y,Fin.append_left] using hi.1 (Fin.castAdd t a)
      | right a =>
        simp only [y,Fin.append_right]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr hd)]
        linarith [mul_le_mul_of_nonneg_left (hi.1 (Fin.natAdd k a)) (sub_nonneg.mpr hd),
          mul_le_mul_of_nonneg_left (vb z a) hp.le]
    · simp [y,v,ha,hi.2.2 a ha]
  let g (z) : L.space := ⟨y z,mem_iUnion.mpr ⟨i,ym z⟩⟩
  refine ⟨g,cy.subtype_mk _,?_,fun z ↦ ⟨he ?_,ym z⟩,fun z w ↦ (yb z).trans (yb w).symm⟩
  · intro z w hw
    funext a
    let j := (L.block i).equivFin.symm a
    have hh : y z (Fin.natAdd k j.val) = y w (Fin.natAdd k j.val) :=
      congrFun (congrArg Subtype.val hw) _
    simp only [y,Fin.append_right,add_right_inj,mul_right_inj' hp.ne',v,dite_eq_left j.property] at hh
    have e : (L.block i).equivFin (⟨j.val,j.property⟩ : L.block i) = a := Equiv.apply_symm_apply _ _
    rw [e] at hh
    exact squash_inj hh
  · change dist (y z) x.val < ε
    apply (dist_pi_lt_iff hε).mpr
    intro a
    cases a using Fin.addCases with
    | left a => simpa [y,base] using hε
    | right a =>
      rw [Real.dist_eq,abs_lt]
      simp only [y,Fin.append_right]
      have h1 := abs_le.mp (hi.1 (Fin.natAdd k a))
      have h2 := abs_le.mp (vb z a)
      constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2]

lemma cover (x : L.space) : ∃ i, x ∈ L.part i := by
  obtain ⟨i,h⟩ := mem_iUnion.mp x.property
  exact ⟨i,h⟩

lemma pure (i) (U : Set L.space) (ho : IsOpen U) (hn : (U ∩ L.part i).Nonempty) :
    ∃ V : Set L.space, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ L.part i := by
  let A := ⋃ j ∈ ({i}ᶜ : Set (Fin l)), L.part j
  have ca : IsClosed A := (toFinite _).isClosed_biUnion fun j _ ↦ L.part_closed j
  obtain ⟨g,_,hi,hm,hb⟩ := L.insert_block i ho hn
  refine ⟨U ∩ Aᶜ,ho.inter ca.isOpen_compl,?_,?_⟩
  · by_contra hem
    have hh (z) : pad t (base k t (g z).val) = (g z).val := by
      have hz : g z ∈ A := Classical.byContradiction fun h ↦ hem ⟨_,(hm z).1,h⟩
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hz
      exact L.exclusive (Ne.symm hj) (hm z).2 hx
    have eq : (0 : RSpace (L.block i).card) = 1 := hi (Subtype.ext
      ((hh 0).symm.trans ((congrArg (pad t) (hb 0 1)).trans (hh 1))))
    exact zero_ne_one (congrFun eq ⟨0,(Nat.zero_le _).trans_lt (L.large i)⟩ : (0:ℝ) = 1)
  · rintro x ⟨hx,ha⟩
    obtain ⟨j,hj⟩ := L.cover x
    by_cases h : j = i
    · exact ⟨hx,h ▸ hj⟩
    exact (ha (mem_iUnion₂.mpr ⟨j,h,hj⟩)).elim

lemma compare (i j) (e : L.space ≃ₜ L.space) (U : Set L.space) (ho : IsOpen U)
    (hn : U.Nonempty) (hi : U ⊆ L.part i) (hj : MapsTo e U (L.part j)) : i ≤ j := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨g,cg,ig,hm,_⟩ := L.insert_block i ho (U := U) ⟨x,hx,hi hx⟩
  let b (z) := base k t (e (g z)).val
  let r (z) := L.readBlock j (e (g z))
  let u (z) : RSpace (k + (L.block j).card) := Fin.append (b z) (r z)
  have cu : Continuous u := by
    have cb : Continuous b := (base_ct k t).comp (continuous_subtype_val.comp (e.continuous.comp cg))
    have cr : Continuous r := (L.read_ct j).comp (e.continuous.comp cg)
    refine continuous_pi fun a ↦ ?_
    cases a using Fin.addCases with
    | left a => simp only [u,Fin.append_left]; exact (continuous_apply a).comp cb
    | right a => simp only [u,Fin.append_right]; exact (continuous_apply a).comp cr
  have iu : Function.Injective u := by
    intro z w h
    refine ig (e.injective (L.read_inj j _ _ (hj (hm z).1) (hj (hm w).1) ?_ ?_))
    · funext a
      simpa only [u,b,Fin.append_left] using congrFun h (Fin.castAdd _ a)
    · funext a
      simpa only [u,r,Fin.append_right] using congrFun h (Fin.natAdd k a)
  exact le_of_not_gt fun h ↦ (L.gap j i h).not_ge (dimension_le u cu iu)

theorem preserved (e : L.space ≃ₜ L.space) (i) (x : L.space) :
    x ∈ L.part i ↔ e x ∈ L.part i := by
  have h := rigid L.part L.part_closed L.cover L.pure L.compare
  exact ⟨fun hx ↦ h e i hx,fun hx ↦ by simpa using h e.symm i hx⟩

end Layout
end SemialgebraicTriangulation.Lower
