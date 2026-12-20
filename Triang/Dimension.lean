import Triang.Skeleton
import Mathlib.Topology.TietzeExtension
import Triang.UnionTorsion

/-! No dimension-lowering continuous injections. A hypothetical compression
by one coordinate could be repeated. Embed a simplex skeleton, extend its
inverse by Tietze and retract a polyhedral neighbourhood onto the skeleton.
This contradicts the homology bound above the ambient dimension. -/
noncomputable section
open Classical Set Geometry Geometry.SimplicialComplex MvPolynomial Metric
namespace SemialgebraicTriangulation.Lower
open Chains
variable {m n q : ℕ}

lemma sk_coords {x} (hx : x ∈ (sk m n).space) :
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  obtain ⟨s,hs,h⟩ := mem_space_iff.mp hx
  have hi : (s : Set (RSpace m)) ⊆ range unitVec := by
    intro v hv
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (hs.2.1 hv)
    exact ⟨i,he⟩
  let T := {v : RSpace m | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  have hc : Convex ℝ T := by
    intro v hv w hw a b ha hb he
    exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hb (hw.1 i)),
      by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,hv.2,hw.2,mul_one,he]⟩
  apply convexHull_min (t := T) _ hc h
  intro v hv
  obtain ⟨i,rfl⟩ := hi hv
  simp [T,unitVec,Pi.single_apply]
  intro j; split <;> norm_num

def cut (n : ℕ) (x : RSpace m) (i : Fin m) := max (x i - infDist x (sk m n).space) 0

def tot (n : ℕ) (x : RSpace m) := ∑ i, cut n x i

lemma cut_ct (n : ℕ) (i : Fin m) : Continuous (fun x ↦ cut n x i) :=
  ((continuous_apply i).sub (continuous_infDist_pt _)).max continuous_const

lemma tot_ct (n m : ℕ) : Continuous (@tot m n) :=
  continuous_finsetSum _ fun i _ ↦ cut_ct n i

lemma cut_self {x} (hx : x ∈ (sk m n).space) (i) : cut n x i = x i := by
  rw [cut,infDist_zero_of_mem hx,sub_zero,max_eq_left ((sk_coords hx).1 i)]

lemma tot_self {x} (hx : x ∈ (sk m n).space) : tot n x = 1 := by
  simpa only [tot,cut_self hx] using (sk_coords hx).2

lemma normalized {x : RSpace m} (hp : 0 < tot n x) (hn : (sk m n).space.Nonempty) :
    (fun i ↦ cut n x i / tot n x) ∈ (sk m n).space := by
  obtain ⟨y,hy,he⟩ := (sk_compact m n).exists_infDist_eq_dist hn x
  obtain ⟨s,hs,hm⟩ := mem_space_iff.mp hy
  let A := Finset.univ.filter fun i ↦ unitVec i ∈ s
  have ha : A.image unitVec = s := by
    ext v
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs.2.1 hv)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  have hz (i) (hi : i ∉ A) : cut n x i = 0 := by
    have hyi := coord_zero hs.2.1 (i := i)
      (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) hm
    have h := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y)) i
    rw [Real.dist_eq,hyi,sub_zero] at h
    exact max_eq_right (sub_nonpos.mpr (he.symm ▸ (le_abs_self _).trans h))
  let w (v : RSpace m) := ∑ i, v i * (cut n x i / tot n x)
  have hw (i : Fin m) : w (unitVec i) = cut n x i / tot n x := by
    simp [w,unitVec,Pi.single_apply,ite_mul]
  refine convexHull_subset_space hs (Finset.mem_convexHull'.mpr ⟨w,?_,?_,?_⟩)
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs.2.1 hv)
    rw [hw]; exact div_nonneg (le_max_right _ _) hp.le
  · rw [← ha,Finset.sum_image unit_inj.injOn]
    simp only [hw,div_eq_mul_inv,← Finset.sum_mul]
    rw [Fintype.sum_subset (s := A) (f := cut n x) fun i h ↦ Classical.byContradiction fun h' ↦ h (hz i h')]
    exact mul_inv_cancel₀ hp.ne'
  · rw [← ha,Finset.sum_image unit_inj.injOn]
    funext i
    simp only [hw]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unitVec,Pi.single_apply,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    split
    · rfl
    · rename_i h; rw [hz i h,zero_div]

/-- A finite union of closed cubes between a compact set and an open set. -/
lemma poly_between {S U : Set (RSpace q)} (hs : IsCompact S) (hu : IsOpen U)
    (h : S ⊆ U) :
    ∃ K : SimplicialComplex ℝ (RSpace q), K.faces.Finite ∧ S ⊆ K.space ∧ K.space ⊆ U := by
  choose r hr he using fun x : S ↦ nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (h x.property))
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (fun x : S ↦ ball x.val (r x))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr
      ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let l (x : S) (i : Fin q) := X i - C (x.val i - r x)
  let u (x : S) (i : Fin q) := X i - C (x.val i + r x)
  let c (x : S) := (Finset.univ.toList.map fun i ↦ ClosedAtom.ge (l x i)) ++
    (Finset.univ.toList.map fun i ↦ ClosedAtom.le (u x i))
  let φ : ClosedFormula q := ⟨t.toList.map c⟩
  have hd : ∀ p ∈ φ.polys, p.totalDegree ≤ 1 := by
    intro p hp
    simp only [φ,ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten,
      Finset.mem_toList] at hp
    obtain ⟨a,⟨_,⟨x,_,rfl⟩,ha⟩,rfl⟩ := hp
    rcases List.mem_append.mp ha with ha|ha <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    · exact (totalDegree_sub_C_le _ _).trans (by simp)
    · exact (totalDegree_sub_C_le _ _).trans (by simp)
  have eq : φ.realization = ⋃ x ∈ t, closedBall x.val (r x) := by
    ext y
    simp only [φ,ClosedFormula.realization,mem_ofPred_eq,List.mem_map,Finset.mem_toList,
      exists_exists_and_eq_and,mem_iUnion,exists_prop]
    apply exists_congr
    intro x
    refine and_congr_right fun _ ↦ ?_
    rw [mem_closedBall,dist_pi_le_iff (hr x).le]
    have lo (i) : (ClosedAtom.ge (l x i)).Holds y ↔ x.val i - r x ≤ y i := by
      simp [ClosedAtom.Holds,l,sub_nonneg]
    have up (i) : (ClosedAtom.le (u x i)).Holds y ↔ y i ≤ x.val i + r x := by
      simp [ClosedAtom.Holds,u]
    constructor
    · intro hh i
      have a := (lo i).mp (hh _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)))
      have b := (up i).mp (hh _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)))
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith
    · intro hh a ha
      rcases List.mem_append.mp ha with ha|ha <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha <;>
        specialize hh i <;> rw [Real.dist_eq,abs_le] at hh
      · apply (lo i).mpr; linarith [hh.1]
      · apply (up i).mpr; linarith [hh.2]
  have hb : Bornology.IsBounded φ.realization := eq.symm ▸
    (t.finite_toSet.isCompact_biUnion (fun x _ ↦ isCompact_closedBall x.val (r x))).isBounded
  refine ⟨_,(AffineCover.complex_count hd).1,?_⟩
  rw [AffineCover.complex_space hd hb,eq]
  exact ⟨ht.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall),
    iUnion₂_subset fun x _ ↦ he x⟩

open CategoryTheory in
lemma homology_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X,Y)) (b : C(Y,X)) (h : ∀ x, b (a x) = x) (hy : Subsingleton (H Y n)) :
    Subsingleton (H X n) := by
  let G := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Chains.R
  have hc : TopCat.ofHom a ≫ TopCat.ofHom b = 𝟙 (TopCat.of X) := by ext x; exact h x
  have hg : G.map (TopCat.ofHom a) ≫ G.map (TopCat.ofHom b) = 𝟙 _ := by
    rw [← G.map_comp,hc,G.map_id]
  have hl : Function.LeftInverse (G.map (TopCat.ofHom b)).hom (G.map (TopCat.ofHom a)).hom :=
    fun y ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) y
  exact ⟨fun x y ↦ hl.injective (hy.elim _ _)⟩

lemma no_compression (hm : 2*(q+1)+1 < m) (g : RSpace m → RSpace q)
    (hg : Continuous g) (hi : Function.Injective g) : False := by
  let n := q + 1
  let S := (sk m n).space
  let := isCompact_iff_compactSpace.mp (sk_compact m n)
  let a (x : S) := g x.val
  have ca : Continuous a := hg.comp continuous_subtype_val
  have ia := ca.isClosedEmbedding (hi.comp Subtype.val_injective)
  obtain ⟨b,hb⟩ := ContinuousMap.exists_extension' ia
    (⟨Subtype.val,continuous_subtype_val⟩ : C(S,RSpace m))
  have eq (x : S) : b (a x) = x.val := congrArg (fun f : S → RSpace m ↦ f x) hb
  let U := {y : RSpace q | 0 < tot n (b y)}
  have ho : IsOpen U := isOpen_lt continuous_const ((tot_ct n m).comp b.continuous)
  have hs : range a ⊆ U := by
    rintro _ ⟨x,rfl⟩
    change 0 < tot n (b (a x))
    rw [eq,tot_self x.property]; norm_num
  obtain ⟨K,hf,hk,hu⟩ := poly_between (isCompact_range ca) ho hs
  have hn : S.Nonempty := by
    let v := unitVec (⟨0,by omega⟩ : Fin m)
    have hv : {v} ∈ (sk m n).faces :=
      ⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)),by simp⟩
    exact ⟨v,SimplicialComplex.subset_space hv (Finset.mem_singleton_self _)⟩
  let j : C(S,K.space) := ⟨fun x ↦ ⟨a x,hk (mem_range_self _)⟩,ca.subtype_mk _⟩
  have hp (y : K.space) : 0 < tot n (b y.val) := hu y.property
  have cb : Continuous (fun y : K.space ↦ b y.val) := b.continuous.comp continuous_subtype_val
  let r : C(K.space,S) := ⟨fun y ↦ ⟨_,normalized (hp y) hn⟩,
    (continuous_pi fun i ↦ ((cut_ct n i).comp cb).div ((tot_ct n m).comp cb)
      (fun y ↦ (hp y).ne')).subtype_mk _⟩
  apply sk_homology (n := n) (Nat.succ_pos _) hm
  refine homology_retract j r ?_ (Stars.homology_above_finrank hf (by simp [n,RSpace]))
  intro x
  apply Subtype.ext
  funext i
  change cut n (b (a x)) i / tot n (b (a x)) = x.val i
  rw [eq,cut_self x.property,tot_self x.property,div_one]

/-- One lost dimension would suffice to compress arbitrarily many. -/
theorem dimension_le (g : RSpace m → RSpace q) (hg : Continuous g)
    (hi : Function.Injective g) : m ≤ q := by
  by_contra! h
  let extend (x : RSpace (q+1)) : RSpace m :=
    fun i ↦ if e : i.val < q+1 then x ⟨i.val,e⟩ else 0
  have ce : Continuous extend := continuous_pi fun i ↦ by
    unfold extend; split <;> fun_prop
  have ie : Function.Injective extend := by
    intro x y he
    funext i
    simpa only [extend,Fin.val_castLE,dite_eq_left i.isLt] using congrFun he (Fin.castLE h i)
  have compress (l : ℕ) : ∃ u : RSpace l → RSpace q, Continuous u ∧ Function.Injective u := by
    induction l with
    | zero => exact ⟨fun _ ↦ 0,continuous_const,fun _ _ _ ↦ Subsingleton.elim _ _⟩
    | succ l ih =>
      obtain ⟨u,cu,iu⟩ := ih
      let v (x : RSpace (l+1)) : RSpace (q+1) := Fin.cons (x 0) (u (Fin.tail x))
      have cv : Continuous v := by
        refine continuous_pi fun i ↦ ?_
        cases i using Fin.cases with
        | zero => simpa only [v,Fin.cons_zero] using (continuous_apply (0 : Fin (l+1))
            (A := fun _ ↦ ℝ))
        | succ i =>
          simp only [v,Fin.cons_succ]
          exact (continuous_apply i).comp (cu.comp (continuous_pi fun j ↦ continuous_apply j.succ))
      have iv : Function.Injective v := by
        intro x y e
        obtain ⟨e0,et⟩ := Fin.cons_inj.mp e
        exact (Fin.cons_self_tail x).symm.trans
          ((congrArg₂ (fun a b ↦ (Fin.cons a b : RSpace (l+1))) e0 (iu et)).trans
            (Fin.cons_self_tail y))
      exact ⟨_,hg.comp (ce.comp cv),hi.comp (ie.comp iv)⟩
  obtain ⟨u,cu,iu⟩ := compress (2*(q+1)+2)
  exact no_compression (by omega) u cu iu

end SemialgebraicTriangulation.Lower
