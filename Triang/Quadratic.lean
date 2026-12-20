import Triang.LowerBound
import Mathlib.Tactic.FinCases

/-! A linear number of quadratic tests suffice for the cubic forcing argument.
The last seven coordinates are A,B,C,D,t,U,V. On a curve through the
zero section they are ta,tb,tc,td,t,(ta)²,(tb)². Only the *zero loci*
of the equations for these values need to be marked. -/
noncomputable section
open Classical Set MvPolynomial Filter Topology
namespace SemialgebraicTriangulation.Lower.Quadratic
variable {k : ℕ}

def aux (k : ℕ) (j : Fin 7) : Poly (k+7) := X (Fin.natAdd k j)

def copyTest (p : Fin 4 × Fin k) : Poly (k+7) :=
  aux k (Fin.castAdd 3 p.1) - aux k 4 * X (Fin.castAdd 7 p.2)

def squareA (k : ℕ) := aux k 5 - aux k 0 ^ 2
def squareB (k : ℕ) := aux k 6 - aux k 1 ^ 2
def relation (k : ℕ) :=
  (aux k 5 + aux k 5 - aux k 6) * aux k 3 - aux k 2 * aux k 6

def marks (k : ℕ) : Finset (Poly (k+7)) :=
  (Finset.univ.image X ∪ Finset.univ.image (fun i ↦ X i - 1)) ∪
  (Finset.univ.image copyTest ∪ {squareA k, squareB k, relation k})

lemma count (k) : (marks k).card ≤ (k+7)+(k+7)+(4*k+3) := by
  unfold marks
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans ?_)
      (Finset.card_image_le.trans ?_))) ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans ?_) ?_))) <;> try simp
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (by simp)) 1)

lemma degree (p) (hp : p ∈ marks k) : p.totalDegree ≤ 2 := by
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    · simp
    · exact (totalDegree_sub _ _).trans (by simp)
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (totalDegree_sub _ _).trans (max_le (by simp [aux])
      ((totalDegree_mul _ _).trans (by simp [aux])))
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact (totalDegree_sub _ _).trans (max_le (by simp [aux])
      ((totalDegree_pow _ _).trans (by simp [aux])))
  · exact (totalDegree_sub _ _).trans (max_le (by simp [aux])
      ((totalDegree_pow _ _).trans (by simp [aux])))
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans (by simp [aux])))
  exact Nat.add_le_add ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_add _ _).trans (by simp [aux])) (by simp [aux])))
    (show (aux k 3).totalDegree ≤ 1 by simp [aux])

variable {g : RSpace (k+7) → RSpace (k+7)}

lemma at_zero (h : Preserves g (marks k)) {x} (hx : x ∈ cube (k+7)) (i) :
    x i = 0 ↔ g x i = 0 := by
  simpa using h.test x hx (X i) (by simp [marks])

def sectionMap (g : RSpace (k+7) → RSpace (k+7)) :=
  base k 7 ∘ g ∘ pad 7

lemma in_box {x : RSpace k} (hx : x ∈ cube k) : pad 7 x ∈ cube (k+7) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [pad,Fin.append_left] using hx i
  | right i => simp [pad]

lemma section_eq (h : Preserves g (marks k)) {x} (hx : x ∈ cube k) :
    pad 7 (sectionMap g x) = g (pad 7 x) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [pad,sectionMap,base]
  | right i =>
    have hz := (at_zero h (in_box hx) (Fin.natAdd k i)).mp (by simp [pad])
    rw [hz]; simp [pad]

lemma section_box (h : Preserves g (marks k)) : MapsTo (sectionMap g) (cube k) (cube k) :=
  fun _ hx i ↦ h.maps (in_box hx) (Fin.castAdd 7 i)

def wired (a b c d : Fin k) (y : RSpace (k+7)) : Prop :=
  eval y (copyTest (0,a)) = 0 ∧ eval y (copyTest (1,b)) = 0 ∧
  eval y (copyTest (2,c)) = 0 ∧ eval y (copyTest (3,d)) = 0 ∧
  eval y (squareA k) = 0 ∧ eval y (squareB k) = 0

lemma transfer (h : Preserves g (marks k)) (a b c d : Fin k)
    {y} (hy : y ∈ cube (k+7)) (hw : wired a b c d y) : wired a b c d (g y) := by
  have cp (i : Fin 4 × Fin k) := (h.test y hy (copyTest i)
    (by simp [marks])).mp
  exact ⟨cp _ hw.1, cp _ hw.2.1, cp _ hw.2.2.1, cp _ hw.2.2.2.1,
    (h.test y hy (squareA k) (by simp [marks])).mp hw.2.2.2.2.1,
    (h.test y hy (squareB k) (by simp [marks])).mp hw.2.2.2.2.2⟩

lemma identity {a b c d : Fin k} {y} (hw : wired a b c d y) :
    eval y (relation k) = y (Fin.natAdd k 4)^3 * eval (base k 7 y) (graphTest a b c d) := by
  simp only [wired,copyTest,squareA,squareB,aux,map_sub,map_mul,map_pow,eval_X,sub_eq_zero] at hw
  obtain ⟨ha,hb,hc,hd,hu,hv⟩ := hw
  simp only [relation,aux,graphTest,base,map_sub,map_mul,map_pow,map_add,map_ofNat,eval_X]
  rw [hu,hv]
  change y (Fin.natAdd k 0) = _ at ha
  change y (Fin.natAdd k 1) = _ at hb
  change y (Fin.natAdd k 2) = _ at hc
  change y (Fin.natAdd k 3) = _ at hd
  rw [ha,hb,hc,hd]
  ring

/-- One common scale recovers every cubic, even at points with zero denominators. -/
lemma graph (h : Preserves g (marks k)) {x} (hx : x ∈ cube k) (a b c d : Fin k)
    (he : eval x (graphTest a b c d) = 0) :
    eval (sectionMap g x) (graphTest a b c d) = 0 := by
  let y (t : ℝ) : RSpace (k+7) :=
    Fin.append x ![t*x a,t*x b,t*x c,t*x d,t,(t*x a)^2,(t*x b)^2]
  have cy : Continuous y := by
    refine continuous_pi fun i ↦ ?_
    cases i using Fin.addCases with
    | left i => simp [y]; exact continuous_const
    | right i => fin_cases i <;> simp [y] <;> fun_prop
  have y0 : y 0 = pad 7 x := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [y,pad]
    | right i => fin_cases i <;> simp [y,pad]
  have ty : Tendsto y (𝓝[>] 0) (𝓝 (pad 7 x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (cy.tendsto' 0 _ y0)
  have ey : ∀ᶠ t in 𝓝[>] (0:ℝ), y t ∈ cube (k+7) := by
    refine eventually_all.mpr fun i ↦ ?_
    cases i using Fin.addCases with
    | left i => exact Eventually.of_forall fun t ↦ by simpa [y] using hx i
    | right i =>
      have hi : |pad 7 x (Fin.natAdd k i)| < 1 := by simp [pad]
      exact ((tendsto_pi_nhds.mp ty _).abs.eventually (gt_mem_nhds hi)).mono fun _ ht ↦ ht.le
  have tg := (h.cont _ (in_box hx)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y ty ey)
  have ct := (graphTest a b c d).continuous_eval.comp (base_ct k 7)
  refine tendsto_nhds_unique_of_eventuallyEq (ct.continuousAt.tendsto.comp tg)
    tendsto_const_nhds ?_
  filter_upwards [ey,self_mem_nhdsWithin] with t ht ht'
  have hw : wired a b c d (y t) := by
    simp only [wired,copyTest,squareA,squareB,aux,map_sub,map_mul,map_pow,eval_X,sub_eq_zero,
      y,Fin.append_left,Fin.append_right]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hr : eval (y t) (relation k) = 0 := by
    have hb : base k 7 (y t) = x := by funext i; simp [base,y]
    rw [identity hw,hb,he,mul_zero]
  have hr' := (h.test _ ht _ (by simp [marks] : relation k ∈ marks k)).mp hr
  rw [identity (transfer h a b c d ht hw)] at hr'
  have hn : g (y t) (Fin.natAdd k 4) ≠ 0 :=
    mt (at_zero h ht _).mpr (by simpa [y] using (show 0 < t from ht').ne')
  exact (mul_eq_zero.mp hr').resolve_left (pow_ne_zero _ hn)

/-- The reverse map can depend on the point. This is useful on a finite
family of sections over the cube, where a lift may change sheets. -/
lemma recover (h : Preserves g (marks k))
    (hinv : ∀ x ∈ cube (k+7), ∃ r, Preserves r (marks k) ∧ r (g x) = x) :
    Preserves (sectionMap g) := by
  refine ⟨(base_ct k 7).comp_continuousOn
    (h.cont.comp (pad_ct 7 k).continuousOn (fun _ ↦ in_box)), section_box h, ?_⟩
  intro x hx p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · rcases Finset.mem_union.mp hp with hp|hp <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    · simpa [sectionMap,base,pad] using at_zero h (in_box hx) (Fin.castAdd 7 i)
    · have hm : X (Fin.castAdd 7 i) - 1 ∈ marks k :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      simpa [sectionMap,base,pad] using h.test _ (in_box hx) _ hm
  obtain ⟨⟨⟨a,b⟩,c,d⟩,_,rfl⟩ := Finset.mem_image.mp hp
  refine ⟨graph h hx a b c d,fun he ↦ ?_⟩
  obtain ⟨r,hr,hi⟩ := hinv _ (in_box hx)
  have he' := graph hr (section_box h hx) a b c d he
  have eq : sectionMap r (sectionMap g x) = x := by
    change base k 7 (r (pad 7 (sectionMap g x))) = x
    rw [section_eq h hx,hi,pad_base]
  rwa [eq] at he'

theorem forced_marks (n : ℕ) (hk : 3+2*n ≤ k) :
    ∃ T : Finset (RSpace (k+7)), T.card = 2^(2^n) ∧ (∀ x ∈ T, x ∈ cube (k+7)) ∧
      ∀ g, Preserves g (marks k) →
        (∀ x ∈ cube (k+7), ∃ r, Preserves r (marks k) ∧ r (g x) = x) →
        ∀ x ∈ T, g x ∈ T := by
  obtain ⟨S,hs,hb,hg⟩ := forced n k hk
  have inj : Function.Injective (@pad k 7) := fun x y e ↦ by
    simpa only [pad_base] using congrArg (base k 7) e
  let T := S.image (pad 7)
  have ht : T.card = 2^(2^n) := by rw [Finset.card_image_of_injective _ inj,hs]
  refine ⟨T,ht,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact in_box (hb y hy)
  intro g hp hi x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨_,hg _ (recover hp hi) y hy,section_eq hp (hb y hy)⟩

theorem lower {t l : ℕ} (L : Layout (k+7) t l) (h : L.Complete (marks k))
    (n : ℕ) (hk : 3+2*n ≤ k)
    (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N))
    (hf : K.faces.Finite) (homeo : K.space ≃ₜ L.space) :
    2^(2^n) ≤ K.vertices.ncard := by
  obtain ⟨T,ht,hb,hg⟩ := forced_marks n hk
  rw [← ht]
  exact L.lower_of_forced h T hb (fun g r hp hr hi ↦
    hg g hp fun x hx ↦ ⟨r,hr,hi x hx⟩) N K hf homeo

/-- The original disjoint cube markers, with the linear list of quadratic tests. -/
theorem hard_inputs (n : ℕ) (hn : 10 ≤ n) :
    ∃ (m : ℕ) (φ : ClosedFormula m), Bornology.IsBounded φ.realization ∧
      m+1 ≤ 1025*n^3 ∧ φ.size ≤ 6*m+2 ∧ (∀ p ∈ φ.polys, p.totalDegree ≤ 2) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ φ.realization) → 2^(2^n) ≤ K.vertices.ncard := by
  let k := 3+2*n
  let l := (marks k).card + 2
  let L := layout (labelsFor (k+7) (marks k))
  obtain ⟨φ,he,hs,hd⟩ := L.description_of_degree (by decide : 2 ≤ 2)
    (labels_degree_of degree)
  have hk : k+7+1 ≤ 4*n := by unfold k; omega
  have hl : l ≤ 16*n := by
    have := count k
    unfold l; unfold k at *; omega
  have ht : slots (k+7) l ≤ 1024*n^3 := by
    rw [show 1024*n^3 = 16*n*(4*n*(16*n)) by ring]
    exact Nat.mul_le_mul hl (Nat.mul_le_mul hk hl)
  have hsmall : l ≤ slots (k+7) l := by
    exact Nat.le_mul_of_pos_right _ (by unfold l; positivity)
  unfold l at ht hsmall
  refine ⟨_,φ,he.symm ▸ L.bounded,?_,hs.trans ?_,hd,?_⟩
  · have : 4*n ≤ n^3 := by nlinarith [Nat.mul_le_mul_left n (show 4 ≤ n^2 by nlinarith)]
    omega
  · omega
  rw [he]
  exact lower L (completeFor _ _) n le_rfl

end SemialgebraicTriangulation.Lower.Quadratic
