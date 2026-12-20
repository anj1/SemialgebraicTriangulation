import Triang.Markers
import Triang.InvariantVertices

/-! Build a closed formula with intrinsic zero-locus tests. Only cubes
and equations are used. The two dummy tests mark the entire base. -/
noncomputable section
open Classical Set MvPolynomial
namespace SemialgebraicTriangulation.Lower
variable {k t l : ℕ}

def slots (k l : ℕ) := l * ((k+1)*l)

def width (k : ℕ) (i : Fin l) := (k+1)*(i.val+1)

def slot (k : ℕ) (i : Fin l) (j : Fin (width k i)) : Fin (slots k l) :=
  finProdFinEquiv (i,Fin.castLE (Nat.mul_le_mul_left (k+1) i.isLt) j)

def group (k : ℕ) (i : Fin l) := Finset.univ.image (slot k i)

lemma group_card (k : ℕ) (i : Fin l) : (group k i).card = width k i := by
  have hi : Function.Injective (slot k i) := by
    intro a b h
    exact Fin.ext (congrArg (fun p : Fin l × Fin ((k+1)*l) ↦ p.2.val)
      (finProdFinEquiv.injective h))
  rw [group,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

def layout (P : Fin l → Poly k) : Layout k (slots k l) l where
  P := P
  block := group k
  disj i j h := by
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
    exact h (congrArg (fun p : Fin l × Fin ((k+1)*l) ↦ p.1)
      (finProdFinEquiv.injective hv.symm))
  large i := by rw [group_card,width]; nlinarith
  gap i j h := by
    rw [group_card,group_card,width,width]
    have : i.val + 1 ≤ j.val := h
    nlinarith

def boxPoly (i : Fin k) : Poly k := 1 - X i ^ 2

lemma box_iff (x : RSpace k) (i) : 0 ≤ eval x (boxPoly i) ↔ |x i| ≤ 1 := by
  simp only [boxPoly,map_sub,map_one,map_pow,eval_X,abs_le]
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨h,g⟩; nlinarith

namespace Layout
variable (L : Layout k t l)

def inventory : Finset (Poly (k+t)) :=
  (Finset.univ.image boxPoly ∪ Finset.univ.image X) ∪
    Finset.univ.image (fun i ↦ rename (Fin.castAdd t) (L.P i))

lemma inv_card : L.inventory.card ≤ (k+t)+(k+t)+l := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans ?_)
      (Finset.card_image_le.trans ?_))) (Finset.card_image_le.trans ?_)) <;> simp

lemma inv_deg_of_degree {d : ℕ} (hd2 : 2 ≤ d) (hd : ∀ i, (L.P i).totalDegree ≤ d)
    (p) (hp : p ∈ L.inventory) : p.totalDegree ≤ d := by
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    · exact le_trans ((totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_pow _ _).trans (by simp)))) hd2
    · simp; omega
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact (totalDegree_rename_le _ _).trans (hd i)

lemma inv_deg (hd : ∀ i, (L.P i).totalDegree ≤ 3)
    (p) (hp : p ∈ L.inventory) : p.totalDegree ≤ 3 :=
  L.inv_deg_of_degree (by decide) hd p hp

abbrev Over (L : Layout k t l) :=
  DNF ClosedAtom.Holds (fun a : ClosedAtom (k+t) ↦ a.poly ∈ L.inventory)

lemma equation {p} (hp : p ∈ L.inventory) : L.Over (fun x ↦ eval x p = 0) := by
  have a : L.Over (ClosedAtom.Holds (.ge p)) := DNF.atom hp
  have b : L.Over (ClosedAtom.Holds (.le p)) := DNF.atom hp
  exact (a.and b).congr fun _ ↦ by simp [ClosedAtom.Holds,le_antisymm_iff, and_comm]

lemma piece_dnf (i) : L.Over (fun x ↦ x ∈ L.piece i) := by
  have hb (j : Fin (k+t)) (_ : j ∈ Finset.univ) : L.Over (fun x ↦ |x j| ≤ 1) := by
    have a : L.Over (ClosedAtom.Holds (.ge (boxPoly j))) :=
      DNF.atom (by simp [ClosedAtom.poly,inventory])
    exact a.congr fun x ↦ box_iff x j
  have hb' : L.Over (fun x ↦ x ∈ cube (k+t)) := (DNF.all_finset hb).congr fun x ↦ by simp [cube]
  have hp : L.Over (fun x ↦ eval (base k t x) (L.P i) = 0) := by
    have hh : rename (Fin.castAdd t) (L.P i) ∈ L.inventory :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact (L.equation hh).congr fun x ↦ by rw [eval_rename]; rfl
  have hz (j : Fin t) (_ : j ∈ (L.block i)ᶜ) : L.Over (fun x ↦ x (Fin.natAdd k j) = 0) :=
    (L.equation (p := X (Fin.natAdd k j)) (by simp [inventory])).congr fun x ↦ by rw [eval_X]
  exact hb'.and (hp.and ((DNF.all_finset hz).congr fun x ↦ by simp))

/-- The same box and coordinate equations are shared by all the clauses.
Only one additional polynomial per marker is needed. -/
theorem description_of_degree {d : ℕ} (hd2 : 2 ≤ d) (hd : ∀ i, (L.P i).totalDegree ≤ d) :
    ∃ φ : ClosedFormula (k+t), φ.realization = L.space ∧
      φ.size ≤ ((k+t)+(k+t)+l)*d+2 ∧ (∀ p ∈ φ.polys, p.totalDegree ≤ d) := by
  have h : L.Over (fun x ↦ x ∈ L.space) :=
    (DNF.any (l := Finset.univ.toList) (F := fun i x ↦ x ∈ L.piece i)
      (fun i _ ↦ L.piece_dnf i)).congr fun x ↦ by simp [space]
  obtain ⟨c,hc,he⟩ := h
  let φ : ClosedFormula (k+t) := ⟨c⟩
  have hsub : φ.polys ⊆ L.inventory := by
    intro p hp
    simp only [φ,ClosedFormula.polys,List.mem_toFinset,List.mem_map,List.mem_flatten] at hp
    obtain ⟨a,⟨s,hs,ha⟩,rfl⟩ := hp
    exact hc s hs a ha
  exact ⟨φ,Set.ext he,Nat.add_le_add_right (Nat.mul_le_mul
    ((Finset.card_le_card hsub).trans L.inv_card)
    (max_le (by omega) (Finset.sup_le_iff.mpr fun p hp ↦ L.inv_deg_of_degree hd2 hd p (hsub hp)))) 2,
    fun p hp ↦ L.inv_deg_of_degree hd2 hd p (hsub hp)⟩

theorem description (hd : ∀ i, (L.P i).totalDegree ≤ 3) :
    ∃ φ : ClosedFormula (k+t), φ.realization = L.space ∧
      φ.size ≤ ((k+t)+(k+t)+l)*3+2 ∧ (∀ p ∈ φ.polys, p.totalDegree ≤ 3) :=
  L.description_of_degree (by decide) hd

lemma bounded : Bornology.IsBounded L.space := by
  refine (Metric.isBounded_closedBall (x := (0 : RSpace (k+t))) (r := 1)).subset ?_
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  exact hi.1

structure Complete (ps : Finset (Poly k) := tests k) : Prop where
  dummy : ∃ i j, i ≠ j ∧ L.P i = 0 ∧ L.P j = 0
  all : ∀ p ∈ ps, ∃ i, L.P i = p

lemma embed {ps} (h : L.Complete ps) {x} (hx : x ∈ cube k) : pad t x ∈ L.space := by
  obtain ⟨i,_,_,hi,_⟩ := h.dummy
  exact mem_iUnion.mpr ⟨i,(L.pad_mem i hx).mpr (by rw [hi,map_zero])⟩

lemma restrict_base {ps} (h : L.Complete ps) (e : L.space ≃ₜ L.space) :
    ∃ g : RSpace k → RSpace k, Preserves g ps ∧
      ∀ x (hx : x ∈ cube k), pad t (g x) = (e ⟨pad t x,L.embed h hx⟩).val := by
  let u (x : cube k) : L.space := ⟨pad t x.val,L.embed h x.property⟩
  let r (x : cube k) := e (u x)
  let g (x : RSpace k) := if hx : x ∈ cube k then base k t (r ⟨x,hx⟩).val else 0
  have eq (x) (hx : x ∈ cube k) : g x = base k t (r ⟨x,hx⟩).val := dite_eq_left hx
  have cg : ContinuousOn g (cube k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have cu : Continuous u := ((pad_ct t k).comp continuous_subtype_val).subtype_mk _
    exact ((base_ct k t).comp (continuous_subtype_val.comp (e.continuous.comp cu))).congr
      fun x ↦ (eq x.val x.property).symm
  have maps (x) (hx : x ∈ cube k) : g x ∈ cube k := by
    rw [eq x hx]
    obtain ⟨i,hi⟩ := L.cover (r ⟨x,hx⟩)
    exact fun j ↦ hi.1 (Fin.castAdd t j)
  have lift (x) (hx : x ∈ cube k) : pad t (g x) = (r ⟨x,hx⟩).val := by
    obtain ⟨i,j,hij,hi,hj⟩ := h.dummy
    have hm (a) (ha : L.P a = 0) : r ⟨x,hx⟩ ∈ L.part a :=
      (L.preserved e a (u ⟨x,hx⟩)).mp ((L.pad_mem a hx).mpr (by rw [ha,map_zero]))
    rw [eq x hx]
    exact L.exclusive hij (hm i hi) (hm j hj)
  refine ⟨g,⟨cg,fun _ ↦ maps _,?_⟩,lift⟩
  intro x hx p hp
  obtain ⟨i,rfl⟩ := h.all p hp
  rw [← L.pad_mem i hx,← L.pad_mem i (maps x hx),lift x hx]
  exact L.preserved e i (u ⟨x,hx⟩)

/-- A finite set of base points invariant under the induced homeomorphisms
gives a vertex lower bound. Both directions of the homeomorphism are available. -/
theorem lower_of_forced {ps} (h : L.Complete ps)
    (S : Finset (RSpace k)) (hb : ∀ x ∈ S, x ∈ cube k)
    (hg : ∀ g r : RSpace k → RSpace k, Preserves g ps → Preserves r ps →
      (∀ x ∈ cube k, r (g x) = x) → ∀ x ∈ S, g x ∈ S)
    (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N))
    (hf : K.faces.Finite) (homeo : K.space ≃ₜ L.space) :
    S.card ≤ K.vertices.ncard := by
  let a (x : S) : L.space := ⟨pad t x.val,L.embed h (hb x.val x.property)⟩
  have ia : Function.Injective a := by
    intro x y he
    apply Subtype.ext
    have hh : pad t x.val = pad t y.val := congrArg Subtype.val he
    simpa only [pad_base] using congrArg (base k t) hh
  have card : (range a).ncard = S.card := by
    rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofInjective a ia).symm,Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [← card]
  refine invariant_bound hf homeo _ (finite_range a) ?_
  rintro e _ ⟨x,rfl⟩
  obtain ⟨g,hp,he⟩ := L.restrict_base h e
  obtain ⟨r,hr,hr'⟩ := L.restrict_base h e.symm
  have inv (y) (hy : y ∈ cube k) : r (g y) = y := by
    have eq : (⟨pad t (g y),L.embed h (hp.maps hy)⟩ : L.space) =
        e ⟨pad t y,L.embed h hy⟩ := Subtype.ext (he y hy)
    have eq' := hr' (g y) (hp.maps hy)
    rw [eq,e.symm_apply_apply] at eq'
    simpa only [pad_base] using congrArg (base k t) eq'
  exact ⟨⟨g x.val,hg g r hp hr inv _ x.property⟩,Subtype.ext (he _ (hb _ x.property))⟩

/-- No compatibility or definability condition on the homeomorphism is needed. -/
theorem lower (h : L.Complete) (n : ℕ) (hk : 3+2*n ≤ k)
    (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N))
    (hf : K.faces.Finite) (homeo : K.space ≃ₜ L.space) :
    2^(2^n) ≤ K.vertices.ncard := by
  obtain ⟨S,hs,hb,hg⟩ := forced n k hk
  rw [← hs]
  exact L.lower_of_forced h S hb (fun g _ hp _ _ ↦ hg g hp) N K hf homeo

end Layout

end SemialgebraicTriangulation.Lower
