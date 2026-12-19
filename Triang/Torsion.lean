import Triang.Reduction

/-! Passage from singular homology to cycles modulo boundaries, and the
torsion estimate in terms of the number of faces. -/
noncomputable section
open AlgebraicTopology CategoryTheory
namespace SemialgebraicTriangulation.Chains
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := (CC X).homology n
abbrev Tor (X : Type) [TopologicalSpace X] (n : ℕ) := ↥(AddCommGroup.torsion (H X n))

/-- We work in the group of all chains modulo boundaries. Homology embeds there. -/
def rep (x : Tor X n) (z : Ch X (n+1)) : Prop :=
  ((CC X).pOpcycles n).hom (realize z) = ((CC X).homologyι n).hom x.val

lemma rep_unique {x y : Tor X n} {z : Ch X (n+1)} (hx : rep x z) (hy : rep y z) :
    x = y :=
  Subtype.ext ((ModuleCat.mono_iff_injective ((CC X).homologyι n)).mp inferInstance
    (hx.symm.trans hy))

lemma rep_sub {x : Tor X n} {z y : Ch X (n+1)} (hx : rep x z)
    {b : Ch X (n+2)} (hb : d b = z - y) : rep x y := by
  have he := ((CC X).sc n).moduleCat_pOpcycles_eq_iff (realize z) (realize y)
  have he' : ((CC X).pOpcycles n).hom (realize z) =
      ((CC X).pOpcycles n).hom (realize y) := by
    apply he.mpr
    change realize z - realize y ∈ ((CC X).d ((ComplexShape.down ℕ).prev n) n).hom.range
    rw [ChainComplex.prev]
    refine ⟨realize b, ?_⟩
    rw [← map_sub, ← hb, realize_d]
  exact he'.symm.trans hx

lemma rep_exists (x : Tor X n) : ∃ (z : Ch X (n+1)) (b : Ch X (n+2)) (t : ℤ),
    rep x z ∧ 0 < t ∧ d b = t • z := by
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((CC X).pOpcycles n)).mp
    inferInstance (((CC X).homologyι n).hom x.val)
  change ((CC X).pOpcycles n).hom a = ((CC X).homologyι n).hom x.val at ha
  obtain ⟨t,ht,he⟩ := ((AddCommGroup.mem_torsion _).mp x.property).exists_nsmul_eq_zero
  have hz : ((CC X).pOpcycles n).hom (t • a) = 0 := by
    rw [map_nsmul,ha,← map_nsmul,he,map_zero]
  have hr := (((CC X).sc n).moduleCat_pOpcycles_eq_zero_iff _).mp hz
  change t • a ∈ ((CC X).d ((ComplexShape.down ℕ).prev n) n).hom.range at hr
  rw [ChainComplex.prev] at hr
  obtain ⟨b,hb⟩ := hr
  change ((CC X).d (n+1) n).hom b = t • a at hb
  refine ⟨readCh.hom a,readCh.hom b,t,?_,by exact_mod_cast ht,?_⟩
  · unfold rep; rwa [realize_read]
  · rw [← read_realize (d _), realize_d, realize_read, hb, map_nsmul]
    simp

lemma torsion_trivial [Subsingleton X] (n : ℕ) : Subsingleton (Tor X n) := by
  have hx (x : Tor X n) : rep x 0 := by
    obtain ⟨z,b,t,hz,ht,hb⟩ := rep_exists x
    have hc : d z = 0 := by
      apply (smul_eq_zero_iff_right ht.ne').mp
      rw [← map_smul, ← hb, dd]
    rcases isEmpty_or_nonempty X with he|ha
    · have he' : z = 0 := by
        ext σ; exact isEmptyElim (σ (.single 0))
      rwa [he'] at hz
    · let a := Classical.choice ha
      let F : Fan X := ⟨a,fun _ _ ↦ a,fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
      exact rep_sub hz (b := F.lift z) (by
        rw [sub_zero]; exact F.fill hc fun _ _ ↦ continuous_const)
  exact ⟨fun x y ↦ rep_unique (hx x) (hx y)⟩

lemma torEmbedding {A B : ModuleCat.{0} ℤ} (f : A →ₗ[ℤ] B) (hf : Function.Injective f) :
    Nonempty (↥(AddCommGroup.torsion A) ↪ ↥(AddCommGroup.torsion B)) := by
  have ht (x : AddCommGroup.torsion A) : f x.val ∈ AddCommGroup.torsion B := by
    obtain ⟨m,hm,he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion _).mp x.property)
    rw [AddCommGroup.mem_torsion,isOfFinAddOrder_iff_zsmul_eq_zero]
    exact ⟨m,hm, by rw [← map_zsmul,he,map_zero]⟩
  exact ⟨⟨fun x ↦ ⟨_,ht x⟩,fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))⟩⟩

/-- The inverse of a homotopy equivalence induces an injection on homology. -/
lemma homology_injection (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    ∃ f : H Y n →ₗ[ℤ] H X n, Function.Injective f := by
  let G := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨h⟩ := e.right_inv
  have hg : G.map g ≫ G.map f = 𝟙 _ := by
    rw [← G.map_comp, ← G.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := g ≫ f) (g := 𝟙 _) h R n
  have hi : Function.Injective (G.map g).hom := by
    have hl : Function.LeftInverse (G.map f).hom (G.map g).hom :=
      fun y ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) y
    exact hl.injective
  exact ⟨(G.map g).hom, hi⟩

lemma torsion_injection (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Nonempty (Tor Y n ↪ Tor X n) := by
  obtain ⟨f,hf⟩ := homology_injection e n
  exact torEmbedding f hf

end SemialgebraicTriangulation.Chains

namespace SemialgebraicTriangulation.Chains
open Geometry
variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {K : SimplicialComplex ℝ E}

lemma box_count (m : ℕ) :
    Nat.card ↥(Finset.Icc (-(m : ℤ)^2) ((m : ℤ)^2)) = 2*m^2+1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc, ← Nat.cast_pow]
  omega

theorem torsion_count_of_bounds (hf : K.faces.Finite) {n M : ℕ} (hM : Stars.Bounds K n M) :
    Finite (Tor K.space n) ∧ Nat.card (Tor K.space n) ≤ (2*M^2+1)^M := by
  have hrep (x : Tor K.space n) :
      ∃ y : Ch K.space (n+1), rep x y ∧ On Stars.Ordered y ∧
        ∀ τ, |y τ| ≤ (M : ℤ)^2 := by
    obtain ⟨z,b,t,hz,ht,hb⟩ := rep_exists x
    obtain ⟨y,hy,hy',c,hc⟩ := Stars.representative hf hM ht hb
    exact ⟨y,rep_sub hz hc,hy,hy'⟩
  choose y hy ho hb using hrep
  let A := {σ : Simplex K.space (n+1) // Stars.Ordered σ}
  let B := ↥(Finset.Icc (-(M : ℤ)^2) ((M : ℤ)^2))
  obtain ⟨hfin,_⟩ := Stars.ordered_count hf (n+1)
  have : Finite A := hfin
  let code : Tor K.space n → A → B := fun x σ ↦
    ⟨y x σ.val, Finset.mem_Icc.mpr (abs_le.mp (hb x _))⟩
  have hi : Function.Injective code := by
    intro x w h
    have he : y x = y w := by
      ext σ
      by_cases hs : Stars.Ordered σ
      · exact congrArg Subtype.val (congrFun h ⟨σ,hs⟩)
      · have he' (a) : y a σ = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ hs (ho a σ hm)
        rw [he',he']
    exact rep_unique (hy x) (he.symm ▸ hy w)
  refine ⟨Finite.of_injective code hi,(Nat.card_le_card_of_injective code hi).trans ?_⟩
  rw [Nat.card_fun, show Nat.card B = _ from box_count M]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) hM.cycles

theorem torsion_count (hf : K.faces.Finite) (n : ℕ) :
    Finite (Tor K.space n) ∧
      Nat.card (Tor K.space n) ≤ (2*K.faces.ncard^2+1)^K.faces.ncard :=
  torsion_count_of_bounds hf (Stars.face_bounds hf n)

theorem torsion_bound_of_bounds (hf : K.faces.Finite) {n M : ℕ} (hM : Stars.Bounds K n M)
    (f : Tor Y n ↪ Tor K.space n) :
    Finite (Tor Y n) ∧ Nat.log 2 (Nat.card (Tor Y n)) ≤ (2*M^2+1)*M := by
  obtain ⟨hfin,hcard⟩ := torsion_count_of_bounds hf hM
  refine ⟨Finite.of_injective f f.injective, ?_⟩
  have he := (Nat.card_le_card_of_injective f f.injective).trans hcard
  apply (Nat.log_mono_right he).trans
  apply (Nat.log_mono_right (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans
  rw [← pow_mul, Nat.log_pow (by decide : 1 < 2)]

/-- It suffices to embed the torsion in the single degree under consideration. -/
theorem torsion_bound_of_embedding (hf : K.faces.Finite) {n : ℕ} (f : Tor Y n ↪ Tor K.space n) :
    Finite (Tor Y n) ∧ Nat.log 2 (Nat.card (Tor Y n)) ≤ (2*K.faces.ncard^2+1)*K.faces.ncard :=
  torsion_bound_of_bounds hf (Stars.face_bounds hf n) f

/-- A polynomial logarithmic torsion bound for every homotopy model. -/
theorem torsion_bound (hf : K.faces.Finite) (e : ContinuousMap.HomotopyEquiv K.space Y)
    (n : ℕ) :
    Finite (Tor Y n) ∧ Nat.log 2 (Nat.card (Tor Y n)) ≤ (2*K.faces.ncard^2+1)*K.faces.ncard := by
  obtain ⟨f⟩ := torsion_injection e n
  exact torsion_bound_of_embedding hf f

end SemialgebraicTriangulation.Chains
