import Triang.LabelTorsion
import Triang.CoverCarrier
import Triang.SingularClasses

/-! The acyclic carrier argument with chosen fillings instead of cones.
A region *fills* if every augmented cycle supported in it bounds a chain
supported in it. Contractible regions fill via cones. A region that is
path-connected and has vanishing positive-degree integral homology also
fills. The label scheme and the torsion count of `LabelTorsion` carry over
unchanged once fillings are chosen from vertex labels. -/
noncomputable section
open Classical Geometry
namespace SemialgebraicTriangulation.Chains
variable {X Y L : Type} [TopologicalSpace X] [TopologicalSpace Y] {n M : ℕ}

/-- Chain-level reduced acyclicity of a subset. -/
def Fills (R : Set X) : Prop :=
  ∀ (n : ℕ) (z : Ch X n), Cycle z → On (Inside R) z →
    ∃ c : Ch X (n+1), On (Inside R) c ∧ d c = z

/-- A chosen filling, zero when none exists. -/
def fill (R : Set X) (z : Ch X n) : Ch X (n+1) :=
  if h : ∃ c : Ch X (n+1), On (Inside R) c ∧ d c = z then h.choose else 0

lemma fill_inside (R : Set X) (z : Ch X n) : On (Inside R) (fill R z) := by
  unfold fill
  split
  · exact (‹∃ c : Ch X (n+1), On (Inside R) c ∧ d c = z›).choose_spec.1
  · exact On.zero

lemma d_fill {R : Set X} (hR : Fills R) {z : Ch X n} (hz : Cycle z) (hi : On (Inside R) z) :
    d (fill R z) = z := by
  have h := hR _ z hz hi
  rw [fill, dite_eq_left h]
  exact h.choose_spec.2

/-! ### Acyclic regions fill -/

section Fill
variable {R : Set X}

/-- Paths from a base point give cones on points. -/
lemma fills_low [PathConnectedSpace R] {n : ℕ} (hn : n ≤ 1) (z : Ch X n) (hz : Cycle z)
    (hi : On (Inside R) z) : ∃ c : Ch X (n+1), On (Inside R) c ∧ d c = z := by
  let p : R := Classical.arbitrary R
  let γ (x : R) : Path p x := PathConnectedSpace.somePath p x
  let F : Fan X :=
    { apex := p.val
      path := fun t x ↦ if hx : x ∈ R then (γ ⟨x,hx⟩ t).val else if t = 0 then p.val else x
      start := by intro x; split <;> simp
      stop := by intro x; split <;> simp }
  have hpath (t : unitInterval) (x : X) (hx : x ∈ R) : F.path t x = (γ ⟨x,hx⟩ t).val := by
    simp [F,hx]
  have good {m : ℕ} (hm : m ≤ 1) (σ : Simplex X m) (hσ : Inside R σ) :
      F.Good σ ∧ Inside R (F.cone σ) := by
    have hg : F.Good σ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
      · exact continuous_of_discreteTopology
      · have he : (fun q : unitInterval × D 1 ↦ F.path q.1 (σ q.2)) =
            fun q ↦ (γ ⟨_,hσ (.single 0)⟩ q.1).val := by
          funext q
          rw [Subsingleton.elim q.2 (.single 0),hpath _ _ (hσ _)]
        unfold Fan.Good
        rw [he]
        fun_prop
    refine ⟨hg,F.cone_range (p := (· ∈ R)) hg p.property fun t y ↦ ?_⟩
    rw [hpath _ _ (hσ y)]
    exact (γ _ t).property
  refine ⟨F.lift z,?_,?_⟩
  · exact hi.map F.lift fun σ hσ ↦ by rw [Fan.lift_pt]; exact On.atom (good hn σ hσ).2
  · exact F.fill hz (hi.mono fun σ hσ ↦ (good hn σ hσ).1)

/-- Restricting the codomain of chains supported in a subset. -/
def pull (R : Set X) : Ch X n →ₗ[ℤ] Ch R n :=
  extend fun σ ↦ if h : ∀ x, σ x ∈ R then pt ⟨fun x ↦ ⟨σ x,h x⟩,σ.continuous.subtype_mk _⟩ else 0

def incl (R : Set X) : C(R, X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma push_pull {z : Ch X n} (hz : On (Inside R) z) : push (incl R) (pull R z) = z := by
  conv => rhs; rw [expand z]
  conv => lhs; rw [expand z]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have h : ∀ x, σ x ∈ R := hz σ hσ
  simp only [pull,ext_pt,dite_eq_left h,push_pt]
  rfl

lemma push_injective (f : C(X,Y)) (hf : Function.Injective f) :
    Function.Injective (push f : Ch X n → Ch Y n) := by
  have h (z : Ch X n) : push f z = Finsupp.mapDomain (fun σ ↦ f.comp σ) z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,ha,hb,Finsupp.mapDomain_add]
    | single σ r =>
      rw [Finsupp.mapDomain_single,show Finsupp.single σ r = r • pt σ by simp [pt],
        map_smul,push_pt]
      simp [pt]
  intro a b hab
  rw [h,h] at hab
  refine Finsupp.mapDomain_injective (fun σ τ he ↦ ?_) hab
  ext x
  exact hf (DFunLike.congr_fun he x)

lemma push_inside (b : Ch R n) : On (Inside R) (push (incl R) b) :=
  On.map (p := fun _ ↦ True) (fun _ _ ↦ trivial) _ fun τ _ ↦ by
    rw [push_pt]; exact On.atom fun x ↦ (τ x).property

/-- A path-connected subset with vanishing positive-degree integral homology
fills. -/
lemma fills_of_acyclic [PathConnectedSpace R] (h : ∀ i, Subsingleton (H R (i+1))) :
    Fills R := by
  intro n z hz hi
  rcases Nat.lt_or_ge n 2 with hn|hn
  · exact fills_low (by omega) z hz hi
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  change d z = 0 at hz
  let w := pull R z
  have hw : d w = 0 := by
    apply push_injective (incl R) Subtype.val_injective
    rw [← d_push,push_pull hi,hz,map_zero]
  obtain ⟨b,hb⟩ := (classOf_zero (n := m+1) ⟨w,mem_cycles_iff.mpr (Or.inr hw)⟩).mp
    (Subsingleton.elim _ _)
  refine ⟨push (incl R) b,push_inside b,?_⟩
  rw [d_push,hb]
  exact push_pull hi

/-- Positive-degree homology of a contractible space vanishes. -/
lemma homology_contractible [ContractibleSpace Y] (i : ℕ) : Subsingleton (H Y (i+1)) := by
  have hc : ContractibleSpace (Set.univ : Set Y) :=
    (Homeomorph.Set.univ Y).symm.contractibleSpace_iff.mp inferInstance
  obtain ⟨F,-,hF⟩ := Labels.fan_on (Set.univ : Set Y) hc
  refine ⟨fun x y ↦ ?_⟩
  suffices h : ∀ x : H Y (i+1), x = 0 by rw [h x,h y]
  intro x
  obtain ⟨⟨z,hz⟩,rfl⟩ := classOf_surjective Y (i+1) x
  have hd : d z = 0 := (mem_cycles_iff.mp hz).resolve_left (Nat.succ_ne_zero _)
  exact (classOf_zero _).mpr ⟨F.lift z,F.fill hd fun σ _ ↦ (hF σ fun _ ↦ trivial).1⟩

end Fill

/-! ### Carriers with acyclic regions -/

structure ACarrier (X : Type) [TopologicalSpace X] where
  allowed : ∀ {n}, Simplex X n → Prop
  region : ∀ {n}, Simplex X n → Set X
  face : ∀ {n} {σ : Simplex X (n+1)}, allowed σ → ∀ i,
    allowed (σ.comp (δ i)) ∧ region (σ.comp (δ i)) ⊆ region σ
  fills : ∀ {n} {σ : Simplex X (n+1)}, allowed σ → Fills (region σ)

namespace ACarrier
variable (U : ACarrier X) (A : ∀ n, Ch X n →ₗ[ℤ] Ch X n)

lemma homotopy (h0 : A 0 = 0)
    (hd : ∀ {n} (σ : Simplex X (n+1)), U.allowed σ →
      d (A _ (pt σ)) = A _ (d (pt σ)))
    (ha : ∀ {n} (σ : Simplex X n), U.allowed σ → On (Inside (U.region σ)) (A _ (pt σ)))
    (n : ℕ) :
    ∃ H : Ch X n →ₗ[ℤ] Ch X (n+1),
      (∀ σ, U.allowed σ → On (Inside (U.region σ)) (H (pt σ))) ∧
      ∀ z, On U.allowed z → Cycle z → d (H z) = A n z := by
  induction n with
  | zero => exact ⟨0, fun _ _ ↦ On.zero, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨H, hH, he⟩ := ih
    let B (σ : Simplex X (n+1)) := A _ (pt σ) - H (d (pt σ))
    have hb (σ : Simplex X (n+1)) (hσ : U.allowed σ) :
        On (Inside (U.region σ)) (B σ) := by
      refine (ha σ hσ).sub (On.map (p := fun τ ↦ U.allowed τ ∧ U.region τ ⊆ U.region σ)
        (on_d σ (U.face hσ)) H ?_)
      exact fun τ hτ ↦ (hH τ hτ.1).mono fun _ ht x ↦ hτ.2 (ht x)
    let G := extend fun σ : Simplex X (n+1) ↦ fill (U.region σ) (B σ)
    refine ⟨G, fun σ _ ↦ ?_, ?_⟩
    · simp only [G, ext_pt]
      exact fill_inside _ _
    · have e (σ : Simplex X (n+1)) (hσ : U.allowed σ) : d (G (pt σ)) = B σ := by
        simp only [G, ext_pt]
        refine d_fill (U.fills hσ) ?_ (hb σ hσ)
        change d (A _ _ - _) = 0
        rw [map_sub, hd σ hσ, he _ (on_d σ fun i ↦ (U.face hσ i).1) (cycle_d _), sub_self]
      intro z hz hc
      change d z = 0 at hc
      suffices d (G z) = A _ z - H (d z) by simpa [hc] using this
      rw [expand z, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha' ↦ by
        simp only [map_smul, e a (hz a ha'), B, smul_sub]

end ACarrier

namespace Labels

/-- Fillings for admissible simplices are chosen in regions determined by
vertex labels. -/
structure AScheme (X L : Type) [TopologicalSpace X] where
  label : X → L
  U : ACarrier X
  inside : ∀ {n} (σ : Simplex X n), U.allowed σ → Inside (U.region σ) σ
  region : ∀ {n}, (Fin (n+1) → L) → Set X
  agree : ∀ {n} (σ : Simplex X (n+1)), U.allowed σ → region (tuple label σ) = U.region σ

namespace AScheme
variable (S : AScheme X L)

def lift : ∀ n : ℕ, V L n →ₗ[ℤ] Ch X n
  | 0 => extend fun _ ↦ pt ⟨fun x ↦ isEmptyElim x,continuous_of_discreteTopology⟩
  | n+1 => extend fun u ↦ fill (S.region u) (lift n (boundary (pt u)))

def project (n : ℕ) : Ch X n →ₗ[ℤ] Ch X n := (S.lift n).comp (encode S.label)

lemma project_zero : S.project 0 = LinearMap.id := by
  have e (σ : Simplex X 0) : S.project 0 (pt σ) = pt σ := by
    simp only [project,LinearMap.comp_apply,encode_pt,lift,ext_pt]
    congr 1
    ext x
    exact isEmptyElim x
  apply LinearMap.ext
  intro z
  rw [expand z]
  simp only [map_sum,map_smul,e,LinearMap.id_apply]

lemma project_pt {σ : Simplex X (n+1)} (h : S.U.allowed σ) :
    S.project _ (pt σ) = fill (S.U.region σ) (S.project _ (d (pt σ))) := by
  change S.lift _ (encode S.label (pt σ)) = fill _ (S.lift _ (encode S.label (d (pt σ))))
  rw [← boundary_encode, encode_pt, lift, ext_pt, S.agree σ h]

lemma carried (σ : Simplex X n) (h : S.U.allowed σ) :
    On (Inside (S.U.region σ)) (S.project _ (pt σ)) := by
  cases n with
  | zero => rw [project_zero,LinearMap.id_apply]; exact On.atom (S.inside σ h)
  | succ n => rw [S.project_pt h]; exact fill_inside _ _

lemma projected_faces {σ : Simplex X (n+1)} (h : S.U.allowed σ) :
    On (Inside (S.U.region σ)) (S.project _ (d (pt σ))) := by
  refine On.map (p := fun τ ↦ S.U.allowed τ ∧ S.U.region τ ⊆ S.U.region σ)
    (on_d σ (S.U.face h)) _ ?_
  exact fun τ ht ↦ (S.carried τ ht.1).mono fun _ hi x ↦ ht.2 (hi x)

lemma commutes_pt : ∀ {n} (σ : Simplex X (n+1)), S.U.allowed σ →
    d (S.project _ (pt σ)) = S.project _ (d (pt σ))
  | 0, σ, hσ => by
    rw [S.project_pt hσ]
    exact d_fill (S.U.fills hσ) trivial (S.projected_faces hσ)
  | n+1, σ, hσ => by
    rw [S.project_pt hσ]
    refine d_fill (S.U.fills hσ) ?_ (S.projected_faces hσ)
    change d (S.project _ (d (pt σ))) = 0
    have hf : On S.U.allowed (d (pt σ)) := on_d σ fun i ↦ (S.U.face hσ i).1
    have e : d (S.project _ (d (pt σ))) = S.project _ (d (d (pt σ))) := by
      rw [expand (d (pt σ))]
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun τ hτ ↦ by rw [commutes_pt τ (hf τ hτ)]
    rw [e,dd,map_zero]

lemma commutes {z : Ch X (n+1)} (h : On S.U.allowed z) :
    d (S.project _ z) = S.project _ (d z) := by
  rw [expand z]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun σ hσ ↦ by rw [S.commutes_pt σ (h _ hσ)]

lemma homologous {z : Ch X (n+1)} (h : On S.U.allowed z) (hz : d z = 0) :
    ∃ b : Ch X (n+2), d b = z - S.lift _ (encode S.label z) := by
  let A (i) := LinearMap.id - S.project i
  have hd {j : ℕ} (σ : Simplex X (j+1)) (hs : S.U.allowed σ) :
      d (A _ (pt σ)) = A _ (d (pt σ)) := by
    simp only [A,LinearMap.sub_apply,LinearMap.id_apply,map_sub,S.commutes (On.atom hs)]
  have ha {j : ℕ} (σ : Simplex X j) (hs : S.U.allowed σ) :
      On (Inside (S.U.region σ)) (A _ (pt σ)) :=
    (On.atom (S.inside σ hs)).sub (S.carried σ hs)
  obtain ⟨H,_,he⟩ := S.U.homotopy A (by simp [A,S.project_zero]) hd ha (n+1)
  exact ⟨H z, he _ h hz⟩

lemma lift_boundary {b : Ch X (n+1)} (h : On S.U.allowed b)
    {q : V L (n+1)} (hq : On (fun u ↦ u ∈ (encode S.label b).support) q) :
    d (S.lift _ q) = S.lift _ (boundary q) := by
  have hs : On (fun u ↦ ∃ σ, S.U.allowed σ ∧ tuple S.label σ = u) (encode S.label b) := by
    refine h.map _ fun σ hσ ↦ ?_
    rw [encode_pt]
    exact On.atom ⟨_,hσ,rfl⟩
  rw [expand q]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨σ,hσ,rfl⟩ := hs u (hq _ hu)
  rw [← encode_pt, boundary_encode]
  exact congrArg (fun a ↦ q (tuple S.label σ) • a) (S.commutes (On.atom hσ))

end AScheme

/-! ### The torsion count -/

namespace AScheme
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E}
  [Fintype L] (S : AScheme K.space L)
  (ho : ∀ {j} (σ : Simplex K.space (j+1)), Stars.Ordered σ → S.U.allowed σ)

include ho in
lemma bounded_representative (hf : K.faces.Finite)
    (hm : Fintype.card L ≤ M) (hm' : 2 ≤ M) (x : Tor K.space n) :
    ∃ y : V L (n+1), rep x (S.lift _ y) ∧ ∀ u, |y u| ≤ (↑(M^(n+2)) : ℤ)^2 := by
  obtain ⟨z,b,t,hz,hz',hb',ht,hb⟩ := ordered_relation hf x
  have hc : d z = 0 := by
    apply (smul_eq_zero_iff_right ht.ne').mp
    rw [← map_smul,← hb,dd]
  obtain ⟨p,hp⟩ := S.homologous (hz'.mono ho) hc
  have he : boundary (encode S.label b) = t • encode S.label z := by
    rw [boundary_encode,hb,map_smul]
  have hsize : (encode S.label b).support.card ≤ M^(n+2) := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left hm _
  have hn : n+2 ≤ M^(n+2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm' _)
  obtain ⟨q,hq,hbound⟩ := reduce_matrix boundary ht he hsize
    (fun u _ v ↦ (boundary_bound u v).trans (by exact_mod_cast hn))
  refine ⟨_,rep_sub (rep_sub hz hp) (b := S.lift _ q) ?_,hbound⟩
  rw [S.lift_boundary (hb'.mono ho) hq,map_sub,sub_sub_cancel]

include ho in
theorem torsion_count (hf : K.faces.Finite) (hm : Fintype.card L ≤ M) (hm' : 2 ≤ M) (n : ℕ) :
    Finite (Tor K.space n) ∧
      Nat.card (Tor K.space n) ≤ (2*(M^(n+2))^2+1)^(M^(n+2)) := by
  choose y hy hb using S.bounded_representative ho hf hm hm' (n := n)
  let m := M^(n+2)
  let B := ↥(Finset.Icc (-(m : ℤ)^2) ((m : ℤ)^2))
  let code (x : Tor K.space n) (u : Fin (n+1) → L) : B :=
    ⟨y x u,Finset.mem_Icc.mpr (abs_le.mp (hb x u))⟩
  have hi : Function.Injective code := by
    intro x w he
    have h : y x = y w := Finsupp.ext fun u ↦ congrArg Subtype.val (congrFun he u)
    exact rep_unique (hy x) (h.symm ▸ hy w)
  refine ⟨Finite.of_injective code hi,(Nat.card_le_card_of_injective code hi).trans ?_⟩
  rw [Nat.card_fun, show Nat.card B = _ from box_count m,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.pow_le_pow_left hm _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

include ho in
theorem torsion_bound {Y : Type} [TopologicalSpace Y] (hf : K.faces.Finite)
    (e : ContinuousMap.HomotopyEquiv K.space Y) (hm : Fintype.card L ≤ M) (hm' : 2 ≤ M)
    (n : ℕ) : Finite (Tor Y n) ∧
      Nat.log 2 (Nat.card (Tor Y n)) ≤ (2*(M^(n+2))^2+1)*(M^(n+2)) := by
  obtain ⟨f⟩ := torsion_injection e n
  obtain ⟨hfin,hcard⟩ := S.torsion_count ho hf hm hm' n
  refine ⟨Finite.of_injective f f.injective, ?_⟩
  have he := (Nat.card_le_card_of_injective f f.injective).trans hcard
  apply (Nat.log_mono_right he).trans
  apply (Nat.log_mono_right (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans
  rw [← pow_mul,Nat.log_pow (by decide : 1 < 2)]

end AScheme
end Labels
end SemialgebraicTriangulation.Chains
