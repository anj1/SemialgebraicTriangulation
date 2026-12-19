import Triang.Torsion

/-! Chains of vertex labels. The carrier may have many simplices, but
the reconstruction of a simplex depends only on its ordered list of labels. -/
noncomputable section
open Classical
namespace SemialgebraicTriangulation.Chains
namespace Labels
variable {L X : Type} [TopologicalSpace X] {n : ℕ}

abbrev V (L : Type) (n : ℕ) := (Fin n → L) →₀ ℤ

def tuple (l : X → L) (σ : Simplex X n) (i : Fin n) := l (σ (.single i))
def encode (l : X → L) : Ch X n →ₗ[ℤ] V L n := extend fun σ ↦ pt (tuple l σ)

def boundary : V L (n+1) →ₗ[ℤ] V L n :=
  extend fun u ↦ ∑ i : Fin (n+1), (-1 : ℤ)^i.val • pt (u ∘ i.succAbove)

lemma tuple_face (l : X → L) (σ : Simplex X (n+1)) (i : Fin (n+1)) :
    tuple l (σ.comp (δ i)) = tuple l σ ∘ i.succAbove := by
  funext j
  change l (σ (Convexity.StdSimplex.map i.succAbove (.single j))) = _
  rw [Convexity.StdSimplex.map_single]
  rfl

@[simp] lemma encode_pt (l : X → L) (σ : Simplex X n) :
    encode l (pt σ) = pt (tuple l σ) := ext_pt _ _

lemma boundary_encode (l : X → L) (z : Ch X (n+1)) :
    boundary (encode l z) = encode l (d z) := by
  have e (σ : Simplex X (n+1)) : boundary (encode l (pt σ)) = encode l (d (pt σ)) := by
    simp only [encode_pt,boundary,ext_pt,d_pt,map_sum,map_smul,tuple_face]
  rw [expand z]
  simp only [map_sum,map_smul,e]

lemma boundary_bound (u : Fin (n+1) → L) (v : Fin n → L) :
    |boundary (pt u) v| ≤ (↑(n+1 : ℕ) : ℤ) := by
  rw [boundary,ext_pt,Finsupp.finsetSum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin (n+1), (1 : ℤ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp [pt,Finsupp.single_apply]
      split <;> simp
    _ = _ := by simp

/-- Cones for admissible singular simplices are determined by vertex labels. -/
structure Scheme (X L : Type) [TopologicalSpace X] where
  label : X → L
  U : Carrier X
  inside : ∀ {n} (σ : Simplex X n), U.allowed σ → Inside (U.region σ) σ
  fan : ∀ {n}, (Fin (n+1) → L) → Fan X
  agree : ∀ {n} (σ : Simplex X (n+1)), U.allowed σ → fan (tuple label σ) = U.fan σ

namespace Scheme
variable (S : Scheme X L)

def lift : ∀ n : ℕ, V L n →ₗ[ℤ] Ch X n
  | 0 => extend fun _ ↦ pt ⟨fun x ↦ isEmptyElim x,continuous_of_discreteTopology⟩
  | n+1 => extend fun u ↦ (S.fan u).lift (lift n (boundary (pt u)))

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
    S.project _ (pt σ) = (S.U.fan σ).lift (S.project _ (d (pt σ))) := by
  change S.lift _ (encode S.label (pt σ)) = (S.U.fan σ).lift
    (S.lift _ (encode S.label (d (pt σ))))
  rw [← boundary_encode, encode_pt, lift, ext_pt, S.agree σ h]

lemma projected_faces {σ : Simplex X (n+1)} (h : S.U.allowed σ)
    (ih : ∀ τ : Simplex X n, S.U.allowed τ →
      On (Inside (S.U.region τ)) (S.project _ (pt τ))) :
    On (Inside (S.U.region σ)) (S.project _ (d (pt σ))) := by
  refine On.map (p := fun τ ↦ S.U.allowed τ ∧ S.U.region τ ⊆ S.U.region σ)
    (on_d σ (S.U.face h)) _ ?_
  exact fun τ ht ↦ (ih τ ht.1).mono fun _ hi x ↦ ht.2 (hi x)

lemma carried (σ : Simplex X n) (h : S.U.allowed σ) :
    On (Inside (S.U.region σ)) (S.project _ (pt σ)) := by
  induction n with
  | zero => rw [project_zero,LinearMap.id_apply]; exact On.atom (S.inside σ h)
  | succ n ih =>
    rw [S.project_pt h]
    refine (S.projected_faces h ih).map _ fun τ ht ↦ ?_
    rw [Fan.lift_pt]
    exact On.atom ((S.U.contract h).2 τ ht).2

lemma commutes {z : Ch X (n+1)} (h : On S.U.allowed z) :
    d (S.project _ z) = S.project _ (d z) := by
  induction n with
  | _ =>
    suffices e : ∀ σ : Simplex X (_+1), S.U.allowed σ →
        d (S.project _ (pt σ)) = S.project _ (d (pt σ)) by
      rw [expand z]
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [e _ (h _ hσ)]
    intro σ hσ
    rw [S.project_pt hσ]
    apply Fan.fill
    · first
      | trivial
      | (rename_i n ih
         change d (S.project _ (d (pt σ))) = 0
         rw [ih (on_d σ fun i ↦ (S.U.face hσ i).1),dd,map_zero])
    · exact (S.projected_faces hσ S.carried).mono fun τ ht ↦ ((S.U.contract hσ).2 τ ht).1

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

end Scheme
end Labels
end SemialgebraicTriangulation.Chains
