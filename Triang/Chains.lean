import Triang.Statements
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
Augmented singular chains, indexed by the number of vertices. Keeping the empty
simplex in degree zero lets the cone formula work also on points.
-/
noncomputable section
open Convexity CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace SemialgebraicTriangulation.Chains

abbrev D (n : ℕ) := StdSimplex ℝ (Fin n)
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) := C(D n, X)
abbrev Ch (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℤ

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n m : ℕ}

instance : IsEmpty (D 0) := ⟨fun x ↦ isEmptyElim (Classical.choice x.nonempty)⟩

def pt {A : Type} (a : A) : A →₀ ℤ := Finsupp.single a 1
def extend {A M : Type} [AddCommGroup M] [Module ℤ M] (f : A → M) :
    (A →₀ ℤ) →ₗ[ℤ] M := Finsupp.lift _ _ _ f

@[simp] lemma ext_pt {A M : Type} [AddCommGroup M] [Module ℤ M] (f : A → M) (a : A) :
    extend f (pt a) = f a := by
  exact congrFun ((Finsupp.lift M ℤ A).symm_apply_apply f) a

lemma expand {A : Type} (z : A →₀ ℤ) : z = ∑ a ∈ z.support, z a • pt a := by
  simpa [pt, ← Finsupp.single_smul, Finsupp.sum] using (Finsupp.sum_single z).symm

def On {A : Type} (p : A → Prop) (z : A →₀ ℤ) : Prop := ∀ a ∈ z.support, p a

namespace On
variable {A B : Type} {p q : A → Prop} {z w : A →₀ ℤ}
lemma mono (h : On p z) (hp : ∀ a, p a → q a) : On q z :=
  fun a ha ↦ hp a (h a ha)
lemma zero : On p 0 := by simp [On]
lemma atom {a : A} (ha : p a) : On p (pt a) := by simpa [On, pt]
lemma sub (h : On p z) (h' : On p w) : On p (z - w) := by
  intro a ha
  classical
  rcases Finset.mem_union.mp (Finsupp.support_sub ha) with ha|ha
  · exact h _ ha
  · exact h' _ ha
lemma smul (h : On p z) (r : ℤ) : On p (r • z) :=
  fun a ha ↦ h a (Finsupp.support_smul ha)
lemma sum {ι : Type} {s : Finset ι} {f : ι → A →₀ ℤ}
    (h : ∀ i ∈ s, On p (f i)) : On p (∑ i ∈ s, f i) := by
  intro a ha
  by_contra hn
  apply Finsupp.mem_support_iff.mp ha
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ Finsupp.notMem_support_iff.mp fun hm ↦ hn (h i hi a hm)
lemma map {r : B → Prop} (h : On p z) (f : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (hf : ∀ a, p a → On r (f (pt a))) : On r (f z) := by
  conv => rhs; rhs; rw [expand z]
  rw [map_sum]
  exact sum fun a ha ↦ by rw [map_smul]; exact (hf a (h a ha)).smul _
end On

def δ (i : Fin (n+1)) : C(D n, D (n+1)) :=
  ⟨_, StdSimplex.continuous_map ℝ i.succAbove⟩

def d : Ch X (n+1) →ₗ[ℤ] Ch X n :=
  extend fun σ ↦ ∑ i : Fin (n+1), (-1 : ℤ)^i.val • pt (σ.comp (δ i))

lemma d_pt (σ : Simplex X (n+1)) :
    d (pt σ) = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • pt (σ.comp (δ i)) :=
  ext_pt _ _

lemma on_d {p : Simplex X n → Prop} (σ : Simplex X (n+1))
    (h : ∀ i, p (σ.comp (δ i))) : On p (d (pt σ)) := by
  rw [d_pt]
  exact On.sum fun i _ ↦ (On.atom (h i)).smul _

def push (f : C(X, Y)) : Ch X n →ₗ[ℤ] Ch Y n := extend fun σ ↦ pt (f.comp σ)
@[simp] lemma push_pt (f : C(X, Y)) (σ : Simplex X n) :
    push f (pt σ) = pt (f.comp σ) := ext_pt _ _

lemma push_comp (f : C(Y, Z)) (g : C(X, Y)) (z : Ch X n) :
    push f (push g z) = push (f.comp g) z := by
  rw [expand z]; simp only [map_sum, map_smul, push_pt]; rfl

lemma d_push (f : C(X, Y)) (z : Ch X (n+1)) : d (push f z) = push f (d z) := by
  rw [expand z]; simp only [map_sum, map_smul, push_pt, d_pt]; rfl

/-! The concrete chains and Mathlib's coproduct presentation. -/
abbrev sing (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev R := ModuleCat.of ℤ ℤ
abbrev CC (X : Type) [TopologicalSpace X] := (sing X).chainComplex R

def simpEquiv : (sing X) _⦋n⦌ ≃ Simplex X (n+1) :=
  TopCat.toSSetObjEquiv (TopCat.of X) _

def realize : Ch X (n+1) →ₗ[ℤ] (CC X).X n :=
  extend fun σ ↦ ((sing X).ιChainComplex (R := R) (simpEquiv.symm σ)).hom (1 : ℤ)

def readCh : (CC X).X n ⟶ ModuleCat.of ℤ (Ch X (n+1)) :=
  Sigma.desc fun x : (sing X) _⦋n⦌ ↦ ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℤ _ (pt (simpEquiv x)))

lemma read_ι (x : (sing X) _⦋n⦌) :
    ((sing X).ιChainComplex x ≫ readCh (X := X) (n := n)) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (pt (simpEquiv x))) :=
  Sigma.ι_comp_desc _ _

lemma realize_pt (σ : Simplex X (n+1)) :
    realize (pt σ) = ((sing X).ιChainComplex (R := R) (simpEquiv.symm σ)).hom (1 : ℤ) :=
  ext_pt _ _

lemma read_realize (z : Ch X (n+1)) : readCh.hom (realize z) = z := by
  have aux (x : (sing X) _⦋n⦌) :
      readCh.hom (((sing X).ιChainComplex (R := R) x).hom (1 : ℤ)) = pt (simpEquiv x) := by
    change (((sing X).ιChainComplex x ≫ readCh (X := X) (n := n)).hom (1 : ℤ)) = _
    rw [read_ι]; simp
  rw [expand z]
  simp only [map_sum, LinearMap.map_smul, realize_pt, aux, Equiv.apply_symm_apply]

lemma realize_read (z : (CC X).X n) : realize (readCh.hom z) = z := by
  have h : readCh (X := X) (n := n) ≫ ModuleCat.ofHom realize = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc, read_ι, Category.comp_id]
    apply ModuleCat.hom_ext
    ext1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul, realize_pt, Equiv.symm_apply_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

lemma realize_d (z : Ch X (n+2)) :
    realize (d z) = ((CC X).d (n+1) n).hom (realize z) := by
  suffices h : ∀ σ : Simplex X (n+2),
      realize (d (pt σ)) = ((CC X).d (n+1) n).hom (realize (pt σ)) by
    rw [expand z]; simp only [map_sum, LinearMap.map_smul, h]
  intro σ
  rw [d_pt, map_sum, realize_pt]
  change _ = (((sing X).ιChainComplex (simpEquiv.symm σ) ≫ ((sing X).chainComplex R).d
    (n+1) n).hom (1 : ℤ))
  rw [SSet.ιChainComplex_d, ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, realize_pt, ModuleCat.hom_zsmul]
  rfl

lemma dd (z : Ch X (n+2)) : d (d z) = 0 := by
  cases n with
  | zero =>
    have hs : Subsingleton (Simplex X 0) := ⟨fun f g ↦ by ext x; exact isEmptyElim x⟩
    have h (σ : Simplex X 2) : d (d (pt σ)) = 0 := by
      simp [d_pt, Fin.sum_univ_two, -ContinuousMap.comp_assoc, Subsingleton.elim (α := Simplex X 0)
        ((σ.comp (δ 1)).comp (δ 0)) ((σ.comp (δ 0)).comp (δ 0))]
    rw [expand z]; simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
  | succ n =>
    rw [← read_realize (d (d z)), realize_d, realize_d]
    have h := (CC X).d_comp_d (n+2) (n+1) n
    change readCh.hom (((CC X).d (n+2) (n+1) ≫ (CC X).d (n+1) n).hom (realize z)) = _
    rw [h]; simp

end SemialgebraicTriangulation.Chains
