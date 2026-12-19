import Triang.SingularClasses
import Triang.Retraction

/-! The inclusion of oriented, ordered geometric simplices induces an
isomorphism onto singular homology over ℤ. The proof uses subdivision for
surjectivity and its left inverse on ordered chains for injectivity. -/
noncomputable section
open Geometry
namespace SemialgebraicTriangulation.Chains
variable {n : ℕ}

lemma On.add {A : Type} {p : A → Prop} {z w : A →₀ ℤ} (h : On p z) (h' : On p w) :
    On p (z + w) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha|ha
  · exact h _ ha
  · exact h' _ ha

namespace Stars
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : SimplicialComplex ℝ E}

/-- Ordinary simplicial cycles, oriented by the fixed order of the vertices. -/
def orderedCycles (K : SimplicialComplex ℝ E) (n : ℕ) : Submodule ℤ (cycles K.space n) where
  carrier := {z | On Ordered z.val}
  zero_mem' := On.zero
  add_mem' h g := On.add h g
  smul_mem' r _ h := On.smul h r

def orderedBoundaries (K : SimplicialComplex ℝ E) (n : ℕ) :
    Submodule ℤ (orderedCycles K n) where
  carrier := {z | ∃ b : Ch K.space (n+2), On Ordered b ∧ d b = z.val.val}
  zero_mem' := ⟨0,On.zero,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨b,hb,hb'⟩ ⟨a,ha,ha'⟩
    exact ⟨b+a,hb.add ha,by rw [map_add,hb',ha']; rfl⟩
  smul_mem' := by
    rintro r _ ⟨b,hb,hb'⟩
    exact ⟨r • b,hb.smul _,by rw [map_smul,hb']; rfl⟩

abbrev simplicialHomology (K : SimplicialComplex ℝ E) (n : ℕ) :=
  (orderedCycles K n) ⧸ (orderedBoundaries K n)

def inclusion (K : SimplicialComplex ℝ E) (n : ℕ) :
    orderedCycles K n →ₗ[ℤ] H K.space n := (classOf K.space n).comp (orderedCycles K n).subtype

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

omit [T2Space E] in
/-- Each point and its projected vertex lie in a common contractible carrier.
This handles zero chains even if their augmentation is nonzero. -/
lemma point_boundary (hf : K.faces.Finite) (σ : Simplex K.space 1) :
    ∃ b : Ch K.space 2, d b = pt σ - project K 1 (pt σ) := by
  obtain ⟨v,hv⟩ := cover hf (σ (.single 0))
  have hs : Small star σ := ⟨v,fun x ↦ by rwa [Subsingleton.elim x (.single 0)]⟩
  have hc : d (pt σ - project K 1 (pt σ)) = 0 := by
    rw [map_sub,project_d (On.atom hs),project,LinearMap.id_apply,sub_self]
  have hi : On (Inside (region σ)) (pt σ - project K 1 (pt σ)) :=
    (On.atom (region_self σ)).sub ((project_carried σ hs).mono fun _ ht ↦ ht.1)
  exact ⟨_,(fan (pick σ)).fill hc (hi.mono fun _ ↦ good (pick_mem hs))⟩

lemma ordered_representative (hf : K.faces.Finite) {z : Ch K.space (n+1)} (hz : IsCycle z) :
    ∃ (w : Ch K.space (n+1)) (b : Ch K.space (n+2)), On Ordered w ∧ d b = z - w := by
  rcases hz with rfl|hz
  · have hs : On (Small star) z := by
      intro σ _
      obtain ⟨v,hv⟩ := cover hf (σ (.single 0))
      exact ⟨v,fun x ↦ by rwa [Subsingleton.elim x (.single 0)]⟩
    choose b hb using point_boundary hf
    refine ⟨_,extend b z,ordered_project hs,?_⟩
    rw [expand z]
    simp only [map_sum,map_smul,ext_pt,hb,smul_sub,Finset.sum_sub_distrib]
  · obtain ⟨w,q,hw,hw',hq⟩ := small_cycle (isOpen_star hf) (cover hf) hz
    obtain ⟨p,hp⟩ := homologous hw hw'
    refine ⟨_,q+p,ordered_project hw,?_⟩
    rw [map_add,hq,hp]
    abel

theorem inclusion_surjective (hf : K.faces.Finite) (n : ℕ) :
    Function.Surjective (inclusion K n) := by
  intro x
  obtain ⟨z,rfl⟩ := classOf_surjective _ _ x
  have hz := mem_cycles_iff.mp z.property
  obtain ⟨w,b,hw,hb⟩ := ordered_representative hf hz
  have hc : w ∈ cycles K.space n := by
    rw [mem_cycles_iff]
    rcases hz with hz|hz
    · exact Or.inl hz
    · have he := dd b
      rw [hb,map_sub,hz,zero_sub,neg_eq_zero] at he
      exact Or.inr he
  exact ⟨⟨⟨w,hc⟩,hw⟩, ((classOf_eq z ⟨w,hc⟩).mpr ⟨b,hb⟩).symm⟩

theorem boundaries_eq_ker (hf : K.faces.Finite) (n : ℕ) :
    orderedBoundaries K n = LinearMap.ker (inclusion K n) := by
  ext z
  change (∃ b : Ch K.space (n+2), On Ordered b ∧ d b = z.val.val) ↔
    classOf K.space n z.val = 0
  rw [classOf_zero]
  exact ⟨fun ⟨b,_,hb⟩ ↦ ⟨b,hb⟩,fun ⟨_,hb⟩ ↦ ordered_filling hf z.property hb⟩

/-- Simplicial–singular comparison for finite geometric complexes, in every
ordinary homological degree, via inclusion of the ordered simplices. -/
def comparison (hf : K.faces.Finite) (n : ℕ) :
    simplicialHomology K n ≃ₗ[ℤ] H K.space n :=
  (Submodule.quotEquivOfEq _ _ (boundaries_eq_ker hf n)).trans
    ((inclusion K n).quotKerEquivOfSurjective (inclusion_surjective hf n))

@[simp] theorem comparison_mk (hf : K.faces.Finite) (z : orderedCycles K n) :
    comparison hf n (Submodule.Quotient.mk z) = classOf K.space n z.val := rfl

end Stars
end SemialgebraicTriangulation.Chains
