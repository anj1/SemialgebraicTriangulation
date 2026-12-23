import Triang.Statements
import Triang.Triple
import Triang.Motion

/-! The selector space. The large piece is a sphere, with the marked
base as an equator. Off that sphere each of eight tags selects a single
row or column of the same array. -/
noncomputable section
open Classical Set Filter Topology
namespace SemialgebraicTriangulation.Lower.Triple
open Quadratic

abbrev Slot := Fin 4 × Bool
abbrev Label (r : ℕ) := Slot → Fin r
abbrev Tags (r : ℕ) := Slot → RSpace r
abbrev Table (k r : ℕ) := Fin r → Fin r → Fin k
abbrev State (k r : ℕ) := RSpace k × ℝ × ℝ × ℝ × ℝ × Tags r

variable {k r : ℕ}

def tag (t : ℝ) (l : Label r) : Tags r := fun s i ↦ if i = l s then t else 0

def OneHot (t : ℝ) (u : Tags r) : Prop :=
  (∀ s, ∑ i, u s i = t) ∧ ∀ s i, u s i * (t - u s i) = 0

lemma tag_hot (t : ℝ) (l : Label r) : OneHot t (tag t l) := by
  constructor
  · intro s; simp [tag]
  intro s i; unfold tag; split <;> simp

lemma OneHot.zero {u : Tags r} (h : OneHot 0 u) : u = 0 := by
  funext s i
  simpa using h.2 s i

lemma OneHot.exists_tag {t : ℝ} {u : Tags r} (h : OneHot t u) (hn : t ≠ 0) :
    ∃ l, u = tag t l := by
  have ex (s) : ∃ i, u s i ≠ 0 := by
    by_contra! he
    exact hn ((h.1 s).symm.trans (Finset.sum_eq_zero fun i _ ↦ he i))
  choose l hl using ex
  refine ⟨l,?_⟩
  funext s i
  unfold tag
  split_ifs with hi
  · subst i; exact (sub_eq_zero.mp ((mul_eq_zero.mp (h.2 s _)).resolve_left (hl s))).symm
  exact unique_tag (fun j ↦ by rw [h.1]; exact h.2 s j) (hl s) i hi

variable (L : Table k r)

def row (x : RSpace k) (u : Tags r) (a : Fin 4) (j : Fin r) :=
  ∑ i, u (a,false) i * x (L i j)

def readout (x : RSpace k) (u : Tags r) (a : Fin 4) :=
  ∑ j, u (a,true) j * row L x u a j

def index (l : Label r) (a : Fin 4) := L (l (a,false)) (l (a,true))

def Test (x : RSpace k) (l : Label r) :=
  Mark x (index L l 0) (index L l 1) (index L l 2) (index L l 3)

lemma row_tag (x : RSpace k) (l : Label r) (t a j) :
    row L x (tag t l) a j = t * x (L (l (a,false)) j) := by
  simp [row,tag,ite_mul]

lemma read_tag (x : RSpace k) (l : Label r) (t a) :
    readout L x (tag t l) a = t^2 * x (index L l a) := by
  simp only [readout,row_tag]
  simp [tag,ite_mul,index]; ring

def check (A : RSpace 4) := G (A 0) (A 1) (A 2) (A 3)

lemma check_tag (x : RSpace k) (l : Label r) (t) :
    check (readout L x (tag t l)) = 0 ↔ t = 0 ∨ Test L x l := by
  have he : check (readout L x (tag t l)) =
      t^6 * G (x (index L l 0)) (x (index L l 1)) (x (index L l 2)) (x (index L l 3)) := by
    simp only [check,read_tag,G]; ring
  rw [he,mul_eq_zero,pow_eq_zero_iff (by decide : 6 ≠ 0)]
  rfl

def valid (x : RSpace k) (z w t y : ℝ) (u : Tags r) : Prop :=
  energy x + z^2 + w^2 = 1 ∧ t^2 + y^2 = t ∧ t*z = 0 ∧ t*w = 0 ∧
  OneHot t u ∧ check (readout L x u) = 0

def model : Set (State k r) :=
  {p | valid L p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2}

lemma main_mem (x : RSpace k) (z w : ℝ) (h : energy x + z^2 + w^2 = 1) :
    (x,z,w,0,0,0) ∈ model L := by
  simp [model,valid,h,OneHot,check,G,readout]

lemma side_mem (x : RSpace k) (l : Label r) (hx : energy x = 1) (hl : Test L x l)
    (t y : ℝ) (ht : t^2+y^2=t) : (x,0,0,t,y,tag t l) ∈ model L :=
  ⟨by simpa using hx,ht,mul_zero _,mul_zero _,tag_hot _ _,(check_tag L x l t).mpr (.inr hl)⟩

/-- Optional hemisphere cuts keep all the poles and one arc per mark. -/
def region (b : Bool) (L : Table k r) : Set (State k r) :=
  {p | p ∈ model L ∧ (b = true → p.2.2.1 ≤ 0 ∧ 0 ≤ p.2.2.2.2.1)}

abbrev Space (b : Bool) (L : Table k r) := ↥(region b L)
variable {b : Bool}
variable {L}
def time (p : Space b L) := p.val.2.2.2.1
def baseX (p : Space b L) := p.val.1
def codes (p : Space b L) := p.val.2.2.2.2.2
def height (p : Space b L) := p.val.2.2.2.2.1

lemma info (p : Space b L) :
    valid L (baseX p) p.val.2.1 p.val.2.2.1 (time p) (height p) (codes p) := p.property.1

lemma side (p : Space b L) (h : time p ≠ 0) :
    p.val.2.1 = 0 ∧ p.val.2.2.1 = 0 ∧ energy (baseX p) = 1 ∧
    ∃ l, codes p = tag (time p) l ∧ Test L (baseX p) l := by
  obtain ⟨he,_,hz,hw,hu,hc⟩ := info p
  obtain ⟨l,hl⟩ := hu.exists_tag h
  rw [hl,check_tag] at hc
  have a := (mul_eq_zero.mp hz).resolve_left h
  have b := (mul_eq_zero.mp hw).resolve_left h
  exact ⟨a,b,by simpa [a,b] using he,l,hl,hc.resolve_left h⟩

lemma time_ct : Continuous (time (b := b) (L := L)) := by unfold time; fun_prop
lemma base_ct : Continuous (baseX (b := b) (L := L)) := by unfold baseX; fun_prop
lemma codes_ct : Continuous (codes (b := b) (L := L)) := by unfold codes; fun_prop
lemma height_ct : Continuous (height (b := b) (L := L)) := by unfold height; fun_prop

lemma main_eq (p : Space b L) (h : time p = 0) :
    p.val = (baseX p,p.val.2.1,p.val.2.2.1,0,0,0) := by
  obtain ⟨_,he,_,_,hu,_⟩ := info p
  rw [h] at he hu
  have hy : height p = 0 := by nlinarith
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext h (Prod.ext hy hu.zero))))

/-- Each nonzero tag stays in the same position throughout a motion. -/
lemma stable (p : ℝ → Space b L) (cp : Continuous p) (hn : ∀ t, time (p t) ≠ 0)
    (l : Label r) (hl : codes (p 0) = tag (time (p 0)) l) (a : ℝ) :
    codes (p a) = tag (time (p a)) l := by
  funext s i
  let u (t : ℝ) := codes (p t) s i / time (p t)
  have cu : Continuous u :=
    ((continuous_apply i).comp ((continuous_apply s).comp (codes_ct.comp cp))).div
      (time_ct.comp cp) hn
  have hu (t) : u t ∈ ({0,1} : Set ℝ) := by
    rcases mul_eq_zero.mp ((info (p t)).2.2.2.2.1.2 s i) with h|h
    · simp [u,h]
    · simp [u,← sub_eq_zero.mp h,div_self (hn t)]
  have he := constant_of_finite cu (finite_singleton 1 |>.insert 0) hu a 0
  unfold u at he
  rw [hl,div_eq_div_iff (hn a) (hn 0)] at he
  apply mul_right_cancel₀ (hn 0)
  rw [he]
  unfold tag; split <;> ring

end SemialgebraicTriangulation.Lower.Triple
