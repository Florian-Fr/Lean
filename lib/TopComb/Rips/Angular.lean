module

public import TopComb.Index.DoubleCover
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import TopComb.Index.Antipodal

@[expose] public section

/-!
# The angular metric on the sphere

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Angular.lean`.
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Rips
open Examples InnerProductGeometry
variable {d : ℕ}
abbrev S := Sphere
def θ (x y : S d) := angle x.val y.val
theorem unit (x : S d) : ‖x.val‖ = 1 := by simp
theorem nz (x : S d) : x.val ≠ 0 := by intro h; simpa [h] using unit x
theorem angle_formula (x y : S d) : θ x y = Real.arccos (inner ℝ x.val y.val) := by
  simp [θ,angle]
theorem comm (x y : S d) : θ x y = θ y x := angle_comm _ _
@[simp] theorem self (x : S d) : θ x x = 0 := angle_self (nz x)
theorem neg_left (x y : S d) : θ (-x) y = Real.pi - θ x y := angle_neg_left _ _
theorem neg_right (x y : S d) : θ x (-y) = Real.pi - θ x y := angle_neg_right _ _
theorem neg_both (x y : S d) : θ (-x) (-y) = θ x y := angle_neg_neg _ _
theorem triangle (x y z : S d) : θ x z ≤ θ x y + θ y z := angle_le_angle_add_angle _ _ _
theorem cont (x : S d) : Continuous (θ x) := by
  rw [show θ x = fun y => Real.arccos (inner ℝ x.val y.val) from funext (angle_formula x)]
  fun_prop

def rep (x : RP d) := ((projectiveDoubleCover d).onto x).choose
theorem rep_proj (x : RP d) : projection d (rep x) = x := ((projectiveDoubleCover d).onto x).choose_spec
theorem rep_of (x : S d) : rep (projection d x) = x ∨ rep (projection d x) = -x :=
  (projectiveDoubleCover d).fiber _ _ (rep_proj _)

def sep (x y : S d) := min (θ x y) (θ x (-y))
def pdist (x y : RP d) := sep (rep x) (rep y)
theorem sep_flip (x y : S d) : sep x (-y) = sep x y := by simp [sep,min_comm]
theorem sep_neg (x y : S d) : sep (-x) y = sep x y := by rw [sep,neg_both,neg_left,← neg_right,min_comm]; rfl
theorem pdist_proj (x y : S d) : pdist (projection d x) (projection d y) = sep x y := by
  rcases rep_of x with h|h <;> rcases rep_of y with h'|h' <;> simp only [pdist,h,h',sep_neg,sep_flip]
theorem pdist_self (x : RP d) : pdist x x ≤ 0 := le_trans (min_le_left _ _) (self _).le

theorem finite_net (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ T : Finset (S d), ∀ x, ∃ y ∈ T, θ y x < ε := by
  let U (y : S d) := {x | θ y x < ε}
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U
    (fun y => isOpen_lt (cont y) continuous_const)
    (fun x _ => mem_iUnion.mpr ⟨x,by simpa [U]⟩)
  refine ⟨T,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨i,hi,hx⟩

def Packed (δ : ℝ) (C : Finset (RP d)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ ≤ pdist x y
def Covers (ε : ℝ) (C : Finset (RP d)) := ∀ x, ∃ y ∈ C, pdist x y < ε
def sizes (d : ℕ) (P : Finset (RP d) → Prop) := {n | ∃ T, P T ∧ T.card = n}
def packing (d : ℕ) (δ : ℝ) := sSup (sizes d (Packed δ))
def covering (d : ℕ) (ε : ℝ) := sInf (sizes d (Covers ε))

theorem packed_bdd (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : BddAbove (sizes d (Packed δ)) := by
  classical
  obtain ⟨T,hT⟩ := finite_net d (half_pos hδ)
  choose f hf he using hT
  refine ⟨T.card,?_⟩
  rintro _ ⟨C,hC,rfl⟩
  let g := fun x : RP d => f (rep x)
  have hi : Set.InjOn g (↑C : Set (RP d)) := by
    intro x hx y hy eq
    by_contra hn
    have hh := (hC _ hx _ hy hn).trans (min_le_left _ _)
    have tri := triangle (rep x) (g x) (rep y)
    have h1 := he (rep x)
    have h2 := he (rep y)
    change θ (g y) (rep y) < δ/2 at h2
    change θ (g x) (rep x) < δ/2 at h1
    rw [← eq] at h2
    rw [comm] at h1
    linarith
  rw [← Finset.card_image_iff.mpr hi]
  exact Finset.card_le_card (by rintro _ hy; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy; exact hf _)

theorem packing_attained (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : Finset (RP d), Packed δ C ∧ C.card = packing d δ :=
  Nat.sSup_mem (s := sizes d (Packed δ)) ⟨0,∅,by simp [Packed],rfl⟩ (packed_bdd d hδ)

theorem covering_attained (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : Finset (RP d), Covers ε C ∧ C.card = covering d ε := by
  classical
  obtain ⟨T,hT⟩ := finite_net d hε
  have h : Covers ε (T.image (projection d)) := by
    intro x
    obtain ⟨y,hy,he⟩ := hT (rep x)
    refine ⟨projection d y,Finset.mem_image_of_mem _ hy,?_⟩
    rw [← rep_proj x,pdist_proj]
    rw [comm] at he
    exact (min_le_left _ _).trans_lt he
  exact Nat.sInf_mem (s := sizes d (Covers ε)) ⟨_,_,h,rfl⟩

theorem packing_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < packing d δ := by
  obtain ⟨x⟩ := sphere_nonempty d
  exact le_csSup (packed_bdd d hδ) ⟨{projection d x},by simp [Packed],by simp⟩
end Rips

end TopComb
