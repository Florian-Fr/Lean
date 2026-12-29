module

public import TopComb.Subdivisions.Representation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Positive dependences and affine lines of coefficients

For a tuple of `d+1` vectors with all `d`-subtuples independent, each fibre of the
linear combination map is a line. The locus where a particular coefficient vanishes
consists of just one point of the line.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function Subdivisions

/-- The vector space of real coordinate vectors in dimension `d`. -/
abbrev Point (d : ℕ) := Fin d → ℝ
/-- Index set of colours and also of points within a colour class. -/
abbrev Idx (d : ℕ) := Fin (d+1)
/-- A tuple of `d+1` vectors. -/
abbrev Row (d : ℕ) := Idx d → Point d

variable {d : ℕ} {F : Row d} {i j : Idx d} {s t : Idx d → ℝ}

/-- Every deletion of one vector gives an independent tuple. -/
def Frame (F : Row d) : Prop := ∀ i : Idx d, LinearIndependent ℝ (F ∘ i.succAbove)

/-- The origin lies in the convex hull of the tuple. -/
def Hit (F : Row d) : Prop := (0 : Point d) ∈ convexHull ℝ (Set.range F)

theorem Frame.unique (hf : Frame F) (hi : s i = t i)
    (h : ∑ k, s k • F k = ∑ k, t k • F k) : s = t := by
  have h0 : ∑ k, (s k - t k) • F k = 0 := by
    simp only [sub_smul, sum_sub_distrib, h, sub_self]
  rw [Fin.sum_univ_succAbove _ i, hi, sub_self, zero_smul, zero_add] at h0
  have h1 := Fintype.linearIndependent_iff.mp (hf i)
    (fun k => s (i.succAbove k) - t (i.succAbove k)) h0
  funext k
  by_cases hk : k = i
  · exact hk ▸ hi
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
  exact sub_eq_zero.mp (h1 l)

theorem Frame.solve (hf : Frame F) (i : Idx d) (a : ℝ) (w : Point d) :
    ∃ s : Idx d → ℝ, s i = a ∧ ∑ k, s k • F k = w := by
  let B := basisOfLinearIndependentOfCardEqFinrank' _ (hf i)
    (by simp [Point])
  let u := w - a • F i
  refine ⟨Fin.insertNth (α := fun _ => ℝ) i a (B.repr u), Fin.insertNth_apply_same .., ?_⟩
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  have he : ∑ k : Fin d, B.repr u k • F (i.succAbove k) = u := by
    simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank', comp_apply] using
      B.sum_repr u
  rw [he]
  exact add_sub_cancel _ _

/-- A relation with no vanishing coefficient, normalized at the first index. -/
structure Direction (F : Row d) (u : Idx d → ℝ) : Prop where
  first : u 0 = 1
  ker : ∑ i, u i • F i = 0
  ne : ∀ i, u i ≠ 0

theorem Frame.direction (hf : Frame F) : ∃ u, Direction F u := by
  obtain ⟨u, hu, he⟩ := hf.solve 0 1 0
  refine ⟨u, hu, he, fun i hi => ?_⟩
  have h : u = 0 := hf.unique (i := i) hi
    (by simpa only [Pi.zero_apply, zero_smul, sum_const_zero] using he)
  simp [h] at hu

theorem Direction.hit_iff {u} (hu : Direction F u) (hf : Frame F) :
    Hit F ↔ ∀ i, 0 < u i := by
  rw [Hit, mem_convexHull_range_iff]
  constructor
  · rintro ⟨s, hs⟩
    have h : s = fun i => s 0 * u i := by
      apply hf.unique (i := 0) (by simp [hu.first])
      simp only [mul_smul, ← smul_sum, hs.sum_smul, hu.ker, smul_zero]
    have hp : 0 < s 0 := by
      apply lt_of_le_of_ne (hs.nonneg 0)
      intro he
      have e : s = 0 := by funext i; simpa [← he] using congrFun h i
      have := hs.sum_eq
      simp [e] at this
    intro i
    have h' := hs.nonneg i
    rw [congrFun h i] at h'
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h' hp) (hu.ne i).symm
  · intro h
    have hs : 0 < ∑ i, u i := sum_pos (fun i _ => h i) univ_nonempty
    refine ⟨fun i => (∑ j, u j)⁻¹ * u i, fun i => mul_nonneg (inv_pos.mpr hs).le (h i).le,
      ?_, ?_⟩
    · rw [← mul_sum, inv_mul_cancel₀ hs.ne']
    simp only [mul_smul, ← smul_sum, hu.ker, smul_zero]

end TopComb.ColourfulDepth
