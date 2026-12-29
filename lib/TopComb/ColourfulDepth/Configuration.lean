module

public import TopComb.ColourfulDepth.Perturb
public import TauCeti.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Regular configurations

The `d+1` points of each balanced class are affinely independent. Every transversal
and every transversal with one vector replaced by the ray direction has all its
`d`-subtuples linearly independent.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function Subdivisions
open scoped Classical

variable {d : ℕ} {q : Data d} {F : Row d}

theorem Regular.frame (h : Regular q) (e : Idx d → Label d) (he : Injective e) :
    Frame (q ∘ e) :=
  fun i => h ⟨e ∘ i.succAbove, he.comp Fin.succAbove_right_injective⟩

theorem Regular.row (h : Regular q) (i : Idx d) : Frame (rows q i) :=
  h.frame (fun j => some (i,j)) (fun _ _ he => by simpa using he)

theorem Regular.rainbow (h : Regular q) (x : Tuple (d+1)) :
    Frame (rainbow (rows q) x) :=
  h.frame (fun i => some (i,x i)) (fun _ _ he => congrArg Prod.fst (Option.some.inj he))

theorem Regular.replace (h : Regular q) (x : Tuple (d+1)) (j : Idx d) :
    Frame (update (ColourfulDepth.rainbow (rows q) x) j (q none)) := by
  let e (i : Idx d) : Label d := if i = j then none else some (i,x i)
  have hi : Injective e := by
    intro i k he
    by_cases h1 : i = j <;> by_cases h2 : k = j <;> simp [e, h1, h2] at he ⊢
    exact he.1
  have hh : update (ColourfulDepth.rainbow (rows q) x) j (q none) = q ∘ e := by
    funext i
    by_cases h1 : i = j
    · simp [h1,e]
    simp [ColourfulDepth.rainbow, rows, e, h1]
  rw [hh]
  exact h.frame e hi

theorem Regular.oct (h : Regular q) : Oct univ (system (rows q)) :=
  octahedron (q none) h.rainbow h.replace

theorem Balanced.hit (h : Balanced q) (i : Idx d) : Hit (rows q i) :=
  mem_convexHull_range_iff.mpr (let ⟨w, hw, _⟩ := h i; ⟨w, hw⟩)

theorem Frame.affine (h : Frame F) (hh : Hit F) : AffineIndependent ℝ F := by
  obtain ⟨w, hw⟩ := mem_convexHull_range_iff.mp hh
  rw [affineIndependent_iff_of_fintype]
  intro u hu he i
  rw [Finset.weightedVSub_eq_linear_combination (s := univ) hu] at he
  obtain ⟨v, hv⟩ := h.direction
  have hwt : w = fun i => w 0 * v i := by
    apply h.unique (i := 0) (by simp [hv.first])
    simp only [mul_smul, ← smul_sum, hw.sum_smul, hv.ker, smul_zero]
  have hw' : w 0 ≠ 0 := by
    intro h0
    have e : w = 0 := by funext j; simpa [h0] using congrFun hwt j
    have := hw.sum_eq
    simp [e] at this
  let t := u 0 / w 0
  have hx : u = fun j => t * w j := by
    apply h.unique (i := 0) (div_mul_cancel₀ _ hw').symm
    simp only [mul_smul, ← smul_sum, hw.sum_smul, he, smul_zero]
  rw [hx, ← mul_sum, hw.sum_eq, mul_one] at hu
  rw [hx]
  simp [hu]

theorem Regular.interior (h : Regular q) (hb : Balanced q) (i : Idx d) :
    (0 : Point d) ∈ interior (convexHull ℝ (Set.range (rows q i))) := by
  obtain ⟨w, hw, hw'⟩ := hb i
  have ha := (h.row i).affine (hb.hit i)
  have ht := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Idx])
  have hi := (mem_intrinsicInterior_convexHull_iff (C := univ)).mpr
    ⟨w, hw, fun j => iff_of_true (hw' j).ne' (mem_univ _)⟩
  rw [coe_univ, Set.image_univ, TauCeti.mem_intrinsicInterior_iff_eventually,
    affineSpan_convexHull, ht] at hi
  exact mem_interior_iff_mem_nhds.mpr (hi.2.mono fun _ hy => hy (AffineSubspace.mem_top _ _ _))

end TopComb.ColourfulDepth
