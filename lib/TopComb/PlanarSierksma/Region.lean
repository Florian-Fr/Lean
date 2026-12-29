module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The depth region of seven points in the plane

In arXiv:2604.18485, Lemma 1, the depth region is the intersection
of the convex hulls obtained by discarding two points. Three such hulls
have a common input point. Along a nondegenerate boundary segment the
exterior half-plane contains at most two input points.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset Filter Topology

/-- Twice the oriented area in the complex plane. -/
def area (a b z : ℂ) : ℝ :=
  (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re)

variable {x a b c z : ℂ}

theorem swap (a b z : ℂ) : area b a z = -area a b z := by unfold area; ring
theorem rot (a b z : ℂ) : area b z a = area a b z := by unfold area; ring
theorem add_area (a b c z : ℂ) :
    area a b z + area b c z + area c a z = area a b c := by unfold area; ring

@[simp] theorem area_self (a b : ℂ) : area a b a = 0 := by simp [area]
@[simp] theorem area_self' (a b : ℂ) : area a b b = 0 := by unfold area; ring
@[simp] theorem area_eq (a b : ℂ) : area a a b = 0 := by simp [area]

theorem area_line (a b x y : ℂ) (r : ℝ) :
    area a b (x + r • (y - x)) = (1-r) * area a b x + r * area a b y := by
  simp [area]
  ring

theorem area_cont (a b : ℂ) : Continuous (area a b) := by unfold area; fun_prop

theorem convex_side (a b : ℂ) : Convex ℝ {z | 0 ≤ area a b z} := by
  intro x hx y hy r s hr hs h
  change 0 ≤ area a b x at hx
  change 0 ≤ area a b y at hy
  change 0 ≤ area a b _
  rw [show r • x + s • y = x + s • (y - x) by rw [show r = 1-s by linarith]; module,
    area_line,show 1-s = r by linarith]
  exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)

theorem triangle {K : Set ℂ} (hk : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h : 0 < area a b c) (h₁ : 0 ≤ area a b z) (h₂ : 0 ≤ area b c z)
    (h₃ : 0 ≤ area c a z) : z ∈ K := by
  have he : area a b c • z = area b c z • a + area c a z • b + area a b z • c := by
    apply Complex.ext <;> simp [area] <;> ring
  have e := hk.sum_mem (t := univ) (z := ![a,b,c])
    (w := ![area b c z / area a b c, area c a z / area a b c, area a b z / area a b c])
    (by simp [Fin.forall_fin_succ, div_nonneg, h₁, h₂, h₃, h.le])
    (by
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Finset.univ_eq_empty,
        sum_empty, add_zero, ← add_div]
      exact (div_eq_one_iff_eq h.ne').mpr (by linarith [add_area a b c z]))
    (by simp [Fin.forall_fin_succ,ha,hb,hc])
  simpa only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, sum_empty, add_zero, ← add_assoc,
    div_eq_inv_mul, mul_smul, ← smul_add, ← he, inv_smul_smul₀ h.ne'] using e

/-- A point giving positive orientation with a nondegenerate segment. -/
theorem left_point (h : a ≠ b) : ∃ z, 0 < area a b z := by
  refine ⟨a + Complex.I * (b-a),?_⟩
  have h' : 0 < (b.re - a.re)^2 + (b.im - a.im)^2 :=
    by
      by_cases he : b.re = a.re
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
          fun hz => h (Complex.ext he (sub_eq_zero.mp hz)).symm)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)
  simp [area]
  linarith

theorem line_through {u v : ℂ} (h : a ≠ b)
    (hu : area a b u = 0) (hv : area a b v = 0) (hx : area a b x = 0) :
    area u v x = 0 := by
  have h₀ : b.re - a.re ≠ 0 ∨ b.im - a.im ≠ 0 := by
    by_contra! hn
    exact h (Complex.ext (sub_eq_zero.mp hn.1) (sub_eq_zero.mp hn.2)).symm
  unfold area at *
  rcases h₀ with h₀ | h₀
  · refine (mul_eq_zero.mp ?_).resolve_left h₀
    linear_combination (v.re-u.re) * hx - (x.re-u.re) * hv + (x.re-v.re) * hu
  · refine (mul_eq_zero.mp ?_).resolve_left h₀
    linear_combination (v.im-u.im) * hx - (x.im-u.im) * hv + (x.im-v.im) * hu

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}

/-- The hull left by removing the indices in `s`. -/
def keep (p : ι → ℂ) (s : Finset ι) := convexHull ℝ (p '' {i | i ∉ s})

/-- Depth at least three, expressed by deletion of pairs. -/
def core (p : ι → ℂ) := ⋂ s ∈ univ.powersetCard 2, keep p s

omit [Fintype ι] [DecidableEq ι] in
theorem kept {s : Finset ι} {i : ι} (hi : i ∉ s) : p i ∈ keep p s :=
  subset_convexHull ℝ _ ⟨i,hi,rfl⟩

omit [DecidableEq ι] in
theorem convex_core (p : ι → ℂ) : Convex ℝ (core p) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_convexHull _ _

omit [DecidableEq ι] in
theorem mem_core (hz : z ∈ core p) {s : Finset ι} (hs : #s = 2) :
    z ∈ keep p s := Set.mem_iInter₂.mp hz _ (mem_powersetCard.mpr ⟨subset_univ _,hs⟩)

theorem omitted (hn : Fintype.card ι = 7) {F : Finset (Finset ι)}
    (hF : ∀ s ∈ F, #s = 2) (h : #F ≤ 3) : ∃ i, ∀ s ∈ F, i ∉ s := by
  have hl : #(F.biUnion id) < #(@univ ι _) := calc
    _ ≤ ∑ s ∈ F, #(id s) := card_biUnion_le
    _ = #F * 2 := by rw [sum_congr rfl (show ∀ s ∈ F, #(id s) = 2 from hF)]; simp
    _ < _ := by rw [card_univ,hn]; omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨i, by simpa using hi⟩

theorem nonempty_core (p : ι → ℂ) (hn : Fintype.card ι = 7) : (core p).Nonempty := by
  refine Convex.helly_theorem' (F := keep p) (𝕜 := ℝ) (fun _ _ => convex_convexHull _ _) ?_
  intro F hF h
  obtain ⟨i,hi⟩ := omitted hn (fun s hs => (mem_powersetCard.mp (hF hs)).2)
    (by simpa using h)
  exact ⟨p i,Set.mem_iInter₂.mpr fun s hs => kept (hi s hs)⟩

end TopComb.PlanarSierksma
