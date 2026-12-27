module

public import TopComb.Convex.LinealitySpace
public import TopComb.Convex.MatrixPolyhedron
public import TopComb.Convex.PolyhedronRecession

/-!
# Lecture 1: lineality space, recession cone and homogenization

G. M. Ziegler, *Lectures on Polytopes*, Section 1.5, pp. 43–45.

`TopComb.linealitySpace P` is the lineality space of `P`, and `Set.recessionCone ℝ P` is the
recession cone.

The homogenization `homog P` of Definition 1.13 is the union of the set of the vectors `t (1, x)`
with `x ∈ P` and `t > 0` and of the set of the vectors `(0, y)` with `y` in the recession cone. For
a nonempty closed convex set it is the set `Set.homogenization P` of the library, up to the order of
the coordinates. For the empty set the recession cone is the whole space; therefore Propositions
1.12 and 1.14 are stated for nonempty polyhedra.
-/

@[expose] public section

open Set Matrix TopComb
open scoped Pointwise

namespace LecturesOnPolytopes

section Lineality

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Definition 1.11** (p. 43). The lineality space of `P` consists of the vectors `y` with
`x + t y ∈ P` for all `x ∈ P` and all `t`. It consists of the vectors `y` such that `y` and `-y` lie
in the recession cone. -/
theorem definition_1_11 (P : Set E) (y : E) :
    (y ∈ linealitySpace P ↔ ∀ x ∈ P, ∀ t : ℝ, x + t • y ∈ P) ∧
      (y ∈ linealitySpace P ↔ y ∈ recessionCone ℝ P ∧ -y ∈ recessionCone ℝ P) :=
  ⟨Iff.rfl, by rw [← lineal_recessionCone]; exact Iff.rfl⟩

/-- **Splitting off the lineality space** (p. 43). If `P` is nonempty and `U` is a linear complement
of the lineality space of `P`, then `P` is the Minkowski sum of its lineality space and of `P ∩ U`,
and the lineality space of `P ∩ U` is zero. -/
theorem page_43_decomposition {P : Set E} (hP : P.Nonempty) {U : Submodule ℝ E}
    (hU : IsCompl (linealitySpace P) U) :
    P = (linealitySpace P : Set E) + P ∩ U ∧ linealitySpace (P ∩ U) = ⊥ :=
  ⟨eq_linealitySpace_add_inter hU.codisjoint, linealitySpace_inter_eq_bot hP hU⟩

/-- **The lineality space of an H-polyhedron** (p. 43). For a nonempty polyhedron `P(A, z)` in `ℝ^d`
it is the kernel of `A`; it is zero if and only if `A` has rank `d`. -/
theorem page_43_lineality {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {z : Fin m → ℝ}
    (hne : {x | A *ᵥ x ≤ z}.Nonempty) :
    (linealitySpace {x | A *ᵥ x ≤ z} : Set (Fin d → ℝ)) = {x | A *ᵥ x = 0} ∧
      (linealitySpace {x | A *ᵥ x ≤ z} = ⊥ ↔ A.rank = d) := by
  constructor
  · rw [show linealitySpace {x | A *ᵥ x ≤ z} = _ from linealitySpace_halfspacePolyhedron hne]
    rfl
  · have h := linealitySpace_halfspacePolyhedron_eq_bot_iff hne
    rw [Fintype.card_fin] at h
    exact h

end Lineality

section Homogenization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Definition 1.13** (p. 44), the homogenization of `P`: the union of the set of the vectors
`t (1, x)` with `x ∈ P` and `t > 0` and of the set of the vectors `(0, y)` with `y` in the recession
cone of `P`. -/
def homog (P : Set E) : Set (ℝ × E) :=
  {p | ∃ t : ℝ, 0 < t ∧ ∃ x ∈ P, p = t • ((1 : ℝ), x)} ∪
    {p | ∃ y ∈ recessionCone ℝ P, p = (0, y)}

theorem mem_homog_iff_of_pos {P : Set E} {t : ℝ} (ht : 0 < t) {x : E} :
    (t, x) ∈ homog P ↔ t⁻¹ • x ∈ P := by
  constructor
  · rintro (⟨s, hs, w, hw, h⟩ | ⟨y, -, h⟩)
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at h₁ h₂
      subst h₁
      rwa [h₂, inv_smul_smul₀ ht.ne']
    · exact absurd (Prod.ext_iff.1 h).1 ht.ne'
  · exact fun hx => .inl ⟨t, ht, _, hx, by simp [smul_smul, ht.ne']⟩

theorem mem_homog_zero_iff {P : Set E} {y : E} :
    ((0 : ℝ), y) ∈ homog P ↔ y ∈ recessionCone ℝ P := by
  constructor
  · rintro (⟨s, hs, w, hw, h⟩ | ⟨y', hy', h⟩)
    · exact absurd (Prod.ext_iff.1 h).1 (by simpa using hs.ne)
    · rw [show y = y' from (Prod.ext_iff.1 h).2]
      exact hy'
  · exact fun hy => .inr ⟨y, hy, rfl⟩

theorem nonneg_of_mem_homog {P : Set E} {t : ℝ} {x : E} (h : (t, x) ∈ homog P) : 0 ≤ t := by
  rcases h with ⟨s, hs, w, -, h⟩ | ⟨y, -, h⟩
  · rw [show t = s by simpa using (Prod.ext_iff.1 h).1]
    exact hs.le
  · exact (Prod.ext_iff.1 h).1.ge

/-- **Homogenizations are convex cones** (p. 45). For every convex set `P` the homogenization of `P`
is a convex cone, and `P` is its slice `x₀ = 1`. -/
theorem page_45_homogenization {P : Set E} (hP : Convex ℝ P) :
    (∃ C : PointedCone ℝ (ℝ × E), (C : Set (ℝ × E)) = homog P) ∧
      P = {x | ((1 : ℝ), x) ∈ homog P} := by
  have hrec : ∀ (t : ℝ) (x y : E), 0 < t → (t, x) ∈ homog P → y ∈ recessionCone ℝ P →
      (t, x + y) ∈ homog P := fun t x y ht hx hy => by
    rw [mem_homog_iff_of_pos ht] at hx ⊢
    rw [smul_add]
    exact mem_recessionCone.1 hy _ hx _ (inv_nonneg.2 ht.le)
  refine ⟨⟨{ carrier := homog P, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, rfl⟩, ?_⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ hx hy
    rw [Prod.mk_add_mk]
    rcases (nonneg_of_mem_homog hx).eq_or_lt with rfl | hs
    · rcases (nonneg_of_mem_homog hy).eq_or_lt with rfl | ht
      · rw [add_zero, mem_homog_zero_iff]
        exact add_mem (mem_homog_zero_iff.1 hx) (mem_homog_zero_iff.1 hy)
      · rw [zero_add, add_comm]
        exact hrec t y x ht hy (mem_homog_zero_iff.1 hx)
    · rcases (nonneg_of_mem_homog hy).eq_or_lt with rfl | ht
      · rw [add_zero]
        exact hrec s x y hs hx (mem_homog_zero_iff.1 hy)
      · have hst : 0 < s + t := add_pos hs ht
        rw [mem_homog_iff_of_pos hs] at hx
        rw [mem_homog_iff_of_pos ht] at hy
        rw [mem_homog_iff_of_pos hst]
        have h := hP hx hy (div_nonneg hs.le hst.le) (div_nonneg ht.le hst.le)
          (by rw [← add_div, div_self hst.ne'])
        rw [smul_smul, smul_smul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_inv_cancel₀ hs.ne',
          mul_inv_cancel₀ ht.ne', one_div, ← smul_add] at h
        exact h
  · exact .inr ⟨0, zero_mem _, rfl⟩
  · rintro ⟨c, hc⟩ ⟨t, x⟩ hx
    change (c * t, c • x) ∈ homog P
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_mul, zero_smul, mem_homog_zero_iff]
      exact zero_mem _
    · rcases (nonneg_of_mem_homog hx).eq_or_lt with rfl | ht
      · rw [mul_zero, mem_homog_zero_iff]
        exact (recessionCone ℝ P).smul_mem hc.le (mem_homog_zero_iff.1 hx)
      · rw [mem_homog_iff_of_pos ht] at hx
        rw [mem_homog_iff_of_pos (mul_pos hc ht), smul_smul, _root_.mul_inv_rev, mul_assoc,
          inv_mul_cancel₀ hc.ne', mul_one]
        exact hx
  · refine ext fun x => Iff.symm ((mem_homog_iff_of_pos one_pos).trans ?_)
    rw [inv_one, one_smul]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Definition 1.13** (p. 44) and the homogenization of the library. For a nonempty closed convex
set `P`, in particular for a nonempty polyhedron, the homogenization is the closure of the cone over
`P × {1}`, up to the order of the coordinates. -/
theorem definition_1_13 {P : Set E} (hP : Convex ℝ P) (hne : P.Nonempty) (hclosed : IsClosed P)
    (t : ℝ) (x : E) : (t, x) ∈ homog P ↔ (x, t) ∈ homogenization P := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact iff_of_false (fun h => ht.not_ge (nonneg_of_mem_homog h))
      fun h => ht.not_ge (homogenization_height_nonneg h)
  · rw [mem_homog_zero_iff, hP.mem_homogenization_zero_iff hne hclosed]
  · rw [mem_homog_iff_of_pos ht, hP.mem_homogenization_pos_iff hclosed ht]

variable [T2Space E] [FiniteDimensional ℝ E]

/-- **Proposition 1.12(ii)** (p. 44). For a nonempty finite set `V` and a finite set `Y`, the
recession cone of `conv V + cone Y` is `cone Y`. -/
theorem proposition_1_12_ii {V : Finset E} (hV : V.Nonempty) (Y : Finset E) :
    recessionCone ℝ (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (Y : Set E) : Set E)) =
      PointedCone.hull ℝ (Y : Set E) :=
  recessionCone_convexHull_add_hull hV Y

/-- **Proposition 1.14(ii)** (p. 45). For a nonempty finite set `V` and a finite set `Y`, the
homogenization of `conv V + cone Y` is the cone generated by the vectors `(1, v)` with `v ∈ V` and
`(0, y)` with `y ∈ Y`. -/
theorem proposition_1_14_ii {V : Finset E} (hV : V.Nonempty) (Y : Finset E) :
    homog (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (Y : Set E) : Set E)) =
      PointedCone.hull ℝ ((fun v => ((1 : ℝ), v)) '' (V : Set E) ∪
        (fun y => ((0 : ℝ), y)) '' (Y : Set E)) := by
  have hP : IsVPolyhedron (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (Y : Set E) : Set E)) :=
    ⟨V, Y, rfl⟩
  ext ⟨t, x⟩
  rw [definition_1_13 hP.convex ((convexHull_nonempty_iff.2 hV).add ⟨0, zero_mem _⟩) hP.isClosed,
    homogenization_convexHull_add_hull hV]
  exact prodMk_mem_hull_iff.symm

end Homogenization

end LecturesOnPolytopes
