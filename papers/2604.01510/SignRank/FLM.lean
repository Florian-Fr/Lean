module

public import TopologicalFLM.PolytopeFLM
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The Figiel–Lindenstrauss–Milman theorem

Theorem 38 of arXiv:2604.01510 (Figiel–Lindenstrauss–Milman, cited): there is an absolute
constant `c > 0` such that every centrally symmetric polytope `P ⊆ ℝ^d` with `N` vertices and `M`
facets satisfies `d ≤ c log N log M`.

A polytope is a compact convex set with finitely many extreme points (`TopologicalFLM.vertices`),
symmetric about the origin and with the origin in its interior, so of dimension `d`. Its facets
are its maximal faces exposed by linear functionals, each recorded by its vertex set
(`TopologicalFLM.Radial.Face`), as in arXiv:2609.10402.

* `theorem_38`: the printed statement, for `ℝ^d = EuclideanSpace ℝ (Fin d)`, with `c = 8`.
* `theorem_38_explicit`: `dim E ≤ 8 log N log M` in every finite-dimensional real normed space.

The proof starts from `TopologicalFLM.Ball.polytope_flm`, the bound `d ≤ 4 log N log M` for a
polytope in dimension `d + 1`. A polytope of dimension at least `1` has at least two vertices
(`two_le_ncard_vertices`: a vertex `x` and `-x ≠ x`) and at least two facets
(`two_le_ncard_facets`: a facet through `x` and one through `-x`, which differ), so
`log N log M ≥ (log 2)² ≥ 1/4` and `d + 1 ≤ 4 log N log M + 1 ≤ 8 log N log M`.
-/

noncomputable section
open Set Module

namespace SignRank
open TopologicalFLM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertices of a polytope symmetric about the origin are symmetric. -/
theorem neg_mem_vertices {P : Set E} (hs : ∀ x ∈ P, -x ∈ P) {x : E} (hx : x ∈ vertices P) :
    -x ∈ vertices P := by
  have eq : (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' P = P :=
    Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hs y hy)
      (fun y hy => ⟨-y, hs y hy, neg_neg y⟩)
  change -x ∈ P.extremePoints ℝ
  rw [← eq, ← image_extremePoints]
  exact ⟨x, hx, rfl⟩

/-- A polytope with the origin in its interior, in a nonzero space, does not have the origin as a
vertex. -/
theorem ne_zero_of_mem_vertices [Nontrivial E] {P : Set E} (hc : IsCompact P) (hv : Convex ℝ P)
    (hs : ∀ x ∈ P, -x ∈ P) (ho : 0 ∈ interior P) {x : E} (hx : x ∈ vertices P) : x ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨t, ht, hp, -⟩ := Radial.radial hc hv ho y hy
  have mid : (0 : E) ∈ openSegment ℝ (t • y) (-(t • y)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  exact (smul_ne_zero ht.ne' hy) ((mem_extremePoints_iff_left.mp hx).2 _ hp _ (hs _ hp) mid)

theorem vertices_nonempty {P : Set E} (hc : IsCompact P) (hv : Convex ℝ P)
    (ho : 0 ∈ interior P) (hf : (vertices P).Finite) : (vertices P).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h0 : (0 : E) ∈ P := interior_subset ho
  rw [← finite_hull P hc hv hf, h, convexHull_empty] at h0
  exact h0

/-- A vertex `x` of a polytope symmetric about the origin, with `-x` also a vertex. -/
theorem exists_vertex [Nontrivial E] {P : Set E} (hc : IsCompact P) (hv : Convex ℝ P)
    (hs : ∀ x ∈ P, -x ∈ P) (ho : 0 ∈ interior P) (hf : (vertices P).Finite) :
    ∃ x ∈ vertices P, -x ∈ vertices P ∧ -x ≠ x := by
  obtain ⟨x, hx⟩ := vertices_nonempty hc hv ho hf
  refine ⟨x, hx, neg_mem_vertices hs hx, fun h => ne_zero_of_mem_vertices hc hv hs ho hx ?_⟩
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **A polytope of positive dimension has at least two vertices.** -/
theorem two_le_ncard_vertices [Nontrivial E] {P : Set E} (hc : IsCompact P) (hv : Convex ℝ P)
    (hs : ∀ x ∈ P, -x ∈ P) (ho : 0 ∈ interior P) (hf : (vertices P).Finite) :
    2 ≤ (vertices P).ncard := by
  obtain ⟨x, hx, hm, hn⟩ := exists_vertex hc hv hs ho hf
  exact (one_lt_ncard_iff hf).2 ⟨x, -x, hx, hm, hn.symm⟩

/-- **A polytope of positive dimension has at least two facets**: a facet through a vertex `x`
and a facet through `-x`, which differ since no face contains both. -/
theorem two_le_ncard_facets [Nontrivial E] {P : Set E} (hc : IsCompact P) (hv : Convex ℝ P)
    (hs : ∀ x ∈ P, -x ∈ P) (ho : 0 ∈ interior P) (hf : (vertices P).Finite) :
    2 ≤ {S | Maximal (Radial.Face P) S}.ncard := by
  have face (z : E) (hz : z ∈ vertices P) (hnz : -z ∈ vertices P) (hn : -z ≠ z) :
      ∃ T, z ∈ T ∧ Maximal (Radial.Face P) T := by
    obtain ⟨f, hf1, hlt⟩ := Radial.expose hv hf hz hnz hn
    have hface : Radial.Face P {y ∈ vertices P | f y = 1} :=
      ⟨f, fun y hy => by
        by_cases h : y = z
        · rw [h, hf1]
        · exact (hlt y hy h).le, rfl⟩
    obtain ⟨T, hsub, hT⟩ := Radial.face_extend hf hface
    exact ⟨T, hsub ⟨hz, hf1⟩, hT⟩
  obtain ⟨x, hx, hm, hn⟩ := exists_vertex hc hv hs ho hf
  obtain ⟨T₁, h1, hT₁⟩ := face x hx hm hn
  obtain ⟨T₂, h2, hT₂⟩ := face (-x) hm (by rwa [neg_neg]) (by rw [neg_neg]; exact hn.symm)
  have hfin : {S | Maximal (Radial.Face P) S}.Finite :=
    (Ball.face_finite hf).subset fun S hS => hS.1
  refine (one_lt_ncard_iff hfin).2 ⟨T₁, T₂, hT₁, hT₂, ?_⟩
  rintro rfl
  obtain ⟨g, -, hg⟩ := hT₁.1
  rw [hg] at h1 h2
  have a : g x = 1 := h1.2
  have b : g (-x) = 1 := h2.2
  rw [map_neg] at b
  linarith

/-- **Theorem 38** of arXiv:2604.01510 (Figiel–Lindenstrauss–Milman), with the constant `8`: a
polytope `P` symmetric about the origin, with the origin in its interior, in a finite-dimensional
real normed space `E`, with `N` vertices and `M` facets, satisfies `dim E ≤ 8 log N log M`. -/
theorem theorem_38_explicit [FiniteDimensional ℝ E] (P : Set E) (hc : IsCompact P)
    (hv : Convex ℝ P) (hs : ∀ x ∈ P, -x ∈ P) (ho : 0 ∈ interior P) (hf : (vertices P).Finite) :
    (finrank ℝ E : ℝ) ≤
      8 * Real.log (vertices P).ncard * Real.log {S | Maximal (Radial.Face P) S}.ncard := by
  have hN0 := Real.log_natCast_nonneg (vertices P).ncard
  have hM0 := Real.log_natCast_nonneg {S | Maximal (Radial.Face P) S}.ncard
  cases h : finrank ℝ E with
  | zero =>
    rw [Nat.cast_zero]
    positivity
  | succ d =>
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    have hflm := Ball.polytope_flm h P hc hv hs ho hf
    have hl2 := Real.log_two_gt_d9
    have hN : Real.log 2 ≤ Real.log (vertices P).ncard :=
      Real.log_le_log (by norm_num) (by exact_mod_cast two_le_ncard_vertices hc hv hs ho hf)
    have hM : Real.log 2 ≤ Real.log {S | Maximal (Radial.Face P) S}.ncard :=
      Real.log_le_log (by norm_num) (by exact_mod_cast two_le_ncard_facets hc hv hs ho hf)
    have hL : 1 / 4 ≤ Real.log (vertices P).ncard *
        Real.log {S | Maximal (Radial.Face P) S}.ncard := by
      nlinarith
    push_cast
    nlinarith

/-- **Theorem 38** of arXiv:2604.01510 (Figiel–Lindenstrauss–Milman theorem): there is an
absolute constant `c > 0` such that every centrally symmetric polytope `P ⊆ ℝ^d` (symmetric about
the origin, with the origin in its interior) with `N` vertices and `M` facets satisfies
`d ≤ c log N log M`. Here `c = 8` (`theorem_38_explicit`). -/
theorem theorem_38 : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))),
    IsCompact P → Convex ℝ P → (∀ x ∈ P, -x ∈ P) → 0 ∈ interior P → (vertices P).Finite →
      (d : ℝ) ≤
        c * Real.log (vertices P).ncard * Real.log {S | Maximal (Radial.Face P) S}.ncard :=
  ⟨8, by norm_num, fun d P hc hv hs ho hf => by
    simpa [finrank_euclideanSpace_fin] using theorem_38_explicit P hc hv hs ho hf⟩

end SignRank
