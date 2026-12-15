/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under the Apache License 2.0. See LICENSE and NOTICE.

Selected parts of DifferentialGeometry v1.0.0 (260d78bde1734eea2c25ed8b015c254d680f481f).
Adapted for independent compilation. Imports are reduced, the namespace prefix
DifferentialGeometry is renamed to TopCombDG, the module root DifferentialGeometry is renamed to
TopCombDG (this module is TopCombDG.FinitePL), and the sections below identify the original
source files.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-!
# Finite polyhedral geometry

Finite geometric triangulations, subdivisions, hyperplane cells, and mesh estimates from
DifferentialGeometry v1.0.0. The module root and the declarations use `TopCombDG` in place of
upstream's `DifferentialGeometry`; they provide the polyhedral constructions for
`TopComb.PLMfd.EquivariantTriangulation`.

The sections identify their upstream source files. `PROVENANCE.json` records the source revision,
extraction ranges, SHA-256 digests, and adaptations. `LICENSE` and `NOTICE` preserve the upstream
licensing and attribution.
-/


/-! ## Analysis/Convex/OpenSimplex.lean -/

section

open Set
open scoped BigOperators

namespace TopCombDG.Analysis.Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def openSimplex (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}

theorem openSimplex_subset_convexHull (s : Finset E) :
    openSimplex s ⊆ convexHull ℝ (s : Set E) := by
  rintro x ⟨w, hw₀, hw₁, hwx⟩
  exact Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw₀ v hv).le, hw₁, hwx⟩

theorem openSimplex_nonempty {s : Finset E} {x : E} (hx : x ∈ openSimplex s) :
    s.Nonempty := by
  obtain ⟨w, hw, hsum, -⟩ := hx
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst s
  simp at hsum

theorem exists_openSimplex_of_mem_convexHull {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨s.filter fun v => 0 < w v, Finset.filter_subset _ _, ?_, w,
    fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : ∑ v ∈ s, w v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.mp (hne hv)) (hw₀ v hv)
    linarith
  · rw [← hw₁]
    exact Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) (Ne.symm hne)
  · rw [← hwx]
    refine Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) fun h => hne ?_
    rw [← h, zero_smul]

private theorem eq_on_of_sum_smul_eq {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {w w' : E → ℝ}
    (hw : ∑ v ∈ s, w v = 1) (hw' : ∑ v ∈ s, w' v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : ∀ v ∈ s, w v = w' v := by
  have hw₁ : ∑ i : s, w i = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw
  have hw₂ : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w']
    exact hw'
  have key := (hs.affineCombination_eq_iff_eq (s := Finset.univ) hw₁ hw₂).mp ?_
  · intro v hv
    exact key ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    change ∑ i : s, w i • (i : E) = ∑ i : s, w' i • (i : E)
    rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => w' v • v)]
    exact h

private theorem eq_openSimplex_of_affineIndependent {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h₁ : t₁ ⊆ s) (h₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ := by
  classical
  obtain ⟨w₁, hw₁pos, hw₁sum, hw₁x⟩ := hx₁
  obtain ⟨w₂, hw₂pos, hw₂sum, hw₂x⟩ := hx₂
  let w₁' : E → ℝ := fun v => if v ∈ t₁ then w₁ v else 0
  let w₂' : E → ℝ := fun v => if v ∈ t₂ then w₂ v else 0
  have hw₁' : ∑ v ∈ s, w₁' v = 1 := by
    simp only [w₁']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₁]
    exact hw₁sum
  have hw₂' : ∑ v ∈ s, w₂' v = 1 := by
    simp only [w₂']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₂]
    exact hw₂sum
  have hw₁'x : ∑ v ∈ s, w₁' v • v = x := by
    simp only [w₁', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₁]
    exact hw₁x
  have hw₂'x : ∑ v ∈ s, w₂' v • v = x := by
    simp only [w₂', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₂]
    exact hw₂x
  have heq := eq_on_of_sum_smul_eq hs hw₁' hw₂' (hw₁'x.trans hw₂'x.symm)
  apply Finset.Subset.antisymm
  · intro v hv
    have hpos : 0 < w₁ v := hw₁pos v hv
    have h := heq v (h₁ hv)
    rw [show w₁' v = w₁ v by simp [w₁', hv]] at h
    by_contra hmem
    simp [w₂', hmem] at h
    linarith
  · intro v hv
    have hpos : 0 < w₂ v := hw₂pos v hv
    have h := (heq v (h₂ hv)).symm
    rw [show w₂' v = w₂ v by simp [w₂', hv]] at h
    by_contra hmem
    simp [w₁', hmem] at h
    linarith

theorem subset_of_mem_openSimplex_of_mem_convexHull {s t u : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) (hu : u ⊆ s) {x : E}
    (hx : x ∈ openSimplex t) (hxu : x ∈ convexHull ℝ (u : Set E)) : t ⊆ u := by
  obtain ⟨u', hu'u, -, hxu'⟩ := exists_openSimplex_of_mem_convexHull hxu
  have hu's : u' ⊆ s := hu'u.trans hu
  have hEq : t = u' :=
    eq_openSimplex_of_affineIndependent hs ht hu's hx hxu'
  rw [hEq]
  exact hu'u

theorem existsUnique_openSimplex_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃! t : Finset E, t ⊆ s ∧ t.Nonempty ∧ x ∈ openSimplex t := by
  obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hx
  refine ⟨t, ⟨hts, htne, hxt⟩, ?_⟩
  intro u hu
  exact (eq_openSimplex_of_affineIndependent hs hts hu.1 hxt hu.2.2).symm

end TopCombDG.Analysis.Convex

end

/-! ## Topology/PiecewiseLinear/Barycentric.lean -/

section

open Set
open TopCombDG.Analysis.Convex (openSimplex)

namespace TopCombDG.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mem_convexHull_iff_exists_weights {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  rw [Finset.mem_convexHull]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hw => ?_
  rw [Finset.centerMass_eq_of_sum_1 s id hw]
  exact Iff.rfl

theorem eq_on_of_sum_smul_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {w w' : E → ℝ} (hw : ∑ v ∈ s, w v = 1) (hw' : ∑ v ∈ s, w' v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : ∀ v ∈ s, w v = w' v := by
  have hw₁ : ∑ i : s, w i = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw
  have hw₂ : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w']
    exact hw'
  have key := (hs.affineCombination_eq_iff_eq (s := Finset.univ) hw₁ hw₂).mp ?_
  · intro v hv
    exact key ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    change ∑ i : s, w i • (i : E) = ∑ i : s, w' i • (i : E)
    rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => w' v • v)]
    exact h

theorem mem_of_mem_convexHull_of_affineIndependent {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) {v : E} (hv : v ∈ s)
    (h : v ∈ convexHull ℝ (t : Set E)) : v ∈ t := by
  classical
  obtain ⟨w, -, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp h
  let w' : E → ℝ := fun u => if u ∈ t then w u else 0
  have hw'₁ : ∑ u ∈ s, w' u = 1 := by
    simp only [w']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
    exact hw₁
  have hw'x : ∑ u ∈ s, w' u • u = v := by
    simp only [w', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
    exact hwx
  let δ : E → ℝ := fun u => if u = v then 1 else 0
  have hδ₁ : ∑ u ∈ s, δ u = 1 := by simp [δ, hv]
  have hδx : ∑ u ∈ s, δ u • u = v := by simp [δ, ite_smul, hv]
  have hvv := eq_on_of_sum_smul_eq hs hw'₁ hδ₁ (hw'x.trans hδx.symm) v hv
  by_contra hvt
  simp [w', δ, hvt] at hvv

theorem subset_convexHull_of_mem_openSimplex {s t u : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (hu : u ⊆ t)
    (hs : (s : Set E) ⊆ convexHull ℝ (t : Set E)) {x : E} (hx : x ∈ openSimplex s)
    (hxu : x ∈ convexHull ℝ (u : Set E)) : (s : Set E) ⊆ convexHull ℝ (u : Set E) := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := hx
  have hμ : ∀ v ∈ s, ∃ μ : E → ℝ, (∀ q ∈ t, 0 ≤ μ q) ∧ ∑ q ∈ t, μ q = 1 ∧ ∑ q ∈ t, μ q • q = v :=
    fun v hv => mem_convexHull_iff_exists_weights.mp (hs hv)
  choose! μ hμ₀ hμ₁ hμv using hμ
  let ν : E → ℝ := fun q => ∑ v ∈ s, w v * μ v q
  have hν₀ : ∀ q ∈ t, 0 ≤ ν q := fun q hq =>
    Finset.sum_nonneg fun v hv => mul_nonneg (hw₀ v hv).le (hμ₀ v hv q hq)
  have hν₁ : ∑ q ∈ t, ν q = 1 := by
    simp only [ν]
    rw [Finset.sum_comm, ← hw₁]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.mul_sum, hμ₁ v hv, mul_one]
  have key : ∀ v ∈ s, ∀ (a : ℝ) (y : E), ∑ q ∈ t, μ v q • q = y →
      a • y = ∑ q ∈ t, (a * μ v q) • q := by
    rintro v _ a y rfl
    rw [Finset.smul_sum]
    simp_rw [mul_smul]
  have hνx : ∑ q ∈ t, ν q • q = x := by
    simp only [ν, Finset.sum_smul]
    rw [Finset.sum_comm, ← hwx]
    exact Finset.sum_congr rfl fun v hv => (key v hv (w v) v (hμv v hv)).symm
  obtain ⟨ω, -, hω₁, hωx⟩ := mem_convexHull_iff_exists_weights.mp hxu
  let ω' : E → ℝ := fun q => if q ∈ u then ω q else 0
  have hω'₁ : ∑ q ∈ t, ω' q = 1 := by
    simp only [ω']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu]
    exact hω₁
  have hω'x : ∑ q ∈ t, ω' q • q = x := by
    simp only [ω', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu]
    exact hωx
  have heq := eq_on_of_sum_smul_eq ht hν₁ hω'₁ (hνx.trans hω'x.symm)
  have hμzero : ∀ v ∈ s, ∀ q ∈ t, q ∉ u → μ v q = 0 := by
    intro v hv q hq hqu
    have h0 : ∑ v' ∈ s, w v' * μ v' q = 0 := by
      have := heq q hq
      simp only [ν, ω', hqu, ite_false] at this
      exact this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v' hv' =>
      mul_nonneg (hw₀ v' hv').le (hμ₀ v' hv' q hq)).mp h0 v hv
    rcases mul_eq_zero.mp hall with h | h
    · exact absurd h (hw₀ v hv).ne'
    · exact h
  intro v hv
  refine mem_convexHull_iff_exists_weights.mpr
    ⟨μ v, fun q hq => hμ₀ v hv q (hu hq), ?_, ?_⟩
  · exact (Finset.sum_subset hu fun q hq hqu => hμzero v hv q hq hqu).trans (hμ₁ v hv)
  · exact (Finset.sum_subset hu fun q hq hqu => by
      rw [hμzero v hv q hq hqu, zero_smul]).trans (hμv v hv)

theorem eq_of_mem_openSimplex_of_mem_openSimplex {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ := by
  have hx : x ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr ht₁)
      (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull t₁ hx₁)
  obtain ⟨u, -, huniq⟩ :=
    TopCombDG.Analysis.Convex.existsUnique_openSimplex_of_affineIndependent hs hx
  exact (huniq t₁ ⟨ht₁, TopCombDG.Analysis.Convex.openSimplex_nonempty
      hx₁,
hx₁⟩).trans
    (huniq t₂ ⟨ht₂, TopCombDG.Analysis.Convex.openSimplex_nonempty
      hx₂,
hx₂⟩).symm

theorem exists_face_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {x : E}
    (hx : x ∈ K.space) : ∃ t ∈ K.faces, x ∈ openSimplex t := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, hts, htne, hxt⟩ := TopCombDG.Analysis.Convex.exists_openSimplex_of_mem_convexHull hxs
  exact ⟨t, K.down_closed hs hts htne, hxt⟩

theorem face_subset_of_mem_openSimplex_of_mem_convexHull (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (ht : t ∈ K.faces) (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex t)
    (hxs : x ∈ convexHull ℝ (s : Set E)) : t ⊆ s := by
  classical
  have hx' : x ∈ convexHull ℝ ((t ∩ s : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht hs
      ⟨TopCombDG.Analysis.Convex.openSimplex_subset_convexHull t hx, hxs⟩
  exact (TopCombDG.Analysis.Convex.subset_of_mem_openSimplex_of_mem_convexHull
    (K.indep ht) (Finset.Subset.refl t)
    Finset.inter_subset_left hx hx').trans Finset.inter_subset_right

theorem face_eq_of_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {t₁ t₂ : Finset E}
    (h₁ : t₁ ∈ K.faces) (h₂ : t₂ ∈ K.faces) {x : E} (hx₁ : x ∈ openSimplex t₁)
    (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ := by
  have h₂₁ : t₂ ⊆ t₁ :=
    face_subset_of_mem_openSimplex_of_mem_convexHull K h₂ h₁ hx₂
      (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull t₁ hx₁)
  have hx : x ∈ convexHull ℝ (t₁ : Set E) :=
    TopCombDG.Analysis.Convex.openSimplex_subset_convexHull t₁ hx₁
  obtain ⟨u, -, huniq⟩ :=
    TopCombDG.Analysis.Convex.existsUnique_openSimplex_of_affineIndependent
      (K.indep h₁) hx
  exact (huniq t₁ ⟨Finset.Subset.refl t₁,
      TopCombDG.Analysis.Convex.openSimplex_nonempty
        hx₁,
hx₁⟩).trans
    (huniq t₂ ⟨h₂₁, TopCombDG.Analysis.Convex.openSimplex_nonempty
      hx₂,
hx₂⟩).symm

open Classical in
noncomputable def weights (s : Finset E) (x : E) : E → ℝ :=
  if h : x ∈ convexHull ℝ (s : Set E) then
    Classical.choose (mem_convexHull_iff_exists_weights.mp h)
  else 0

theorem weights_spec {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    (∀ v ∈ s, 0 ≤ weights s x v) ∧ ∑ v ∈ s, weights s x v = 1 ∧
      ∑ v ∈ s, weights s x v • v = x := by
  rw [weights, dite_eq_left hx]
  exact Classical.choose_spec (mem_convexHull_iff_exists_weights.mp hx)

theorem weights_nonneg {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {v : E}
    (hv : v ∈ s) : 0 ≤ weights s x v :=
  (weights_spec hx).1 v hv

theorem sum_weights {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v = 1 :=
  (weights_spec hx).2.1

theorem sum_weights_smul {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v • v = x :=
  (weights_spec hx).2.2

theorem weights_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {w : E → ℝ} (hw : ∑ v ∈ s, w v = 1)
    (hwx : ∑ v ∈ s, w v • v = x) : ∀ v ∈ s, weights s x v = w v :=
  eq_on_of_sum_smul_eq hs (sum_weights hx) hw ((sum_weights_smul hx).trans hwx.symm)

theorem weights_eq_of_subset [DecidableEq E] {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∀ v ∈ s, weights s x v = if v ∈ t then weights t x v else 0 := by
  have hxs : x ∈ convexHull ℝ (s : Set E) := convexHull_mono (Finset.coe_subset.mpr hts) hxt
  refine weights_eq hs hxs ?_ ?_
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights hxt
  · simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights_smul hxt

theorem weights_eq_of_subset_of_mem {s t : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hts : t ⊆ s) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hv : v ∈ t) :
    weights s x v = weights t x v := by
  classical
  rw [weights_eq_of_subset hs hts hxt v (hts hv), ite_eq_left hv]

theorem weights_eq_zero_of_subset_of_notMem {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hvs : v ∈ s) (hvt : v ∉ t) :
    weights s x v = 0 := by
  classical
  rw [weights_eq_of_subset hs hts hxt v hvs, ite_eq_right hvt]

theorem weights_combo {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {a b : E}
    (ha : a ∈ convexHull ℝ (s : Set E)) (hb : b ∈ convexHull ℝ (s : Set E)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    ∀ v ∈ s, weights s (α • a + β • b) v = α * weights s a v + β * weights s b v := by
  have hmem : α • a + β • b ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) ha hb hα hβ hab
  refine weights_eq hs hmem ?_ ?_
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights ha,
      sum_weights hb, mul_one, mul_one, hab]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_weights_smul ha,
      sum_weights_smul hb]

theorem mem_openSimplex_iff_weights_pos {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ openSimplex t ↔ ∀ v ∈ s, 0 < weights s x v ↔ v ∈ t := by
  classical
  constructor
  · rintro ⟨w, hw₀, hw₁, hwx⟩ v hv
    let w' : E → ℝ := fun u => if u ∈ t then w u else 0
    have hw'₁ : ∑ u ∈ s, w' u = 1 := by
      simp only [w']
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      exact hw₁
    have hw'x : ∑ u ∈ s, w' u • u = x := by
      simp only [w', ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      exact hwx
    rw [weights_eq hs hx hw'₁ hw'x v hv]
    by_cases hvt : v ∈ t
    · simp [w', hvt, hw₀ v hvt]
    · simp [w', hvt]
  · intro h
    refine ⟨weights s x, fun v hv => (h v (ht hv)).mpr hv, ?_, ?_⟩
    · rw [← sum_weights hx]
      exact Finset.sum_subset ht fun v hv hvt =>
        le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv)
    · refine (Finset.sum_subset ht fun v hv hvt => ?_).trans (sum_weights_smul hx)
      rw [le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv), zero_smul]

theorem mem_openSimplex_self_iff {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ openSimplex s ↔ ∀ v ∈ s, 0 < weights s x v := by
  rw [mem_openSimplex_iff_weights_pos hs (Finset.Subset.refl s) hx]
  exact forall₂_congr fun v hv => ⟨fun h => h.mpr hv, fun h => ⟨fun _ => hv, fun _ => h⟩⟩

theorem weights_sum_smul {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {ι : Type*}
    (S : Finset ι) {p : ι → E} (hp : ∀ i ∈ S, p i ∈ convexHull ℝ (s : Set E)) {l : ι → ℝ}
    (hl : ∀ i ∈ S, 0 ≤ l i) (hl₁ : ∑ i ∈ S, l i = 1) :
    ∀ v ∈ s, weights s (∑ i ∈ S, l i • p i) v = ∑ i ∈ S, l i * weights s (p i) v := by
  have hmem : ∑ i ∈ S, l i • p i ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem hl hl₁ hp
  refine weights_eq hs hmem ?_ ?_
  · rw [Finset.sum_comm, ← hl₁]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, sum_weights (hp i hi), mul_one]
  · simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.smul_sum, sum_weights_smul (hp i hi)]

theorem mem_openSimplex_image_iff [DecidableEq E] {ι : Type*} {S : Finset ι} {f : ι → E}
    (hf : Set.InjOn f S) {x : E} :
    x ∈ openSimplex (S.image f) ↔
      ∃ l : ι → ℝ, (∀ i ∈ S, 0 < l i) ∧ ∑ i ∈ S, l i = 1 ∧ ∑ i ∈ S, l i • f i = x := by
  classical
  constructor
  · rintro ⟨w, hw₀, hw₁, hwx⟩
    refine ⟨w ∘ f, fun i hi => hw₀ _ (Finset.mem_image_of_mem f hi), ?_, ?_⟩
    · rw [← hw₁, Finset.sum_image fun i hi j hj h => hf hi hj h]
      rfl
    · rw [← hwx, Finset.sum_image fun i hi j hj h => hf hi hj h]
      rfl
  · rintro ⟨l, hl₀, hl₁, hlx⟩
    let w : E → ℝ := fun p => ∑ i ∈ S.filter fun i => f i = p, l i
    have hw : ∀ i ∈ S, w (f i) = l i := by
      intro i hi
      have hfilter : (S.filter fun j => f j = f i) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => hf h.1 hi h.2, fun h => by subst h; exact ⟨hi, rfl⟩⟩
      simp only [w, hfilter, Finset.sum_singleton]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      rw [hw i hi]
      exact hl₀ i hi
    · rw [Finset.sum_image fun i hi j hj h => hf hi hj h, ← hl₁]
      exact Finset.sum_congr rfl fun i hi => hw i hi
    · rw [Finset.sum_image fun i hi j hj h => hf hi hj h, ← hlx]
      exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Polytope.lean -/

section

open Set Topology

namespace TopCombDG.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsHPolytope (C : Set E) : Prop :=
  IsCompact C ∧ ∃ (ι : Type) (_ : Finite ι) (l : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ),
    C = {x | ∀ i, l i x ≤ c i}

namespace IsHPolytope

variable {C D : Set E}

theorem isCompact (hC : IsHPolytope C) : IsCompact C := hC.1

theorem isClosed (hC : IsHPolytope C) : IsClosed C := hC.1.isClosed

theorem convex (hC : IsHPolytope C) : Convex ℝ C := by
  obtain ⟨_, ι, _, l, c, rfl⟩ := hC
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul]
  change a * l i x + b * l i y ≤ c i
  calc
    a * l i x + b * l i y ≤ a * c i + b * c i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = c i := by rw [← add_mul, hab, one_mul]

theorem univ_of_subsingleton [Subsingleton E] : IsHPolytope (univ : Set E) :=
  ⟨isCompact_univ, Empty, inferInstance, fun i => i.elim, fun i => i.elim, by
    ext x
    simp⟩

theorem inter (hC : IsHPolytope C) (hD : IsHPolytope D) : IsHPolytope (C ∩ D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  refine ⟨hCc.inter_right hDc.isClosed, ι ⊕ κ, inferInstance, Sum.elim l m, Sum.elim c d, ?_⟩
  ext x
  simp [Sum.forall]

theorem inter_preimage [FiniteDimensional ℝ E] (hC : IsHPolytope C) {D : Set F}
    (hD : IsHPolytope D) (A : E →ᵃ[ℝ] F) : IsHPolytope (C ∩ A ⁻¹' D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  have hA : ∀ y, A y = A.linear y + A 0 := fun y => by simpa using A.map_vadd 0 y
  refine ⟨hCc.inter_right (hDc.isClosed.preimage A.continuous_of_finiteDimensional),
    ι ⊕ κ, inferInstance, Sum.elim l fun j => (m j).comp A.linear,
    Sum.elim c fun j => d j - m j (A 0), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [hA x, map_add]
  constructor <;> intro h <;> linarith

theorem image_affineEquiv [FiniteDimensional ℝ E] (hC : IsHPolytope C) (T : E ≃ᵃ[ℝ] F) :
    IsHPolytope (T '' C) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  have := hι
  have hT : Continuous T := by simpa using T.toAffineMap.continuous_of_finiteDimensional
  have hS : ∀ y, T.symm y = T.symm.linear y + T.symm 0 := fun y => by
    simpa using T.symm.map_vadd 0 y
  refine ⟨hCc.image hT, ι, inferInstance, fun i => (l i).comp (T.symm.linear : F →ₗ[ℝ] E),
    fun i => c i - l i (T.symm 0), ?_⟩
  ext y
  simp only [mem_image, mem_ofPred_eq, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hx' := hx i
    have h1 : T.symm.linear (T x) = x - T.symm 0 := by
      have h := hS (T x)
      rw [T.symm_apply_apply] at h
      exact eq_sub_of_add_eq h.symm
    rw [h1, map_sub]
    linarith
  · intro hy
    refine ⟨T.symm y, fun i => ?_, T.apply_symm_apply y⟩
    have h := hy i
    rw [hS y, map_add]
    linarith

end IsHPolytope

theorem exists_isHPolytope_subset_mem_nhds [FiniteDimensional ℝ E] {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) : ∃ C : Set E, IsHPolytope C ∧ C ⊆ U ∧ C ∈ 𝓝 x := by
  let L := (Module.finBasis ℝ E).equivFunL
  have hpre : L.symm ⁻¹' U ∈ 𝓝 (L x) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨L ⁻¹' Metric.closedBall (L x) (r / 2), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← L.image_symm_eq_preimage]
    exact (isCompact_closedBall _ _).image L.symm.continuous
  · let Lℓ : E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := L.toLinearEquiv
    refine ⟨Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E), inferInstance,
      Sum.elim (fun i => (LinearMap.proj i).comp Lℓ) (fun i => -((LinearMap.proj i).comp Lℓ)),
      Sum.elim (fun i => L x i + r / 2) (fun i => r / 2 - L x i), ?_⟩
    ext y
    simp only [mem_preimage, Metric.mem_closedBall, mem_ofPred_eq, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.neg_apply, Lℓ,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [dist_pi_le_iff (by positivity)]
    simp only [Real.dist_eq, abs_le]
    constructor
    · intro h
      exact ⟨fun i => by linarith [(h i).2], fun i => by linarith [(h i).1]⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨by linarith [h2 i], by linarith [h1 i]⟩
  · intro y hy
    have hy' : L y ∈ Metric.ball (L x) r := Metric.closedBall_subset_ball (by linarith) hy
    simpa using hball hy'
  · exact L.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (by positivity))

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Polyhedra.lean -/

section

open Set Topology

namespace TopCombDG.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPolyhedron (P : Set E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set E), (∀ i, IsHPolytope (C i)) ∧ P = ⋃ i, C i

theorem IsHPolytope.isPolyhedron {C : Set E} (hC : IsHPolytope C) : IsPolyhedron C :=
  ⟨Unit, inferInstance, fun _ => C, fun _ => hC, (iUnion_const C).symm⟩

namespace IsPolyhedron

variable {P Q : Set E}

theorem isCompact (hP : IsPolyhedron P) : IsCompact P := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  exact isCompact_iUnion fun i => (hC i).isCompact

theorem isClosed (hP : IsPolyhedron P) : IsClosed P := hP.isCompact.isClosed

theorem empty : IsPolyhedron (∅ : Set E) :=
  ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, by simp⟩

theorem union (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∪ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim C D, fun i => ?_, ?_⟩
  · cases i <;> simp [hC, hD]
  · rw [iUnion_sum]
    simp

theorem iUnion {ι : Type*} [Finite ι] {P : ι → Set E} (hP : ∀ i, IsPolyhedron (P i)) :
    IsPolyhedron (⋃ i, P i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose κ hκ C hC hP using hP
  have : ∀ i, Finite (κ i) := hκ
  refine ⟨Σ k : Fin n, κ (e.symm k), inferInstance, fun p => C (e.symm p.1) p.2,
    fun p => hC _ _, ?_⟩
  rw [iUnion_sigma]
  simp_rw [← hP]
  exact (e.symm.surjective.iUnion_comp P).symm

theorem finsetBiUnion {ι : Type*} (t : Finset ι) {P : ι → Set E} (hP : ∀ i, IsPolyhedron (P i)) :
    IsPolyhedron (⋃ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsPolyhedron.empty
  | insert j t hj ih =>
    rw [Finset.set_biUnion_insert]
    exact (hP j).union ih

theorem inter (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∩ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ D p.2, fun p => (hC p.1).inter (hD p.2), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

theorem image_affineEquiv [FiniteDimensional ℝ E] (hP : IsPolyhedron P) (T : E ≃ᵃ[ℝ] F) :
    IsPolyhedron (T '' P) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  exact ⟨ι, inferInstance, fun i => T '' C i, fun i => (hC i).image_affineEquiv T, image_iUnion⟩

theorem inter_preimage [FiniteDimensional ℝ E] (hP : IsPolyhedron P) {Q : Set F}
    (hQ : IsPolyhedron Q) (A : E →ᵃ[ℝ] F) : IsPolyhedron (P ∩ A ⁻¹' Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ A ⁻¹' D p.2,
    fun p => (hC p.1).inter_preimage (hD p.2) A, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_preimage, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

end IsPolyhedron

theorem mem_convexHull_image_affineBasis_iff {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E)
    (S : Finset ι) {x : E} :
    x ∈ convexHull ℝ (b '' (S : Set ι)) ↔
      (∀ i, 0 ≤ b.coord i x) ∧ ∀ i, i ∉ S → b.coord i x = 0 := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hx
    rw [← Finset.coe_image, Finset.mem_convexHull] at hx
    obtain ⟨w, hw₀, hw₁, rfl⟩ := hx
    have hinj : Function.Injective b := b.ind.injective
    have hsum : ∑ i ∈ S, (w ∘ b) i = 1 := by
      rw [← hw₁, Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    have hcm : (S.image b).centerMass w id = S.affineCombination ℝ b (w ∘ b) := by
      rw [Finset.centerMass_eq_of_sum_1 (S.image b) id hw₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum,
        Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    rw [hcm]
    refine ⟨fun i => ?_, fun i hi => b.coord_apply_combination_of_notMem hi hsum⟩
    by_cases hi : i ∈ S
    · rw [b.coord_apply_combination_of_mem hi hsum]
      exact hw₀ _ (Finset.mem_image_of_mem b hi)
    · rw [b.coord_apply_combination_of_notMem hi hsum]
  · rintro ⟨h0, hS⟩
    have hsum : ∑ i ∈ S, b.coord i x = 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hS i hi
    have hind : (S : Set ι).indicator (fun i => b.coord i x) = fun i => b.coord i x := by
      funext i
      by_cases hi : i ∈ S
      · rw [indicator_of_mem (Finset.mem_coe.mpr hi)]
      · rw [indicator_of_notMem (fun h => hi (Finset.mem_coe.mp h)), hS i hi]
    have hx : S.affineCombination ℝ b (fun i => b.coord i x) = x := by
      rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ S), hind,
        b.affineCombination_coord_eq_self]
    have hmem : S.centerMass (fun i => b.coord i x) b ∈ convexHull ℝ (b '' (S : Set ι)) :=
      Finset.centerMass_mem_convexHull S (fun i _ => h0 i) (by rw [hsum]; exact one_pos)
        fun i hi => mem_image_of_mem b (Finset.mem_coe.mpr hi)
    rw [Finset.centerMass_eq_of_sum_1 S b hsum] at hmem
    rw [← hx, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact hmem

theorem isHPolytope_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsHPolytope (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := (finiteDimensional_iff_setFinite ℝ hti).mp inferInstance
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  let S : Finset t := Finset.univ.filter fun i : t => (i : E) ∈ s
  have hmemS : ∀ i : t, i ∈ S ↔ (i : E) ∈ s := fun i => by simp [S]
  have himage : b '' (S : Set t) = (s : Set E) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hmemS i).mp (Finset.mem_coe.mp hi)
    · intro hy
      exact ⟨⟨y, hst hy⟩, Finset.mem_coe.mpr ((hmemS _).mpr hy), rfl⟩
  have hcoord : ∀ (i : t) (y : E), b.coord i y = (b.coord i).linear y + b.coord i 0 :=
    fun i y => by simpa using (b.coord i).map_vadd 0 y
  refine ⟨s.finite_toSet.isCompact_convexHull ℝ, Fin m ⊕ Fin m, inferInstance,
    Sum.elim (fun j => -(b.coord (e.symm j)).linear)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else (b.coord (e.symm j)).linear),
    Sum.elim (fun j => b.coord (e.symm j) 0)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else -(b.coord (e.symm j) 0)), ?_⟩
  ext x
  rw [← himage, mem_convexHull_image_affineBasis_iff]
  simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply]
  constructor
  · rintro ⟨h0, hS⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := h0 (e.symm j)
      rw [hcoord] at this
      linarith
    · by_cases hj : ((e.symm j : t) : E) ∈ s
      · rw [ite_eq_left hj, ite_eq_left hj]
        simp
      · have := hS (e.symm j) (fun h => hj ((hmemS _).mp h))
        rw [hcoord] at this
        rw [ite_eq_right hj, ite_eq_right hj]
        linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have := h1 (e i)
      rw [Equiv.symm_apply_apply] at this
      rw [hcoord]
      linarith
    · have hi' : (i : E) ∉ s := fun h => hi ((hmemS i).mpr h)
      have h2i := h2 (e i)
      rw [Equiv.symm_apply_apply, ite_eq_right hi', ite_eq_right hi'] at h2i
      have h1i := h1 (e i)
      rw [Equiv.symm_apply_apply] at h1i
      rw [hcoord]
      linarith

theorem isPolyhedron_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsPolyhedron (convexHull ℝ (s : Set E)) :=
  (isHPolytope_convexHull_of_affineIndependent s hs).isPolyhedron

theorem isPolyhedron_space [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] : IsPolyhedron K.space := by
  have h : K.space = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) := by
    rw [Geometry.SimplicialComplex.space, biUnion_eq_iUnion]
  rw [h]
  exact IsPolyhedron.iUnion fun s =>
    isPolyhedron_convexHull_of_affineIndependent _ (K.indep s.2)

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Subdivision.lean -/

section

open Set

namespace TopCombDG.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsSubdivision (K' K : Geometry.SimplicialComplex ℝ E) : Prop :=
  K'.space = K.space ∧
    ∀ s ∈ K'.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)

namespace IsSubdivision

variable {K K' K'' : Geometry.SimplicialComplex ℝ E}

protected theorem refl (K : Geometry.SimplicialComplex ℝ E) : IsSubdivision K K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩

theorem space_eq (h : IsSubdivision K' K) : K'.space = K.space := h.1

theorem exists_face_subset (h : IsSubdivision K' K) {s : Finset E} (hs : s ∈ K'.faces) :
    ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := h.2 s hs

protected theorem trans (h₁ : IsSubdivision K'' K') (h₂ : IsSubdivision K' K) :
    IsSubdivision K'' K := by
  refine ⟨h₁.1.trans h₂.1, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := h₁.exists_face_subset hs
  obtain ⟨u, hu, htu⟩ := h₂.exists_face_subset ht
  exact ⟨u, hu, hst.trans htu⟩

theorem convexHull_subset_of_mem_openSimplex (h : IsSubdivision K' K) {t : Finset E}
    (ht : t ∈ K.faces) {s : Finset E} (hs : s ∈ K'.faces) {x : E}
    (hx : x ∈ Analysis.Convex.openSimplex s)
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨t', ht', hst'⟩ := h.exists_face_subset hs
  have hx' : x ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht ht'
      ⟨hxt, hst' (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull s hx)⟩
  have hsub := subset_convexHull_of_mem_openSimplex (K.indep ht') Finset.inter_subset_right
    ((subset_convexHull ℝ _).trans hst') hx hx'
  exact (convexHull_min hsub (convex_convexHull ℝ _)).trans
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))

theorem convexHull_eq_biUnion (h : IsSubdivision K' K) {t : Finset E} (ht : t ∈ K.faces) :
    convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ K'.space := h.1 ▸ K.convexHull_subset_space ht hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K' hx'
    exact mem_biUnion (x := s) ⟨hs, h.convexHull_subset_of_mem_openSimplex ht hs hxs hx⟩
      (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull s hxs)
  · exact iUnion₂_subset fun s hs => hs.2

theorem exists_face_subset_of_mem (h : IsSubdivision K' K) {t : Finset E} (ht : t ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ∈ K'.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  have hx' : x ∈ K'.space := h.1 ▸ K.convexHull_subset_space ht hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K' hx'
  exact ⟨s, hs, TopCombDG.Analysis.Convex.openSimplex_subset_convexHull s hxs,
    h.convexHull_subset_of_mem_openSimplex ht hs hxs hx⟩

end IsSubdivision

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Derived.lean -/

section

open Set

namespace TopCombDG.Topology.PiecewiseLinear

theorem image_filter_mem_eq {α β : Type*} [DecidableEq β] {f : α → β} {d : Finset α}
    {g : Finset β} (hg : g ⊆ d.image f) : (d.filter fun a => f a ∈ g).image f = g := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp ha).2
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hg hp)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩, rfl⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsFlag (K : Geometry.SimplicialComplex ℝ E) (d : Finset (Finset E)) : Prop :=
  (∀ s ∈ d, s ∈ K.faces) ∧ ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s

namespace IsFlag

variable {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}

theorem mem_faces (h : IsFlag K d) {s : Finset E} (hs : s ∈ d) : s ∈ K.faces := h.1 s hs

theorem subset_or_subset (h : IsFlag K d) {s t : Finset E} (hs : s ∈ d) (ht : t ∈ d) :
    s ⊆ t ∨ t ⊆ s :=
  h.2 s hs t ht

theorem mono (h : IsFlag K d) {d' : Finset (Finset E)} (hd' : d' ⊆ d) : IsFlag K d' :=
  ⟨fun s hs => h.1 s (hd' hs), fun s hs t ht => h.2 s (hd' hs) t (hd' ht)⟩

theorem coe_subset_faces (h : IsFlag K d) : (d : Set (Finset E)) ⊆ K.faces :=
  fun s hs => h.1 s (Finset.mem_coe.mp hs)

theorem exists_top (h : IsFlag K d) (hd : d.Nonempty) : ∃ u ∈ d, ∀ s ∈ d, s ⊆ u := by
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image Finset.card hd
  refine ⟨u, hu, fun s hs => ?_⟩
  rcases h.subset_or_subset hs hu with hsu | hus
  · exact hsu
  · exact (Finset.eq_of_subset_of_card_le hus (hmax s hs)).ge

theorem exists_mem_top_notMem (h : IsFlag K d) {s₀ : Finset E} (hs₀ : s₀ ∈ d)
    (htop : ∀ s ∈ d, s ⊆ s₀) : ∃ v ∈ s₀, ∀ s ∈ d, s ≠ s₀ → v ∉ s := by
  classical
  by_cases hrest : (d.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (h.mono (Finset.erase_subset s₀ d)).exists_top hrest
    have hss : s₁ ⊂ s₀ := Finset.ssubset_iff_subset_ne.mpr
      ⟨htop s₁ (Finset.mem_of_mem_erase hs₁), Finset.ne_of_mem_erase hs₁⟩
    obtain ⟨v, hv, hvs₁⟩ := Finset.exists_of_ssubset hss
    exact ⟨v, hv, fun s hs hne hvs => hvs₁ (htop₁ s (Finset.mem_erase.mpr ⟨hne, hs⟩) hvs)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (h.mem_faces hs₀)
    refine ⟨v, hv, fun s hs hne => ?_⟩
    have hmem : s ∈ d.erase s₀ := Finset.mem_erase.mpr ⟨hne, hs⟩
    rw [hrest] at hmem
    exact absurd hmem (Finset.notMem_empty s)

end IsFlag

section Derived

variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ Analysis.Convex.openSimplex s)

include hc

theorem injOn_faces_of_mem_openSimplex : Set.InjOn c K.faces := by
  intro s hs t ht h
  refine face_eq_of_mem_openSimplex K hs ht (hc s hs) ?_
  rw [h]
  exact hc t ht

theorem mem_convexHull_of_subset_of_mem_openSimplex {u s : Finset E} (hsu : s ⊆ u)
    (hs : s ∈ K.faces) : c s ∈ convexHull ℝ (u : Set E) :=
  convexHull_mono (Finset.coe_subset.mpr hsu)
    (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull s (hc s hs))

theorem weights_pos_iff_of_mem_openSimplex {u s : Finset E} (hu : u ∈ K.faces) (hsu : s ⊆ u)
    (hs : s ∈ K.faces) {v : E} (hv : v ∈ u) : 0 < weights u (c s) v ↔ v ∈ s :=
  (mem_openSimplex_iff_weights_pos (K.indep hu) hsu
    (mem_convexHull_of_subset_of_mem_openSimplex K hc hsu hs)).mp (hc s hs) v hv

theorem IsFlag.injOn {d : Finset (Finset E)} (hd : IsFlag K d) :
    Set.InjOn c (d : Set (Finset E)) :=
  (injOn_faces_of_mem_openSimplex K hc).mono hd.coe_subset_faces

theorem mem_openSimplex_top [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {x : E}
    (hx : x ∈ Analysis.Convex.openSimplex (d.image c)) : x ∈ Analysis.Convex.openSimplex u := by
  obtain ⟨l, hl₀, hl₁, hlx⟩ := (mem_openSimplex_image_iff (hd.injOn K hc)).mp hx
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    rw [← hlx]
    exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hl₀ s hs).le) hl₁ hcs
  rw [mem_openSimplex_self_iff (K.indep huK) hxu]
  intro v hv
  rw [← hlx, weights_sum_smul (K.indep huK) d hcs (fun s hs => (hl₀ s hs).le) hl₁ v hv]
  refine Finset.sum_pos' (fun s hs => mul_nonneg (hl₀ s hs).le (weights_nonneg (hcs s hs) hv))
    ⟨u, hu, mul_pos (hl₀ u hu) ?_⟩
  exact (weights_pos_iff_of_mem_openSimplex K hc huK (Finset.Subset.refl u) huK hv).mpr hv

theorem top_coeff_le {d d' : Finset (Finset E)} (hd : IsFlag K d)
    (hd' : IsFlag K d') {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) (hu' : u ∈ d')
    (htop' : ∀ s ∈ d', s ⊆ u) {l l' : Finset E → ℝ} (hl₀ : ∀ s ∈ d, 0 < l s)
    (hl₁ : ∑ s ∈ d, l s = 1) (hl'₀ : ∀ s ∈ d', 0 < l' s) (hl'₁ : ∑ s ∈ d', l' s = 1)
    (heq : ∑ s ∈ d, l s • c s = ∑ s ∈ d', l' s • c s) : l' u ≤ l u := by
  classical
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  have hcs' : ∀ s ∈ d', c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop' s hs) (hd'.mem_faces hs)
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
    have hs₁u : s₁ ⊂ u :=
      Finset.ssubset_iff_subset_ne.mpr ⟨htop s₁ (Finset.mem_of_mem_erase hs₁),
        Finset.ne_of_mem_erase hs₁⟩
    obtain ⟨v, hvu, hvs₁⟩ := Finset.exists_of_ssubset hs₁u
    have hw : weights u (∑ s ∈ d, l s • c s) v = weights u (∑ s ∈ d', l' s • c s) v := by
      rw [heq]
    rw [weights_sum_smul (K.indep huK) d hcs (fun s hs => (hl₀ s hs).le) hl₁ v hvu,
      weights_sum_smul (K.indep huK) d' hcs' (fun s hs => (hl'₀ s hs).le) hl'₁ v hvu] at hw
    have hleft : ∑ s ∈ d, l s * weights u (c s) v = l u * weights u (c u) v := by
      rw [← Finset.add_sum_erase d _ hu]
      have hzero : ∑ s ∈ d.erase u, l s * weights u (c s) v = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hvs : v ∉ s := fun hvs => hvs₁ (htop₁ s hs hvs)
        have h0 : weights u (c s) v = 0 :=
          le_antisymm (not_lt.mp (mt (weights_pos_iff_of_mem_openSimplex K hc huK
            (htop s (Finset.mem_of_mem_erase hs)) (hd.mem_faces (Finset.mem_of_mem_erase hs))
            hvu).mp hvs)) (weights_nonneg (hcs s (Finset.mem_of_mem_erase hs)) hvu)
        rw [h0, mul_zero]
      rw [hzero, add_zero]
    have hright : l' u * weights u (c u) v ≤ ∑ s ∈ d', l' s * weights u (c s) v :=
      Finset.single_le_sum (fun s hs => mul_nonneg (hl'₀ s hs).le (weights_nonneg (hcs' s hs) hvu))
        hu'
    have hpos : 0 < weights u (c u) v :=
      (weights_pos_iff_of_mem_openSimplex K hc huK (Finset.Subset.refl u) huK hvu).mpr hvu
    rw [hleft] at hw
    exact le_of_mul_le_mul_right (hw ▸ hright) hpos
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    have hd1 : d = {u} := by
      ext s
      constructor
      · intro hs
        by_contra hne
        have : s ∈ d.erase u := Finset.mem_erase.mpr ⟨fun h => hne (h ▸ Finset.mem_singleton_self
            u), hs⟩
        rw [hrest] at this
        exact absurd this (Finset.notMem_empty s)
      · intro hs
        rw [Finset.mem_singleton] at hs
        exact hs ▸ hu
    have hlu : l u = 1 := by
      rw [hd1, Finset.sum_singleton] at hl₁
      exact hl₁
    rw [hlu]
    calc l' u ≤ ∑ s ∈ d', l' s := Finset.single_le_sum (fun s hs => (hl'₀ s hs).le) hu'
      _ = 1 := hl'₁

theorem eq_of_mem_openSimplex_image_aux [DecidableEq E] :
    ∀ (n : ℕ) {d d' : Finset (Finset E)}, d.card ≤ n → IsFlag K d → IsFlag K d' →
      d.Nonempty → d'.Nonempty → ∀ {x : E}, x ∈ Analysis.Convex.openSimplex (d.image c) →
        x ∈ Analysis.Convex.openSimplex (d'.image c) → d = d' := by
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := face_eq_of_mem_openSimplex K (hd.mem_faces hu) (hd'.mem_faces hu')
      (mem_openSimplex_top K hc hd hu htop hx) (mem_openSimplex_top K hc hd' hu' htop' hx')
    subst huu'
    obtain ⟨l, hl₀, hl₁, hlx⟩ := (mem_openSimplex_image_iff (hd.injOn K hc)).mp hx
    obtain ⟨l', hl'₀, hl'₁, hl'x⟩ := (mem_openSimplex_image_iff (hd'.injOn K hc)).mp hx'
    have heq : ∑ s ∈ d, l s • c s = ∑ s ∈ d', l' s • c s := hlx.trans hl'x.symm
    have hlu : l u = l' u :=
      le_antisymm (top_coeff_le K hc hd' hd hu' htop' hu htop hl'₀ hl'₁ hl₀ hl₁ heq.symm)
        (top_coeff_le K hc hd hd' hu htop hu' htop' hl₀ hl₁ hl'₀ hl'₁ heq)
    have hrest : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, u ∈ e → (∀ s ∈ e, 0 < m s) →
        ∑ s ∈ e, m s = 1 → m u < 1 → (e.erase u).Nonempty := by
      intro e m hue hm₀ hm₁ hmu
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : ∑ s ∈ e, m s = m u := by
        rw [← Finset.add_sum_erase e _ hue, hemp, Finset.sum_empty, add_zero]
      rw [hm₁] at h1
      exact absurd h1.symm hmu.ne
    by_cases hlu1 : l u = 1
    · have hsingle : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, IsFlag K e → u ∈ e →
          (∀ s ∈ e, 0 < m s) → ∑ s ∈ e, m s = 1 → m u = 1 → e = {u} := by
        intro e m _ hue hm₀ hm₁ hmu
        have hzero : ∑ s ∈ e.erase u, m s = 0 := by
          have := Finset.add_sum_erase e m hue
          rw [hm₁, hmu] at this
          linarith
        have hemp : e.erase u = ∅ := by
          by_contra hne
          have hpos : 0 < ∑ s ∈ e.erase u, m s :=
            Finset.sum_pos (fun s hs => hm₀ s (Finset.mem_of_mem_erase hs))
              (Finset.nonempty_iff_ne_empty.mpr hne)
          exact absurd hzero hpos.ne'
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          by_contra hne
          have : s ∈ e.erase u := Finset.mem_erase.mpr ⟨hne, hs⟩
          rw [hemp] at this
          exact absurd this (Finset.notMem_empty s)
        · intro hs
          exact hs ▸ hue
      rw [hsingle hd hu hl₀ hl₁ hlu1, hsingle hd' hu' hl'₀ hl'₁ (hlu ▸ hlu1)]
    · have hlt : l u < 1 :=
        lt_of_le_of_ne (hl₁ ▸ Finset.single_le_sum (fun s hs => (hl₀ s hs).le) hu) hlu1
      have hne₁ := hrest hu hl₀ hl₁ hlt
      have hne₁' := hrest hu' hl'₀ hl'₁ (hlu ▸ hlt)
      have hremainder : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, IsFlag K e → u ∈ e →
          (∀ s ∈ e, 0 < m s) → ∑ s ∈ e, m s = 1 → ∑ s ∈ e, m s • c s = x → m u < 1 →
          (1 - m u)⁻¹ • (x - m u • c u) ∈ Analysis.Convex.openSimplex ((e.erase u).image c) := by
        intro e m he hue hm₀ hm₁ hmx hmu
        rw [mem_openSimplex_image_iff ((he.mono (Finset.erase_subset u e)).injOn K hc)]
        have hne0 : 1 - m u ≠ 0 := (sub_pos.mpr hmu).ne'
        refine ⟨fun s => m s / (1 - m u),
          fun s hs => div_pos (hm₀ s (Finset.mem_of_mem_erase hs)) (sub_pos.mpr hmu), ?_, ?_⟩
        · simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_erase_eq_sub hue, hm₁, mul_inv_cancel₀ hne0]
        · simp_rw [div_eq_inv_mul, mul_smul]
          rw [← Finset.smul_sum, Finset.sum_erase_eq_sub hue, hmx]
      have hyd := hremainder hd hu hl₀ hl₁ hlx hlt
      have hyd' := hremainder hd' hu' hl'₀ hl'₁ hl'x (hlu ▸ hlt)
      rw [hlu] at hyd
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hne₁ hne₁' hyd hyd'
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]

theorem eq_of_mem_openSimplex_image [DecidableEq E] {d d' : Finset (Finset E)} (hd : IsFlag K d)
    (hd' : IsFlag K d') (hne : d.Nonempty) (hne' : d'.Nonempty) {x : E}
    (hx : x ∈ Analysis.Convex.openSimplex (d.image c))
    (hx' : x ∈ Analysis.Convex.openSimplex (d'.image c)) : d = d' :=
  eq_of_mem_openSimplex_image_aux K hc d.card le_rfl hd hd' hne hne' hx hx'

theorem weights_eq_zero_of_notMem {u s : Finset E} (hu : u ∈ K.faces) (hsu : s ⊆ u)
    (hs : s ∈ K.faces) {v : E} (hv : v ∈ u) (hvs : v ∉ s) : weights u (c s) v = 0 :=
  le_antisymm (not_lt.mp (mt (weights_pos_iff_of_mem_openSimplex K hc hu hsu hs hv).mp hvs))
    (weights_nonneg (mem_convexHull_of_subset_of_mem_openSimplex K hc hsu hs) hv)

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (Finset E)} (hd : IsFlag K d) (hne : d.Nonempty)
    {m : Finset E → ℝ} (hm₀ : ∑ s ∈ d, m s = 0) (hmx : ∑ s ∈ d, m s • c s = 0) :
    ∀ s ∈ d, m s = 0 := by
  classical
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  let a : Finset E → ℝ := fun s => max (m s) 0
  let b : Finset E → ℝ := fun s => max (-m s) 0
  have hab : ∀ s, a s - b s = m s := fun s => max_zero_sub_max_neg_zero_eq_self (m s)
  have ha₀ : ∀ s, 0 ≤ a s := fun s => le_max_right _ _
  have hb₀ : ∀ s, 0 ≤ b s := fun s => le_max_right _ _
  have hsum : ∑ s ∈ d, a s = ∑ s ∈ d, b s := by
    have h := hm₀
    simp_rw [← hab, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hsmul : ∑ s ∈ d, a s • c s = ∑ s ∈ d, b s • c s := by
    have h := hmx
    simp_rw [← hab, sub_smul, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  by_cases hW : ∑ s ∈ d, a s = 0
  · have ha : ∀ s ∈ d, a s = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => ha₀ s).mp hW
    have hb : ∀ s ∈ d, b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hb₀ s).mp (hsum ▸ hW)
    intro s hs
    rw [← hab s, ha s hs, hb s hs, sub_zero]
  · have hWpos : 0 < ∑ s ∈ d, a s :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ => ha₀ s) (Ne.symm hW)
    set W := ∑ s ∈ d, a s with hWdef
    have hla : ∀ s ∈ d, 0 ≤ a s / W := fun s _ => div_nonneg (ha₀ s) hWpos.le
    have hlb : ∀ s ∈ d, 0 ≤ b s / W := fun s _ => div_nonneg (hb₀ s) hWpos.le
    have hla₁ : ∑ s ∈ d, a s / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hWpos.ne']
    have hlb₁ : ∑ s ∈ d, b s / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hsum, mul_inv_cancel₀ hWpos.ne']
    have hpts : ∑ s ∈ d, (a s / W) • c s = ∑ s ∈ d, (b s / W) • c s := by
      simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      rw [hsmul]
    have hweights : ∀ v ∈ u, ∑ s ∈ d, a s / W * weights u (c s) v =
        ∑ s ∈ d, b s / W * weights u (c s) v := by
      intro v hv
      rw [← weights_sum_smul (K.indep huK) d hcs hla hla₁ v hv,
        ← weights_sum_smul (K.indep huK) d hcs hlb hlb₁ v hv, hpts]
    set S := d.filter fun s => m s ≠ 0 with hSdef
    have hSflag : IsFlag K S := hd.mono (Finset.filter_subset _ _)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      apply hW
      exact Finset.sum_eq_zero fun s hs => by
        have : m s = 0 := not_not.mp (hemp hs)
        simp [a, this]
    obtain ⟨s₀, hs₀, htop₀⟩ := hSflag.exists_top hSne
    obtain ⟨v, hv, hvs⟩ := hSflag.exists_mem_top_notMem hs₀ htop₀
    have hs₀d : s₀ ∈ d := Finset.mem_of_mem_filter s₀ hs₀
    have hvu : v ∈ u := htop s₀ hs₀d hv
    have hsingle : ∀ f : Finset E → ℝ, (∀ s ∈ d, m s = 0 → f s = 0) →
        ∑ s ∈ d, f s * weights u (c s) v = f s₀ * weights u (c s₀) v := by
      intro f hf
      refine Finset.sum_eq_single s₀ (fun s hs hne => ?_) fun h => absurd hs₀d h
      by_cases hms : m s = 0
      · rw [hf s hs hms, zero_mul]
      · have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hs, hms⟩
        rw [weights_eq_zero_of_notMem K hc huK (htop s hs) (hd.mem_faces hs) hvu
          (hvs s hsS hne), mul_zero]
    have hkey := hweights v hvu
    rw [hsingle (fun s => a s / W) fun s _ hms => by simp [a, hms],
      hsingle (fun s => b s / W) fun s _ hms => by simp [b, hms]] at hkey
    have hpos : 0 < weights u (c s₀) v :=
      (weights_pos_iff_of_mem_openSimplex K hc huK (htop s₀ hs₀d) (hd.mem_faces hs₀d) hvu).mpr hv
    have hab₀ : a s₀ / W = b s₀ / W := mul_right_cancel₀ hpos.ne' hkey
    have hms₀ : m s₀ = 0 := by
      rw [← hab s₀, sub_eq_zero]
      exact (div_left_inj₀ hWpos.ne').mp hab₀
    exact absurd hms₀ (Finset.mem_filter.mp hs₀).2

theorem affineIndependent_image [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    (hne : d.Nonempty) : AffineIndependent ℝ ((↑) : ((d.image c : Finset E) : Set E) → E) := by
  have hind : AffineIndependent ℝ fun s : d => c s := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : Finset E → ℝ := fun s => if h : s ∈ d then w ⟨s, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ s ∈ d, m s = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ s ∈ d, m s • c s = 0 := by
      rw [← Finset.sum_coe_sort d (fun s => m s • c s)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero K hc hd hne hm₀ hmx i i.2
  have hrange : Set.range (fun s : d => c s) = ((d.image c : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

noncomputable def derived [DecidableEq E] : Geometry.SimplicialComplex ℝ E where
  faces := {f | ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ f = d.image c}
  isRelLowerSet_faces := by
    rintro f ⟨d, hd, hne, rfl⟩
    refine ⟨hne.image c, fun g hgf hg => ?_⟩
    refine ⟨d.filter fun s => c s ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
      (image_filter_mem_eq hgf).symm⟩
    obtain ⟨p, hp⟩ := hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hgf hp)
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
  indep := by
    rintro f ⟨d, hd, hne, rfl⟩
    exact affineIndependent_image K hc hd hne
  inter_subset_convexHull := by
    rintro f g ⟨d, hd, hne, rfl⟩ ⟨d', hd', hne', rfl⟩ x ⟨hxf, hxg⟩
    obtain ⟨T, hTf, hTne, hxT⟩ := TopCombDG.Analysis.Convex.exists_openSimplex_of_mem_convexHull hxf
    obtain ⟨T', hTg, hTne', hxT'⟩ :=
      TopCombDG.Analysis.Convex.exists_openSimplex_of_mem_convexHull hxg
    rw [← image_filter_mem_eq hTf] at hxT
    rw [← image_filter_mem_eq hTg] at hxT'
    have heT : (d.filter fun s => c s ∈ T).Nonempty := by
      obtain ⟨p, hp⟩ := hTne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hTf hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    have heT' : (d'.filter fun s => c s ∈ T').Nonempty := by
      obtain ⟨p, hp⟩ := hTne'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hTg hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    have heq := eq_of_mem_openSimplex_image K hc (hd.mono (Finset.filter_subset _ _))
      (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
    refine convexHull_mono ?_ (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull _ hxT)
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_of_mem_filter s hs)), ?_⟩
    rw [heq] at hs
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_of_mem_filter s hs))

theorem mem_derived_faces_iff [DecidableEq E] {f : Finset E} :
    f ∈ (derived K hc).faces ↔ ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ f = d.image c :=
  Iff.rfl

theorem exists_flag_of_mem_openSimplex_aux [DecidableEq E] :
    ∀ (n : ℕ) {u : Finset E}, u.card ≤ n → u ∈ K.faces →
      ∀ {x : E}, x ∈ Analysis.Convex.openSimplex u →
      ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, s ⊆ u) ∧
        x ∈ convexHull ℝ ((d.image c : Finset E) : Set E) := by
  intro n
  induction n with
  | zero =>
    intro u hcard hu x _
    exact absurd (Finset.card_pos.mpr (K.nonempty_of_mem_faces hu)) (by omega)
  | succ n ih =>
    intro u hcard hu x hx
    have hindep := K.indep hu
    have hxu : x ∈ convexHull ℝ (u : Set E) :=
      TopCombDG.Analysis.Convex.openSimplex_subset_convexHull u hx
    have hcu : c u ∈ convexHull ℝ (u : Set E) :=
      TopCombDG.Analysis.Convex.openSimplex_subset_convexHull u (hc u hu)
    have hw : ∀ v ∈ u, 0 < weights u x v := (mem_openSimplex_self_iff hindep hxu).mp hx
    have hμ : ∀ v ∈ u, 0 < weights u (c u) v := (mem_openSimplex_self_iff hindep hcu).mp (hc u hu)
    obtain ⟨v₀, hv₀, hmin⟩ :=
      u.exists_min_image (fun v => weights u x v / weights u (c u) v) (K.nonempty_of_mem_faces hu)
    set r := weights u x v₀ / weights u (c u) v₀ with hrdef
    have hrpos : 0 < r := div_pos (hw v₀ hv₀) (hμ v₀ hv₀)
    have hrle : ∀ v ∈ u, r * weights u (c u) v ≤ weights u x v := fun v hv =>
      (le_div_iff₀ (hμ v hv)).mp (hmin v hv)
    have hr1 : r ≤ 1 := by
      have h1 : ∑ v ∈ u, r * weights u (c u) v ≤ ∑ v ∈ u, weights u x v :=
        Finset.sum_le_sum hrle
      rw [← Finset.mul_sum, sum_weights hcu, sum_weights hxu, mul_one] at h1
      exact h1
    by_cases hr : r = 1
    · have hle : ∀ v ∈ u, weights u (c u) v ≤ weights u x v := fun v hv => by
        simpa [hr] using hrle v hv
      have hwμ : ∀ v ∈ u, weights u (c u) v = weights u x v :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [sum_weights hcu, sum_weights hxu])
      have hxc : x = c u := by
        rw [← sum_weights_smul hxu, ← sum_weights_smul hcu]
        exact Finset.sum_congr rfl fun v hv => by rw [hwμ v hv]
      refine ⟨{u}, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩, Finset.singleton_nonempty u,
        fun s hs => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hs
        exact hs ▸ hu
      · rw [Finset.mem_singleton] at hs ht
        exact Or.inl (hs ▸ ht ▸ Finset.Subset.refl u)
      · rw [Finset.mem_singleton] at hs
        exact hs ▸ Finset.Subset.refl u
      · rw [Finset.image_singleton, Finset.coe_singleton, hxc]
        exact subset_convexHull ℝ _ (mem_singleton _)
    · have hrlt : r < 1 := lt_of_le_of_ne hr1 hr
      have h1r : 0 < 1 - r := sub_pos.mpr hrlt
      let w' : E → ℝ := fun v => (weights u x v - r * weights u (c u) v) / (1 - r)
      have hw'₀ : ∀ v ∈ u, 0 ≤ w' v := fun v hv =>
        div_nonneg (sub_nonneg.mpr (hrle v hv)) h1r.le
      have hw'₁ : ∑ v ∈ u, w' v = 1 := by
        simp only [w']
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hxu,
          sum_weights hcu, mul_one, mul_inv_cancel₀ h1r.ne']
      set y := ∑ v ∈ u, w' v • v with hydef
      have hy : y ∈ convexHull ℝ (u : Set E) :=
        mem_convexHull_iff_exists_weights.mpr ⟨w', hw'₀, hw'₁, rfl⟩
      have hwy : ∀ v ∈ u, weights u y v = w' v := weights_eq hindep hy hw'₁ rfl
      have hw'v₀ : w' v₀ = 0 := by
        simp only [w', hrdef]
        rw [div_mul_cancel₀ _ (hμ v₀ hv₀).ne', sub_self, zero_div]
      obtain ⟨t, htu, htne, hyt⟩ :=
        TopCombDG.Analysis.Convex.exists_openSimplex_of_mem_convexHull hy
      have htne' : t ≠ u := by
        intro htu'
        subst htu'
        have := (mem_openSimplex_self_iff hindep hy).mp hyt v₀ hv₀
        rw [hwy v₀ hv₀, hw'v₀] at this
        exact lt_irrefl _ this
      have htss : t ⊂ u := Finset.ssubset_iff_subset_ne.mpr ⟨htu, htne'⟩
      have htK : t ∈ K.faces := K.down_closed hu htu htne
      have hcard' : t.card ≤ n := by
        have := Finset.card_lt_card htss
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hcard' htK hyt
      refine ⟨insert u d₁, ⟨fun s hs => ?_, fun s hs t' ht' => ?_⟩,
        Finset.insert_nonempty u d₁, fun s hs => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
          exact hu
        · exact hd₁.mem_faces hs
      · rcases Finset.mem_insert.mp hs with hsu | hs <;>
          rcases Finset.mem_insert.mp ht' with htu' | ht'
        · rw [hsu, htu']
          exact Or.inl (Finset.Subset.refl _)
        · rw [hsu]
          exact Or.inr ((htop₁ t' ht').trans htu)
        · rw [htu']
          exact Or.inl ((htop₁ s hs).trans htu)
        · exact hd₁.subset_or_subset hs ht'
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
        · exact (htop₁ s hs).trans htu
      · have hx' : x = r • c u + (1 - r) • y := by
          rw [hydef, ← sum_weights_smul hxu, ← sum_weights_smul hcu]
          simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          simp only [w']
          field_simp
          ring
        rw [hx']
        refine (convex_convexHull ℝ _) ?_ ?_ hrpos.le h1r.le (by ring)
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem c (Finset.mem_insert_self u d₁)))
        · exact convexHull_mono (Finset.coe_subset.mpr
            (Finset.image_subset_image (Finset.subset_insert u d₁))) hyd₁

theorem exists_flag_of_mem_openSimplex [DecidableEq E] {u : Finset E} (hu : u ∈ K.faces) {x : E}
    (hx : x ∈ Analysis.Convex.openSimplex u) :
    ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, s ⊆ u) ∧
      x ∈ convexHull ℝ ((d.image c : Finset E) : Set E) :=
  exists_flag_of_mem_openSimplex_aux K hc u.card le_rfl hu hx

theorem convexHull_image_subset [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    {u : Finset E} (htop : ∀ s ∈ d, s ⊆ u) :
    convexHull ℝ ((d.image c : Finset E) : Set E) ⊆ convexHull ℝ (u : Set E) := by
  refine convexHull_min (fun p hp => ?_) (convex_convexHull ℝ _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)

theorem derived_isSubdivision [DecidableEq E] : IsSubdivision (derived K hc) K := by
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived K hc).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact K.convexHull_subset_space (hd.mem_faces hu) (convexHull_image_subset K hc hd htop hxf)
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex K hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_flag_of_mem_openSimplex K hc hu hxu
    exact (derived K hc).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd
  · rintro f ⟨d, hd, hne, rfl⟩
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact ⟨u, hd.mem_faces hu, convexHull_image_subset K hc hd htop⟩

end Derived

theorem centroid_mem_openSimplex {s : Finset E} (hs : s.Nonempty) :
    s.centroid ℝ id ∈ Analysis.Convex.openSimplex s := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun v _ => inv_pos.mpr hcard, ?_, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  · rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.centroidWeights_apply]; rfl

theorem centroid_mem_openSimplex_of_mem_faces (K : Geometry.SimplicialComplex ℝ E) :
    ∀ s ∈ K.faces, s.centroid ℝ id ∈ Analysis.Convex.openSimplex s :=
  fun _ hs => centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)

noncomputable def barycentricSubdivision [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E :=
  derived K (centroid_mem_openSimplex_of_mem_faces K)

theorem barycentricSubdivision_isSubdivision [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    IsSubdivision (barycentricSubdivision K) K :=
  derived_isSubdivision K (centroid_mem_openSimplex_of_mem_faces K)

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/PLCellComplexTopology.lean -/

section

section ArrangementBody

open Set Topology

namespace TopCombDG.Topology.PiecewiseLinear

theorem signType_cases_of_sign {a : ℝ} {s : SignType} :
    (SignType.sign a = s ∨ SignType.sign a = 0) ↔
      (s = 0 → a = 0) ∧ (s = 1 → 0 ≤ a) ∧ (s = -1 → a ≤ 0) := by
  rcases s with _ | _ | _
  · simp [sign_eq_zero_iff]
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_neg_one_iff.mp
          h).le⟩
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_zero_iff.mp
          h).le⟩
    · rintro ⟨-, -, h⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_neg_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h')
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_one_iff.mp h).le, fun h1 => by simp at h1⟩
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_zero_iff.mp h).ge,
          fun h1 => by simp at h1⟩
    · rintro ⟨-, h, -⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h'.symm)

theorem isClosed_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsClosed {y | q y}) : IsClosed {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isClosed_univ

theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsOpen {y | q y}) : IsOpen {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isOpen_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Cells

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ)

def SignLE (σ σ' : ι → SignType) : Prop := ∀ k, σ k = σ' k ∨ σ k = 0

protected theorem SignLE.refl (σ : ι → SignType) : SignLE σ σ := fun _ => Or.inl rfl

protected theorem SignLE.trans {σ σ' σ'' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ'') :
    SignLE σ σ'' := fun k => by
  rcases h k with h1 | h1
  · rw [h1]
    exact h' k
  · exact Or.inr h1

protected theorem SignLE.antisymm {σ σ' : ι → SignType} (h : SignLE σ σ')
    (h' : SignLE σ' σ) : σ = σ' := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · rcases h' k with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

noncomputable def signVec (x : E) : ι → SignType := fun k => SignType.sign (l k x)

def openCell (σ : ι → SignType) : Set E := {y | signVec l y = σ}

def closedCell (σ : ι → SignType) : Set E := {y | SignLE (signVec l y) σ}

theorem mem_openCell_iff {σ : ι → SignType} {y : E} : y ∈ openCell l σ ↔ signVec l y = σ := Iff.rfl

theorem mem_closedCell_iff {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔ SignLE (signVec l y) σ := Iff.rfl

theorem mem_openCell_signVec (x : E) : x ∈ openCell l (signVec l x) := rfl

theorem openCell_subset_closedCell (σ : ι → SignType) : openCell l σ ⊆ closedCell l σ :=
  fun _ hy => hy ▸ SignLE.refl _

theorem closedCell_mono {σ σ' : ι → SignType} (h : SignLE σ σ') :
    closedCell l σ ⊆ closedCell l σ' :=
  fun _ hy => SignLE.trans hy h

theorem closedCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    closedCell l (signVec l y) ⊆ closedCell l σ :=
  closedCell_mono l hy

theorem openCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    openCell l (signVec l y) ⊆ closedCell l σ :=
  (openCell_subset_closedCell l _).trans (closedCell_signVec_subset l hy)

theorem openCell_disjoint {σ σ' : ι → SignType} (h : σ ≠ σ') :
    Disjoint (openCell l σ) (openCell l σ') :=
  Set.disjoint_left.mpr fun _ hy hy' => h (hy.symm.trans hy')

theorem signLE_of_openCell_subset_closedCell {σ σ' : ι → SignType} {x : E} (hx : x ∈ openCell l σ)
    (h : openCell l σ ⊆ closedCell l σ') : SignLE σ σ' :=
  hx ▸ h hx

theorem mem_closedCell_iff_forall {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔
      ∀ k, (σ k = 0 → l k y = 0) ∧ (σ k = 1 → 0 ≤ l k y) ∧ (σ k = -1 → l k y ≤ 0) := by
  simp only [mem_closedCell_iff, SignLE, signVec, signType_cases_of_sign]

theorem eq_zero_of_mem_closedCell {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) {k : ι}
    (hk : σ k = 0) : l k y = 0 :=
  ((mem_closedCell_iff_forall l).mp hy k).1 hk

theorem combo_mem_openCell {σ : ι → SignType} {p y : E} (hp : p ∈ openCell l σ)
    (hy : y ∈ closedCell l σ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ openCell l σ := by
  funext k
  have hpk : SignType.sign (l k p) = σ k := congrFun hp k
  have hyk := (mem_closedCell_iff_forall l).mp hy k
  change SignType.sign (l k (a • p + b • y)) = σ k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  rcases hσ : σ k with _ | _ | _
  · rw [hσ] at hpk hyk
    rw [sign_eq_zero_iff.mp hpk, hyk.1 rfl]
    simp
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_neg_one_iff.mp hpk
    have h2 := hyk.2.2 rfl
    exact sign_eq_neg_one_iff.mpr (by nlinarith)
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_one_iff.mp hpk
    have h2 := hyk.2.1 rfl
    exact sign_eq_one_iff.mpr (by nlinarith)

theorem convex_closedCell (σ : ι → SignType) : Convex ℝ (closedCell l σ) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_closedCell_iff_forall] at hy hy' ⊢
  intro k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  obtain ⟨h0, h1, h2⟩ := hy k
  obtain ⟨h0', h1', h2'⟩ := hy' k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h0 h, h0' h]
    ring
  · nlinarith [h1 h, h1' h]
  · nlinarith [h2 h, h2' h]

theorem exists_ne_zero_eq_zero_of_notMem_openCell {σ : ι → SignType} {y : E}
    (hy : y ∈ closedCell l σ) (hyo : y ∉ openCell l σ) : ∃ k, σ k ≠ 0 ∧ l k y = 0 := by
  by_contra h
  push Not at h
  apply hyo
  funext k
  rcases hy k with h1 | h1
  · exact h1
  · by_cases hσ : σ k = 0
    · rw [hσ]
      exact h1
    · exact absurd (sign_eq_zero_iff.mp h1) (h k hσ)

theorem closedCell_subset_hyperplane {σ : ι → SignType} {k : ι} (hk : σ k = 0) :
    closedCell l σ ⊆ {y | l k y = 0} :=
  fun _ hy => eq_zero_of_mem_closedCell l hy hk

theorem mem_openCell_of_lt {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ}
    (hT : 0 < T) (hlt : T < T') (hy' : p + T' • (x - p) ∈ closedCell l σ) :
    p + T • (x - p) ∈ openCell l σ := by
  have hT' : 0 < T' := hT.trans hlt
  have hcombo : p + T • (x - p) = (1 - T / T') • p + (T / T') • (p + T' • (x - p)) := by
    have hTT : T / T' * T' = T := div_mul_cancel₀ T hT'.ne'
    rw [smul_add, smul_smul, hTT, sub_smul, one_smul]
    abel
  rw [hcombo]
  exact combo_mem_openCell l hp hy' (by rw [sub_pos, div_lt_one hT']; exact hlt)
    (div_nonneg hT.le hT'.le) (by ring)

theorem exit_unique {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') (hy : p + T • (x - p) ∈ closedCell l σ)
    (hy' : p + T' • (x - p) ∈ closedCell l σ) (hyo : p + T • (x - p) ∉ openCell l σ)
    (hyo' : p + T' • (x - p) ∉ openCell l σ) : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd (mem_openCell_of_lt l hp hT hlt hy') hyo
  · exact heq
  · exact absurd (mem_openCell_of_lt l hp hT' hgt hy) hyo'

variable [FiniteDimensional ℝ E]

theorem isClosed_closedCell (σ : ι → SignType) : IsClosed (closedCell l σ) := by
  have h : closedCell l σ = ⋂ k, ({y | σ k = 0 → l k y = 0} ∩ {y | σ k = 1 → 0 ≤ l k y} ∩
      {y | σ k = -1 → l k y ≤ 0}) := by
    ext y
    rw [mem_closedCell_iff_forall, mem_iInter]
    refine forall_congr' fun k => ?_
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [h]
  refine isClosed_iInter fun k => ?_
  have hc : Continuous (l k) := (l k).continuous_of_finiteDimensional
  exact ((isClosed_setOf_imp _ (isClosed_eq hc continuous_const)).inter
    (isClosed_setOf_imp _ (isClosed_le continuous_const hc))).inter
    (isClosed_setOf_imp _ (isClosed_le hc continuous_const))

theorem exists_extension_of_mem_openCell [Finite ι] {σ : ι → SignType} {p y : E}
    (hp : p ∈ closedCell l σ) (hy : y ∈ openCell l σ) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ, y + t • (y - p) ∈ openCell l σ := by
  let g : ι → ℝ → ℝ := fun k t => l k (y + t • (y - p))
  have hg : ∀ k, Continuous (g k) := fun k =>
    (l k).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : ∀ k, g k 0 = l k y := fun k => by simp [g]
  let U : Set ℝ := ⋂ k, ({t | σ k = 1 → 0 < g k t} ∩ {t | σ k = -1 → g k t < 0})
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun k =>
      (isOpen_setOf_imp _ (isOpen_lt continuous_const (hg k))).inter
        (isOpen_setOf_imp _ (isOpen_lt (hg k) continuous_const))
  have h0U : (0 : ℝ) ∈ U := by
    refine mem_iInter.mpr fun k => ?_
    have hyk : SignType.sign (l k y) = σ k := congrFun hy k
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [hg0]
      exact sign_eq_one_iff.mp (hyk.trans h1)
    · rw [hg0]
      exact sign_eq_neg_one_iff.mp (hyk.trans h1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have htk := mem_iInter.mp htU
  funext k
  change SignType.sign (g k t) = σ k
  rcases hσ : σ k with _ | _ | _
  · have hyk : l k y = 0 := eq_zero_of_mem_closedCell l (openCell_subset_closedCell l σ hy) hσ
    have hpk : l k p = 0 := eq_zero_of_mem_closedCell l hp hσ
    have hlin : (l k).linear (y - p) = 0 := by
      rw [← vsub_eq_sub, (l k).linear_apply_vsub, hyk, hpk, vsub_eq_sub, sub_zero]
    have hg : g k t = 0 := by
      simp only [g]
      rw [add_comm, ← vadd_eq_add, (l k).map_vadd, vadd_eq_add, map_smul, hlin, smul_zero,
        zero_add, hyk]
    rw [hg]
    exact sign_zero
  · have h1 : σ k = -1 → g k t < 0 := (htk k).2
    exact sign_neg (h1 hσ)
  · have h1 : σ k = 1 → 0 < g k t := (htk k).1
    exact sign_pos (h1 hσ)

theorem exists_exit_of_mem_openCell [Finite ι] {σ : ι → SignType} (hc : IsCompact (closedCell l σ))
    {p x : E} (hp : p ∈ openCell l σ) (hx : x ∈ closedCell l σ) (hne : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧ p + T • (x - p) ∈ closedCell l σ ∧ p + T • (x - p) ∉ openCell l σ := by
  let S : Set ℝ := {t | p + t • (x - p) ∈ closedCell l σ}
  have hS_closed : IsClosed S :=
    (isClosed_closedCell l σ).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall p
    refine ⟨R / ‖x - p‖, fun t ht => ?_⟩
    have h := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [le_div_iff₀ hxp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hxp.le).trans h
  have h0 : (0 : ℝ) ∈ S := by
    change p + (0 : ℝ) • (x - p) ∈ closedCell l σ
    rw [zero_smul, add_zero]
    exact openCell_subset_closedCell l σ hp
  have h1 : (1 : ℝ) ∈ S := by
    change p + (1 : ℝ) • (x - p) ∈ closedCell l σ
    rw [one_smul, add_sub_cancel]
    exact hx
  have hT : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
  have hT1 : 1 ≤ sSup S := le_csSup hS_bdd h1
  refine ⟨sSup S, hT1, hT, fun hTo => ?_⟩
  obtain ⟨δ, hδ, hext⟩ :=
    exists_extension_of_mem_openCell l (openCell_subset_closedCell l σ hp) hTo
  have hmem : sSup S * (1 + δ) ∈ S := by
    have h := hext δ ⟨hδ.le, le_rfl⟩
    have heq : p + sSup S • (x - p) + δ • (p + sSup S • (x - p) - p) =
        p + (sSup S * (1 + δ)) • (x - p) := by
      rw [add_sub_cancel_left, smul_smul, mul_comm δ, mul_add, mul_one, add_smul, add_assoc]
    rw [heq] at h
    exact openCell_subset_closedCell l σ h
  have := le_csSup hS_bdd hmem
  nlinarith

end Cells

end TopCombDG.Topology.PiecewiseLinear

end ArrangementBody

end

/-! ## Topology/PiecewiseLinear/CellComplex.lean -/

section

open Set Topology

namespace TopCombDG.Topology.PiecewiseLinear

theorem exists_ne_zero_of_signLE_ne {ι : Type*} {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) : ∃ k, τ k ≠ 0 ∧ σ k = 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (hcon k hτ)

section SignSupport

variable {ι : Type*} [Fintype ι]

def signSupport (σ : ι → SignType) : Finset ι := Finset.univ.filter fun k => σ k ≠ 0

theorem mem_signSupport {σ : ι → SignType} {k : ι} : k ∈ signSupport σ ↔ σ k ≠ 0 := by
  simp [signSupport]

theorem signSupport_mono {σ τ : ι → SignType} (h : SignLE σ τ) :
    signSupport σ ⊆ signSupport τ := by
  intro k hk
  rw [mem_signSupport] at hk ⊢
  rcases h k with h1 | h1
  · rw [← h1]
    exact hk
  · exact absurd h1 hk

theorem SignLE.eq_of_signSupport_subset {σ τ : ι → SignType} (h : SignLE σ τ)
    (hs : signSupport τ ⊆ signSupport σ) : σ = τ := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (mem_signSupport.mp (hs (mem_signSupport.mpr hτ)))

theorem signSupport_ssubset_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ) (hne : σ ≠ τ) :
    signSupport σ ⊂ signSupport τ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨signSupport_mono h, fun heq =>
    hne (h.eq_of_signSupport_subset heq.ge)⟩

end SignSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_of_combo_eq {p y : E} {a : ℝ} (ha : a < 1)
    (h : p = a • p + (1 - a) • y) : y = p := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  have h2 : (1 - a) • y = (1 - a) • p := by
    have h3 : p - a • p = (1 - a) • y := (sub_eq_iff_eq_add').mpr h
    rw [← h3, sub_smul, one_smul]
  exact smul_right_injective E h1.ne' h2

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ) (P : Set E)

def IsCellClosed : Prop := ∀ x ∈ P, closedCell l (signVec l x) ⊆ P

def cellsOf : Set (ι → SignType) := {σ | ∃ x ∈ P, signVec l x = σ}

theorem signVec_mem_cellsOf {x : E} (hx : x ∈ P) : signVec l x ∈ cellsOf l P := ⟨x, hx, rfl⟩

open Classical in
noncomputable def cellPt (σ : ι → SignType) : E :=
  if h : ∃ x ∈ P, signVec l x = σ then Classical.choose h else 0

theorem cellPt_spec {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ P ∧ cellPt l P σ ∈ openCell l σ := by
  have h : ∃ x ∈ P, signVec l x = σ := hσ
  rw [cellPt, dite_eq_left h]
  exact Classical.choose_spec h

theorem cellPt_mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : cellPt l P σ ∈ P :=
  (cellPt_spec l P hσ).1

theorem cellPt_mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ openCell l σ :=
  (cellPt_spec l P hσ).2

theorem cellPt_mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    cellPt l P σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (cellPt_mem_openCell l P hσ))

theorem cellPt_injOn : Set.InjOn (cellPt l P) (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (cellPt_mem_openCell l P hσ)
    (h ▸ cellPt_mem_openCell l P hτ)

theorem closedCell_subset_of_isCellClosed (hP : IsCellClosed l P) {σ : ι → SignType}
    (hσ : σ ∈ cellsOf l P) : closedCell l σ ⊆ P := by
  obtain ⟨x, hx, rfl⟩ := hσ
  exact hP x hx

def IsCellFlag (d : Finset (ι → SignType)) : Prop :=
  (∀ σ ∈ d, σ ∈ cellsOf l P) ∧ ∀ σ ∈ d, ∀ τ ∈ d, SignLE σ τ ∨ SignLE τ σ

namespace IsCellFlag

variable {l P} {d : Finset (ι → SignType)}

theorem mem_cells (h : IsCellFlag l P d) {σ : ι → SignType} (hσ : σ ∈ d) : σ ∈ cellsOf l P :=
  h.1 σ hσ

theorem le_or_le (h : IsCellFlag l P d) {σ τ : ι → SignType} (hσ : σ ∈ d) (hτ : τ ∈ d) :
    SignLE σ τ ∨ SignLE τ σ :=
  h.2 σ hσ τ hτ

theorem mono (h : IsCellFlag l P d) {d' : Finset (ι → SignType)} (hd' : d' ⊆ d) :
    IsCellFlag l P d' :=
  ⟨fun σ hσ => h.1 σ (hd' hσ), fun σ hσ τ hτ => h.2 σ (hd' hσ) τ (hd' hτ)⟩

theorem injOn (h : IsCellFlag l P d) : Set.InjOn (cellPt l P) (d : Set (ι → SignType)) :=
  (cellPt_injOn l P).mono fun σ hσ => h.1 σ (Finset.mem_coe.mp hσ)

theorem singleton {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCellFlag l P {σ} :=
  ⟨fun τ hτ => by
      rw [Finset.mem_singleton] at hτ
      exact hτ ▸ hσ,
    fun τ hτ τ' hτ' => by
      rw [Finset.mem_singleton] at hτ hτ'
      exact Or.inl (hτ ▸ hτ' ▸ SignLE.refl _)⟩

theorem exists_top [Finite ι] (h : IsCellFlag l P d) (hd : d.Nonempty) :
    ∃ u ∈ d, ∀ σ ∈ d, SignLE σ u := by
  cases nonempty_fintype ι
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image (fun σ => (signSupport σ).card) hd
  refine ⟨u, hu, fun σ hσ => ?_⟩
  rcases h.le_or_le hσ hu with h1 | h1
  · exact h1
  · have heq : signSupport σ ⊆ signSupport u :=
      (Finset.eq_of_subset_of_card_le (signSupport_mono h1) (hmax σ hσ)).ge
    rw [h1.eq_of_signSupport_subset heq]
    exact SignLE.refl _

end IsCellFlag

theorem notMem_openCell_of_mem_closedCell_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) {y : E} (hy : y ∈ closedCell l σ) : y ∉ openCell l τ := by
  obtain ⟨k, hτk, hσk⟩ := exists_ne_zero_of_signLE_ne h hne
  intro hyτ
  have h1 : l k y = 0 := eq_zero_of_mem_closedCell l hy hσk
  have h2 : SignType.sign (l k y) = τ k := congrFun hyτ k
  rw [h1, sign_zero] at h2
  exact hτk h2.symm

theorem eq_singleton_of_erase_eq_empty [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    {u : ι → SignType} (hu : u ∈ d)
    (h : d.erase u = ∅) : d = {u} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun σ hσ => by
    by_contra hne
    exact Finset.notMem_empty σ (h ▸ Finset.mem_erase.mpr ⟨hne, hσ⟩)⟩

theorem ray_of_decomp {p x z : E} {a : ℝ} (ha : a < 1) (hz : x = a • p + (1 - a) • z) :
    z = p + (1 - a)⁻¹ • (x - p) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  rw [hz]
  have h2 : a • p + (1 - a) • z - p = (1 - a) • (z - p) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul, add_sub_cancel]

section

variable [FiniteDimensional ℝ E]

theorem isCompact_closedCell_of_mem_cellsOf (hP : IsCellClosed l P) (hPc : IsCompact P)
    {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCompact (closedCell l σ) :=
  hPc.of_isClosed_subset (isClosed_closedCell l σ) (closedCell_subset_of_isCellClosed l P hP hσ)

end

structure CellCenters where
  point : (ι → SignType) → E
  point_mem : ∀ σ ∈ cellsOf l P, point σ ∈ P ∧ point σ ∈ openCell l σ

noncomputable def canonicalCellCenters : CellCenters l P where
  point := cellPt l P
  point_mem := fun _ hσ => cellPt_spec l P hσ

namespace CellCenters

variable {l P} (c : CellCenters l P)

theorem mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : c.point σ ∈ P :=
  (c.point_mem σ hσ).1

theorem mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    c.point σ ∈ openCell l σ :=
  (c.point_mem σ hσ).2

theorem mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    c.point σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (c.mem_openCell hσ))

theorem injOn : Set.InjOn c.point (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (c.mem_openCell hσ)
    (h ▸ c.mem_openCell hτ)

theorem injOn_flag {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    Set.InjOn c.point (d : Set (ι → SignType)) :=
  c.injOn.mono fun _ hσ => hd.mem_cells (Finset.mem_coe.mp hσ)

variable (l P)

theorem convexHull_image_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image c.point : Finset E) : Set E) ⊆ closedCell l u := by
  refine convexHull_min (fun p hp => ?_) (convex_closedCell l u)
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact c.mem_closedCell (hd.mem_cells hσ) (htop σ hσ)

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • c.point σ = 0) : ∀ σ ∈ d, m σ = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨σ₀, hσ₀, hmσ₀⟩ := hcon
  set S := d.filter fun σ => m σ ≠ 0 with hSdef
  have hSne : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hmσ₀⟩⟩
  have hS : IsCellFlag l P S := hd.mono (Finset.filter_subset _ _)
  obtain ⟨s₀, hs₀, htop₀⟩ := hS.exists_top hSne
  have hms₀ : m s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hsumS : ∑ σ ∈ S, m σ = 0 := by
    rw [← hm₀]
    exact Finset.sum_filter_of_ne fun σ _ h => h
  have hsmulS : ∑ σ ∈ S, m σ • c.point σ = 0 := by
    rw [← hmx]
    exact Finset.sum_filter_of_ne fun σ _ h h0 => h (by rw [h0, zero_smul])
  by_cases hrest : (S.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hS.mono (Finset.erase_subset s₀ S)).exists_top hrest
    obtain ⟨k, hk₀, hk₁⟩ := exists_ne_zero_of_signLE_ne (htop₀ s₁ (Finset.mem_of_mem_erase hs₁))
      (Finset.ne_of_mem_erase hs₁)
    have hl : ∀ q : E, (l k).linear q = l k q - l k 0 := fun q => by
      have h := (l k).linear_apply_vsub q 0
      rwa [vsub_eq_sub, sub_zero, vsub_eq_sub] at h
    have hlin : ∑ σ ∈ S, m σ * l k (c.point σ) = 0 := by
      have h := congrArg (l k).linear hsmulS
      rw [map_sum, map_zero] at h
      simp_rw [map_smul, hl, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsumS, zero_mul, sub_zero] at h
      exact h
    have hzero : ∀ σ ∈ S.erase s₀, l k (c.point σ) = 0 := fun σ hσ =>
      eq_zero_of_mem_closedCell l (c.mem_closedCell
        (hS.mem_cells (Finset.mem_of_mem_erase hσ)) (htop₁ σ hσ)) hk₁
    rw [← Finset.add_sum_erase S _ hs₀,
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, mul_zero], add_zero] at hlin
    have hlk : l k (c.point s₀) ≠ 0 := by
      intro h0
      have h := congrFun (c.mem_openCell (hS.mem_cells hs₀)) k
      change SignType.sign (l k (c.point s₀)) = s₀ k at h
      rw [h0, sign_zero] at h
      exact hk₀ h.symm
    exact hms₀ ((mul_eq_zero.mp hlin).resolve_right hlk)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hs₀ hrest, Finset.sum_singleton] at hsumS
    exact hms₀ hsumS

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • c.point σ = w u • c.point u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧
        y ∈ Analysis.Convex.openSimplex ((d.erase u).image c.point) := by
  have hpos : 0 < ∑ σ ∈ d.erase u, w σ :=
    Finset.sum_pos (fun σ hσ => hw₀ σ (Finset.mem_of_mem_erase hσ)) hrest
  have hsum : ∑ σ ∈ d.erase u, w σ = 1 - w u := by
    rw [Finset.sum_erase_eq_sub hu, hw₁]
  have hlt : w u < 1 := by linarith
  have h1 : 0 < 1 - w u := sub_pos.mpr hlt
  have hy : (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ =
      ∑ σ ∈ d.erase u, (w σ / (1 - w u)) • c.point σ := by
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [Finset.smul_sum]
  have hw' : ∑ σ ∈ d.erase u, w σ / (1 - w u) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ h1.ne']
  have hmem : ∀ s : ι → SignType, (∀ σ ∈ d.erase u, SignLE σ s) →
      (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ ∈ closedCell l s := by
    intro s hs
    rw [hy]
    exact (convex_closedCell l s).sum_mem (fun σ hσ =>
        div_nonneg (hw₀ σ (Finset.mem_of_mem_erase hσ)).le h1.le) hw'
      fun σ hσ => c.mem_closedCell (hd.mem_cells (Finset.mem_of_mem_erase hσ)) (hs σ hσ)
  obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
  refine ⟨(1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ, hlt, ?_,
    hmem u fun σ hσ => htop σ (Finset.mem_of_mem_erase hσ), ?_, ?_⟩
  · rw [← Finset.add_sum_erase d _ hu, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  · exact notMem_openCell_of_mem_closedCell_of_signLE_ne l
      (htop s₁ (Finset.mem_of_mem_erase hs₁)) (Finset.ne_of_mem_erase hs₁) (hmem s₁ htop₁)
  · rw [mem_openSimplex_image_iff (c.injOn_flag (hd.mono (Finset.erase_subset u d)))]
    exact ⟨fun σ => w σ / (1 - w u),
      fun σ hσ => div_pos (hw₀ σ (Finset.mem_of_mem_erase hσ)) h1, hw', hy.symm⟩

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ Analysis.Convex.openSimplex (d.image c.point)) : x ∈ openCell l u := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨y, hlt, hdecomp, hyc, -, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
    rw [← hwx, hdecomp]
    exact combo_mem_openCell l (c.mem_openCell (hd.mem_cells hu)) hyc (hw₀ u hu)
      (sub_pos.mpr hlt).le (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at hwx hw₁
    rw [← hwx, hw₁, one_smul]
    exact c.mem_openCell (hd.mem_cells hu)

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • c.point σ = ∑ σ ∈ d', w' σ • c.point σ) : w u = w' u := by
  classical
  have hp : c.point u ∈ openCell l u := c.mem_openCell (hd.mem_cells hu)
  by_cases hrest : (d.erase u).Nonempty
  · by_cases hrest' : (d'.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, hyc, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      obtain ⟨y', hlt', hdec', hyc', hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hy := ray_of_decomp hlt hdec
      have hy' := ray_of_decomp hlt' (heq.trans hdec')
      have hT := exit_unique l hp (inv_pos.mpr (sub_pos.mpr hlt)) (inv_pos.mpr (sub_pos.mpr hlt'))
        (by rw [← hy]; exact hyc) (by rw [← hy']; exact hyc') (by rw [← hy]; exact hyo)
        (by rw [← hy']; exact hyo')
      have := inv_inj.mp hT
      linarith
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at heq hw'₁
      rw [hw'₁, one_smul] at heq
      obtain ⟨y, hlt, hdec, -, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      rw [heq] at hdec
      apply hyo
      rw [eq_of_combo_eq hlt hdec]
      exact hp
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at heq hw₁
    rw [hw₁, one_smul] at heq
    by_cases hrest' : (d'.erase u).Nonempty
    · exfalso
      obtain ⟨y', hlt', hdec', -, hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      rw [← heq] at hdec'
      apply hyo'
      rw [eq_of_combo_eq hlt' hdec']
      exact hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at hw'₁
      rw [hw₁, hw'₁]

theorem eq_of_mem_openSimplex_image_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ Analysis.Convex.openSimplex (d.image c.point) →
        x ∈ Analysis.Convex.openSimplex (d'.image c.point) →
          d = d' := by
  classical
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := by
      by_contra hne''
      exact Set.disjoint_left.mp (openCell_disjoint l hne'')
        (mem_openCell_top l P c hd hu htop hx) (mem_openCell_top l P c hd' hu' htop' hx')
    subst huu'
    obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
    obtain ⟨w', hw'₀, hw'₁, hw'x⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd')).mp hx'
    have heq := hwx.trans hw'x.symm
    have hwu := top_coeff_eq l P c hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq
    by_cases hrest : (d.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, -, -, hy⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      have hrest' : (d'.erase u).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [eq_singleton_of_erase_eq_empty hu' h, Finset.sum_singleton] at hw'₁
        linarith
      obtain ⟨y', -, hdec', -, -, hy'⟩ := exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hyy' : y = y' := by
        have h := hdec.symm.trans (heq.trans hdec')
        rw [← hwu] at h
        exact smul_right_injective E (sub_pos.mpr hlt).ne' (add_left_cancel h)
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hrest hrest' hy (hyy' ▸ hy')
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      have hd1 := eq_singleton_of_erase_eq_empty hu hrest
      have hw1 : w u = 1 := by
        rw [hd1, Finset.sum_singleton] at hw₁
        exact hw₁
      have hemp : d'.erase u = ∅ := by
        by_contra hne''
        have h0 : ∑ σ ∈ d'.erase u, w' σ = 0 := by
          rw [Finset.sum_erase_eq_sub hu', hw'₁, ← hwu, hw1, sub_self]
        exact absurd h0 (Finset.sum_pos (fun σ hσ => hw'₀ σ (Finset.mem_of_mem_erase hσ))
          (Finset.nonempty_iff_ne_empty.mpr hne'')).ne'
      rw [hd1, eq_singleton_of_erase_eq_empty hu' hemp]

theorem eq_of_mem_openSimplex_image {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ Analysis.Convex.openSimplex (d.image c.point))
    (hx' : x ∈ Analysis.Convex.openSimplex (d'.image c.point)) : d = d' :=
  eq_of_mem_openSimplex_image_aux l P c d.card le_rfl hd hd' hne hne' hx hx'

theorem affineIndependent_image {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image c.point : Finset E) : Set E) → E) := by
  classical
  have hind : AffineIndependent ℝ fun σ : d => c.point σ := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : (ι → SignType) → ℝ := fun σ => if h : σ ∈ d then w ⟨σ, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ σ ∈ d, m σ = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ σ ∈ d, m σ • c.point σ = 0 := by
      rw [← Finset.sum_coe_sort d (fun σ => m σ • c.point σ)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero l P c hd hm₀ hmx i i.2
  have hrange : Set.range (fun σ : d => c.point σ) =
      ((d.image c.point : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

def derivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point}

omit [Finite ι] in
theorem derivedFaces_isRelLowerSet :
    IsRelLowerSet (derivedFaces l P c) Finset.Nonempty := by
  rintro f ⟨d, hd, hne, rfl⟩
  refine ⟨hne.image _, fun g hgf hg => ?_⟩
  refine ⟨d.filter fun σ => c.point σ ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
    (image_filter_mem_eq hgf).symm⟩
  obtain ⟨p, hp⟩ := hg
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hgf hp)
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩

theorem derivedFaces_indep {f : Finset E} (hf : f ∈ derivedFaces l P c) :
    AffineIndependent ℝ ((↑) : f → E) := by
  obtain ⟨d, hd, -, rfl⟩ := hf
  exact affineIndependent_image l P c hd

theorem derivedFaces_inter {f g : Finset E} (hf : f ∈ derivedFaces l P c)
    (hg : g ∈ derivedFaces l P c) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨d', hd', hne', rfl⟩ := hg
  rintro x ⟨hxf, hxg⟩
  obtain ⟨T, hTf, hTne, hxT⟩ := TopCombDG.Analysis.Convex.exists_openSimplex_of_mem_convexHull hxf
  obtain ⟨T', hTg, hTne', hxT'⟩ :=
    TopCombDG.Analysis.Convex.exists_openSimplex_of_mem_convexHull hxg
  rw [← image_filter_mem_eq hTf] at hxT
  rw [← image_filter_mem_eq hTg] at hxT'
  have heT : (d.filter fun σ => c.point σ ∈ T).Nonempty := by
    obtain ⟨p, hp⟩ := hTne
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTf hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heT' : (d'.filter fun σ => c.point σ ∈ T').Nonempty := by
    obtain ⟨p, hp⟩ := hTne'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTg hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heq := eq_of_mem_openSimplex_image l P c (hd.mono (Finset.filter_subset _ _))
    (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
  refine convexHull_mono ?_ (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull _ hxT)
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ)), ?_⟩
  rw [heq] at hσ
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ))

noncomputable def derived : Geometry.SimplicialComplex ℝ E where
  faces := derivedFaces l P c
  isRelLowerSet_faces := derivedFaces_isRelLowerSet l P c
  indep hf := derivedFaces_indep l P c hf
  inter_subset_convexHull hf hg := derivedFaces_inter l P c hf hg

theorem mem_derived_faces_iff {f : Finset E} :
    f ∈ (derived l P c).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point :=
  Iff.rfl

theorem finite_derived_faces : (derived l P c).faces.Finite := by
  classical
  cases nonempty_fintype ι
  refine Set.Finite.subset (Set.Finite.image (fun d : Finset (ι → SignType) => d.image c.point)
    (Set.toFinite (univ : Set (Finset (ι → SignType))))) ?_
  rintro f ⟨d, -, -, rfl⟩
  exact ⟨d, mem_univ d, rfl⟩

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = c.point (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • c.point (signVec l x) + b • y := by
  have hσ : signVec l x ∈ cellsOf l P := signVec_mem_cellsOf l P hx
  have hp : c.point (signVec l x) ∈ openCell l (signVec l x) := c.mem_openCell hσ
  by_cases hxp : x = c.point (signVec l x)
  · exact Or.inl hxp
  · right
    have hxc : x ∈ closedCell l (signVec l x) :=
      openCell_subset_closedCell l _ (mem_openCell_signVec l x)
    obtain ⟨T, hT1, hyc, hyo⟩ := exists_exit_of_mem_openCell l
      (isCompact_closedCell_of_mem_cellsOf l P hP hPc hσ) hp hxc hxp
    have hT : 0 < T := by linarith
    refine ⟨1 - T⁻¹, T⁻¹, c.point (signVec l x) + T • (x - c.point (signVec l x)),
      ?_, inv_pos.mpr hT, by ring, closedCell_subset_of_isCellClosed l P hP hσ hyc, hyc, ?_, ?_⟩
    · rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hT1
    · intro heq
      exact hyo ((mem_openCell_iff l).mpr heq)
    · rw [smul_add, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, sub_smul, one_smul]
      abel

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  have hsingle : ∀ {x : E}, x ∈ P → x = c.point (signVec l x) →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
    intro x hx hxp
    refine ⟨{signVec l x}, IsCellFlag.singleton (signVec_mem_cellsOf l P hx),
      Finset.singleton_nonempty _, fun σ hσ => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hσ
      exact hσ ▸ SignLE.refl _
    · rw [Finset.image_singleton, Finset.coe_singleton]
      exact subset_convexHull ℝ _ (Set.mem_singleton_iff.mpr hxp)
  intro n
  induction n with
  | zero =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, -, -, -, -, hle, hne, -⟩
    · exact hsingle hx h
    · exfalso
      have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
      omega
  | succ n ih =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, ha, hb, hab, hy, hle, hne, hxy⟩
    · exact hsingle hx h
    · have hcard' : (signSupport (signVec l y)).card ≤ n := by
        have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hy hcard'
      refine ⟨insert (signVec l x) d₁, ⟨fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩,
        Finset.insert_nonempty _ _, fun σ hσ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact signVec_mem_cellsOf l P hx
        · exact hd₁.mem_cells hσ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ <;>
          rcases Finset.mem_insert.mp hτ with hτx | hτ
        · rw [hσx, hτx]
          exact Or.inl (SignLE.refl _)
        · rw [hσx]
          exact Or.inr ((htop₁ τ hτ).trans hle)
        · rw [hτx]
          exact Or.inl ((htop₁ σ hσ).trans hle)
        · exact hd₁.le_or_le hσ hτ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact SignLE.refl _
        · exact (htop₁ σ hσ).trans hle
      · have hmem : a • c.point (signVec l x) + b • y ∈
            convexHull ℝ (((insert (signVec l x) d₁).image c.point : Finset E) : Set E) := by
          refine (convex_convexHull ℝ _) ?_ ?_ ha hb.le hab
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
          · exact convexHull_mono (Finset.coe_subset.mpr
              (Finset.image_subset_image (Finset.subset_insert _ _))) hyd₁
        rw [← hxy] at hmem
        exact hmem

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  cases nonempty_fintype ι
  exact exists_cellFlag_aux l P c hP hPc _ hx le_rfl

theorem space_derived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (derived l P c).space = P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived l P c).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact closedCell_subset_of_isCellClosed l P hP (hd.mem_cells hu)
      (convexHull_image_subset_closedCell l P c hd htop hxf)
  · intro x hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_cellFlag l P c hP hPc hx
    exact (derived l P c).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd

theorem eq_biUnion_derived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hne, htop, hxd⟩ := exists_cellFlag l P c hP hPc (hCP hx)
    refine mem_biUnion (s := {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C})
      (t := fun s : Finset E => convexHull ℝ (s : Set E)) ⟨⟨d, hd, hne, rfl⟩, ?_⟩ hxd
    exact (convexHull_image_subset_closedCell l P c hd htop).trans (hC x hx)
  · exact iUnion₂_subset fun s hs => hs.2

end FiniteIota

end CellCenters

theorem convexHull_image_cellPt_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) ⊆ closedCell l u :=
  CellCenters.convexHull_image_subset_closedCell l P (canonicalCellCenters l P) hd htop

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_cellPt_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • cellPt l P σ = 0) : ∀ σ ∈ d, m σ = 0 :=
  CellCenters.eq_zero_of_sum_smul_eq_zero l P (canonicalCellCenters l P) hd hm₀ hmx

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • cellPt l P σ = w u • cellPt l P u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧
        y ∈ Analysis.Convex.openSimplex ((d.erase u).image (cellPt l P)) :=
  CellCenters.exists_decomp l P (canonicalCellCenters l P) hd hu htop hw₀ hw₁ hrest

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ Analysis.Convex.openSimplex (d.image (cellPt l P))) : x ∈ openCell l u :=
  CellCenters.mem_openCell_top l P (canonicalCellCenters l P) hd hu htop hx

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • cellPt l P σ = ∑ σ ∈ d', w' σ • cellPt l P σ) : w u = w' u :=
  CellCenters.top_coeff_eq l P (canonicalCellCenters l P)
    hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq

theorem eq_of_mem_openSimplex_image_cellPt_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ Analysis.Convex.openSimplex (d.image (cellPt l P)) →
        x ∈ Analysis.Convex.openSimplex (d'.image (cellPt l P)) →
          d = d' :=
  CellCenters.eq_of_mem_openSimplex_image_aux l P (canonicalCellCenters l P)

theorem eq_of_mem_openSimplex_image_cellPt {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ Analysis.Convex.openSimplex (d.image (cellPt l P)))
    (hx' : x ∈ Analysis.Convex.openSimplex (d'.image (cellPt l P))) : d = d' :=
  CellCenters.eq_of_mem_openSimplex_image l P (canonicalCellCenters l P) hd hd' hne hne' hx hx'

theorem affineIndependent_image_cellPt {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image (cellPt l P) : Finset E) : Set E) → E) :=
  CellCenters.affineIndependent_image l P (canonicalCellCenters l P) hd

def cellDerivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P)}

omit [Finite ι] in
theorem cellDerivedFaces_isRelLowerSet :
    IsRelLowerSet (cellDerivedFaces l P) Finset.Nonempty :=
  CellCenters.derivedFaces_isRelLowerSet l P (canonicalCellCenters l P)

theorem cellDerivedFaces_indep {f : Finset E} (hf : f ∈ cellDerivedFaces l P) :
    AffineIndependent ℝ ((↑) : f → E) :=
  CellCenters.derivedFaces_indep l P (canonicalCellCenters l P) hf

theorem cellDerivedFaces_inter {f g : Finset E} (hf : f ∈ cellDerivedFaces l P)
    (hg : g ∈ cellDerivedFaces l P) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) :=
  CellCenters.derivedFaces_inter l P (canonicalCellCenters l P) hf hg

noncomputable def cellDerived : Geometry.SimplicialComplex ℝ E where
  faces := cellDerivedFaces l P
  isRelLowerSet_faces := cellDerivedFaces_isRelLowerSet l P
  indep hf := cellDerivedFaces_indep l P hf
  inter_subset_convexHull hf hg := cellDerivedFaces_inter l P hf hg

theorem mem_cellDerived_faces_iff {f : Finset E} :
    f ∈ (cellDerived l P).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P) :=
  Iff.rfl

theorem finite_cellDerived_faces : (cellDerived l P).faces.Finite :=
  CellCenters.finite_derived_faces l P (canonicalCellCenters l P)

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = cellPt l P (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • cellPt l P (signVec l x) + b • y :=
  CellCenters.exists_step l P (canonicalCellCenters l P) hP hPc hx

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag_aux l P (canonicalCellCenters l P) hP hPc

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag l P (canonicalCellCenters l P) hP hPc hx

theorem space_cellDerived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (cellDerived l P).space = P :=
  CellCenters.space_derived l P (canonicalCellCenters l P) hP hPc

theorem eq_biUnion_cellDerived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (cellDerived l P).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) :=
  CellCenters.eq_biUnion_derived_faces l P (canonicalCellCenters l P) hP hPc hC hCP

end FiniteIota

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Triangulation.lean -/

section

open Set Topology

namespace TopCombDG.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSubdivision_of_forall_convexHull_eq_biUnion (K' K : Geometry.SimplicialComplex ℝ E)
    (hspace : K'.space = K.space)
    (h : ∀ t ∈ K.faces, convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E)) : IsSubdivision K' K := by
  refine ⟨hspace, fun f hf => ?_⟩
  have hx : (f.centroid ℝ id) ∈ Analysis.Convex.openSimplex f :=
    centroid_mem_openSimplex (K'.nonempty_of_mem_faces hf)
  have hxK : f.centroid ℝ id ∈ K.space :=
    hspace ▸ K'.convexHull_subset_space hf
      (TopCombDG.Analysis.Convex.openSimplex_subset_convexHull f hx)
  obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hxK
  rw [h t ht] at hxt
  obtain ⟨f', ⟨hf', hf't⟩, hxf'⟩ := mem_iUnion₂.mp hxt
  refine ⟨t, ht, ?_⟩
  exact (convexHull_mono (Finset.coe_subset.mpr
    (face_subset_of_mem_openSimplex_of_mem_convexHull K' hf hf' hx hxf'))).trans hf't

variable [FiniteDimensional ℝ E]

theorem exists_simplicialComplex_of_forall_isHPolytope {J : Type*} [Finite J] (C : J → Set E)
    (hC : ∀ j, IsHPolytope (C j)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ j, C j ∧
      ∀ j, C j = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ C j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ L c hCeq using fun j => (hC j).2
  have := hκ
  let l : (Σ j, κ j) → E →ᵃ[ℝ] ℝ := fun p =>
    (L p.1 p.2).toAffineMap - AffineMap.const ℝ E (c p.1 p.2)
  have hl : ∀ (p : Σ j, κ j) (x : E), l p x = L p.1 p.2 x - c p.1 p.2 := fun p x => by
    simp [l]
  have hcell : ∀ j, IsCellClosed l (C j) := by
    intro j x hx y hy
    rw [hCeq j] at hx ⊢
    intro k
    have hxk : l ⟨j, k⟩ x ≤ 0 := by
      rw [hl]
      linarith [hx k]
    have hyk := (mem_closedCell_iff_forall l).mp hy ⟨j, k⟩
    have hsign : SignType.sign (l ⟨j, k⟩ x) = 0 ∨ SignType.sign (l ⟨j, k⟩ x) = -1 := by
      rcases hxk.lt_or_eq with h | h
      · exact Or.inr (sign_eq_neg_one_iff.mpr h)
      · exact Or.inl (sign_eq_zero_iff.mpr h)
    have hyk' : l ⟨j, k⟩ y ≤ 0 := by
      rcases hsign with h | h
      · exact (hyk.1 h).le
      · exact hyk.2.2 h
    rw [hl] at hyk'
    linarith
  have hP : IsCellClosed l (⋃ j, C j) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hcell j x hj).trans (subset_iUnion C j)
  have hPc : IsCompact (⋃ j, C j) := isCompact_iUnion fun j => (hC j).1
  refine ⟨cellDerived l (⋃ j, C j), finite_cellDerived_faces l _, space_cellDerived l _ hP hPc,
    fun j => eq_biUnion_cellDerived_faces l _ hP hPc (hcell j) (subset_iUnion C j)⟩

theorem IsPolyhedron.exists_simplicialComplex {P : Set E} (hP : IsPolyhedron P) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P := by
  classical
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  obtain ⟨K, hfin, hspace, -⟩ := exists_simplicialComplex_of_forall_isHPolytope C hC
  exact ⟨K, hfin, hspace⟩

end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Mesh.lean -/

section

open Set Metric

namespace TopCombDG.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dist_centroid_le_of_mem (s : Finset E) (hs : s.Nonempty) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) :
    dist p (s.centroid ℝ id) ≤ ((s.card - 1 : ℝ) / s.card) * diam (s : Set E) := by
  classical
  obtain ⟨v, hv, hle⟩ := (convexOn_dist (s.centroid ℝ id)
    (convex_convexHull ℝ (s : Set E))).exists_ge_of_mem_convexHull (subset_convexHull ℝ _) hp
  refine hle.trans ?_
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hbd : Bornology.IsBounded (s : Set E) := s.finite_toSet.isBounded
  have hb : s.centroid ℝ id = (s.card : ℝ)⁻¹ • ∑ u ∈ s, u := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs), Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.centroidWeights_apply]; rfl
  have hv' : v = (s.card : ℝ)⁻¹ • ∑ _u ∈ s, v := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne',
      one_smul]
  have hvs : v ∈ s := Finset.mem_coe.mp hv
  rw [dist_eq_norm, hb]
  conv_lhs => rw [hv']
  clear hv'
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
  calc (s.card : ℝ)⁻¹ * ‖∑ u ∈ s, (v - u)‖
      ≤ (s.card : ℝ)⁻¹ * ∑ u ∈ s, ‖v - u‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = (s.card : ℝ)⁻¹ * ∑ u ∈ s.erase v, ‖v - u‖ := by
        rw [← Finset.add_sum_erase s _ hvs, sub_self, norm_zero, zero_add]
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _u ∈ s.erase v, diam (s : Set E) := by
        gcongr with u hu
        rw [← dist_eq_norm]
        exact dist_le_diam_of_mem hbd hv (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hu))
    _ = ((s.card - 1 : ℝ) / s.card) * diam (s : Set E) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hvs, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr hs), Nat.cast_one, div_eq_inv_mul]
        ring

theorem dist_centroid_centroid_le {s t : Finset E} (hst : s ⊆ t) (hs : s.Nonempty) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤ ((t.card - 1 : ℝ) / t.card) * diam (t : Set E) :=
  dist_centroid_le_of_mem t (hs.mono hst)
    (convexHull_mono (Finset.coe_subset.mpr hst) (s.centroid_mem_convexHull hs))

theorem card_ratio_le {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N + 1) :
    ((k - 1 : ℝ) / k) ≤ (N : ℝ) / (N + 1) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkN' : (k : ℝ) ≤ N + 1 := by exact_mod_cast hkN
  rw [div_le_div_iff₀ hk' (by positivity)]
  nlinarith

theorem IsFlag.card_le {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag K d) {u : Finset E} (htop : ∀ s ∈ d, s ⊆ u) : d.card ≤ u.card := by
  classical
  have hmaps : Set.MapsTo Finset.card (d : Set (Finset E)) ((Finset.Icc 1 u.card : Finset ℕ) : Set
      ℕ) := by
    intro s hs
    rw [Finset.coe_Icc, mem_Icc]
    exact ⟨Finset.card_pos.mpr (K.nonempty_of_mem_faces (hd.mem_faces hs)),
      Finset.card_le_card (htop s hs)⟩
  have hinj : (d : Set (Finset E)).InjOn Finset.card := by
    intro s hs t ht h
    rcases hd.subset_or_subset hs ht with hst | hts
    · exact Finset.eq_of_subset_of_card_le hst h.ge
    · exact (Finset.eq_of_subset_of_card_le hts h.le).symm
  have := Finset.card_le_card_of_injOn Finset.card hmaps hinj
  simpa using this

section Derived

variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ Analysis.Convex.openSimplex s)

include hc

theorem card_le_of_mem_derived_faces [DecidableEq E] {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (derived K hc).faces) : f.card ≤ N + 1 := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  exact Finset.card_image_le.trans ((hd.card_le htop).trans (hK u (hd.mem_faces hu)))

theorem finite_derived_faces [DecidableEq E] [Finite K.faces] : (derived K hc).faces.Finite := by
  have hfin : K.faces.Finite := Set.toFinite _
  have hsub : (derived K hc).faces ⊆
      (fun d : Finset (Finset E) => d.image c) '' {d | (d : Set (Finset E)) ⊆ K.faces} := by
    rintro f ⟨d, hd, -, rfl⟩
    exact ⟨d, hd.coe_subset_faces, rfl⟩
  refine Set.Finite.subset (Set.Finite.image _ ?_) hsub
  exact hfin.finite_subsets.preimage Finset.coe_injective.injOn

end Derived

instance [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (barycentricSubdivision K).faces :=
  (finite_derived_faces K (centroid_mem_openSimplex_of_mem_faces K)).to_subtype

theorem card_le_of_mem_barycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (barycentricSubdivision K).faces) : f.card ≤ N + 1 :=
  card_le_of_mem_derived_faces K (centroid_mem_openSimplex_of_mem_faces K) hK hf

theorem exists_diam_le_of_mem_barycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (barycentricSubdivision K).faces) :
    ∃ u ∈ K.faces, diam (convexHull ℝ (f : Set E)) ≤
      ((N : ℝ) / (N + 1)) * diam (convexHull ℝ (u : Set E)) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  refine ⟨u, hd.mem_faces hu, ?_⟩
  rw [convexHull_diam, convexHull_diam]
  have hbd : Bornology.IsBounded (u : Set E) := u.finite_toSet.isBounded
  have hN : (0 : ℝ) ≤ N / (N + 1) := by positivity
  refine diam_le_of_forall_dist_le (mul_nonneg hN diam_nonneg) ?_
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have key : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t →
      dist (s.centroid ℝ id) (t.centroid ℝ id) ≤ (N / (N + 1)) * diam (u : Set E) := by
    intro s hs t ht hst
    have htK := hd.mem_faces ht
    calc dist (s.centroid ℝ id) (t.centroid ℝ id)
        ≤ ((t.card - 1 : ℝ) / t.card) * diam (t : Set E) :=
          dist_centroid_centroid_le hst (K.nonempty_of_mem_faces (hd.mem_faces hs))
      _ ≤ (N / (N + 1)) * diam (u : Set E) :=
          mul_le_mul (card_ratio_le (Finset.card_pos.mpr (K.nonempty_of_mem_faces htK)) (hK t htK))
            (diam_mono (Finset.coe_subset.mpr (htop t ht)) hbd) diam_nonneg hN
  rcases hd.subset_or_subset hs ht with hst | hts
  · exact key s hs t ht hst
  · rw [dist_comm]
    exact key t ht s hs hts

noncomputable def iteratedBarycentricSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) : ℕ → Geometry.SimplicialComplex ℝ E
  | 0 => K
  | m + 1 => barycentricSubdivision (iteratedBarycentricSubdivision K m)

theorem iteratedBarycentricSubdivision_isSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (m : ℕ) :
    IsSubdivision (iteratedBarycentricSubdivision K m) K := by
  induction m with
  | zero => exact IsSubdivision.refl K
  | succ m ih => exact (barycentricSubdivision_isSubdivision _).trans ih

instance [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (m : ℕ) :
    Finite (iteratedBarycentricSubdivision K m).faces := by
  induction m with
  | zero => exact inferInstanceAs (Finite K.faces)
  | succ m _ =>
    exact inferInstanceAs (Finite (barycentricSubdivision (iteratedBarycentricSubdivision K
        m)).faces)

theorem card_le_of_mem_iteratedBarycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) (m : ℕ) :
    ∀ f ∈ (iteratedBarycentricSubdivision K m).faces, f.card ≤ N + 1 := by
  induction m with
  | zero => exact hK
  | succ m ih => exact fun f hf => card_le_of_mem_barycentricSubdivision_faces _ ih hf

theorem diam_le_of_mem_iteratedBarycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) {M : ℝ}
    (hM : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ M) (m : ℕ) :
    ∀ f ∈ (iteratedBarycentricSubdivision K m).faces,
      diam (convexHull ℝ (f : Set E)) ≤ ((N : ℝ) / (N + 1)) ^ m * M := by
  induction m with
  | zero =>
    intro f hf
    rw [pow_zero, one_mul]
    exact hM f hf
  | succ m ih =>
    intro f hf
    obtain ⟨u, hu, hle⟩ := exists_diam_le_of_mem_barycentricSubdivision_faces _
      (card_le_of_mem_iteratedBarycentricSubdivision_faces K hK m) hf
    have hN : (0 : ℝ) ≤ N / (N + 1) := by positivity
    calc diam (convexHull ℝ (f : Set E))
        ≤ ((N : ℝ) / (N + 1)) * diam (convexHull ℝ (u : Set E)) := hle
      _ ≤ ((N : ℝ) / (N + 1)) * (((N : ℝ) / (N + 1)) ^ m * M) := by gcongr; exact ih u hu
      _ = ((N : ℝ) / (N + 1)) ^ (m + 1) * M := by ring

theorem exists_isSubdivision_diam_lt (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      (∀ s ∈ K'.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ K'.faces, diam (convexHull ℝ (s : Set E)) < ε := by
  classical
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ M := by
    obtain ⟨M, hM⟩ := ((Set.toFinite K.faces).image
      fun s : Finset E => diam (convexHull ℝ (s : Set E))).bddAbove
    exact ⟨max M 0, le_max_right _ _,
      fun s hs => (hM (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  have hM₁ : (0 : ℝ) < M + 1 := by linarith
  have hr : (N : ℝ) / (N + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hM₁) hr
  refine ⟨iteratedBarycentricSubdivision K m, iteratedBarycentricSubdivision_isSubdivision K m,
    Set.toFinite _, card_le_of_mem_iteratedBarycentricSubdivision_faces K hK m, fun s hs => ?_⟩
  have hrm : (0 : ℝ) ≤ ((N : ℝ) / (N + 1)) ^ m := by positivity
  calc diam (convexHull ℝ (s : Set E))
      ≤ ((N : ℝ) / (N + 1)) ^ m * M :=
        diam_le_of_mem_iteratedBarycentricSubdivision_faces K hK hM m s hs
    _ ≤ ((N : ℝ) / (N + 1)) ^ m * (M + 1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hM₁).mp hm


end TopCombDG.Topology.PiecewiseLinear

end

/-! ## Topology/PiecewiseLinear/Subcomplex.lean -/

section

open Set

namespace TopCombDG.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Restrict

variable (K : Geometry.SimplicialComplex ℝ E) (Q : Set E)

def restrict : Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Q}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsQ⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht => ⟨K.down_closed hs hts ht,
      (convexHull_mono (Finset.coe_subset.mpr hts)).trans hsQ⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_restrict_faces_iff {s : Finset E} :
    s ∈ (restrict K Q).faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q := Iff.rfl

theorem restrict_faces_subset : (restrict K Q).faces ⊆ K.faces := fun _ hs => hs.1

theorem restrict_faces_finite [Finite K.faces] : (restrict K Q).faces.Finite :=
  (Set.toFinite K.faces).subset (restrict_faces_subset K Q)

theorem restrict_space_subset : (restrict K Q).space ⊆ Q := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict K Q).mem_space_iff.mp hx
  exact hs.2 hxs

theorem restrict_space_of_eq_biUnion
    (h : Q = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Q}, convexHull ℝ (s : Set E)) :
    (restrict K Q).space = Q :=
  h.symm

end Restrict

end TopCombDG.Topology.PiecewiseLinear

end
