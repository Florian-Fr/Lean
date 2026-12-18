module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Gluing cones with apexes in different directions to a geometric complex

Let `L₀` be a geometric simplicial complex in a real vector space `E` on which two linear
functionals `f` and `g` vanish, and for each index `j` let `a j` be a point with `f (a j) = 1` and
`g (a j) = h j`, the values `h j` pairwise distinct. If `C j` is a down-closed set of faces of `L₀`,
then the faces of `L₀`, the cones `insert (a j) s` over the faces `s ∈ C j` and the apexes `{a j}`
form a geometric simplicial complex (`TopComb.Simplicial.coneGlue`). The cone over `C j` meets
`L₀` only in the faces of `C j` (on it `f` is the cone parameter), two different cones meet only
in `L₀` (the point `(f, g)` of the cone over `C j` lies on the ray through `(1, h j)`), and each
cone is parametrized injectively by its base and the cone parameter.

This is the gluing step of the realization of finitely presented groups by `2`-dimensional
polyhedra in `ℝ⁴` (`Simplicial/PresentationR4.lean`), where `L₀` is a planar graph and the cones
are discs over simple cycles. The declarations are in the namespace `TopComb.Simplicial`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace TopComb.Simplicial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear functional vanishing on a set vanishes on its convex hull. -/
theorem eq_zero_of_mem_convexHull {f : E →ₗ[ℝ] ℝ} {s : Set E} (hs : ∀ x ∈ s, f x = 0) {x : E}
    (hx : x ∈ convexHull ℝ s) : f x = 0 := by
  have hsub : s ⊆ (LinearMap.ker f : Set E) := fun y hy => hs y hy
  exact convexHull_min hsub (LinearMap.ker f).convex hx

/-- A point of the convex hull of `insert a s` is `(1 - θ) • y + θ • a` with `θ ∈ [0, 1]` and,
unless `θ = 1`, `y ∈ conv s`. -/
theorem exists_of_mem_convexHull_insert [DecidableEq E] {a x : E} {s : Finset E}
    (hx : x ∈ convexHull ℝ (↑(insert a s) : Set E)) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∃ y, x = (1 - θ) • y + θ • a ∧ (θ ≠ 1 → y ∈ convexHull ℝ (s : Set E)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [insert_empty, coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, a, by simp [hx], fun h => absurd rfl h⟩
  rw [coe_insert, convexHull_insert (by exact_mod_cast hs), mem_convexJoin] at hx
  obtain ⟨b, hb, y, hy, hxs⟩ := hx
  rw [mem_singleton_iff] at hb
  subst hb
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hxs
  refine ⟨p, ⟨hp, by linarith⟩, y, ?_, fun _ => hy⟩
  rw [show q = 1 - p by linarith]
  abel

/-- The cone parameter: `f` vanishes on `s` and `f a = 1`. -/
theorem apply_of_mem_convexHull_insert {f : E →ₗ[ℝ] ℝ} {a y : E} {s : Finset E}
    (hs : ∀ z ∈ s, f z = 0) (ha : f a = 1) {θ : ℝ}
    (hy : θ ≠ 1 → y ∈ convexHull ℝ (s : Set E)) : f ((1 - θ) • y + θ • a) = θ := by
  by_cases hθ : θ = 1
  · subst hθ
    simp [ha]
  · rw [map_add, map_smul, map_smul, eq_zero_of_mem_convexHull (s := (s : Set E))
      (fun z hz => hs z hz) (hy hθ), ha]
    simp

section Glue

variable {J : Type*} [DecidableEq E]

/-- The faces of the complex obtained from `L₀` by gluing the cones with apex `a j` over the sets
of faces `C j`: the faces of `L₀`, the cones `insert (a j) s` over `s ∈ C j`, and the apexes. -/
def coneGlueFaces (L₀ : Geometry.SimplicialComplex ℝ E) (C : J → Set (Finset E)) (a : J → E) :
    Set (Finset E) :=
  L₀.faces ∪ {F | ∃ j, ∃ s, (s ∈ C j ∨ s = ∅) ∧ F = insert (a j) s}

variable {L₀ : Geometry.SimplicialComplex ℝ E} {C : J → Set (Finset E)} {a : J → E}
  {f g : E →ₗ[ℝ] ℝ} {h : J → ℝ}

/-- The hypotheses of the gluing. -/
structure ConeGlueData (L₀ : Geometry.SimplicialComplex ℝ E) (C : J → Set (Finset E))
    (a : J → E) (f g : E →ₗ[ℝ] ℝ) (h : J → ℝ) : Prop where
  /-- Cones are taken over faces of `L₀`. -/
  sub : ∀ j, C j ⊆ L₀.faces
  /-- The bases of the cones are closed under taking nonempty subsets. -/
  down : ∀ j, ∀ s ∈ C j, ∀ t ⊆ s, t.Nonempty → t ∈ C j
  /-- `f` vanishes on `L₀`. -/
  f_base : ∀ s ∈ L₀.faces, ∀ x ∈ s, f x = 0
  /-- `g` vanishes on `L₀`. -/
  g_base : ∀ s ∈ L₀.faces, ∀ x ∈ s, g x = 0
  /-- The apexes have `f = 1`. -/
  f_apex : ∀ j, f (a j) = 1
  /-- The apexes have `g = h j`. -/
  g_apex : ∀ j, g (a j) = h j
  /-- The values `h j` are pairwise distinct. -/
  inj : Function.Injective h

namespace ConeGlueData

variable (hD : ConeGlueData L₀ C a f g h)
include hD

omit [DecidableEq E] in
/-- On a cone face, the functional `g` is `h j` times the cone parameter `f`. -/
theorem g_eq {j : J} {s : Finset E} (hs : s ∈ C j ∨ s = ∅) {θ : ℝ} {y : E}
    (hy : θ ≠ 1 → y ∈ convexHull ℝ (s : Set E)) :
    f ((1 - θ) • y + θ • a j) = θ ∧ g ((1 - θ) • y + θ • a j) = θ * h j := by
  have hbase : ∀ k : E →ₗ[ℝ] ℝ, (∀ t ∈ L₀.faces, ∀ x ∈ t, k x = 0) → ∀ z ∈ s, k z = 0 := by
    intro k hk z hz
    rcases hs with hs | rfl
    · exact hk s (hD.sub j hs) z hz
    · simp at hz
  refine ⟨apply_of_mem_convexHull_insert (hbase f hD.f_base) (hD.f_apex j) hy, ?_⟩
  by_cases hθ : θ = 1
  · subst hθ
    simp [hD.g_apex j]
  · rw [map_add, map_smul, map_smul, eq_zero_of_mem_convexHull (s := (s : Set E))
      (fun z hz => hbase g hD.g_base z hz) (hy hθ), hD.g_apex j]
    simp [mul_comm]

omit [DecidableEq E] hD in
/-- A cone point with cone parameter `0` lies in the convex hull of the base. -/
theorem mem_base_of_zero {j : J} {s : Finset E} {x y : E} {θ : ℝ}
    (hxy : x = (1 - θ) • y + θ • a j) (hy : θ ≠ 1 → y ∈ convexHull ℝ (s : Set E)) (hθ : θ = 0) :
    x ∈ convexHull ℝ (s : Set E) := by
  subst hθ
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hxy
  subst hxy
  exact hy zero_ne_one

omit [DecidableEq E] in
/-- A point of a base face has `f = 0`. -/
theorem f_eq_zero_of_mem_base {s : Finset E} (hs : s ∈ L₀.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : f x = 0 :=
  eq_zero_of_mem_convexHull (fun z hz => hD.f_base s hs z hz) hx

theorem inter_base_cone {F : Finset E} (hF : F ∈ L₀.faces) {j : J} {s : Finset E}
    (hs : s ∈ C j ∨ s = ∅) :
    convexHull ℝ (F : Set E) ∩ convexHull ℝ (↑(insert (a j) s) : Set E) ⊆
      convexHull ℝ (↑(F ∩ insert (a j) s) : Set E) := by
  rintro x ⟨hxF, hxG⟩
  obtain ⟨θ, -, y, hxy, hy⟩ := exists_of_mem_convexHull_insert hxG
  have hf := (hD.g_eq hs hy).1
  rw [← hxy, hD.f_eq_zero_of_mem_base hF hxF] at hf
  have hxs := mem_base_of_zero hxy hy hf.symm
  rcases hs with hs | rfl
  · refine convexHull_mono ?_ (L₀.inter_subset_convexHull hF (hD.sub j hs) ⟨hxF, hxs⟩)
    exact_mod_cast Finset.inter_subset_inter_left (Finset.subset_insert _ _)
  · simp at hxs

theorem inter_cone_cone {j k : J} {s t : Finset E} (hs : s ∈ C j ∨ s = ∅)
    (ht : t ∈ C k ∨ t = ∅) :
    convexHull ℝ (↑(insert (a j) s) : Set E) ∩ convexHull ℝ (↑(insert (a k) t) : Set E) ⊆
      convexHull ℝ (↑(insert (a j) s ∩ insert (a k) t) : Set E) := by
  rintro x ⟨hxF, hxG⟩
  obtain ⟨θ, hθ, y, hxy, hy⟩ := exists_of_mem_convexHull_insert hxF
  obtain ⟨θ', -, y', hxy', hy'⟩ := exists_of_mem_convexHull_insert hxG
  obtain ⟨hf, hg⟩ := hD.g_eq hs hy
  obtain ⟨hf', hg'⟩ := hD.g_eq ht hy'
  rw [← hxy] at hf hg
  rw [← hxy'] at hf' hg'
  have hθθ : θ = θ' := hf.symm.trans hf'
  subst hθθ
  by_cases hjk : j = k
  · subst hjk
    by_cases h1 : θ = 1
    · subst h1
      have : x = a j := by simpa using hxy
      subst this
      exact subset_convexHull ℝ _ (by simp)
    · -- the same cone: equal parameters give equal base points
      have hyy : y = y' := by
        have h2 : (1 - θ) • y = (1 - θ) • y' := by
          have := hxy.symm.trans hxy'
          exact add_right_cancel this
        exact smul_right_injective E (sub_ne_zero.2 (Ne.symm h1)) h2
      subst hyy
      have hys := hy h1
      have hyt := hy' h1
      have hst : y ∈ convexHull ℝ (↑(s ∩ t) : Set E) := by
        rcases hs with hs | rfl
        · rcases ht with ht | rfl
          · exact_mod_cast L₀.inter_subset_convexHull (hD.sub j hs) (hD.sub j ht) ⟨hys, hyt⟩
          · simp at hyt
        · simp at hys
      have hsub : (↑(insert (a j) (s ∩ t)) : Set E) ⊆ ↑(insert (a j) s ∩ insert (a j) t) := by
        intro z hz
        simp only [coe_insert, coe_inter, mem_insert_iff, mem_inter_iff, mem_coe] at hz ⊢
        tauto
      refine convexHull_mono hsub ?_
      rw [hxy]
      have hst' : (s ∩ t).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne] at hst
        simp at hst
      rw [coe_insert, convexHull_insert (by exact_mod_cast hst')]
      refine mem_convexJoin.2 ⟨a j, rfl, y, hst, ⟨θ, 1 - θ, hθ.1, by linarith [hθ.2], by ring, ?_⟩⟩
      abel
  · -- different cones: the parameter is `0`
    have h0 : θ = 0 := by
      have := hg.symm.trans hg'
      rcases mul_eq_mul_left_iff.1 this with h | h
      · exact absurd (hD.inj h) hjk
      · exact h
    have hxs := mem_base_of_zero hxy hy h0
    have hxt := mem_base_of_zero hxy' hy' h0
    rcases hs with hs | rfl
    · rcases ht with ht | rfl
      · refine convexHull_mono ?_ (L₀.inter_subset_convexHull (hD.sub j hs) (hD.sub k ht)
          ⟨hxs, hxt⟩)
        exact_mod_cast Finset.inter_subset_inter (Finset.subset_insert _ _)
          (Finset.subset_insert _ _)
      · simp at hxt
    · simp at hxs

end ConeGlueData

/-- The complex obtained from `L₀` by gluing the cones with apexes `a j` over the faces `C j`. -/
def coneGlue (hD : ConeGlueData L₀ C a f g h) : Geometry.SimplicialComplex ℝ E where
  faces := coneGlueFaces L₀ C a
  isRelLowerSet_faces := by
    rintro F (hF | ⟨j, s, hs, rfl⟩)
    · exact ⟨L₀.nonempty_of_mem_faces hF, fun t htF ht =>
        Or.inl (L₀.down_closed hF htF ht)⟩
    · refine ⟨insert_nonempty _ _, fun t htF ht => ?_⟩
      by_cases hat : a j ∈ t
      · refine Or.inr ⟨j, t.erase (a j), ?_, (insert_erase hat).symm⟩
        rcases (t.erase (a j)).eq_empty_or_nonempty with he | hne
        · exact Or.inr he
        · left
          have hsub : t.erase (a j) ⊆ s := by
            intro z hz
            have := htF (mem_of_mem_erase hz)
            rcases mem_insert.1 this with h' | h'
            · exact absurd h' (ne_of_mem_erase hz)
            · exact h'
          rcases hs with hs | rfl
          · exact hD.down j s hs _ hsub hne
          · obtain ⟨z, hz⟩ := hne
            simpa using hsub hz
      · left
        have hsub : t ⊆ s := by
          intro z hz
          rcases mem_insert.1 (htF hz) with h' | h'
          · exact absurd (h' ▸ hz) hat
          · exact h'
        rcases hs with hs | rfl
        · exact L₀.down_closed (hD.sub j hs) hsub ht
        · obtain ⟨z, hz⟩ := ht
          simpa using hsub hz
  indep := by
    rintro F (hF | ⟨j, s, hs, rfl⟩)
    · exact L₀.indep hF
    · have hs0 : AffineIndepOn ℝ id (s : Set E) := by
        rcases hs with hs | rfl
        · exact L₀.indep (hD.sub j hs)
        · rw [Finset.coe_empty]
          exact affineIndependent_of_subsingleton ℝ _
      have hspan : a j ∉ affineSpan ℝ (s : Set E) := by
        intro hmem
        have hle : affineSpan ℝ (s : Set E) ≤ (LinearMap.ker f).toAffineSubspace := by
          rw [affineSpan_le]
          intro z hz
          rcases hs with hs | rfl
          · exact (Submodule.mem_toAffineSubspace).2 (hD.f_base s (hD.sub j hs) z hz)
          · simp at hz
        have := (Submodule.mem_toAffineSubspace).1 (hle hmem)
        rw [LinearMap.mem_ker, hD.f_apex j] at this
        exact one_ne_zero this
      have := hs0.id_insert hspan
      rw [← coe_insert] at this
      exact this
  inter_subset_convexHull := by
    rintro F G (hF | ⟨j, s, hs, rfl⟩) (hG | ⟨k, t, ht, rfl⟩)
    · exact L₀.inter_subset_convexHull hF hG
    · rw [← Finset.coe_inter]
      exact hD.inter_base_cone hF ht
    · rw [Set.inter_comm, ← Finset.coe_inter, Finset.inter_comm]
      exact hD.inter_base_cone hG hs
    · rw [← Finset.coe_inter]
      exact hD.inter_cone_cone hs ht

theorem coneGlue_faces (hD : ConeGlueData L₀ C a f g h) :
    (coneGlue hD).faces = coneGlueFaces L₀ C a := rfl

end Glue

end TopComb.Simplicial
