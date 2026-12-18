module

public import TopComb.Simplicial.PresentationComplex
public import TopComb.Simplicial.ConeGluing
public import TopComb.PLMfd.Geometric
public import TopComb.Nerve.Polyhedron
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Tactic.Linarith

/-!
# Finitely presented groups as fundamental groups of `2`-dimensional polyhedra in `ℝ⁴`

The theorem of A. N. Dranishnikov and D. Repovš (*Embeddings up to homotopy type in Euclidean
space*, Bull. Austral. Math. Soc. 47 (1993)), cited in arXiv:1602.04131 for Theorem III: every
finitely presented group is the fundamental group of a `2`-dimensional polyhedron in `ℝ⁴`.

The proof here is an explicit construction, not general position. The complex
`TopComb.PresentationComplex.complex rels` of a presentation is realized linearly in `ℝ⁴`
(`TopComb.PresentationComplex.geomComplex`): the grid point `(c, r)` at `(c, r, 0, 0)` and the
apex of a cell with code `h` at `(0, 0, 1, h)`. The grid edges form a straight-line graph in the
plane of the first two coordinates (`TopComb.Simplicial.graphComplex`), and the cones over the
cycles of the cells are glued to it with `TopComb.Simplicial.coneGlue`. The geometric complex has
finitely many faces, all with at most three vertices, and its polyhedron `|vertexComplex L|` has
fundamental group the presented group at every point
(`TopComb.PresentationComplex.exists_geomComplex_fundamentalGroup`,
`TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented`).
-/

@[expose] public section

noncomputable section

open Set Finset AbstractSimplicialComplex

namespace TopComb

/-! ### Straight-line graphs -/

namespace Simplicial

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The hypothesis on a straight-line graph: the endpoints of an edge are distinct, and two
segments meet only if they are the same edge or in a common endpoint. -/
structure IsStraightGraph (Ed : Set (E × E)) : Prop where
  ne : ∀ e ∈ Ed, e.1 ≠ e.2
  cross : ∀ e ∈ Ed, ∀ e' ∈ Ed, ∀ x ∈ segment ℝ e.1 e.2 ∩ segment ℝ e'.1 e'.2,
    ({e.1, e.2} : Set E) = {e'.1, e'.2} ∨ ((x = e.1 ∨ x = e.2) ∧ (x = e'.1 ∨ x = e'.2))

theorem convexHull_subset_segment {s : Finset E} {p q : E} (hs : s ⊆ {p, q}) :
    convexHull ℝ (s : Set E) ⊆ segment ℝ p q := by
  rw [← convexHull_pair]
  exact convexHull_mono (by rw [← Finset.coe_pair]; exact_mod_cast hs)

/-- If the convex hull of `s ⊆ {p, q}` contains `x` and `s` misses `p`, then `x = q`. -/
theorem eq_of_mem_convexHull_of_notMem {s : Finset E} {p q x : E} (hs : s ⊆ {p, q})
    (hx : x ∈ convexHull ℝ (s : Set E)) (hp : p ∉ s) : x = q := by
  have hsub : (s : Set E) ⊆ {q} := fun y hy => by
    have := hs (Finset.mem_coe.1 hy)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd (Finset.mem_coe.1 hy) hp
    · rfl
  have := convexHull_mono hsub hx
  rwa [convexHull_singleton, mem_singleton_iff] at this

/-- An endpoint in the convex hull of a subset of `{p, q}` belongs to the subset. -/
theorem mem_of_mem_convexHull_pair {s : Finset E} {p q x : E} (hpq : p ≠ q) (hs : s ⊆ {p, q})
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxe : x = p ∨ x = q) : x ∈ s := by
  by_contra hxs
  rcases hxe with rfl | rfl
  · exact hpq (eq_of_mem_convexHull_of_notMem hs hx hxs)
  · exact hpq (eq_of_mem_convexHull_of_notMem (Finset.pair_comm p x ▸ hs) hx hxs).symm

/-- A point of the convex hull of a subset of `{p, q}` other than `p, q` needs both. -/
theorem eq_pair_of_mem_convexHull {s : Finset E} {p q x : E} (hs : s ⊆ {p, q})
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxe : x ≠ p ∧ x ≠ q) : s = {p, q} := by
  refine Finset.Subset.antisymm hs (Finset.insert_subset_iff.2 ⟨?_, ?_⟩)
  · by_contra hp
    exact hxe.2 (eq_of_mem_convexHull_of_notMem hs hx hp)
  · rw [Finset.singleton_subset_iff]
    by_contra hq
    exact hxe.1 (eq_of_mem_convexHull_of_notMem (Finset.pair_comm p q ▸ hs) hx hq)

/-- The geometric complex of a straight-line graph: the nonempty subsets of the edges. -/
def graphComplex {Ed : Set (E × E)} (hG : IsStraightGraph Ed) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ e ∈ Ed, s ⊆ {e.1, e.2}}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.choose, hs.2.choose_spec.1, hts.trans hs.2.choose_spec.2⟩⟩
  indep := by
    rintro s ⟨-, e, -, hs⟩
    have := affineIndepOn_pair ℝ e.1 e.2
    refine this.mono ?_
    intro x hx
    have := hs hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  inter_subset_convexHull := by
    rintro s t ⟨-, e, he, hs⟩ ⟨-, e', he', ht⟩ x ⟨hxs, hxt⟩
    rw [← Finset.coe_inter]
    have hne := hG.ne e he
    have hne' := hG.ne e' he'
    rcases hG.cross e he e' he' x ⟨convexHull_subset_segment hs hxs,
      convexHull_subset_segment ht hxt⟩ with heq | ⟨h1, h2⟩
    · by_cases hx : x = e.1 ∨ x = e.2
      · have hx' : x = e'.1 ∨ x = e'.2 := by
          have : x ∈ ({e.1, e.2} : Set E) := by rcases hx with rfl | rfl <;> simp
          rw [heq] at this
          simpa using this
        refine subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_inter.2
          ⟨mem_of_mem_convexHull_pair hne hs hxs hx, mem_of_mem_convexHull_pair hne' ht hxt hx'⟩))
      · simp only [not_or] at hx
        have hx' : x ≠ e'.1 ∧ x ≠ e'.2 := by
          constructor <;> intro h <;> subst h
          · have : e'.1 ∈ ({e.1, e.2} : Set E) := by rw [heq]; simp
            rcases this with h | h <;> simp_all
          · have : e'.2 ∈ ({e.1, e.2} : Set E) := by rw [heq]; simp
            rcases this with h | h <;> simp_all
        have h1 := eq_pair_of_mem_convexHull hs hxs hx
        have h2 := eq_pair_of_mem_convexHull ht hxt hx'
        have : s ∩ t = s := by
          rw [h1, h2]
          apply Finset.inter_eq_left.2
          intro y hy
          have : y ∈ ({e.1, e.2} : Set E) := by simpa using hy
          rw [heq] at this
          simpa using this
        rw [this]
        exact hxs
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_inter.2
        ⟨mem_of_mem_convexHull_pair hne hs hxs h1, mem_of_mem_convexHull_pair hne' ht hxt h2⟩))

end Simplicial

/-! ### The grid in `ℝ⁴` -/

namespace PresentationComplex

open GridCycles _root_.TopComb.Simplicial

/-- Euclidean `4`-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The point `(a, b, 0, 0)`. -/
def gp (a b : ℝ) : E4 := !₂[a, b, 0, 0]

/-- The point `(0, 0, 1, h)`. -/
def apexPt (h : ℝ) : E4 := !₂[0, 0, 1, h]

@[simp] theorem gp_zero (a b : ℝ) : gp a b 0 = a := rfl
@[simp] theorem gp_one (a b : ℝ) : gp a b 1 = b := rfl
@[simp] theorem gp_two (a b : ℝ) : gp a b 2 = 0 := rfl
@[simp] theorem gp_three (a b : ℝ) : gp a b 3 = 0 := rfl
@[simp] theorem apexPt_two (h : ℝ) : apexPt h 2 = 1 := rfl
@[simp] theorem apexPt_three (h : ℝ) : apexPt h 3 = h := rfl

theorem gp_inj {a b a' b' : ℝ} : gp a b = gp a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The position of a vertex in `ℝ⁴`. -/
def pt : U → E4
  | Sum.inl u => gp u.1 u.2
  | Sum.inr s => apexPt s.code

theorem pt_injective : Function.Injective pt := by
  rintro (u | s) (v | t) h
  · obtain ⟨h1, h2⟩ := gp_inj.1 h
    exact congrArg Sum.inl (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  · have := congrArg (· 2) h
    simp [pt] at this
  · have := congrArg (· 2) h
    simp [pt] at this
  · have := congrArg (· 3) h
    simp only [pt, apexPt_three, Nat.cast_inj] at this
    exact congrArg Sum.inr (Spec.code_injective this)

/-- The segment of a horizontal or vertical unit edge. -/
theorem mem_segment_unit {w : Pt} {hor : Bool} {x : E4}
    (hx : x ∈ segment ℝ (gp w.1 w.2)
      (if hor then gp (w.1 + 1 : ℕ) w.2 else gp w.1 (w.2 + 1 : ℕ))) :
    ∃ θ ∈ Icc (0 : ℝ) 1, x = if hor then gp (w.1 + θ) w.2 else gp w.1 (w.2 + θ) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  cases hor <;> ext i <;> fin_cases i <;> simp [gp] <;> ring

/-- Two unit edges of the grid meet only if they are equal or in a common endpoint. -/
theorem unit_cross {w w' : Pt} {hor hor' : Bool} {x : E4} {θ θ' : ℝ}
    (hx : x = (if hor then gp (w.1 + θ) w.2 else gp w.1 (w.2 + θ)))
    (hx' : x = (if hor' then gp (w'.1 + θ') w'.2 else gp w'.1 (w'.2 + θ')))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) :
    (w = w' ∧ hor = hor') ∨ ((θ = 0 ∨ θ = 1) ∧ (θ' = 0 ∨ θ' = 1)) := by
  obtain ⟨h0, h1⟩ := hθ
  obtain ⟨h0', h1'⟩ := hθ'
  have e := hx.symm.trans hx'
  cases hor <;> cases hor' <;> simp only [Bool.false_eq_true, ↓reduceIte, gp_inj] at e <;>
    obtain ⟨e1, e2⟩ := e
  · -- both vertical
    have hw : (w.1 : ℝ) = w'.1 := e1
    have h3 : w.2 ≤ w'.2 + 1 := by exact_mod_cast (show (w.2 : ℝ) ≤ w'.2 + 1 by linarith)
    have h4 : w'.2 ≤ w.2 + 1 := by exact_mod_cast (show (w'.2 : ℝ) ≤ w.2 + 1 by linarith)
    have hw1 : w.1 = w'.1 := by exact_mod_cast hw
    rcases (show w.2 = w'.2 ∨ w.2 = w'.2 + 1 ∨ w'.2 = w.2 + 1 by omega) with h | h | h
    · left
      exact ⟨Prod.ext hw1 h, rfl⟩
    · right
      have : (w.2 : ℝ) = w'.2 + 1 := by exact_mod_cast h
      constructor <;> [left; right] <;> linarith
    · right
      have : (w'.2 : ℝ) = w.2 + 1 := by exact_mod_cast h
      constructor <;> [right; left] <;> linarith
  · -- vertical and horizontal
    right
    have h3 : w'.1 ≤ w.1 ∧ w.1 ≤ w'.1 + 1 := ⟨by exact_mod_cast (show (w'.1 : ℝ) ≤ w.1 by linarith),
      by exact_mod_cast (show (w.1 : ℝ) ≤ w'.1 + 1 by linarith)⟩
    have h4 : w.2 ≤ w'.2 ∧ w'.2 ≤ w.2 + 1 := ⟨by exact_mod_cast (show (w.2 : ℝ) ≤ w'.2 by linarith),
      by exact_mod_cast (show (w'.2 : ℝ) ≤ w.2 + 1 by linarith)⟩
    constructor
    · rcases (show w'.2 = w.2 ∨ w'.2 = w.2 + 1 by omega) with h | h
      · left; have : (w'.2 : ℝ) = w.2 := by exact_mod_cast h
        linarith
      · right; have : (w'.2 : ℝ) = w.2 + 1 := by exact_mod_cast h
        linarith
    · rcases (show w.1 = w'.1 ∨ w.1 = w'.1 + 1 by omega) with h | h
      · left; have : (w.1 : ℝ) = w'.1 := by exact_mod_cast h
        linarith
      · right; have : (w.1 : ℝ) = w'.1 + 1 := by exact_mod_cast h
        linarith
  · -- horizontal and vertical
    right
    have h3 : w.1 ≤ w'.1 ∧ w'.1 ≤ w.1 + 1 := ⟨by exact_mod_cast (show (w.1 : ℝ) ≤ w'.1 by linarith),
      by exact_mod_cast (show (w'.1 : ℝ) ≤ w.1 + 1 by linarith)⟩
    have h4 : w'.2 ≤ w.2 ∧ w.2 ≤ w'.2 + 1 := ⟨by exact_mod_cast (show (w'.2 : ℝ) ≤ w.2 by linarith),
      by exact_mod_cast (show (w.2 : ℝ) ≤ w'.2 + 1 by linarith)⟩
    constructor
    · rcases (show w'.1 = w.1 ∨ w'.1 = w.1 + 1 by omega) with h | h
      · left; have : (w'.1 : ℝ) = w.1 := by exact_mod_cast h
        linarith
      · right; have : (w'.1 : ℝ) = w.1 + 1 := by exact_mod_cast h
        linarith
    · rcases (show w.2 = w'.2 ∨ w.2 = w'.2 + 1 by omega) with h | h
      · left; have : (w.2 : ℝ) = w'.2 := by exact_mod_cast h
        linarith
      · right; have : (w.2 : ℝ) = w'.2 + 1 := by exact_mod_cast h
        linarith
  · -- both horizontal
    have hw2 : w.2 = w'.2 := by exact_mod_cast e2
    have h3 : w.1 ≤ w'.1 + 1 := by exact_mod_cast (show (w.1 : ℝ) ≤ w'.1 + 1 by linarith)
    have h4 : w'.1 ≤ w.1 + 1 := by exact_mod_cast (show (w'.1 : ℝ) ≤ w.1 + 1 by linarith)
    rcases (show w.1 = w'.1 ∨ w.1 = w'.1 + 1 ∨ w'.1 = w.1 + 1 by omega) with h | h | h
    · left
      exact ⟨Prod.ext h hw2, rfl⟩
    · right
      have : (w.1 : ℝ) = w'.1 + 1 := by exact_mod_cast h
      constructor <;> [left; right] <;> linarith
    · right
      have : (w'.1 : ℝ) = w.1 + 1 := by exact_mod_cast h
      constructor <;> [right; left] <;> linarith

/-- The other endpoint of a unit edge. -/
def stepPt (w : Pt) (hor : Bool) : Pt := if hor then (w.1 + 1, w.2) else (w.1, w.2 + 1)

theorem gp_stepPt (w : Pt) (hor : Bool) :
    gp (stepPt w hor).1 (stepPt w hor).2 =
      if hor then gp (w.1 + 1 : ℕ) w.2 else gp w.1 (w.2 + 1 : ℕ) := by
  cases hor <;> rfl

theorem adj_normal {u v : Pt} (h : Adj u v) :
    ∃ w hor, (u = w ∧ v = stepPt w hor) ∨ (v = w ∧ u = stepPt w hor) := by
  obtain ⟨c, r⟩ := u
  obtain ⟨c', r'⟩ := v
  unfold Adj at h
  dsimp only at h
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> subst h
  · exact ⟨(c, r), true, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(c', r), true, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨(c, r), false, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(c, r'), false, Or.inr ⟨rfl, rfl⟩⟩

/-- The endpoints of a unit edge for the parameters `0` and `1`. -/
theorem endpoint_of_param {w : Pt} {hor : Bool} {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) :
    (if hor then gp (w.1 + θ) w.2 else gp w.1 (w.2 + θ)) = gp w.1 w.2 ∨
      (if hor then gp (w.1 + θ) w.2 else gp w.1 (w.2 + θ)) =
        gp (stepPt w hor).1 (stepPt w hor).2 := by
  rcases hθ with rfl | rfl
  · left; cases hor <;> simp
  · right; cases hor <;> simp [stepPt]

variable {n : ℕ} (rels : List (FreeGroup (Fin n)))

/-- The edges of the grid, as pairs of points of `ℝ⁴`. -/
def gridEdges : Set (E4 × E4) :=
  {e | ∃ u v, InRange rels u ∧ InRange rels v ∧ Adj u v ∧ e = (gp u.1 u.2, gp v.1 v.2)}

theorem isStraightGraph_gridEdges : IsStraightGraph (gridEdges rels) where
  ne := by
    rintro e ⟨u, v, -, -, hadj, rfl⟩ h
    obtain ⟨h1, h2⟩ := gp_inj.1 h
    exact hadj.ne (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  cross := by
    rintro e ⟨u, v, -, -, hadj, rfl⟩ e' ⟨u', v', -, -, hadj', rfl⟩ x ⟨hx, hx'⟩
    obtain ⟨w, hor, hw⟩ := adj_normal hadj
    obtain ⟨w', hor', hw'⟩ := adj_normal hadj'
    -- normalize both segments and pairs
    have hseg : ∀ {u v w : Pt} {hor : Bool},
        (u = w ∧ v = stepPt w hor) ∨ (v = w ∧ u = stepPt w hor) →
        segment ℝ (gp u.1 u.2) (gp v.1 v.2) =
          segment ℝ (gp w.1 w.2) (gp (stepPt w hor).1 (stepPt w hor).2) ∧
        ({gp u.1 u.2, gp v.1 v.2} : Set E4) =
          {gp w.1 w.2, gp (stepPt w hor).1 (stepPt w hor).2} := by
      rintro u v w hor (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨segment_symm _ _ _, Set.pair_comm _ _⟩
    obtain ⟨hs1, hp1⟩ := hseg hw
    obtain ⟨hs2, hp2⟩ := hseg hw'
    rw [hs1, gp_stepPt] at hx
    rw [hs2, gp_stepPt] at hx'
    obtain ⟨θ, hθ, rfl⟩ := mem_segment_unit hx
    obtain ⟨θ', hθ', hθθ⟩ := mem_segment_unit hx'
    rcases unit_cross rfl hθθ hθ hθ' with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · left
      exact hp1.trans hp2.symm
    · right
      have m1 : ∀ y, y ∈ ({gp w.1 w.2, gp (stepPt w hor).1 (stepPt w hor).2} : Set E4) →
          y = gp u.1 u.2 ∨ y = gp v.1 v.2 := fun y hy => by
        rw [← hp1] at hy; simpa using hy
      have m2 : ∀ y, y ∈ ({gp w'.1 w'.2, gp (stepPt w' hor').1 (stepPt w' hor').2} : Set E4) →
          y = gp u'.1 u'.2 ∨ y = gp v'.1 v'.2 := fun y hy => by
        rw [← hp2] at hy; simpa using hy
      refine ⟨m1 _ ?_, m2 _ ?_⟩
      · rcases endpoint_of_param (w := w) (hor := hor) h1 with h | h <;> rw [h] <;> simp
      · rw [hθθ]
        rcases endpoint_of_param (w := w') (hor := hor') h2 with h | h <;> rw [h] <;> simp

/-- The grid as a geometric complex in `ℝ⁴`. -/
def gridComplex : Geometry.SimplicialComplex ℝ E4 := graphComplex (isStraightGraph_gridEdges rels)

/-- The edges of the attaching cycle of a cell, as faces in `ℝ⁴`. -/
def coneBase (j : cones rels) : Set (Finset E4) :=
  {t | t.Nonempty ∧ ∃ i < j.1.len, t ⊆ {pt (Sum.inl (j.1.cyc i)), pt (Sum.inl (j.1.cyc (i + 1)))}}

theorem coneGlueData :
    ConeGlueData (gridComplex rels) (coneBase rels) (fun j => pt (Sum.inr j.1))
      (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).toLinearMap
      (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).toLinearMap (fun j => (j.1.code : ℝ)) where
  sub j := by
    rintro t ⟨ht, i, hi, hti⟩
    have hc := isGridCycle_cyc rels j.2
    exact ⟨ht, _, ⟨_, _, inRange_cyc rels j.2 hi.le, inRange_cyc rels j.2 hi, hc.adj i hi, rfl⟩,
      hti⟩
  down j := by
    rintro t ⟨-, i, hi, hti⟩ t' ht't ht'
    exact ⟨ht', i, hi, ht't.trans hti⟩
  f_base := by
    rintro t ⟨-, e, ⟨u, v, -, -, -, rfl⟩, ht⟩ x hx
    have := ht hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  g_base := by
    rintro t ⟨-, e, ⟨u, v, -, -, -, rfl⟩, ht⟩ x hx
    have := ht hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  f_apex j := by simp [pt]
  g_apex j := by simp [pt]
  inj i j h := Subtype.ext (Spec.code_injective (by simpa using h))

/-- The linear realization in `ℝ⁴` of the complex of a presentation. -/
def geomComplex : Geometry.SimplicialComplex ℝ E4 := coneGlue (coneGlueData rels)

/-- A subset of the image of a finite set is the image of a subset. -/
theorem image_filter_mem {α β : Type*} [DecidableEq β] {f : α → β} {m : Finset α}
    {σ : Finset β} (h : σ ⊆ m.image f) : (m.filter fun x => f x ∈ σ).image f = σ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

theorem image_pair_pt (x y : U) : ({x, y} : Finset U).image pt = {pt x, pt y} := by
  simp [Finset.image_insert]

/-- The faces of the geometric complex are the images of the faces of the abstract complex. -/
theorem mem_geomComplex_faces {σ : Finset E4} :
    σ ∈ (geomComplex rels).faces ↔ ∃ τ ∈ genPre (maxFaces rels), τ.image pt = σ := by
  constructor
  · rintro (⟨hσ, e, ⟨u, v, hu, hv, hadj, rfl⟩, hσe⟩ | ⟨j, t, ht, rfl⟩)
    · have hsub : σ ⊆ ({Sum.inl u, Sum.inl v} : Finset U).image pt := by
        rw [image_pair_pt]; exact hσe
      refine ⟨_, ⟨?_, _, Or.inl ⟨u, v, hu, hv, hadj, rfl⟩, Finset.filter_subset _ _⟩,
        image_filter_mem hsub⟩
      obtain ⟨y, hy⟩ := hσ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsub hy)
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩⟩
    · obtain ⟨s, hs⟩ := j
      have hc := isGridCycle_cyc rels hs
      obtain ⟨i, hi, hti⟩ : ∃ i < s.len,
          t ⊆ {pt (Sum.inl (s.cyc i)), pt (Sum.inl (s.cyc (i + 1)))} := by
        rcases ht with ⟨-, i, hi, hti⟩ | rfl
        · exact ⟨i, hi, hti⟩
        · exact ⟨0, by have := hc.three; omega, Finset.empty_subset _⟩
      have hsub : t ⊆ ({Sum.inl (s.cyc i), Sum.inl (s.cyc (i + 1))} : Finset U).image pt := by
        rw [image_pair_pt]; exact hti
      refine ⟨insert (Sum.inr s) (({Sum.inl (s.cyc i), Sum.inl (s.cyc (i + 1))} : Finset U).filter
        fun x => pt x ∈ t), ⟨Finset.insert_nonempty _ _, _, Or.inr ⟨s, hs, i, hi, rfl⟩, ?_⟩, ?_⟩
      · exact Finset.insert_subset_insert _ (Finset.filter_subset _ _)
      · rw [Finset.image_insert, image_filter_mem hsub]
  · rintro ⟨τ, ⟨hτ, m, hm, hτm⟩, rfl⟩
    rcases hm with ⟨u, v, hu, hv, hadj, rfl⟩ | ⟨s, hs, i, hi, rfl⟩
    · refine Or.inl ⟨hτ.image _, _, ⟨u, v, hu, hv, hadj, rfl⟩, ?_⟩
      have := Finset.image_subset_image (f := pt) hτm
      rwa [image_pair_pt] at this
    · have hc := isGridCycle_cyc rels hs
      by_cases hsτ : Sum.inr s ∈ τ
      · right
        refine ⟨⟨s, hs⟩, (τ.erase (Sum.inr s)).image pt, ?_, ?_⟩
        · rcases ((τ.erase (Sum.inr s)).image pt).eq_empty_or_nonempty with he | hne
          · exact Or.inr he
          · refine Or.inl ⟨hne, i, hi, ?_⟩
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            have hx1 := Finset.ne_of_mem_erase hx
            have hx2 := hτm (Finset.mem_of_mem_erase hx)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl | rfl | rfl
            · exact absurd rfl hx1
            · exact Or.inl rfl
            · exact Or.inr rfl
        · rw [← Finset.image_insert, Finset.insert_erase hsτ]
      · left
        refine ⟨hτ.image _, _, ⟨_, _, inRange_cyc rels hs hi.le, inRange_cyc rels hs hi,
          hc.adj i hi, rfl⟩, ?_⟩
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        have hx2 := hτm hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
        rcases hx2 with rfl | rfl | rfl
        · exact absurd hx hsτ
        · exact Or.inl rfl
        · exact Or.inr rfl

/-- The geometric complex is the image of the abstract one. -/
theorem toPre_geomComplex :
    (geomComplex rels).toPreAbstractSimplicialComplex = (genPre (maxFaces rels)).map pt := by
  ext σ
  change σ ∈ (geomComplex rels).faces ↔ σ ∈ (genPre (maxFaces rels)).map pt
  rw [mem_geomComplex_faces, PreAbstractSimplicialComplex.mem_map_iff]

theorem finite_inRange : {u : Pt | InRange rels u}.Finite := by
  refine ((Finset.range (topCount rels + 1)) ×ˢ (Finset.range 3)).finite_toSet.subset ?_
  rintro ⟨c, r⟩ ⟨hc, hr⟩
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  dsimp only at hc hr
  omega

theorem finite_maxFaces : (maxFaces rels).Finite := by
  have h1 : {m : Finset U | ∃ u v, InRange rels u ∧ InRange rels v ∧ Adj u v ∧
      m = {Sum.inl u, Sum.inl v}}.Finite := by
    refine ((finite_inRange rels).image2 (fun u v => ({Sum.inl u, Sum.inl v} : Finset U))
      (finite_inRange rels)).subset ?_
    rintro m ⟨u, v, hu, hv, -, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  have h2 : {m : Finset U | ∃ s ∈ cones rels, ∃ i < s.len,
      m = {Sum.inr s, Sum.inl (s.cyc i), Sum.inl (s.cyc (i + 1))}}.Finite := by
    refine ((cones rels).finite_toSet.biUnion fun s _ =>
      ((Finset.range s.len).finite_toSet.image fun i =>
        ({Sum.inr s, Sum.inl (s.cyc i), Sum.inl (s.cyc (i + 1))} : Finset U))).subset ?_
    rintro m ⟨s, hs, i, hi, rfl⟩
    exact Set.mem_biUnion hs ⟨i, by simpa using hi, rfl⟩
  exact (h1.union h2).subset fun m hm => hm

theorem finite_genPre : (genPre (maxFaces rels)).faces.Finite := by
  refine ((finite_maxFaces rels).biUnion fun m _ => m.powerset.finite_toSet).subset ?_
  rintro σ ⟨-, m, hm, hσm⟩
  exact Set.mem_biUnion hm (Finset.mem_coe.2 (Finset.mem_powerset.2 hσm))

/-- The geometric complex has finitely many faces. -/
theorem finite_faces_geomComplex : (geomComplex rels).faces.Finite := by
  have : (geomComplex rels).faces =
      (fun σ : Finset U => σ.image pt) '' (genPre (maxFaces rels)).faces := by
    ext σ
    rw [mem_geomComplex_faces]
    rfl
  rw [this]
  exact (finite_genPre rels).image _

/-- The geometric complex is `2`-dimensional: its faces have at most three vertices. -/
theorem card_le_three {σ : Finset E4} (hσ : σ ∈ (geomComplex rels).faces) : σ.card ≤ 3 := by
  obtain ⟨τ, ⟨-, m, hm, hτm⟩, rfl⟩ := (mem_geomComplex_faces rels).1 hσ
  refine Finset.card_image_le.trans ((Finset.card_le_card hτm).trans ?_)
  rcases hm with ⟨u, v, -, -, -, rfl⟩ | ⟨s, -, i, -, rfl⟩
  · exact (Finset.card_le_two).trans (by norm_num)
  · exact Finset.card_le_three

/-- The polyhedron of the geometric complex is homeomorphic to the realization of the abstract
complex. -/
def polyHomeomorph :
    Nerve.Poly (vertexComplex (geomComplex rels)) ≃ₜ
      _root_.AbstractSimplicialComplex.Realization (complex rels) := by
  classical
  exact (Nerve.relabelHomeomorph _ (Function.Embedding.subtype _)).trans
    ((Nerve.congrHomeomorph ((map_vertexComplex (geomComplex rels)).trans
      (toPre_geomComplex rels))).trans
    ((Nerve.relabelHomeomorph (genPre (maxFaces rels)) ⟨pt, pt_injective⟩).symm.trans
    ((Nerve.congrHomeomorph (map_genComplex (M := maxFaces rels)).symm).trans
    ((Nerve.relabelHomeomorph _ (Function.Embedding.subtype _)).symm.trans
      (Nerve.realizationHomeomorph (complex rels)).symm))))

instance pathConnectedSpace_realization :
    PathConnectedSpace (_root_.AbstractSimplicialComplex.Realization (complex rels)) :=
  pathConnectedSpace_realization_of_edgePath (complex rels) (base rels) fun v => reach rels v

/-- **Dranishnikov–Repovš**, the form for a presentation: the polyhedron of a `2`-dimensional
finite geometric complex in `ℝ⁴` is path-connected and has the presented group as fundamental
group at every point. -/
theorem exists_geomComplex_fundamentalGroup :
    ∃ L : Geometry.SimplicialComplex ℝ E4, L.faces.Finite ∧ (∀ σ ∈ L.faces, σ.card ≤ 3) ∧
      PathConnectedSpace (Nerve.Poly (vertexComplex L)) ∧
      ∀ y : Nerve.Poly (vertexComplex L),
        Nonempty (FundamentalGroup (Nerve.Poly (vertexComplex L)) y ≃*
          PresentedGroup {r | r ∈ rels}) := by
  refine ⟨geomComplex rels, finite_faces_geomComplex rels, fun σ hσ => card_le_three rels hσ,
    (polyHomeomorph rels).symm.pathConnectedSpace, fun y => ⟨?_⟩⟩
  set e := polyHomeomorph rels
  exact ((e.toHomotopyEquiv.fundamentalGroupMulEquiv y).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)).trans
    (((complex rels).edgePathGroupMulEquivFundamentalGroup (base rels)).symm.trans
      (edgePathGroupEquiv rels).symm)

/-- **Dranishnikov–Repovš**: every finitely presented group is the fundamental group of the
polyhedron of a `2`-dimensional finite geometric complex in `ℝ⁴`, at every point. -/
theorem exists_geomComplex_of_isFinitelyPresented (G : Type*) [Group G]
    [Group.IsFinitelyPresented G] :
    ∃ L : Geometry.SimplicialComplex ℝ E4, L.faces.Finite ∧ (∀ σ ∈ L.faces, σ.card ≤ 3) ∧
      PathConnectedSpace (Nerve.Poly (vertexComplex L)) ∧
      ∀ y : Nerve.Poly (vertexComplex L),
        Nonempty (FundamentalGroup (Nerve.Poly (vertexComplex L)) y ≃* G) := by
  obtain ⟨n, s, hs, ⟨eG⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  obtain ⟨L, hL, hcard, hconn, hπ⟩ := exists_geomComplex_fundamentalGroup hs.toFinset.toList
  have hset : {r | r ∈ hs.toFinset.toList} = s := by
    ext r
    simp
  refine ⟨L, hL, hcard, hconn, fun y => ?_⟩
  obtain ⟨e⟩ := hπ y
  rw [hset] at e
  exact ⟨e.trans eG.symm⟩

end PresentationComplex

end TopComb
