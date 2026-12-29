module

public import TopComb.Nerve.ConvexNerve
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# A convex cover detecting distance constraints

Let a finite set of sites be a δ-net on a convex region, and fix R ≥ δ.
At each site attach a real coordinate in [δ,R]. The cell of a site i
requires that the distance to i be at most its coordinate. For each
incompatible site j it also requires that this distance plus the coordinate
of j be at most R + δ. In particular two incompatible sites at distance
greater than R + δ have disjoint cells. A compatible set of sites lying
within R of a single center in the region has intersecting cells.

The nerve is a contractible complex intermediate between a prescribed finite
family of Rips faces and the whole Rips complex.
-/

@[expose] public section

open Set Metric TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.DenseRips

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {v : ι → E} {C : Set E} {δ R : ℝ} {edge : ι → ι → Prop}

/-- Convex parameter region for the cover. -/
def box (ι : Type*) (C : Set E) (δ R : ℝ) : Set (E × (ι → ℝ)) :=
  C ×ˢ Icc (fun _ => δ) (fun _ => R)

/-- Cell of a site with one inequality for each forbidden pair starting at it. -/
def cell (v : ι → E) (C : Set E) (δ R : ℝ) (edge : ι → ι → Prop) (i : ι) :
    Set (E × (ι → ℝ)) :=
  box ι C δ R ∩ {p | dist p.1 (v i) ≤ p.2 i} ∩
    ⋂ j, ⋂ (_ : ¬ edge i j), {p | dist p.1 (v i) + p.2 j ≤ R + δ}

omit [NormedSpace ℝ E] [Fintype ι] in
theorem cell_closed (hC : IsClosed C) (v : ι → E) (δ R : ℝ) (edge : ι → ι → Prop) (i : ι) :
    IsClosed (cell v C δ R edge i) :=
  ((hC.prod isClosed_Icc).inter (isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const)

omit [Fintype ι] in
theorem cell_convex (hC : Convex ℝ C) (v : ι → E) (δ R : ℝ) (edge : ι → ι → Prop)
    (i : ι) : Convex ℝ (cell v C δ R edge i) := by
  intro p hp q hq a b ha hb hab
  have hm := (convexOn_univ_dist (v i)).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hm
  have hbox : Convex ℝ (box ι C δ R) := hC.prod (convex_Icc _ _)
  refine ⟨⟨hbox hp.1.1 hq.1.1 ha hb hab, ?_⟩, mem_iInter₂.mpr fun j hj => ?_⟩
  · change dist (a • p.1 + b • q.1) (v i) ≤ a * p.2 i + b * q.2 i
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left hp.1.2 ha)
      (mul_le_mul_of_nonneg_left hq.1.2 hb))
  · have hp' : dist p.1 (v i) + p.2 j ≤ R + δ := mem_iInter₂.mp hp.2 j hj
    have hq' : dist q.1 (v i) + q.2 j ≤ R + δ := mem_iInter₂.mp hq.2 j hj
    change dist (a • p.1 + b • q.1) (v i) + (a * p.2 j + b * q.2 j) ≤ R + δ
    linarith [mul_le_mul_of_nonneg_left hp' ha, mul_le_mul_of_nonneg_left hq' hb,
      congrArg (fun x => x * (R + δ)) hab]

omit [Fintype ι] [NormedSpace ℝ E] in
theorem iUnion_cell (hcov : ∀ x ∈ C, ∃ i, dist x (v i) ≤ δ) (R : ℝ)
    (edge : ι → ι → Prop) : ⋃ i, cell v C δ R edge i = box ι C δ R := by
  refine Set.Subset.antisymm (iUnion_subset fun _ _ hp => hp.1.1) ?_
  intro p hp
  obtain ⟨i, hi⟩ := hcov _ hp.1
  refine mem_iUnion.mpr ⟨i, ⟨hp, hi.trans (hp.2.1 i)⟩, mem_iInter₂.mpr fun j _ => ?_⟩
  exact (add_le_add hi (hp.2.2 j)).trans_eq (add_comm δ R)

omit [Fintype ι] [NormedSpace ℝ E] in
theorem edge_of_cell (hfar : ∀ i j, ¬ edge i j → R + δ < dist (v i) (v j))
    {p : E × (ι → ℝ)} {i j : ι} (hi : p ∈ cell v C δ R edge i)
    (hj : p ∈ cell v C δ R edge j) : edge i j := by
  by_contra h
  have hsum : dist p.1 (v i) + p.2 j ≤ R + δ := mem_iInter₂.mp hi.2 j h
  apply (hfar i j h).not_ge
  rw [dist_comm p.1] at hsum
  exact (dist_triangle _ p.1 _).trans ((add_le_add_right hj.1.2 _).trans hsum)

omit [Fintype ι] [NormedSpace ℝ E] in
theorem inter_cell (hR : δ ≤ R) {s : Finset ι} (hs : ∀ i ∈ s, ∀ j ∈ s, edge i j)
    {x : E} (hx : x ∈ C) (hd : ∀ i ∈ s, dist x (v i) ≤ R) :
    (⋂ i ∈ s, cell v C δ R edge i).Nonempty := by
  classical
  let t (i : ι) := if i ∈ s then R else δ
  have hb : (x, t) ∈ box ι C δ R :=
    ⟨hx, fun i => by change δ ≤ t i; unfold t; split <;> simp [hR],
      fun i => by change t i ≤ R; unfold t; split <;> simp [hR]⟩
  refine ⟨(x, t), mem_iInter₂.mpr fun i hi =>
    ⟨⟨hb, show dist x (v i) ≤ t i by simpa [t, hi] using hd i hi⟩,
      mem_iInter₂.mpr fun j hj => ?_⟩⟩
  have hjs : j ∉ s := fun h => hj (hs i hi j h)
  change dist x (v i) + t j ≤ R + δ
  simpa [t, hjs] using hd i hi

/-- The cells cover a convex set, so their nerve is contractible. -/
theorem contractible_cells [FiniteDimensional ℝ E] (hC : IsClosed C) (hne : C.Nonempty)
    (hc : Convex ℝ C) (hR : δ ≤ R) (hcov : ∀ x ∈ C, ∃ i, dist x (v i) ≤ δ)
    (edge : ι → ι → Prop) :
    ContractibleSpace (Poly (PreAbstractSimplicialComplex.nerve univ (cell v C δ R edge))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_of_convex (cell_closed hC v δ R edge)
    (cell_convex hc v δ R edge)
  have : ContractibleSpace (↥(⋃ i, cell v C δ R edge i)) := by
    rw [iUnion_cell hcov R edge]
    have hbox : Convex ℝ (box ι C δ R) := hc.prod (convex_Icc _ _)
    exact hbox.contractibleSpace (hne.prod (Set.nonempty_Icc.mpr fun _ => hR))
  exact e.symm.contractibleSpace

end TopComb.DenseRips
