module

public import TopComb.Hom.Cells
public import TopComb.Hom.Neighborhood
public import TopComb.Index.HomSpace

/-!
# The cell of a point of a Hom complex

A point of the space `HomComplex.HomSp r s` is a family `(x_v)_{v ∈ V}` of probability vectors on
`W` such that the supports at related elements of `V` are completely joined. The supports form a
cell `HomSp.cell x : HomCell r s` of the Hom complex, the smallest closed cell that contains `x`:

* `HomComplex.mem_homRelSet_iff_exists_cell`: a family of probability vectors is a point of
  `Hom(r, s)` if and only if it lies in some cell `η`, that is, `x_v` is a convex combination of
  the elements of `η v` for all `v`.
* `HomSp.closedCell η`: the closed cell of `η`; it is closed, and contains `x` if and only if
  `cell x ≤ η` (`HomSp.mem_closedCell_iff`). Every cell is the cell of a point
  (`HomSp.cell_surjective`).
* `HomSp.cell_comap`, `HomSp.cell_map`: the maps of spaces and the maps of cells induced by
  homomorphisms correspond.

This is the compatibility of the conventions of `TopComb.Index.HomSpace` and `TopComb.Hom.Cells`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: observations (2) and (3),
  p. 141.
-/

@[expose] public section

open Finset

namespace TopComb.HomComplex

open ProductComplex

variable {V V' W W' : Type} [Fintype W] [Fintype W'] {r : V → V → Prop} {r' : V' → V' → Prop}
  {s : W → W → Prop} {s' : W' → W' → Prop}

namespace HomSp

open Classical in
/-- The cell of a point `x` of `Hom(r, s)`: the supports of the probability vectors of `x`. -/
noncomputable def cell (x : HomSp r s) : HomCell r s :=
  ⟨fun v => ⟨univ.filter fun w => x.pt v w ≠ 0,
      (x.exists_pt_ne_zero v).imp fun _ hw => mem_filter.2 ⟨mem_univ _, hw⟩⟩,
    fun _ _ h _ hu _ hw => x.rel h (mem_filter.1 hu).2 (mem_filter.1 hw).2⟩

@[simp] theorem mem_cell {x : HomSp r s} {v : V} {w : W} :
    w ∈ (x.cell.1 v).1 ↔ x.pt v w ≠ 0 := by
  classical
  simp [cell]

/-- The closed cell of `η`: the points whose vector at `v` is a convex combination of the elements
of `η v`, for all `v`. -/
def closedCell (η : V → NonemptyFinset W) : Set (HomSp r s) :=
  {x | ∀ v w, x.pt v w ≠ 0 → w ∈ (η v).1}

theorem mem_closedCell_iff {x : HomSp r s} {η : HomCell r s} :
    x ∈ closedCell η.1 ↔ x.cell ≤ η :=
  ⟨fun h v w hw => h v w (mem_cell.1 hw), fun h v _ hw => h v (mem_cell.2 hw)⟩

theorem mem_closedCell_cell (x : HomSp r s) : x ∈ closedCell x.cell.1 :=
  mem_closedCell_iff.2 le_rfl

/-- Closed cells are closed subsets. -/
theorem isClosed_closedCell (η : V → NonemptyFinset W) :
    IsClosed (closedCell η : Set (HomSp r s)) := by
  have h : (closedCell η : Set (HomSp r s)) =
      ⋂ v, ⋂ w, ⋂ (_ : w ∉ (η v).1), {x | x.pt v w = 0} := by
    ext x
    simp only [closedCell, Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall₂_congr fun v w => not_imp_comm
  rw [h]
  exact isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply w).comp (continuous_pt_apply v)) continuous_const

/-- The cell of the image of a point under the map induced by a homomorphism of the first
argument. -/
theorem cell_comap (f : r →r r') (x : HomSp r' s) :
    (comap f x).cell = HomCell.comap f x.cell :=
  Subtype.ext <| funext fun v => Subtype.ext <| by ext w; simp

/-- The cell of the image of a point under the map induced by a homomorphism of the second
argument. -/
theorem cell_map [DecidableEq W'] (f : s →r s') (x : HomSp r s) :
    (map f x).cell = HomCell.map f x.cell := by
  refine Subtype.ext <| funext fun v => Subtype.ext ?_
  ext w'
  rw [mem_cell, HomCell.map_apply, mem_image, pt_map, HomK.push, Ne,
    sum_eq_zero_iff_of_nonneg fun w _ => x.pt_nonneg v w]
  simp only [mem_filter, mem_univ, true_and, not_forall, mem_cell, exists_prop]
  exact exists_congr fun _ => and_comm

end HomSp

/-- **The points of a Hom complex.** A family of probability vectors on `W` is a point of
`Hom(r, s)` if and only if there is a cell `η` such that the support of the vector at `v` lies in
`η v` for all `v`. -/
theorem mem_homRelSet_iff_exists_cell {x : V → W → ℝ} :
    x ∈ homRelSet r s ↔ (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧
      ∃ η ∈ homCells r s, ∀ v w, x v w ≠ 0 → w ∈ (η v).1 := by
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1, _, (HomSp.mk x hx).cell.2, (HomSp.mk x hx).mem_closedCell_cell⟩
  · rintro ⟨h₀, h₁, η, hη, h⟩
    exact ⟨h₀, h₁, fun a b hab u w hu hw => hη a b hab u (h a u hu) w (h b w hw)⟩

open Classical in
/-- Every cell is the cell of a point, its barycenter. -/
theorem HomSp.cell_surjective : Function.Surjective (HomSp.cell : HomSp r s → HomCell r s) := by
  intro η
  have hx : (fun v w => if w ∈ (η.1 v).1 then ((#(η.1 v).1 : ℝ))⁻¹ else 0) ∈ homRelSet r s := by
    refine mem_homRelSet_iff_exists_cell.2 ⟨fun v w => ?_, fun v => ?_, η.1, η.2, fun v w h => ?_⟩
    · split_ifs <;> positivity
    · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (η.1 v).2.card_pos.ne')]
    · exact (ite_ne_right_iff.1 h).1
  refine ⟨mk _ hx, Subtype.ext <| funext fun v => Subtype.ext ?_⟩
  ext w
  have := (η.1 v).2.card_pos.ne'
  simp [this]

/-- For a graph `G`, the supports of the two vectors of a point of `Hom(K₂, G)` form a complete
bipartite subgraph, and every complete bipartite subgraph arises in this way. -/
theorem exists_mem_bipCells_iff {G : SimpleGraph W} {x : Fin 2 → W → ℝ} :
    x ∈ homSet (⊤ : SimpleGraph (Fin 2)) G ↔ (∀ i w, 0 ≤ x i w) ∧ (∀ i, ∑ w, x i w = 1) ∧
      ∃ p ∈ bipCells G.Adj, (∀ w, x 0 w ≠ 0 → w ∈ p.1.1) ∧ ∀ w, x 1 w ≠ 0 → w ∈ p.2.1 := by
  rw [homSet_eq_homRelSet, mem_homRelSet_iff_exists_cell]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨η, hη, h⟩
    exact ⟨_, (HomCell.edgeIso G.Adj ⟨η, hη⟩).2, h 0, h 1⟩
  · rintro ⟨p, hp, h₀, h₁⟩
    refine ⟨_, ((HomCell.edgeIso G.Adj).symm ⟨p, hp⟩).2, fun i => ?_⟩
    fin_cases i
    exacts [h₀, h₁]

end TopComb.HomComplex
