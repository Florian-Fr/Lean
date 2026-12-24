module

public import TopComb.CW.CollapseWedge
public import TopComb.CW.MaximalTree
import TopComb.Connectivity.Bridge
import TopComb.Connectivity.Glue
import TauCeti.AlgebraicTopology.Cellular.Dimension

@[expose] public section

/-!
# Highly connected CW complexes are wedges of spheres

* `TopComb.exists_homotopyEquiv_sphereWedge`: a `(k - 1)`-connected CW complex without cells of
  dimension greater than `k` is homotopy equivalent to a wedge of `k`-dimensional spheres, for every
  `k ≥ 0`.
* `TopComb.exists_homotopyEquiv_sphereWedge_univ`: the same statement for a CW structure on a whole
  space.
* `TopComb.nonempty_homotopyEquiv_sphereWedge_one`,
  `TopComb.nonempty_homotopyEquiv_sphereWedge_zero`: for `k = 1` and `k = 0` the spheres are indexed
  by the edges outside a maximal tree and by the vertices different from a chosen vertex.

The wedge is `TopCat.sphereWedge fun _ : J => k`, the union of `k`-spheres indexed by `J` with their
base points identified; it is a point if `J` is empty, and `J` may be infinite. No finiteness of the
complex is assumed. Connectivity is `TopComb.ConnGE`, so for `k = 0` the hypothesis says that the
complex is nonempty.

For `k ≥ 2` the complex is simply connected and its integral homology is concentrated in degree `k`,
where it is free, being the group of cycles in the free group of cellular `k`-chains; the Hurewicz
and Whitehead theorems give the equivalence. For `k = 1` a maximal tree is collapsed. See A.
Hatcher, *Algebraic Topology*, Example 4.36 and Proposition 0.17.
-/

noncomputable section

open Set Topology TopologicalSpace CategoryTheory
open scoped ContinuousMap
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

namespace TopComb

variable {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- A CW complex without cells of positive dimension is a wedge of `0`-spheres, one for each vertex
different from a chosen vertex `v`. -/
theorem nonempty_homotopyEquiv_sphereWedge_zero (hC : ∀ m, 0 < m → IsEmpty (cell C m))
    (v : cell C 0) :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{0} fun _ : {w : cell C 0 // w ≠ v} => 0) := by
  have hv : cellFrontier 0 v ⊆ ((⊥ : Subcomplex C) : Set X) := by
    rw [cellFrontier_zero_eq_empty]
    exact empty_subset _
  let T : Subcomplex C := attachCell ⊥ v hv
  have hT : (T : Set X) = {map 0 v ![]} := by
    rw [coe_attachCell, coe_bot, empty_union, closedCell_zero_eq_singleton]
  have hTc : ContractibleSpace T := (Homeomorph.setCongr hT).contractibleSpace
  have hTI : ∀ w : cell C 0, w ∉ T.I 0 ↔ w ≠ v := fun w => by
    rw [mem_attachCell_I]
    simp
  refine nonempty_homotopyEquiv_sphereWedge_of_contractible (fun _ => 0) (fun w => w.1) T ?_ ?_ ?_
  · intro w w' h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · intro n j
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · refine (hTI j).trans ⟨fun h => ⟨⟨j, h⟩, rfl⟩, ?_⟩
      rintro ⟨w, hw⟩
      exact eq_of_heq (Sigma.mk.inj_iff.1 hw).2 ▸ w.2
    · exact ((hC n hn).false j).elim
  · intro w
    rw [cellFrontier_zero_eq_empty]
    exact empty_subset _

/-- A path-connected CW complex without cells of dimension at least `2` has a contractible
subcomplex `T` containing all vertices, and it is a wedge of circles, one for each edge outside `T`.
-/
theorem nonempty_homotopyEquiv_sphereWedge_one [PathConnectedSpace C]
    (hC : ∀ m, 1 < m → IsEmpty (cell C m)) :
    ∃ T : Subcomplex C, ContractibleSpace T ∧ (∀ v : cell C 0, v ∈ T.I 0) ∧
      Nonempty (C ≃ₕ TopCat.sphereWedge.{0} fun _ : {e : cell C 1 // e ∉ T.I 1} => 1) := by
  obtain ⟨T, hT, hv⟩ := exists_contractible_subcomplex_forall_mem hC
  refine ⟨T, hT, hv, nonempty_homotopyEquiv_sphereWedge_of_forall_dim T 1 fun n j hn => ?_⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact hv j
  · exact ((hC n (by lia)).false j).elim

/-- **Highly connected complexes are wedges of spheres.** Let `k ≥ 0`. A `(k - 1)`-connected CW
complex without cells of dimension greater than `k` is homotopy equivalent to a wedge of
`k`-dimensional spheres. -/
theorem exists_homotopyEquiv_sphereWedge {k : ℕ} (hC : ∀ m, k < m → IsEmpty (cell C m))
    (h : ConnGE C ((k : ℤ) - 1)) :
    ∃ J : Type, Nonempty (C ≃ₕ TopCat.sphereWedge.{0} fun _ : J => k) := by
  match k, hC, h with
  | 0, hC, h =>
    obtain ⟨x, hx⟩ : Nonempty C := connGE_neg_one_iff.1 h
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
    obtain ⟨n, j, -⟩ := mem_iUnion₂.1 hx
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact ⟨_, nonempty_homotopyEquiv_sphereWedge_zero hC j⟩
    · exact ((hC n hn).false j).elim
  | 1, hC, h =>
    have : PathConnectedSpace C := connGE_zero_iff.1 (by simpa using h)
    obtain ⟨T, -, -, e⟩ := nonempty_homotopyEquiv_sphereWedge_one hC
    exact ⟨_, e⟩
  | k + 2, hC, h =>
    have hc : IsConnBelow (k + 1 + 1) C := connGE_sub_one_iff.1 h
    have : SimplyConnectedSpace C :=
      isConnBelow_two_iff_simplyConnectedSpace.1 (hc.mono (by lia))
    have := hC (k + 2 + 1) (by lia)
    have := TauCeti.free_singularHomology_of_isEmpty_cell_succ C (ModuleCat.of ℤ ℤ) (k + 2)
    refine TopCat.exists_homotopyEquiv_sphereWedge_of_free_homology (by lia) fun j hj hjk => ?_
    obtain hlt | hgt := lt_or_gt_of_ne hjk
    · exact IsConnBelow.isZero_homology hc (by lia) (by lia)
    · exact TauCeti.isZero_singularHomology_of_isEmpty_cell_gt C (ModuleCat.of ℤ ℤ) hC hgt

/-- **Highly connected complexes are wedges of spheres**, for a CW structure on a whole space `X`:
if `X` is `(k - 1)`-connected and has no cells of dimension greater than `k`, then `X` is homotopy
equivalent to a wedge of `k`-dimensional spheres. -/
theorem exists_homotopyEquiv_sphereWedge_univ [CWComplex (univ : Set X)] {k : ℕ}
    (hX : ∀ m, k < m → IsEmpty (cell (univ : Set X) m)) (h : ConnGE X ((k : ℤ) - 1)) :
    ∃ J : Type, Nonempty (X ≃ₕ TopCat.sphereWedge.{0} fun _ : J => k) := by
  obtain ⟨J, ⟨e⟩⟩ := exists_homotopyEquiv_sphereWedge hX
    (h.of_homeomorph (Homeomorph.Set.univ X))
  exact ⟨J, ⟨(Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans e⟩⟩

end TopComb
