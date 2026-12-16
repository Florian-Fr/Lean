module

public import TopComb.Covering.CyclicObstruction
public import TopComb.Covering.CellDold
public import TauCeti.Topology.CWComplex.Classical.OrbitSpace
public import TauCeti.Topology.Covering.Equivariant
public import TopComb.Covering.Dold

@[expose] public section

/-!
# Dold's theorem for finite groups

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FiniteGroupObstruction.lean` (general part).
-/

noncomputable section

namespace TopComb.ConnectedCover

open Set Topology TauCeti EquivariantMorse ContinuousMap Examples
open Topology.RelCWComplex
open scoped Pointwise

/-- Dold's dimension obstruction for arbitrary nontrivial finite groups and the
finite free CW targets used in the equivariant sampling argument. The same conclusion, for
targets with a free cellular action and domains with any action, is
`TopComb.CellAction.isEmpty_equivariantMap_of_cellular` (`CellAction/GIndex.lean`). -/
theorem finite_cell_dold : CellDold := by
  classical
  intro G _ _ _ E _ _ _ _ d hd m Y _ _ hY f hf
  obtain ⟨_, _, _, _, hfin, hdim, hact⟩ := hY
  choose a hfree hmap using hact
  let _ (n : ℕ) := a n
  let _ (n : ℕ) := hfree n
  obtain ⟨t,ht⟩ := exists_ne (1 : G)
  let H := Subgroup.zpowers t
  have : Nontrivial H := ⟨⟨⟨t,Subgroup.mem_zpowers t⟩,1,fun h => ht (congrArg Subtype.val h)⟩⟩
  have : CompactSpace Y := isCompact_univ_iff.mp (CWComplex.isCompact_of_finite (C := (univ : Set Y)))
  let Q := MulAction.orbitRel.Quotient H Y
  let q : C(Y,Q) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hq : IsQuotientCoveringMap q H := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have moved (g : H) (n : ℕ) (i : cell (univ : Set Y) n) :
      g • openCell n i = openCell n ((g : G) • i) := by
    change (fun y => (g : G) • y) '' (RelCWComplex.map n i '' Metric.ball 0 1) = _
    rw [Set.image_image]
    exact congrArg (fun v : (Fin n → ℝ) → Y => v '' Metric.ball 0 1) (funext (fun x => (hmap n g i x).symm))
  have hc (g : H) (n : ℕ) (i : cell (univ : Set Y) n) :
      ∃ j : cell (univ : Set Y) n, g • openCell n i = openCell n j := ⟨_,moved g n i⟩
  have hfr (g : H) (n : ℕ) (i : cell (univ : Set Y) n) (h : g • openCell n i = openCell n i) : g = 1 := by
    have e := openCell_congr n ((moved g n i).symm.trans h)
    exact Subtype.ext (IsCancelSMul.right_cancel (g : G) 1 i (e.trans (one_smul G i).symm))
  let _ := hq.cwComplexQuotient hc hfr
  have : T2Space Q := hq.t2Space_of_cwComplex hc hfr
  have : CompactSpace Q := inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel H Y)))
  have bound (n : ℕ) (hn : m < n) : IsEmpty (cell (univ : Set Q) n) := by
    have := hdim n hn
    exact ⟨fun i => isEmptyElim (hq.cellQuotientEquiv hc hfr n i)⟩
  let v : E →[H] Y := ⟨f,fun g x => hf g x⟩
  let p : C(E,MulAction.orbitRel.Quotient H E) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hp : IsQuotientCoveringMap p H := v.isQuotientCoveringMap_orbitRelQuotientMk q f.continuous hq
  exact cyclic_cover_dimension bound hp hd hq f (fun g x => hf g x)

/-- The principal-cover formulation of Dold's obstruction in [2609.10402]. -/
theorem finite_dold : DoldInput := finite_cell_dold.toDold

variable {G E B V : Type} [Group G] [Fintype G] [Nontrivial G] [Fintype V]
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (K : AbstractSimplicialComplex V)

end TopComb.ConnectedCover
