module

public import TopComb.PosetTowers.Blocks

/-!
# Exact sequence for homology

Proposition 21 of arXiv:2505.08755. Lifting the incoming differential to the
kernel of the block row uses the correction from (9). Subtracting such a
lift reduces exactness on homology to exactness on cycles.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {S : Segment P k} {F : Lifts S}

namespace Correction

variable (D : Correction F)

/-- Equation (15) with the codomain prior to restriction. -/
def column : F.U.G ⟶ F.middle := col F.d D.θ

theorem column_zero (s) (x) : (F.lower.app s).hom ((D.column.app s).hom x) = 0 := by
  rw [column, col_val, F.lower_val, D.homotopy, sub_self]

/-- Equation (15) of arXiv:2505.08755. -/
def toCycle : F.U.G ⟶ ker F.lower := toKer D.column F.lower D.column_zero

theorem toCycle_comm (s) (x) :
    (F.cycleProjection.app s).hom ((D.toCycle.app s).hom x) =
      (S.boundaries.app s).hom ((F.U.α.app s).hom x) :=
  Subtype.ext (F.lift_d s x)

/-- Right block matrix of (16) of arXiv:2505.08755. -/
def upper : pair F.U.G F.sources ⟶ F.middle := row D.column F.relations

theorem upper_val (s) (a : F.U.G.obj s) (b : F.V.R.obj s) (c : F.W.RR.obj s) :
    (D.upper.app s).hom (a, b, c) =
      ((F.d.app s).hom a + (F.V.p.app s).hom b,
        (D.θ.app s).hom a + (F.r.app s).hom b + (F.W.q.app s).hom c) := by
  erw [upper, row_val, column, col_val, F.relations_val, add_assoc]
  rfl

/-- The two block matrices form a chain complex. -/
theorem upper_zero (s) (z) : (F.lower.app s).hom ((D.upper.app s).hom z) = 0 := by
  obtain ⟨x, y⟩ := z
  rw [upper, row_val, map_add, D.column_zero, F.relations_zero, zero_add]

/-- Diagram (16) of arXiv:2505.08755. -/
def segment : Segment P k where
  R := pair F.U.G F.sources
  C := F.middle
  L := F.W.G
  d := D.upper
  e := F.lower
  zero := D.upper_zero

theorem upper_comm (s) (z) :
    (F.project.app s).hom ((D.upper.app s).hom z) =
      (S.d.app s).hom ((F.U.α.app s).hom z.1) := by
  obtain ⟨a, b, c⟩ := z
  rw [D.upper_val, F.project_val, map_add, F.V.first.zero, add_zero, F.lift_d]

theorem boundaries_val (s) (a : F.U.G.obj s) (b : F.sources.obj s) :
    (D.segment.boundaries.app s).hom (a, b) =
      (D.toCycle.app s).hom a + (F.relationsToKer.app s).hom b := rfl

/-- The surjection of Proposition 21 of arXiv:2505.08755. -/
theorem projection_onto (F : Lifts S) : Onto (F.cycleProjection ≫ S.π) :=
  fun s => (S.π_onto s).comp (F.cycleProjection_onto s)

/-- Proposition 21 of arXiv:2505.08755, exactness at the lifted cycles. -/
theorem projection_exact : Exact D.segment.boundaries (F.cycleProjection ≫ S.π) := by
  intro s
  ext z
  change (ker F.lower).obj s at z
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    erw [LinearMap.mem_ker, comp_val, D.boundaries_val, map_add, F.cycleProjection_exact.zero,
      add_zero, D.toCycle_comm, S.π_exact.zero]
  · intro hz
    erw [LinearMap.mem_ker, comp_val] at hz
    obtain ⟨x, hx⟩ := S.π_exact.preimage hz
    obtain ⟨a, rfl⟩ := F.U.onto s x
    have hr : (F.cycleProjection.app s).hom (z - (D.toCycle.app s).hom a) = 0 := by
      erw [map_sub, D.toCycle_comm, hx, sub_self]
    obtain ⟨b, hb⟩ := F.cycleProjection_exact.preimage hr
    refine ⟨(a, b), ?_⟩
    erw [D.boundaries_val, hb, add_comm, sub_add_cancel]

/-- Both statements of Proposition 21 of arXiv:2505.08755. -/
theorem homology_exact :
    Exact D.segment.boundaries (F.cycleProjection ≫ S.π) ∧ Onto (F.cycleProjection ≫ S.π) :=
  ⟨D.projection_exact, projection_onto F⟩

end Correction

end TopComb.PosetTowers
