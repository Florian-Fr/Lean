module

public import TopComb.PosetTowers.Lifts
public import Mathlib.Algebra.CharP.Two

/-!
# Relations on the lifted cycles

Equations (11) and (13) and Proposition 20 of arXiv:2505.08755.
The outgoing block map is written with a minus sign on the relations,
which gives the printed row in characteristic two and works over any field.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {S : Segment P k}

namespace Lifts

variable (F : Lifts S)

/-- The domain of the row in (11). -/
abbrev middle := pair F.V.G F.W.R

/-- The leftward block map on pairs of generators and relations. -/
def lower : F.middle ⟶ F.W.G :=
  row F.e (homMk _ _ (fun s => -(F.W.p.app s).hom) (by
    intro s t h x
    rw [LinearMap.neg_apply, LinearMap.neg_apply, app_structureMap, map_neg]))

theorem lower_val (s) (x : F.V.G.obj s) (y : F.W.R.obj s) :
    (F.lower.app s).hom (x, y) = (F.e.app s).hom x - (F.W.p.app s).hom y :=
  (sub_eq_add_neg _ _).symm

/-- Equation (11) of arXiv:2505.08755 with its characteristic-two sign. -/
theorem lower_eq_row [CharP k 2] : F.lower = row F.e F.W.p := by
  refine NatTrans.ext (funext fun s => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  obtain ⟨x, y⟩ := z
  rw [lower_val, row_val, sub_eq_add_neg]
  congr 1
  apply neg_eq_iff_add_eq_zero.mpr
  set u := (F.W.p.app s).hom y
  rw [← one_smul k u, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

/-- Domain of the relations block in (13). -/
abbrev sources := pair F.V.R F.W.RR

/-- The last two columns in (16), before restricting the target to the kernel. -/
def relations : F.sources ⟶ F.middle :=
  row (col F.V.p F.r) (col
    (homMk _ _ (fun _ => 0) (by intro s t h x; simp)) F.W.q)

theorem relations_val (s) (x : F.V.R.obj s) (y : F.W.RR.obj s) :
    (F.relations.app s).hom (x, y) =
      ((F.V.p.app s).hom x, (F.r.app s).hom x + (F.W.q.app s).hom y) := by
  change ((F.V.p.app s).hom x + 0, (F.r.app s).hom x + (F.W.q.app s).hom y) = _
  rw [add_zero]

theorem relations_zero (s) (z) : (F.lower.app s).hom ((F.relations.app s).hom z) = 0 := by
  obtain ⟨x, y⟩ := z
  rw [relations_val, lower_val, map_add, F.lift_r, F.W.second.zero, add_zero, sub_self]

/-- The morphism (13) of arXiv:2505.08755. -/
def relationsToKer : F.sources ⟶ ker F.lower := toKer F.relations F.lower F.relations_zero

/-- Augmentation at the middle term, ignoring the relation coordinate. -/
def project : F.middle ⟶ S.C := fst _ _ ≫ F.V.α

theorem project_val (s) (x : F.V.G.obj s) (y : F.W.R.obj s) :
    (F.project.app s).hom (x, y) = (F.V.α.app s).hom x := rfl

theorem project_lower (s) (z) :
    (S.e.app s).hom ((F.project.app s).hom z) = (F.W.α.app s).hom ((F.lower.app s).hom z) := by
  obtain ⟨x, y⟩ := z
  rw [project_val, lower_val, map_sub, F.W.first.zero, F.lift_e, sub_zero]

/-- The middle map of (14), from lifted cycles to cycles. -/
def cycleProjection : ker F.lower ⟶ S.cycles :=
  toKer (incl F.lower ≫ F.project) S.e (by
    intro s z
    change (S.e.app s).hom ((F.project.app s).hom z.val) = 0
    rw [F.project_lower, LinearMap.mem_ker.mp z.property, map_zero])

theorem cycleProjection_val (s) (z : (ker F.lower).obj s) :
    ((F.cycleProjection.app s).hom z).val = (F.project.app s).hom z.val := rfl

/-- Surjectivity in Proposition 20 of arXiv:2505.08755. -/
theorem cycleProjection_onto : Onto F.cycleProjection := by
  intro s z
  obtain ⟨x, hx⟩ := F.V.onto s z.val
  obtain ⟨y, hy⟩ := F.W.first.preimage
    (show (F.W.α.app s).hom ((F.e.app s).hom x) = 0 by
      rw [F.lift_e, hx]; exact z.property)
  have hz : (x, y) ∈ LinearMap.ker (F.lower.app s).hom := by
    change (F.lower.app s).hom (x, y) = 0
    rw [lower_val, hy, sub_self]
  exact ⟨⟨(x, y), hz⟩, Subtype.ext hx⟩

/-- Proposition 20 of arXiv:2505.08755, exactness of the cycle presentation. -/
theorem cycleProjection_exact : Exact F.relationsToKer F.cycleProjection := by
  intro s
  ext z
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
    change (F.project.app s).hom ((F.relations.app s).hom (a, b)) = 0
    rw [relations_val, project_val, F.V.first.zero]
  · intro hz
    rw [LinearMap.mem_ker] at hz
    obtain ⟨⟨x, y⟩, hxy⟩ := z
    have hx : (F.V.α.app s).hom x = 0 :=
      congrArg (fun u : S.cycles.obj s => u.val) hz
    obtain ⟨a, rfl⟩ := F.V.first.preimage hx
    have hy : (F.W.p.app s).hom (y - (F.r.app s).hom a) = 0 := by
      change (F.lower.app s).hom ((F.V.p.app s).hom a, y) = 0 at hxy
      rw [lower_val] at hxy
      rw [map_sub, F.lift_r, sub_eq_zero.mpr (sub_eq_zero.mp hxy).symm]
    obtain ⟨b, hb⟩ := F.W.second.preimage hy
    refine ⟨(a, b), Subtype.ext ?_⟩
    change (F.relations.app s).hom (a, b) = ((F.V.p.app s).hom a, y)
    rw [relations_val, hb, add_comm, sub_add_cancel]

end Lifts

end TopComb.PosetTowers
