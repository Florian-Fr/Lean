module

public import TopComb.Hocolim.ArrowColimit
public import TopComb.Trisp.OfComplex
public import TopComb.Nerve.UpperFiber
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Diagrams over partially ordered sets

The nerve of the arrow picture of a partially ordered set `P`, which has an arrow `x → y` for
`x > y`, is the order complex of `P` (`TopComb.ArrowPicture.posetSpaceHomeomorph`).

If `P` is locally finite, then a diagram over `P` is determined by its spaces and by the maps
`D(x → y)` for the pairs in which `x` covers `y`, and a family of maps is a diagram map if it is
compatible with these maps (`TopComb.ArrowPicture.Diagram.naturality_of_covBy`,
`TopComb.ArrowPicture.Diagram.map_eq_of_covBy`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.1.2.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory TauCeti.AbstractSimplicialComplex

namespace TopComb

/-- Isomorphic gluing data have homeomorphic spaces. -/
def GluingData.spaceHomeomorph {S T : GluingData.{u}} (e : S ≅ T) : S.Space ≃ₜ T.Space :=
  TopCat.homeoOfIso
    { hom := GluingData.spaceMap e.hom
      inv := GluingData.spaceMap e.inv
      hom_inv_id := GluingData.space_hom_ext fun n s t => by
        refine (congrArg _ (GluingData.spaceMap_point e.hom s t)).trans ?_
        refine (GluingData.spaceMap_point e.inv _ t).trans ?_
        exact congrArg (GluingData.point · t) (e.hom_inv_id_app_apply _ s)
      inv_hom_id := GluingData.space_hom_ext fun n s t => by
        refine (congrArg _ (GluingData.spaceMap_point e.inv s t)).trans ?_
        refine (GluingData.spaceMap_point e.hom _ t).trans ?_
        exact congrArg (GluingData.point · t) (e.inv_hom_id_app_apply _ s) }

namespace ArrowPicture

variable (P : Type u) [PartialOrder P]

/-- **The nerve of the arrow picture of a poset** is the order complex of the poset. -/
def posetSpaceHomeomorph [DecidableEq P] :
    (ofPoset P).nerve.Space ≃ₜ (orderComplex P).Realization :=
  (GluingData.spaceHomeomorph (nerveOfPosetIso P)).trans
    ((trispRealizationHomeomorph (CategoryTheory.nerve Pᵒᵈ)).trans
      ((posetNerveRealizationHomeomorph Pᵒᵈ).trans
        (Nerve.orderComplexDualHomeomorph P).symm))

variable {P}

/-- The arrow `x → y` of the arrow picture of a poset, for `x > y`. -/
def posetArrow {x y : P} (h : y < x) : (ofPoset P).Hom x y := ⟨⟨h⟩⟩

namespace Diagram

variable [LocallyFiniteOrder P] {C : Type v} [Category.{w} C]

/-- **For a locally finite poset, a family of morphisms is a diagram map** if it is compatible with
the morphisms of the pairs in which `x` covers `y`. -/
theorem naturality_of_covBy {D₁ D₂ : (ofPoset P).Diagram C} (φ : ∀ x : P, D₁.obj x ⟶ D₂.obj x)
    (h : ∀ (x y : P) (hxy : y ⋖ x),
      D₁.map (posetArrow hxy.lt) ≫ φ y = φ x ≫ D₂.map (posetArrow hxy.lt)) {x y : P} (hxy : y < x) :
    D₁.map (posetArrow hxy) ≫ φ y = φ x ≫ D₂.map (posetArrow hxy) := by
  have hT := transGen_covBy_of_lt hxy
  induction hT with
  | single hc => exact h _ _ hc
  | @tail b c hb hc ih =>
    have hyb : y < b := lt_iff_transGen_covBy.mpr hb
    have h₁ : D₁.map (posetArrow hc.lt) ≫ D₁.map (posetArrow hyb) = D₁.map (posetArrow hxy) :=
      D₁.map_comp rfl
    have h₂ : D₂.map (posetArrow hc.lt) ≫ D₂.map (posetArrow hyb) = D₂.map (posetArrow hxy) :=
      D₂.map_comp rfl
    rw [← h₁, ← h₂, Category.assoc, ih hyb, ← Category.assoc, h _ _ hc, Category.assoc]

/-- **A diagram over a locally finite poset is determined by the objects and by the morphisms for
the pairs in which `x` covers `y`.** -/
theorem map_eq_of_covBy {D : P → C} {m m' : ∀ {x y : P}, (ofPoset P).Hom x y → (D x ⟶ D y)}
    (hm : ∀ {x y z : P} (hxy : y < x) (hyz : z < y),
      m (posetArrow hxy) ≫ m (posetArrow hyz) = m (posetArrow (hyz.trans hxy)))
    (hm' : ∀ {x y z : P} (hxy : y < x) (hyz : z < y),
      m' (posetArrow hxy) ≫ m' (posetArrow hyz) = m' (posetArrow (hyz.trans hxy)))
    (h : ∀ (x y : P) (hxy : y ⋖ x), m (posetArrow hxy.lt) = m' (posetArrow hxy.lt))
    {x y : P} (hxy : y < x) : m (posetArrow hxy) = m' (posetArrow hxy) := by
  let D₁ : (ofPoset P).Diagram C := ⟨D, m, fun {x y z α β γ} _ => hm α.down.down β.down.down⟩
  let D₂ : (ofPoset P).Diagram C := ⟨D, m', fun {x y z α β γ} _ => hm' α.down.down β.down.down⟩
  have := naturality_of_covBy (D₁ := D₁) (D₂ := D₂) (fun x => 𝟙 (D x)) (fun x y hc => by
    change m _ ≫ 𝟙 _ = 𝟙 _ ≫ m' _
    rw [Category.comp_id, Category.id_comp, h x y hc]) hxy
  exact (Category.comp_id _).symm.trans (this.trans (Category.id_comp _))

end Diagram

end ArrowPicture

end TopComb
