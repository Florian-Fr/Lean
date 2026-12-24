module

public import TopComb.AcyclicCat.NerveJoin
public import TopComb.AcyclicCat.ProductSuspension

/-!
# Subdivisions of joins in terms of the arrows into a terminal object

If `t` is a terminal object of `C`, then the category `C_{< t}` of the arrows into `t` other than
the identity is equivalent to the category `C` without `t`. So the subdivision of
`TopComb.AcyclicCat.ProductLink` is a homeomorphism from the realization of the nerve of
`(C × D)_{< (t, t')}` to the realization of the join of the nerves of `C_{< t}` and `D_{< t'}`
(`TopComb.AcyclicCat.productBelowHomeomorph`). In the same way the subdivision of
`TopComb.AcyclicCat.ProductSuspension` has values in the realization of the join of a join of nerves
with the nerve of the discrete category with two objects
(`TopComb.AcyclicCat.productSuspensionJoinHomeomorph`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.23.
-/

@[expose] public noncomputable section

open CategoryTheory Topology SSet Limits

open scoped Simplicial CategoryTheory.Join

universe v u v' u'

namespace TopComb.AcyclicCat

section Below

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {t : C} {t' : D}

/-- For a terminal object `t` the category of the arrows `x ⟶ t` with `x ≠ t` is equivalent to the
category without `t`. -/
def belowTerminalEquiv (ht : IsTerminal t) : Below t ≌ Deletion C {t} where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.forget t) fun f => f.2
  inverse := ObjectProperty.lift _
    { obj := fun x => Over.mk (ht.from x.1)
      map := fun f => Over.homMk f.hom (ht.hom_ext _ _) } fun x => x.2
  unitIso := NatIso.ofComponents
    (fun f => ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) (ht.hom_ext _ _)))
  counitIso := NatIso.ofComponents (fun x => ObjectProperty.isoMk _ (Iso.refl _))

/-- A pair of terminal objects is a terminal object of the product. -/
def isTerminalProd (ht : IsTerminal t) (ht' : IsTerminal t') : IsTerminal ((t, t') : C × D) :=
  IsTerminal.ofUniqueHom (fun x => (ht.from x.1, ht'.from x.2)) fun _ _ =>
    Prod.ext (ht.hom_ext _ _) (ht'.hom_ext _ _)

variable [IsAcyclicCat C] [IsAcyclicCat D]

/-- The homeomorphism from the nerve of `(C × D)_{< (t, t')}` to the nerve of the stack
`C_{< t} ⋆ D_{< t'}`. -/
def productBelowHomeomorph (ht : IsTerminal t) (ht' : IsTerminal t') :
    |nerve (Below ((t, t') : C × D))| ≃ₜ |nerve (Below t ⋆ Below t')| :=
  (nerveRealizationHomeomorph (belowTerminalEquiv (isTerminalProd ht ht'))).trans
    ((productLinkHomeomorph ht ht').trans (nerveRealizationHomeomorph
      (Join.mapPairEquiv (belowTerminalEquiv ht) (belowTerminalEquiv ht')).symm))

theorem isSubdivision_productBelowHomeomorph (ht : IsTerminal t) (ht' : IsTerminal t') :
    IsSubdivision (productBelowHomeomorph ht ht') :=
  (isSubdivision_nerveRealizationHomeomorph _).trans
    ((isSubdivision_productLinkHomeomorph ht ht').trans
      (isSubdivision_nerveRealizationHomeomorph _))

end Below

section Join

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] {s t : C} {s' t' : D}
  [IsAcyclicCat C] [IsAcyclicCat D]

/-- **The nerve of the arrows into the terminal object of a product**: its realization is
homeomorphic to the realization of the join of the nerves of `C_{< t}` and `D_{< t'}`. -/
def productBelowJoinHomeomorph (ht : IsTerminal t) (ht' : IsTerminal t') :
    |nerve (Below ((t, t') : C × D))| ≃ₜ |join (nerve (Below t)) (nerve (Below t'))| :=
  (productBelowHomeomorph ht ht').trans
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveJoinIso (Below t) (Below t'))))

theorem isSubdivision_productBelowJoinHomeomorph (ht : IsTerminal t) (ht' : IsTerminal t') :
    IsSubdivision (productBelowJoinHomeomorph ht ht') :=
  (isSubdivision_productBelowHomeomorph ht ht').trans (isSubdivision_of_iso _)

/-- The realization of the nerve of the product without its terminal object is homeomorphic to the
realization of the join of the nerves of the two categories without their terminal objects. -/
def productLinkJoinHomeomorph (ht : IsTerminal t) (ht' : IsTerminal t') :
    |nerve (Deletion (C × D) {(t, t')})| ≃ₜ
      |join (nerve (Deletion C {t})) (nerve (Deletion D {t'}))| :=
  (productLinkHomeomorph ht ht').trans
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveJoinIso (Deletion C {t}) (Deletion D {t'}))))

theorem isSubdivision_productLinkJoinHomeomorph (ht : IsTerminal t) (ht' : IsTerminal t') :
    IsSubdivision (productLinkJoinHomeomorph ht ht') :=
  (isSubdivision_productLinkHomeomorph ht ht').trans (isSubdivision_of_iso _)

end Join

section Suspension

/-- The simplicial set with two points: the nerve of the discrete category with two objects. The
join of a simplicial set with it is the suspension. -/
abbrev twoPoints : SSet.{u} := nerve (Discrete (ULift.{u} (Fin 2)))

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D] {s t : C} {s' t' : D}
  [IsAcyclicCat C] [IsAcyclicCat D]

/-- **The nerve of a product without its initial and its terminal object**: its realization is
homeomorphic to the realization of the suspension of the join of the nerves of the two categories
without their initial and terminal objects. -/
def productSuspensionJoinHomeomorph (hs : IsInitial s) (ht : IsTerminal t) (hs' : IsInitial s')
    (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    |nerve (Deletion (C × D) {(s, s'), (t, t')})| ≃ₜ
      |join (join (nerve (Deletion C {s, t})) (nerve (Deletion D {s', t'}))) twoPoints| :=
  (productSuspensionHomeomorph hs ht hs' ht' hst hst').trans
    ((nerveRealizationHomeomorph (Join.mapPairEquiv .refl
      (Discrete.equivalence (Equiv.ulift.{u}.symm : Fin 2 ≃ _)))).trans
        (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveJoinIso _ _ ≪≫
          joinIso (nerveJoinIso (Deletion C {s, t}) (Deletion D {s', t'})) (Iso.refl _)))))

theorem isSubdivision_productSuspensionJoinHomeomorph (hs : IsInitial s) (ht : IsTerminal t)
    (hs' : IsInitial s') (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    IsSubdivision (productSuspensionJoinHomeomorph hs ht hs' ht' hst hst') :=
  (isSubdivision_productSuspensionHomeomorph hs ht hs' ht' hst hst').trans
    ((isSubdivision_nerveRealizationHomeomorph _).trans (isSubdivision_of_iso _))

end Suspension

end TopComb.AcyclicCat
