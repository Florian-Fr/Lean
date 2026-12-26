module

public import TopComb.ArtinGroups.HalfTurn

/-!
# The Artin monoid

The Artin monoid of a Coxeter matrix is given by the generators and the braid relations of the
Artin group, read as a presentation of a monoid. It is the quotient of the free monoid by the
relation of braid equivalence. For a matrix of finite type this module identifies the Artin monoid
with the submonoid of the positive elements of the Artin group.

## Main definitions

* `ArtinMonoid M`: the Artin monoid;
* `artinMonoidEquiv cs`: **the Artin monoid of finite type is the monoid of the positive
  elements** of the Artin group.

## Main results

* `artinMonoidEquiv_of`: the generators correspond to the generators.

## References

* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open TauCeti

namespace TopComb.ArtinGroups

open Gallery

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

variable (M) in
/-- **The Artin monoid** of a Coxeter matrix: the words in the generators up to braid moves. -/
abbrev ArtinMonoid : Type _ := (Chambers.braidCon M).Quotient

/-- The range of the map from the free monoid is the monoid of the positive elements. -/
theorem mrange_lift_gen :
    MonoidHom.mrange (FreeMonoid.lift (ArtinGroup.gen M)) = positiveElements M :=
  FreeMonoid.mrange_lift _

theorem ker_lift_gen [Finite W] (cs : CoxeterSystem M W) :
    Con.ker (FreeMonoid.lift (ArtinGroup.gen M)) = Chambers.braidCon M := by
  refine Con.ext fun v w => ?_
  rw [Con.ker_rel, FreeMonoid.lift_apply, FreeMonoid.lift_apply]
  exact Chambers.prod_gen_eq_iff_braidEquivalent cs

/-- **The Artin monoid of finite type embeds in the Artin group** (E. Brieskorn and K. Saito,
P. Deligne): it is isomorphic to the monoid of the products of generators. -/
noncomputable def artinMonoidEquiv [Finite W] (cs : CoxeterSystem M W) :
    ArtinMonoid M ≃* positiveElements M :=
  (Con.congr (.refl _) (ker_lift_gen cs).symm).trans
    ((Con.quotientKerEquivRange (FreeMonoid.lift (ArtinGroup.gen M))).trans
      (MulEquiv.submonoidCongr mrange_lift_gen))

theorem artinMonoidEquiv_of [Finite W] (cs : CoxeterSystem M W) (i : B) :
    (artinMonoidEquiv cs ((FreeMonoid.of i : FreeMonoid B) : ArtinMonoid M) : ArtinGroup M) =
      ArtinGroup.gen M i :=
  FreeMonoid.lift_eval_of _ i

end TopComb.ArtinGroups
