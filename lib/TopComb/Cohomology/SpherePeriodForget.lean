module

public import TopComb.Cohomology.SpherePeriodComplex

/-!
# The action on underlying homology

Forgetting the action commutes with homology. The comparison intertwines
the action on the homology representation with the homology map of the
degreewise action. We use this for cellular chains with integral coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace TopComb.SpherePeriod

variable {G : Type} [Group G]

abbrev underlying (G : Type) [Group G] := forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)

/-- The action of an element as an endomorphism of the underlying-module functor. -/
def act (g : G) : underlying G ⟶ underlying G where
  app M := ModuleCat.ofHom (M.ρ g)
  naturality M N f := by
    ext x
    exact LinearMap.congr_fun (f.hom.isIntertwining' g).symm x

variable {c : ComplexShape ℕ} (C : HomologicalComplex (Rep.{0} ℤ G) c)

abbrev forgetComplex := ((underlying G).mapHomologicalComplex c).obj C

abbrev action (g : G) : forgetComplex C ⟶ forgetComplex C :=
  ((act g).mapHomologicalComplex c).app C

/-- The underlying module of the homology is the homology of the underlying complex. -/
def forgetIso (i : ℕ) : (underlying G).obj (C.homology i) ≅ (forgetComplex C).homology i :=
  ((C.sc i).mapHomologyIso (underlying G)).symm

theorem forgetIso_natural (i : ℕ) (g : G) :
    (act g).app (C.homology i) ≫ (forgetIso C i).hom =
      (forgetIso C i).hom ≫ homologyMap (action C g) i := by
  have h := (act g).app_homology (C.sc i)
  change (act g).app (C.homology i) =
    (forgetIso C i).hom ≫ homologyMap (action C g) i ≫ (forgetIso C i).inv at h
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {N P : Rep.{0} ℤ G}

/-- Promote an equivariant module isomorphism to an isomorphism of representations. -/
def repIso (e : (underlying G).obj N ≅ (underlying G).obj P)
    (he : ∀ g, (act g).app N ≫ e.hom = e.hom ≫ (act g).app P) : N ≅ P :=
  Rep.mkIso (ρ := N.ρ) (σ := P.ρ) (Representation.Equiv.mk e.toLinearEquiv
    fun g => LinearMap.ext fun x => ConcreteCategory.congr_hom (he g) x)

/-- Equivariance of a comparison on homology can be tested after forgetting the action. -/
def homologyIso {i : ℕ} (e : (forgetComplex C).homology i ≅ (underlying G).obj N)
    (he : ∀ g, homologyMap (action C g) i ≫ e.hom = e.hom ≫ (act g).app N) :
    C.homology i ≅ N :=
  repIso (forgetIso C i ≪≫ e) (fun g => by
    rw [Iso.trans_hom, ← Category.assoc, forgetIso_natural, Category.assoc, he, Category.assoc])

end TopComb.SpherePeriod
