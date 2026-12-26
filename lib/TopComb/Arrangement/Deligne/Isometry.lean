module

public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import TopComb.Arrangement.Deligne.Groupoid

/-!
# Isometries and the groupoid of galleries

A map between two sets with metrics in the natural numbers that preserves the distances induces a
map on the classes of positive galleries and on the morphisms of the groupoids of galleries. A
bijective isometry induces isomorphisms of the vertex groups.

## Main results

* `Gallery.galMap`: the map on the morphisms of the groupoid;
* `Gallery.vertexGroupEquiv`: the isomorphism of the vertex groups given by a bijective isometry.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.Gallery

variable {R R' R'' : Type*} [GalleryMetric R] [GalleryMetric R'] [GalleryMetric R'']

section

variable (e : R → R') (he : ∀ C D, d (e C) (e D) = d C D)

/-- The functor on galleries that is given by an isometry. -/
noncomputable def pathIsoFunctor : Paths (Graph R) ⥤ Positive R' :=
  Paths.lift (V := Graph R)
    { obj := fun C => pt (e C)
      map := fun {C D} _ => geod (e C) (e D) }

/-- The image of a gallery under an isometry. -/
noncomputable def pathIso {C D : R} (p : Quiver.Path (V := Graph R) C D) : pt (e C) ⟶ pt (e D) :=
  @CategoryTheory.Functor.map (Paths (Graph R)) _ (Positive R') _ (pathIsoFunctor e) C D p

include he in
theorem weight_pathIso {C D : R} (p : Quiver.Path (V := Graph R) C D) :
    weight (pathIso e p) = pathWeight p := by
  induction p with
  | nil => rfl
  | @cons D E p a ih =>
    have h1 : ∀ {D E : R} (p : Quiver.Path (V := Graph R) C D),
        weight (pathIso e p) = pathWeight p →
          weight (pathIso e p ≫ geod (e D) (e E)) = pathWeight p + d D E := by
      intro D E p h
      rw [weight_comp, h, weight_geod, he]
    exact h1 p ih

/-- The functor between the categories of positive galleries that is given by an isometry. -/
noncomputable def isoFunctor : Positive R ⥤ Positive R' :=
  CategoryTheory.Quotient.lift _ (pathIsoFunctor e) fun C D p q h =>
    (eq_geod_iff (C := e C) (D := e D).2
      ((weight_pathIso e he p).trans (h.1.trans (he _ _).symm))).trans
    (eq_geod_iff (C := e C) (D := e D).2
      ((weight_pathIso e he q).trans (h.2.trans (he _ _).symm))).symm

/-- The image of the class of a positive gallery under an isometry. -/
noncomputable def posMap {C D : R} (f : pt C ⟶ pt D) : pt (e C) ⟶ pt (e D) :=
  (isoFunctor e he).map f

theorem posMap_id (C : R) : posMap e he (𝟙 (pt C)) = 𝟙 _ := (isoFunctor e he).map_id _

theorem posMap_comp {C D E : R} (f : pt C ⟶ pt D) (g : pt D ⟶ pt E) :
    posMap e he (f ≫ g) = posMap e he f ≫ posMap e he g := (isoFunctor e he).map_comp f g

theorem posMap_geod (C D : R) : posMap e he (geod C D) = geod (e C) (e D) := by
  refine eq_geod_iff.2 (Eq.trans ?_ (he C D).symm)
  obtain ⟨p, hp⟩ := cls_surjective (geod C D)
  rw [← hp]
  refine (weight_pathIso e he p).trans ?_
  rw [← weight_cls, hp, weight_geod]

/-- The image of a morphism of the groupoid of galleries under an isometry. -/
noncomputable def galMap {C D : R} (g : gpt C ⟶ gpt D) : gpt (e C) ⟶ gpt (e D) :=
  (FreeGroupoid.map (isoFunctor e he)).map g

theorem galMap_gmk {C D : R} (f : pt C ⟶ pt D) : galMap e he (gmk f) = gmk (posMap e he f) :=
  FreeGroupoid.map_map_homMk _ _

@[simp] theorem galMap_id (C : R) : galMap e he (𝟙 (gpt C)) = 𝟙 _ :=
  (FreeGroupoid.map (isoFunctor e he)).map_id _

@[simp] theorem galMap_comp {C D E : R} (f : gpt C ⟶ gpt D) (g : gpt D ⟶ gpt E) :
    galMap e he (f ≫ g) = galMap e he f ≫ galMap e he g :=
  (FreeGroupoid.map (isoFunctor e he)).map_comp f g

theorem galMap_inv {C D : R} (g : gpt C ⟶ gpt D) : galMap e he (inv g) = inv (galMap e he g) :=
  (FreeGroupoid.map (isoFunctor e he)).map_inv g

/-- Two isometries induce the same map if they are inverse to each other on both sides. -/
theorem galMap_galMap_of_comp_eq_id (e' : R' → R) (he' : ∀ C D, d (e' C) (e' D) = d C D)
    (h : ∀ x, e' (e x) = x) {C D : R} (g : gpt C ⟶ gpt D) :
    galMap e' he' (galMap e he g) = eqToHom (by rw [h]) ≫ g ≫ eqToHom (by rw [h]) := by
  have hpos : ∀ {C D : R} (f : pt C ⟶ pt D), gmk (posMap e' he' (posMap e he f)) =
      eqToHom (by rw [h]) ≫ gmk f ≫ eqToHom (by rw [h]) := by
    intro C D f
    induction f using hom_induction with
    | id => simp [posMap_id]
    | step D E f hD ih =>
      have h1 : gmk (geod (e' (e D)) (e' (e E))) =
          eqToHom (by rw [h]) ≫ gmk (geod D E) ≫ eqToHom (by rw [h]) := by
        have : ∀ {X Y : R} (hX : X = D) (hY : Y = E), gmk (geod X Y) =
            eqToHom (by rw [hX]) ≫ gmk (geod D E) ≫ eqToHom (by rw [hY]) := by
          rintro _ _ rfl rfl
          simp
        exact this (h D) (h E)
      rw [posMap_comp, posMap_comp, gmk_comp, ih, posMap_geod, posMap_geod, h1]
      simp
  induction g using gal_induction with
  | h_mk C D f => rw [galMap_gmk, galMap_gmk, hpos]
  | h_inv C D g ih =>
    rw [galMap_inv, galMap_inv]
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [ih]
    simp
  | h_comp C D E g g' ih ih' => simp [ih, ih']

end

theorem galMap_bijective (e : R ≃ R') (he : ∀ C D, d (e C) (e D) = d C D) (C D : R) :
    Function.Bijective (galMap (C := C) (D := D) e he) := by
  have he' : ∀ C D, d (e.symm C) (e.symm D) = d C D := fun C D => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  have hinj : ∀ C D : R, Function.Injective (galMap (C := C) (D := D) e he) := by
    intro C D g g' h
    have h1 := congrArg (galMap e.symm he') h
    rw [galMap_galMap_of_comp_eq_id e he e.symm he' e.symm_apply_apply,
      galMap_galMap_of_comp_eq_id e he e.symm he' e.symm_apply_apply] at h1
    rwa [cancel_epi, cancel_mono] at h1
  have hinj' : ∀ C D : R', Function.Injective (galMap (C := C) (D := D) e.symm he') := by
    intro C D g g' h
    have h1 := congrArg (galMap e he) h
    rw [galMap_galMap_of_comp_eq_id e.symm he' e he e.apply_symm_apply,
      galMap_galMap_of_comp_eq_id e.symm he' e he e.apply_symm_apply] at h1
    rwa [cancel_epi, cancel_mono] at h1
  refine ⟨hinj C D, fun g => ⟨eqToHom (by simp) ≫ galMap e.symm he' g ≫ eqToHom (by simp), ?_⟩⟩
  refine hinj' _ _ ?_
  rw [galMap_galMap_of_comp_eq_id e he e.symm he' e.symm_apply_apply]
  simp

/-- The homomorphism of the vertex groups that is given by an isometry. -/
noncomputable def vertexGroupMap (e : R → R') (he : ∀ C D, d (e C) (e D) = d C D) (C : R) :
    (gpt C ⟶ gpt C) →* (gpt (e C) ⟶ gpt (e C)) where
  toFun := galMap (C := C) (D := C) e he
  map_one' := galMap_id e he C
  map_mul' f g := galMap_comp (C := C) (D := C) (E := C) e he f g

/-- **A bijective isometry induces isomorphisms of the vertex groups** of the groupoids of
galleries. -/
noncomputable def vertexGroupEquiv (e : R ≃ R') (he : ∀ C D, d (e C) (e D) = d C D) (C : R) :
    (gpt C ⟶ gpt C) ≃* (gpt (e C) ⟶ gpt (e C)) :=
  MulEquiv.ofBijective (vertexGroupMap e he C) (galMap_bijective e he C C)

end TopComb.Gallery
