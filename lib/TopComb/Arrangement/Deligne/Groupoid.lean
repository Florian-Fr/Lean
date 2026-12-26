module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import TopComb.Arrangement.Deligne.Garside

/-!
# The groupoid of galleries

Let `R` be a set with a metric with values in `ℕ` and with an antipodal map `opp`: every point lies
between `C` and `opp C`. For the regions of a central arrangement of hyperplanes `opp C = -C`. The
minimal galleries from `C` to `opp C` form a morphism `halfTurn C`, the *half turn*. The half turns
are a natural transformation from the identity to the functor given by `opp`; so they play the role
of the fundamental element of a Garside group.

The *groupoid of galleries* `Gal R`, the groupoid of P. Deligne, is the free groupoid on the
category of positive galleries: one adds the inverses of the galleries.

## Main results

* `Gallery.comp_halfTurn`: `f ≫ halfTurn D = halfTurn C ≫ anti f`, where `anti` is the antipodal
  functor;
* `Gallery.cancel_left`: **positive galleries can be cancelled on the left**;
* `Gallery.exists_common_right_multiple`, `Gallery.exists_common_left_multiple`: the Ore conditions;
* `Gallery.gmk_injective`: **the functor from the category of positive galleries to the groupoid
  of galleries is faithful**;
* `Gallery.exists_comp_eq_gmk`: every morphism of the groupoid is a fraction `t⁻¹ h` of positive
  galleries.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* L. Paris, *Universal cover of Salvetti's complex and topology of simplicial arrangements of
  hyperplanes*, Trans. Amer. Math. Soc. 340 (1993), 149–178.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.Gallery

variable {R : Type*} [GalleryMetric R] {A C D E X Y Z : R}

/-- An antipodal map: an isometry such that every point lies between `C` and `opp C`. -/
class HasAntipode (R : Type*) [GalleryMetric R] where
  /-- The opposite point. -/
  opp : R → R
  d_opp : ∀ C D : R, d (opp C) (opp D) = d C D
  btw_opp : ∀ C D : R, Btw C D (opp C)

export HasAntipode (opp d_opp btw_opp)

variable [HasAntipode R]

@[simp] theorem opp_opp (C : R) : opp (opp C) = C := by
  have h : d C (opp (opp C)) + d (opp (opp C)) (opp C) = d C (opp C) := btw_opp C _
  rw [d_opp (opp C) C, d_comm (opp C) C] at h
  exact (eq_of_d_eq_zero (by omega)).symm

theorem btw_opp_left (C D : R) : Btw (opp C) D C := (btw_opp C D).symm

theorem Btw.opp (h : Btw C E D) :
    Btw (HasAntipode.opp C) (HasAntipode.opp E) (HasAntipode.opp D) := by
  unfold Btw
  rwa [d_opp, d_opp, d_opp]

/-! ### The antipodal functor -/

/-- The antipodal functor on galleries. -/
noncomputable def pathAntipode (R : Type*) [GalleryMetric R] [HasAntipode R] :
    Paths (Graph R) ⥤ Positive R :=
  Paths.lift (V := Graph R)
    { obj := fun (C : Graph R) => pt (opp (R := R) C)
      map := fun {C D : Graph R} _ => geod (R := R) (opp (R := R) C) (opp (R := R) D) }

/-- The image of a gallery under the antipodal functor. -/
noncomputable def pathAnti {C D : R} (p : Quiver.Path (V := Graph R) C D) :
    pt (opp C) ⟶ pt (opp D) :=
  @CategoryTheory.Functor.map (Paths (Graph R)) _ (Positive R) _ (pathAntipode R) C D p

theorem weight_pathAnti {C D : R} (p : Quiver.Path (V := Graph R) C D) :
    weight (pathAnti p) = pathWeight p := by
  induction p with
  | nil => rfl
  | @cons D E p e ih =>
    have h1 : ∀ {D E : R} (p : Quiver.Path (V := Graph R) C D),
        weight (pathAnti p) = pathWeight p →
          weight (pathAnti p ≫ geod (opp D) (opp E)) = pathWeight p + d D E := by
      intro D E p h
      rw [weight_comp, h, weight_geod, d_opp]
    exact h1 p ih

/-- **The antipodal functor** on the category of positive galleries. -/
noncomputable def antipode (R : Type*) [GalleryMetric R] [HasAntipode R] :
    Positive R ⥤ Positive R :=
  CategoryTheory.Quotient.lift _ (pathAntipode R) fun C D p q h =>
    (eq_geod_iff (C := opp (R := R) C) (D := opp D).2
      ((weight_pathAnti (R := R) p).trans (h.1.trans (d_opp _ _).symm))).trans
    (eq_geod_iff (C := opp (R := R) C) (D := opp D).2
      ((weight_pathAnti (R := R) q).trans (h.2.trans (d_opp _ _).symm))).symm

/-- The antipodal functor on a morphism between points. -/
noncomputable def anti (f : pt C ⟶ pt D) : pt (opp C) ⟶ pt (opp D) := (antipode R).map f

@[simp] theorem anti_id (C : R) : anti (𝟙 (pt C)) = 𝟙 (pt (opp C)) := (antipode R).map_id _

@[simp] theorem anti_comp (f : pt C ⟶ pt D) (g : pt D ⟶ pt E) :
    anti (f ≫ g) = anti f ≫ anti g := (antipode R).map_comp f g

@[simp] theorem weight_anti (f : pt C ⟶ pt D) : weight (anti f) = weight f := by
  obtain ⟨p, rfl⟩ := cls_surjective f
  exact weight_pathAnti p

@[simp] theorem anti_geod (C D : R) : anti (geod C D) = geod (opp C) (opp D) :=
  eq_geod_iff.2 ((weight_anti _).trans ((weight_geod _ _).trans (d_opp _ _).symm))

/-- **The half turn** at `C`: the class of the minimal galleries from `C` to the opposite point. -/
noncomputable def halfTurn (C : R) : pt C ⟶ pt (opp C) := geod C (opp C)

/-- **The half turn is a natural transformation** from the identity to the antipodal functor. -/
theorem comp_halfTurn (f : pt C ⟶ pt D) :
    f ≫ halfTurn D = halfTurn C ≫ anti f := by
  induction f using hom_induction with
  | id => simp
  | step D E f hD ih =>
    have h1 : geod D E ≫ halfTurn E = halfTurn D ≫ geod (opp D) (opp E) := by
      rw [halfTurn, halfTurn, ← geod_comp_geod (btw_opp D E), Category.assoc,
        geod_comp_geod (btw_opp E (opp D))]
    rw [Category.assoc, h1, ← Category.assoc, ih, anti_comp, anti_geod,
      Category.assoc]

/-- The half turn that arrives at the points. -/
theorem geod_opp_comp (f : pt C ⟶ pt D) :
    geod (opp C) C ≫ f = anti f ≫ geod (opp D) D := by
  induction f using hom_induction with
  | id => simp
  | step D E f hD ih =>
    have h1 : geod (opp D) D ≫ geod D E = geod (opp D) (opp E) ≫ geod (opp E) E := by
      rw [← geod_comp_geod (btw_opp_left D (opp E)), Category.assoc,
        geod_comp_geod (btw_opp_left E D)]
    rw [← Category.assoc, ih, Category.assoc, h1, anti_comp, anti_geod,
      Category.assoc]

variable [HasLocalJoins R]

theorem cancel_geod_left {f f' : pt Y ⟶ pt Z} (h : geod X Y ≫ f = geod X Y ≫ f') : f = f' := by
  have h1 : geod (opp Y) Y ≫ f = geod (opp Y) Y ≫ f' := by
    rw [← geod_comp_geod (btw_opp_left Y X), Category.assoc, Category.assoc, h]
  rw [geod_opp_comp, geod_opp_comp] at h1
  have h2 := cancel_right h1
  have h3 := comp_halfTurn f
  rw [h2, ← comp_halfTurn] at h3
  exact cancel_right h3

/-- **Positive galleries can be cancelled on the left.** -/
theorem cancel_left {g : pt X ⟶ pt Y} {f f' : pt Y ⟶ pt Z} (h : g ≫ f = g ≫ f') : f = f' := by
  induction g using hom_induction with
  | id => simpa using h
  | step D E g hD ih =>
    rw [Category.assoc, Category.assoc] at h
    exact cancel_geod_left (ih h)

omit [HasLocalJoins R] in
/-- Two positive galleries that start at the same point have a common extension. -/
theorem exists_common_right_multiple (s : pt A ⟶ pt X) (f : pt A ⟶ pt Y) :
    ∃ (Z : R) (f' : pt X ⟶ pt Z) (s' : pt Y ⟶ pt Z), f ≫ s' = s ≫ f' := by
  induction s using hom_induction with
  | id => exact ⟨Y, f, 𝟙 _, by simp⟩
  | step D E s hD ih =>
    obtain ⟨Z, f', s', h⟩ := ih
    refine ⟨opp Z, geod E (opp D) ≫ anti f', s' ≫ halfTurn Z, ?_⟩
    rw [← Category.assoc, h, Category.assoc, Category.assoc, comp_halfTurn, halfTurn,
      geod_comp_geod_assoc (btw_opp D E)]

omit [HasLocalJoins R] in
/-- Two positive galleries that end at the same point have a common extension to the left. -/
theorem exists_common_left_multiple (s : pt X ⟶ pt A) (f : pt Y ⟶ pt A) :
    ∃ (Z : R) (f' : pt Z ⟶ pt X) (s' : pt Z ⟶ pt Y), s' ≫ f = f' ≫ s := by
  induction s using hom_induction generalizing Y with
  | id => exact ⟨Y, f, 𝟙 _, by simp⟩
  | step D E s hD ih =>
    obtain ⟨Z, f', s', h⟩ := ih (anti f ≫ geod (opp E) D)
    refine ⟨Z, f', s' ≫ geod (opp Y) Y, ?_⟩
    rw [Category.assoc, geod_opp_comp, ← Category.assoc f', ← h, Category.assoc, Category.assoc,
      geod_comp_geod (btw_opp_left E D)]

/-! ### The groupoid of galleries -/

omit [HasAntipode R] [HasLocalJoins R] in
variable (R) in
/-- **The groupoid of galleries**, the free groupoid on the category of positive galleries. -/
abbrev Gal : Type _ := FreeGroupoid (Positive R)

omit [HasAntipode R] [HasLocalJoins R] in
/-- The object of the groupoid of galleries given by a point. -/
abbrev gpt (C : R) : Gal R := FreeGroupoid.mk (pt C)

instance : (⊤ : MorphismProperty (Positive R)).HasLeftCalculusOfFractions where
  id_mem _ := trivial
  comp_mem _ _ _ _ := trivial
  exists_leftFraction X Y φ := by
    obtain ⟨Z, f', s', h⟩ := exists_common_right_multiple φ.s φ.f
    exact ⟨⟨f', s', trivial⟩, h⟩
  ext X' X Y f₁ f₂ s _ h := ⟨Y, 𝟙 _, trivial, by rw [cancel_left h]⟩

omit [HasAntipode R] [HasLocalJoins R] in
/-- The morphism of the groupoid of galleries given by a positive gallery. -/
def gmk (f : pt C ⟶ pt D) : gpt C ⟶ gpt D := FreeGroupoid.homMk f

omit [HasAntipode R] [HasLocalJoins R] in
@[simp] theorem gmk_id (C : R) : gmk (𝟙 (pt C)) = 𝟙 (gpt C) :=
  (FreeGroupoid.of (Positive R)).map_id _

omit [HasAntipode R] [HasLocalJoins R] in
@[simp] theorem gmk_comp (f : pt C ⟶ pt D) (g : pt D ⟶ pt E) : gmk (f ≫ g) = gmk f ≫ gmk g :=
  (FreeGroupoid.of (Positive R)).map_comp _ _

omit [HasAntipode R] [HasLocalJoins R] in
/-- Induction for the morphisms of the groupoid of galleries. -/
theorem gal_induction {P : ∀ C D : R, (gpt C ⟶ gpt D) → Prop}
    (h_mk : ∀ C D (f : pt C ⟶ pt D), P C D (gmk f))
    (h_inv : ∀ C D (g : gpt C ⟶ gpt D), P C D g → P D C (inv g))
    (h_comp : ∀ C D E (g : gpt C ⟶ gpt D) (g' : gpt D ⟶ gpt E), P C D g → P D E g' →
      P C E (g ≫ g')) (g : gpt C ⟶ gpt D) : P C D g :=
  FreeGroupoid.hom_rec (motive := fun x y g => P x.as.as.as y.as.as.as g)
    (fun x y f => h_mk x.as y.as f) (fun x y f h => h_inv x.as.as.as y.as.as.as f h)
    (fun x y z f f' h h' => h_comp x.as.as.as y.as.as.as z.as.as.as f f' h h') g

/-- **The category of positive galleries embeds in the groupoid of galleries.** -/
theorem gmk_injective {f g : pt C ⟶ pt D} (h : gmk f = gmk g) : f = g := by
  obtain ⟨Z, s, -, hs⟩ := (MorphismProperty.map_eq_iff_postcomp
    (FreeGroupoid.of (Positive R)) ⊤ f g).1 h
  exact cancel_right (R := R) (A := C) (X := D) (Y := Z.as) (f := s) hs

omit [HasLocalJoins R] in
/-- Every morphism of the groupoid of galleries is a fraction `t⁻¹ h` of positive galleries. -/
theorem exists_comp_eq_gmk (g : gpt C ⟶ gpt D) :
    ∃ (E : R) (t : pt E ⟶ pt C) (h : pt E ⟶ pt D), gmk t ≫ g = gmk h := by
  induction g using gal_induction with
  | h_mk C D f => exact ⟨C, 𝟙 _, f, by simp⟩
  | h_inv C D f ih =>
    obtain ⟨E, t, h, e⟩ := ih
    exact ⟨E, h, t, by rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  | h_comp C D F f g ih₁ ih₂ =>
    obtain ⟨E, t, h, e⟩ := ih₁
    obtain ⟨E', t', h', e'⟩ := ih₂
    obtain ⟨Z, a, b, hab⟩ := exists_common_left_multiple t' h
    refine ⟨Z, b ≫ t, a ≫ h', ?_⟩
    rw [gmk_comp, Category.assoc, reassoc_of% e, ← Category.assoc, ← gmk_comp, hab, gmk_comp,
      Category.assoc, e', gmk_comp]

omit [HasLocalJoins R] in
/-- Finitely many morphisms of the groupoid of galleries with the same source have a common
denominator. -/
theorem exists_common_denominator {ι : Type*} (s : Finset ι) (D : ι → R)
    (g : ∀ i, gpt C ⟶ gpt (D i)) :
    ∃ (E : R) (t : pt E ⟶ pt C), ∀ i ∈ s, ∃ h : pt E ⟶ pt (D i), gmk t ≫ g i = gmk h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C, 𝟙 _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨E, t, h⟩ := ih
    obtain ⟨E', t', h', e'⟩ := exists_comp_eq_gmk (g i)
    obtain ⟨Z, a, b, hab⟩ := exists_common_left_multiple t t'
    refine ⟨Z, b ≫ t', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨b ≫ h', by rw [gmk_comp, Category.assoc, e', gmk_comp]⟩
    · obtain ⟨k, hk⟩ := h j hj
      exact ⟨a ≫ k, by rw [hab, gmk_comp, Category.assoc, hk, gmk_comp]⟩

end TopComb.Gallery
