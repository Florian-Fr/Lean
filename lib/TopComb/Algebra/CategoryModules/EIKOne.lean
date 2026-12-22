module

public import TopComb.Algebra.CategoryModules.EIKQuotient

/-!
# The automorphism presentation of K₁

A homomorphism out of the group (11.26) is specified by a conjugacy-invariant assignment to
automorphisms of finitely generated free modules, additive for composition and short exact
sequences. We also give the relation with the trivial automorphisms in (11.27).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

/-- Regard an arbitrary automorphism of a finitely generated free module as a K₁ generator. -/
def EIKGenerator.ofAut {M : Γᵒᵖ ⥤ ModuleCat.{u} R} (h : IsFreeCategoryModule M)
    (hf : IsFinitelyGeneratedCategoryModule M) (a : M ≅ M) : EIKGenerator .one R Γ :=
  ⟨M, hf, h.projective, fun _ => h, a, fun hn => (hn True.intro).elim⟩

/-- Invariants of automorphisms of finitely generated free modules as in **(11.26)**. -/
@[ext]
structure KOneInvariant (R : Type u) [CommRing R] (Γ : Type u) [SmallCategory Γ]
    (G : Type*) [AddCommGroup G] where
  value : EIKGenerator .one R Γ → G
  conjugate (A B : EIKGenerator .one R Γ) (e : A.obj ≅ B.obj)
    (he : A.aut.hom ≫ e.hom = e.hom ≫ B.aut.hom) : value A = value B
  compose (A : EIKGenerator .one R Γ) (a : A.obj ≅ A.obj) :
    value (A.withAut trivial (A.aut ≪≫ a)) = value A + value (A.withAut trivial a)
  exact (A B C : EIKGenerator .one R Γ) (i : A.obj ⟶ B.obj) (p : B.obj ⟶ C.obj)
    (hip : i ≫ p = 0) (h : (ShortComplex.mk i p hip).ShortExact)
    (hi : A.aut.hom ≫ i = i ≫ B.aut.hom) (hp : B.aut.hom ≫ p = p ≫ C.aut.hom) :
    value B = value A + value C

namespace KOneInvariant

variable {G : Type*} [AddCommGroup G] (f : KOneInvariant R Γ G)

theorem value_identity {A : EIKGenerator .one R Γ} (h : A.aut.hom = 𝟙 _) : f.value A = 0 := by
  have hc := f.compose A A.aut
  have eq := f.conjugate (A.withAut trivial (A.aut ≪≫ A.aut)) (A.withAut trivial A.aut)
    (Iso.refl _) (by
      change (A.aut.hom ≫ A.aut.hom) ≫ 𝟙 _ = 𝟙 _ ≫ A.aut.hom
      simp [h])
  rw [eq] at hc
  exact add_right_cancel (hc.symm.trans (zero_add _).symm)

/-- The homomorphism specified by an automorphism invariant. -/
def lift : categoryKOne R Γ →+ G := by
  refine EIKGroup.lift f.value ?_
  intro r hr
  cases hr with
  | iso A B e he =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero, f.conjugate A B e he]
  | zero A hz =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact f.value_identity (hz.eq_of_src _ _)
  | split A B C i p hip hs hi hp =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact f.exact A B C i p hip hs.shortExact hi hp
  | compose A _ a =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact f.compose A a
  | reduced _ h _ => contradiction
  | signed _ h _ => simp [EIKKind.isWhitehead] at h
  | identity _ h _ => simp [EIKKind.killsIdentity] at h

@[simp]
theorem lift_cls (A : EIKGenerator .one R Γ) : f.lift (EIKGroup.cls A) = f.value A :=
  EIKGroup.lift_cls _ _ _

/-- **(11.26)** The universal property of K₁. -/
def liftEquiv : KOneInvariant R Γ G ≃ (categoryKOne R Γ →+ G) where
  toFun := lift
  invFun g :=
    { value := fun A => g (EIKGroup.cls A)
      conjugate := fun _ _ e he => congrArg g (EIKGroup.cls_iso e he)
      compose := fun A a => (congrArg g (EIKGroup.cls_compose A trivial a)).trans (map_add _ _ _)
      exact := fun _ _ _ _ _ _ hs hi hp =>
        (congrArg g (EIKGroup.cls_shortExact hs hi hp)).trans (map_add _ _ _) }
  left_inv _ := KOneInvariant.ext (funext fun _ => lift_cls _ _)
  right_inv _ := EIKGroup.hom_ext fun _ => lift_cls _ _

end KOneInvariant

/-- A representable is itself free on one generator and finitely generated. -/
theorem freeYoneda_free_finitelyGenerated (R : Type u) [CommRing R] (x : Γ) :
    IsFreeCategoryModule (freeYoneda R x) ∧ IsFinitelyGeneratedCategoryModule (freeYoneda R x) := by
  let F := fun _ : PUnit.{u + 1} => freeYoneda R x
  let e : freeYoneda R x ≅ ∐ F :=
    ⟨Sigma.ι F PUnit.unit, Sigma.desc (fun _ => 𝟙 _), Sigma.ι_comp_desc _ _, by
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]⟩
  have hF : ∀ i, IsFreeSummandIn Set.univ (F i) := fun _ =>
    Or.inr ⟨x, Set.mem_univ _, ⟨Iso.refl _⟩⟩
  exact ⟨⟨_, F, hF, ⟨e⟩⟩, ⟨_, F, inferInstance, hF, e.inv, epi_of_epi_fac e.hom_inv_id⟩⟩

/-- The K₁ generator associated with an object automorphism. -/
def representableKOneGen (R : Type u) [CommRing R] {x : Γ} (a : x ≅ x) :
    EIKGenerator .one R Γ :=
  EIKGenerator.ofAut (freeYoneda_free_finitelyGenerated R x).1
    (freeYoneda_free_finitelyGenerated R x).2 ((freeYonedaFunctor R Γ).mapIso a)

/-- **(11.27)** The image of every representable automorphism in the Whitehead group vanishes. -/
theorem representableKOne_whitehead_zero (R : Type u) [CommRing R] {x : Γ} (a : x ≅ x) :
    EIKGroup.compare R Γ EIKGroup.whiteheadComparison (EIKGroup.cls (representableKOneGen R a)) = 0 := by
  rw [EIKGroup.compare_cls]
  apply EIKGroup.relation
  apply EIKRelation.signed _ (Or.inl rfl)
  exact ⟨x, a, Iso.refl _, Or.inl ((Category.comp_id _).trans (Category.id_comp _).symm)⟩

end TopComb
