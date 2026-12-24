module

public import TopComb.EquivariantHomotopy.StableCohomotopy.FiberSum
public import TopComb.EquivariantHomotopy.StableCohomotopy.GradingChange
public import TopComb.EquivariantHomotopy.StableTheoryLie.Theories

/-!
# Changing the grading of a stable theory over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. Let `h` be a stable equivariant homology or
cohomology theory over `𝒜` which is graded over an abelian group `A`, and let `π : A → B` be a
homomorphism. The groups `(π_* h)_b(X) = ⨁_{π(a) = b} h_a(X)` form a stable theory graded over `B`,
with the homomorphisms `π ∘ ρ : R(G) → B` and `π ∘ ι : ℤ → B`
(`StableHomologyTheoryOver.pushGrading`, `StableCohomologyTheoryOver.pushGrading`); see T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 145.

If two representations `V` and `W` of the class `𝒜` have the same image in `A`, then there are
natural isomorphisms `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` (`StableHomologyTheoryOver.compareSpheres`,
`StableCohomologyTheoryOver.compareSpheres`). This is a necessary condition for a grading over `A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w t

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type t} [AddCommGroup A] {B : Type*}
  [AddCommGroup B]

/-- The degrees of the two sides of the relation for the suspension with a direct sum. -/
theorem classOf_prod_degree (ρ : 𝒜.RepGroup →+ A) {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    (a : A) : a + ρ (classOf hV) + ρ (classOf hU) = a + ρ (classOf (prod_mem hU hV)) := by
  rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm, add_assoc]

/-! ### Homology -/

/-- **The change of the grading of a homology theory** along `π : A → B`: the theory with the groups
`⨁_{π(a) = b} h_a(X)`, `b ∈ B`. -/
def StableHomologyTheoryOver.pushGrading (T : StableHomologyTheoryOver.{u, v, max w t} 𝒜 C A)
    (π : A →+ B) : StableHomologyTheoryOver.{u, v, max w t} 𝒜 C B where
  h := fiberFunctor T.h π
  ρ := π.comp T.ρ
  ι := π.comp T.ι
  σRep V hV b X hX := fiberShift (s := (· + T.ρ (classOf hV))) (fiber_shift_mem π _)
    fun a ↦ T.σRep V hV a X hX
  σRep_naturality V hV b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σRep_naturality V hV a f hX hY
  σ b X hX := fiberShift (s := (· + T.ι 1)) (fiber_shift_mem π _) fun a ↦ T.σ a X hX
  σ_naturality b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σ_naturality a f hX hY
  homotopy_invariance b X Y f g h := fiberFunctor_hom_ext fun a ha x ↦ by
    rw [fiberFunctor_map_fiberOf, fiberFunctor_map_fiberOf, T.homotopy_invariance a f g h]
  isIso_σ b X hX :=
    have := fun a ↦ T.isIso_σ a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  exact b X Y f hf := fiberFunctor_exact _ _ (fun a ↦ T.exact a f hf) b
  isIso_σRep V hV b X hX :=
    have := fun a ↦ T.isIso_σRep V hV a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  σRep_prod U V hU hV b X h1' h2' h3' := by
    rw [← Category.assoc, ← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (classOf_prod_degree (π.comp T.ρ) hU hV b)]
    refine fiberShift_congr _ _ (classOf_prod_degree T.ρ hU hV) _ _ fun a ↦ ?_
    rw [← T.σRep_prod U V hU hV a X h1' h2' h3', Category.assoc, Category.assoc]
  σRep_twist V hV b X h1' h2' h3' h4' := by
    rw [fiberShift_comp, ← Category.assoc, ← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (add_right_comm _ _ _)]
    refine (fiberShift_congr _ _ (fun a ↦ add_right_comm _ _ _) _ _ fun a ↦ ?_).symm
    rw [T.σRep_twist V hV a X h1' h2' h3' h4', Category.assoc, Category.assoc]
  σRep_congr {U V} e he hU hV b X h1' h2' := by
    rw [← Category.assoc, fiberShift_map,
      fiberShift_eqToHom _ _ (by rw [classOf_congr ⟨e, he⟩ hU hV])]
    refine fiberShift_congr _ _ (fun a ↦ by rw [classOf_congr ⟨e, he⟩ hU hV]) _ _ fun a ↦ ?_
    rw [← T.σRep_congr e he hU hV a X h1' h2', Category.assoc]

/-! ### Cohomology -/

/-- **The change of the grading of a cohomology theory** along `π : A → B`: the theory with the
groups `⨁_{π(a) = b} h^a(X)`, `b ∈ B`. -/
def StableCohomologyTheoryOver.pushGrading (T : StableCohomologyTheoryOver.{u, v, max w t} 𝒜 C A)
    (π : A →+ B) : StableCohomologyTheoryOver.{u, v, max w t} 𝒜 C B where
  h := fiberFunctor T.h π
  ρ := π.comp T.ρ
  ι := π.comp T.ι
  σRep V hV b X hX := fiberShift (s := (· + T.ρ (classOf hV))) (fiber_shift_mem π _)
    fun a ↦ T.σRep V hV a X hX
  σRep_naturality V hV b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σRep_naturality V hV a f hX hY
  σ b X hX := fiberShift (s := (· + T.ι 1)) (fiber_shift_mem π _) fun a ↦ T.σ a X hX
  σ_naturality b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σ_naturality a f hX hY
  homotopy_invariance b X Y f g h := fiberFunctor_hom_ext fun a ha x ↦ by
    rw [fiberFunctor_map_fiberOf, fiberFunctor_map_fiberOf, T.homotopy_invariance a f g h]
  isIso_σ b X hX :=
    have := fun a ↦ T.isIso_σ a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  exact b X Y f hf := fiberFunctor_exact _ _ (fun a ↦ T.exact a f hf) b
  isIso_σRep V hV b X hX :=
    have := fun a ↦ T.isIso_σRep V hV a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  σRep_prod U V hU hV b X h1' h2' h3' := by
    rw [← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (classOf_prod_degree (π.comp T.ρ) hU hV b)]
    refine fiberShift_congr _ _ (classOf_prod_degree T.ρ hU hV) _ _ fun a ↦ ?_
    rw [← T.σRep_prod U V hU hV a X h1' h2' h3', Category.assoc]
  σRep_twist V hV b X h1' h2' h3' h4' := by
    rw [fiberShift_comp, ← Category.assoc, ← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (add_right_comm _ _ _)]
    refine fiberShift_congr _ _ (fun a ↦ add_right_comm _ _ _) _ _ fun a ↦ ?_
    rw [← T.σRep_twist V hV a X h1' h2' h3' h4', Category.assoc, Category.assoc]
  σRep_congr {U V} e he hU hV b X h1' h2' := by
    rw [← Category.assoc, fiberShift_map,
      fiberShift_eqToHom _ _ (by rw [classOf_congr ⟨e, he⟩ hU hV])]
    refine fiberShift_congr _ _ (fun a ↦ by rw [classOf_congr ⟨e, he⟩ hU hV]) _ _ fun a ↦ ?_
    rw [← T.σRep_congr e he hU hV a X h1' h2', Category.assoc]

/-! ### A necessary condition -/

section Compare

variable {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)

/-- **Representations with the same image in the group of degrees**, homology: if `ρ(V) = ρ(W)`,
then `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` for all `a` and `X`, by the suspension isomorphisms. -/
def StableHomologyTheoryOver.compareSpheres (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
    (h : T.ρ (classOf hV) = T.ρ (classOf hW)) (a : A) (X : C.FullSubcategory) (h1) (h2) :
    (T.h (a + T.ρ (classOf hV))).obj ⟨(suspension V).obj X.obj, h1⟩ ≅
      (T.h (a + T.ρ (classOf hV))).obj ⟨(suspension W).obj X.obj, h2⟩ :=
  haveI := T.isIso_σRep V hV a X h1
  haveI := T.isIso_σRep W hW a X h2
  (asIso (T.σRep V hV a X h1)).symm ≪≫ asIso (T.σRep W hW a X h2) ≪≫
    (eqToIso (congrArg T.h (by rw [h]))).app _

/-- The isomorphisms `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` are natural in `X`. -/
theorem StableHomologyTheoryOver.compareSpheres_naturality
    (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
    (h : T.ρ (classOf hV) = T.ρ (classOf hW)) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (h1)
    (h2) (h1') (h2') :
    (T.h _).map (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, h1⟩ : C.FullSubcategory) ⟶ ⟨_, h1'⟩) ≫ (T.compareSpheres hV hW h a Y h1' h2').hom =
      (T.compareSpheres hV hW h a X h1 h2).hom ≫ (T.h _).map
        (ObjectProperty.homMk ((suspension W).map f.hom) :
          (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h2'⟩) := by
  have := T.isIso_σRep V hV a X h1
  have := T.isIso_σRep V hV a Y h1'
  simp only [compareSpheres, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Iso.app_hom,
    eqToIso.hom, Category.assoc]
  rw [← cancel_epi (T.σRep V hV a X h1), IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← T.σRep_naturality V hV a f h1 h1', Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    T.σRep_naturality W hW a f h2 h2', Category.assoc, NatTrans.naturality]

/-- **Representations with the same image in the group of degrees**, cohomology: if `ρ(V) = ρ(W)`,
then `h^a(S^V ∧ X) ≅ h^a(S^W ∧ X)` for all `a` and `X`, by the suspension isomorphisms. -/
def StableCohomologyTheoryOver.compareSpheres (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)
    (h : T.ρ (classOf hV) = T.ρ (classOf hW)) (a : A) (X : C.FullSubcategory) (h1) (h2) :
    (T.h (a + T.ρ (classOf hV))).obj (.op ⟨(suspension V).obj X.obj, h1⟩) ≅
      (T.h (a + T.ρ (classOf hV))).obj (.op ⟨(suspension W).obj X.obj, h2⟩) :=
  haveI := T.isIso_σRep V hV a X h1
  haveI := T.isIso_σRep W hW a X h2
  (asIso (T.σRep V hV a X h1)).symm ≪≫ asIso (T.σRep W hW a X h2) ≪≫
    (eqToIso (congrArg T.h (by rw [h]))).app _

/-- The isomorphisms `h^a(S^V ∧ X) ≅ h^a(S^W ∧ X)` are natural in `X`. -/
theorem StableCohomologyTheoryOver.compareSpheres_naturality
    (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)
    (h : T.ρ (classOf hV) = T.ρ (classOf hW)) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (h1)
    (h2) (h1') (h2') :
    (T.h _).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, h1⟩ : C.FullSubcategory) ⟶ ⟨_, h1'⟩)) ≫ (T.compareSpheres hV hW h a X h1 h2).hom =
      (T.compareSpheres hV hW h a Y h1' h2').hom ≫ (T.h _).map (Quiver.Hom.op
        (ObjectProperty.homMk ((suspension W).map f.hom) :
          (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h2'⟩)) := by
  have := T.isIso_σRep V hV a X h1
  have := T.isIso_σRep V hV a Y h1'
  simp only [compareSpheres, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Iso.app_hom,
    eqToIso.hom, Category.assoc]
  rw [← cancel_epi (T.σRep V hV a Y h1'), IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← T.σRep_naturality V hV a f h1 h1', Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    T.σRep_naturality W hW a f h2 h2', Category.assoc, NatTrans.naturality]

end Compare

end TopComb
