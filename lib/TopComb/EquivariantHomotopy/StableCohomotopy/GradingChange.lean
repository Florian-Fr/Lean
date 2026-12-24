module

public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopyTheory
public import TopComb.EquivariantHomotopy.StableCohomotopy.FiberSum
public import TopComb.EquivariantHomotopy.StableCohomotopy.Realification

/-!
# Changing the grading of a stable equivariant theory

Let `h` be a stable equivariant homology or cohomology theory graded over an abelian group `A`, and
let `π : A → B` be a homomorphism. The groups `(π_* h)_b(X) = ⨁_{π(a) = b} h_a(X)` form a stable
theory graded over `B`, with the homomorphisms `π ∘ ρ : R(G) → B` and `π ∘ ι : ℤ → B`
(`StableHomologyTheory.pushGrading`, `StableCohomologyTheory.pushGrading`).

This gives theories for the two gradings which T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 145, names after (6.8): `A = RO(G)`, with the map `R(G) → RO(G)` which forgets the complex
structure, and `A = ℤ`, with the augmentation `V ↦ dim_ℝ V`. They are obtained from stable
equivariant homotopy and cohomotopy, which are graded over `R(G) × ℤ`, by the homomorphisms
`gradingToReal` and `gradingToInt`.

A theory for such a grading is a restrictive notion: if two complex representations `V` and `W` have
the same image in `A`, then there are natural isomorphisms `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)`
(`StableHomologyTheory.compareSpheres`, `StableCohomologyTheory.compareSpheres`). For `A = ℤ` this
holds for all representations of the same dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w t

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type t} [AddCommGroup A] {B : Type*} [AddCommGroup B]

section Degrees

variable (π : A →+ B)

omit [Group G] [Finite G] in
theorem fiber_shift_exists (c : A) {b : B} (a : A) (h : π a = b + π c) :
    ∃ a', π a' = b ∧ a' + c = a :=
  ⟨a - c, by rw [map_sub, h, add_sub_cancel_right], sub_add_cancel a c⟩

omit [Group G] [Finite G] in
theorem fiber_shift_mem (c : A) {b : B} (a : A) (h : π a = b) : π (a + c) = b + π c := by
  rw [map_add, h]

theorem repClass_prod_degree {A : Type*} [AddCommGroup A] (ρ : repRing ℂ G →+ A)
    (U V : ComplexRep G) (a : A) : a + ρ V.repClass + ρ U.repClass = a + ρ (U.prod V).repClass := by
  rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc]

end Degrees

/-! ### Homology -/

/-- **The change of the grading of a homology theory** along `π : A → B`: the theory with the groups
`⨁_{π(a) = b} h_a(X)`, `b ∈ B`. -/
def StableHomologyTheory.pushGrading (T : StableHomologyTheory.{u, v, max w t} C A) (π : A →+ B) :
    StableHomologyTheory.{u, v, max w t} C B where
  h := fiberFunctor T.h π
  ρ := π.comp T.ρ
  ι := π.comp T.ι
  σRep V b X hX := fiberShift (s := (· + T.ρ V.repClass)) (fiber_shift_mem π _)
    fun a ↦ T.σRep V a X hX
  σRep_naturality V b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σRep_naturality V a f hX hY
  σ b X hX := fiberShift (s := (· + T.ι 1)) (fiber_shift_mem π _) fun a ↦ T.σ a X hX
  σ_naturality b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σ_naturality a f hX hY
  homotopy_invariance b X Y f g h := fiberFunctor_hom_ext fun a ha x ↦ by
    rw [fiberFunctor_map_fiberOf, fiberFunctor_map_fiberOf, T.homotopy_invariance a f g h]
  isIso_σ b X hX :=
    have := fun a ↦ T.isIso_σ a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  exact b X Y f hf := fiberFunctor_exact _ _ (fun a ↦ T.exact a f hf) b
  isIso_σRep V b X hX :=
    have := fun a ↦ T.isIso_σRep V a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  σRep_prod U V b X hV hU hUV := by
    rw [← Category.assoc, ← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (repClass_prod_degree (π.comp T.ρ) U V b)]
    refine fiberShift_congr _ _ (repClass_prod_degree T.ρ U V) _ _ fun a ↦ ?_
    rw [← T.σRep_prod U V a X hV hU hUV, Category.assoc, Category.assoc]
  σRep_twist V b X h1 hV1 hV h1V := by
    rw [fiberShift_comp, ← Category.assoc, ← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (add_right_comm _ _ _)]
    refine (fiberShift_congr _ _ (fun a ↦ add_right_comm _ _ _) _ _ fun a ↦ ?_).symm
    rw [T.σRep_twist V a X h1 hV1 hV h1V, Category.assoc, Category.assoc]
  σRep_congr {U V} e he b X hU hV := by
    rw [← Category.assoc, fiberShift_map,
      fiberShift_eqToHom _ _ (by rw [ComplexRep.repClass_congr e he])]
    refine fiberShift_congr _ _ (fun a ↦ by rw [ComplexRep.repClass_congr e he]) _ _ fun a ↦ ?_
    rw [← T.σRep_congr e he a X hU hV, Category.assoc]

/-! ### Cohomology -/

/-- **The change of the grading of a cohomology theory** along `π : A → B`: the theory with the
groups `⨁_{π(a) = b} h^a(X)`, `b ∈ B`. -/
def StableCohomologyTheory.pushGrading (T : StableCohomologyTheory.{u, v, max w t} C A)
    (π : A →+ B) : StableCohomologyTheory.{u, v, max w t} C B where
  h := fiberFunctor T.h π
  ρ := π.comp T.ρ
  ι := π.comp T.ι
  σRep V b X hX := fiberShift (s := (· + T.ρ V.repClass)) (fiber_shift_mem π _)
    fun a ↦ T.σRep V a X hX
  σRep_naturality V b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σRep_naturality V a f hX hY
  σ b X hX := fiberShift (s := (· + T.ι 1)) (fiber_shift_mem π _) fun a ↦ T.σ a X hX
  σ_naturality b X Y f hX hY :=
    fiberShift_naturality _ _ _ _ _ fun a ↦ T.σ_naturality a f hX hY
  homotopy_invariance b X Y f g h := fiberFunctor_hom_ext fun a ha x ↦ by
    rw [fiberFunctor_map_fiberOf, fiberFunctor_map_fiberOf, T.homotopy_invariance a f g h]
  isIso_σ b X hX :=
    have := fun a ↦ T.isIso_σ a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  exact b X Y f hf := fiberFunctor_exact _ _ (fun a ↦ T.exact a f hf) b
  isIso_σRep V b X hX :=
    have := fun a ↦ T.isIso_σRep V a X hX
    isIso_fiberShift _ _ (add_left_injective _) (fiber_shift_exists π _)
  σRep_prod U V b X hV hU hUV := by
    rw [← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (repClass_prod_degree (π.comp T.ρ) U V b)]
    refine fiberShift_congr _ _ (repClass_prod_degree T.ρ U V) _ _ fun a ↦ ?_
    rw [← T.σRep_prod U V a X hV hU hUV, Category.assoc]
  σRep_twist V b X h1 hV1 hV h1V := by
    rw [fiberShift_comp, ← Category.assoc, ← Category.assoc, fiberShift_comp, fiberShift_map,
      fiberShift_eqToHom _ _ (add_right_comm _ _ _)]
    refine fiberShift_congr _ _ (fun a ↦ add_right_comm _ _ _) _ _ fun a ↦ ?_
    rw [← T.σRep_twist V a X h1 hV1 hV h1V, Category.assoc, Category.assoc]
  σRep_congr {U V} e he b X hU hV := by
    rw [← Category.assoc, fiberShift_map,
      fiberShift_eqToHom _ _ (by rw [ComplexRep.repClass_congr e he])]
    refine fiberShift_congr _ _ (fun a ↦ by rw [ComplexRep.repClass_congr e he]) _ _ fun a ↦ ?_
    rw [← T.σRep_congr e he a X hU hV, Category.assoc]

/-! ### The gradings over `RO(G)` and over `ℤ` -/

variable (G) in
/-- **The homomorphism `R(G) × ℤ → RO(G)`**: it forgets the complex structure and maps `1 ∈ ℤ` to
the trivial one-dimensional representation. -/
def gradingToReal : repRing ℂ G × ℤ →+ repRing ℝ G :=
  (realification G).coprod (zmultiplesHom _ (realClass (TrivialRep G 1)))

variable (G) in
/-- **The homomorphism `R(G) × ℤ → ℤ`**, `(V, n) ↦ dim_ℝ V + n`. -/
def gradingToInt : repRing ℂ G × ℤ →+ ℤ :=
  ((realDimension G).comp (realification G)).coprod (.id ℤ)

theorem gradingToReal_repClass (V : ComplexRep G) :
    gradingToReal G (V.repClass, 0) = realClass (G := G) V := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, add_zero, realification_repClass]

theorem gradingToReal_int (n : ℤ) :
    gradingToReal G (0, n) = n • realClass (TrivialRep G 1) := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, zero_add]
  rfl

theorem gradingToInt_repClass (V : ComplexRep G) :
    gradingToInt G (V.repClass, 0) = 2 * Module.finrank ℂ V := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, add_zero]
  exact realification_dimension V

theorem gradingToInt_int (n : ℤ) : gradingToInt G (0, n) = n := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, zero_add]
  rfl

omit [Group G] [Finite G] in
theorem finrank_trivialRep (n : ℕ) : Module.finrank ℝ (TrivialRep G n) = n :=
  Module.finrank_fin_fun ℝ

/-- The grading over `ℤ` is obtained from the grading over `RO(G)` by the dimension. -/
theorem realDimension_gradingToReal (a : repRing ℂ G × ℤ) :
    realDimension G (gradingToReal G a) = gradingToInt G a := by
  obtain ⟨x, n⟩ := a
  refine (congrArg _ (AddMonoidHom.coprod_apply _ _ _)).trans
    (Eq.trans ?_ (AddMonoidHom.coprod_apply _ _ _).symm)
  rw [map_add]
  refine congrArg (_ + ·) ?_
  change realDimension G (n • realClass (TrivialRep G 1)) = n
  rw [map_zsmul, realDimension_realClass, finrank_trivialRep, Nat.cast_one, smul_eq_mul, mul_one]

/-! ### A necessary condition -/

section Compare

variable (V W : ComplexRep G)

/-- **Representations with the same image in the group of degrees**, homology: if `ρ(V) = ρ(W)`,
then `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` for all `a` and `X`, by the suspension isomorphisms. -/
def StableHomologyTheory.compareSpheres (T : StableHomologyTheory.{u, v, w} C A)
    (h : T.ρ V.repClass = T.ρ W.repClass) (a : A) (X : C.FullSubcategory) (hV) (hW) :
    (T.h (a + T.ρ V.repClass)).obj ⟨(suspension V).obj X.obj, hV⟩ ≅
      (T.h (a + T.ρ V.repClass)).obj ⟨(suspension W).obj X.obj, hW⟩ :=
  haveI := T.isIso_σRep V a X hV
  haveI := T.isIso_σRep W a X hW
  (asIso (T.σRep V a X hV)).symm ≪≫ asIso (T.σRep W a X hW) ≪≫
    (eqToIso (congrArg T.h (by rw [h]))).app _

/-- The isomorphisms `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` are natural in `X`. -/
theorem StableHomologyTheory.compareSpheres_naturality (T : StableHomologyTheory.{u, v, w} C A)
    (h : T.ρ V.repClass = T.ρ W.repClass) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hV) (hW)
    (hV') (hW') :
    (T.h _).map (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hV⟩ : C.FullSubcategory) ⟶ ⟨_, hV'⟩) ≫ (T.compareSpheres V W h a Y hV' hW').hom =
      (T.compareSpheres V W h a X hV hW).hom ≫ (T.h _).map
        (ObjectProperty.homMk ((suspension W).map f.hom) :
          (⟨_, hW⟩ : C.FullSubcategory) ⟶ ⟨_, hW'⟩) := by
  have := T.isIso_σRep V a X hV
  have := T.isIso_σRep V a Y hV'
  simp only [compareSpheres, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Iso.app_hom,
    eqToIso.hom, Category.assoc]
  rw [← cancel_epi (T.σRep V a X hV), IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← T.σRep_naturality V a f hV hV', Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    T.σRep_naturality W a f hW hW', Category.assoc, NatTrans.naturality]

/-- **Representations with the same image in the group of degrees**, cohomology: if `ρ(V) = ρ(W)`,
then `h^a(S^V ∧ X) ≅ h^a(S^W ∧ X)` for all `a` and `X`, by the suspension isomorphisms. -/
def StableCohomologyTheory.compareSpheres (T : StableCohomologyTheory.{u, v, w} C A)
    (h : T.ρ V.repClass = T.ρ W.repClass) (a : A) (X : C.FullSubcategory) (hV) (hW) :
    (T.h (a + T.ρ V.repClass)).obj (.op ⟨(suspension V).obj X.obj, hV⟩) ≅
      (T.h (a + T.ρ V.repClass)).obj (.op ⟨(suspension W).obj X.obj, hW⟩) :=
  haveI := T.isIso_σRep V a X hV
  haveI := T.isIso_σRep W a X hW
  (asIso (T.σRep V a X hV)).symm ≪≫ asIso (T.σRep W a X hW) ≪≫
    (eqToIso (congrArg T.h (by rw [h]))).app _

/-- The isomorphisms `h^a(S^V ∧ X) ≅ h^a(S^W ∧ X)` are natural in `X`. -/
theorem StableCohomologyTheory.compareSpheres_naturality
    (T : StableCohomologyTheory.{u, v, w} C A)
    (h : T.ρ V.repClass = T.ρ W.repClass) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hV) (hW)
    (hV') (hW') :
    (T.h _).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hV⟩ : C.FullSubcategory) ⟶ ⟨_, hV'⟩)) ≫ (T.compareSpheres V W h a X hV hW).hom =
      (T.compareSpheres V W h a Y hV' hW').hom ≫ (T.h _).map (Quiver.Hom.op
        (ObjectProperty.homMk ((suspension W).map f.hom) :
          (⟨_, hW⟩ : C.FullSubcategory) ⟶ ⟨_, hW'⟩)) := by
  have := T.isIso_σRep V a X hV
  have := T.isIso_σRep V a Y hV'
  simp only [compareSpheres, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Iso.app_hom,
    eqToIso.hom, Category.assoc]
  rw [← cancel_epi (T.σRep V a Y hV'), IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← T.σRep_naturality V a f hV hV', Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    T.σRep_naturality W a f hW hW', Category.assoc, NatTrans.naturality]

end Compare

end TopComb
