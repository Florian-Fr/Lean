module

public import TopComb.Mackey.BredonHomology.FunctorTensor
public import TopComb.Mackey.BredonHomology.OrbitDecomposition
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Reduction from finite `G`-sets to orbits

Let `M` be a Mackey functor on finite `G`-sets (T. tom Dieck, *Transformation Groups*, de Gruyter
1987, II (9.2), (9.3)) and `A` a contravariant functor from finite `G`-sets to abelian groups.
The group `A ⊗ M_*` over the category of finite `G`-sets, and the group `Hom(A, M^*)` of natural
transformations, only depend on the restrictions to the full subcategory `OrbitSets G` of
transitive `G`-sets:

* `MackeyFunctor.tensorOrbitEquiv`: `A|_Or ⊗_Or M_*|_Or ≅ A ⊗ M_*`;
* `MackeyFunctor.homOrbitEquiv`: `Hom(A, M^*) ≅ Hom_Or(A|_Or, M^*|_Or)`.

Both follow from the decomposition `x = Σ_o (i_o)_* (i_o)^* x` over the orbits. The orbit category
is the category of the book's Chapter I, Section 10, for finite `G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u v a

variable {G : Type u} [Group G]

variable (G) in
/-- The transitive (nonempty) finite `G`-sets. -/
def isOrbitSet : ObjectProperty (Action FintypeCat.{u} G) :=
  fun S => ∃ s : S.V, ∀ t : S.V, ∃ g : G, g • s = t

variable (G) in
/-- **The category of finite orbits**: the full subcategory of transitive finite `G`-sets. -/
abbrev OrbitSets : Type (u + 1) :=
  (isOrbitSet G).FullSubcategory

variable (G) in
/-- The inclusion of the transitive `G`-sets into the finite `G`-sets. -/
abbrev orbitInclusion : OrbitSets G ⥤ Action FintypeCat.{u} G :=
  (isOrbitSet G).ι

namespace FinGSet

variable {S T : Action FintypeCat.{u} G}

/-- An orbit of a finite `G`-set as an object of the category of transitive `G`-sets. -/
def orbitSet (o : orbitRel.Quotient G S.V) : OrbitSets G :=
  ⟨subObj (orbitSub o), by
    induction o using Quotient.inductionOn with
    | h s =>
      refine ⟨⟨s, rfl⟩, fun t => ?_⟩
      obtain ⟨g, hg⟩ := Quotient.exact (mem_orbitSub.1 t.2)
      exact ⟨g, Subtype.ext hg⟩⟩

/-- The inclusion of an orbit. -/
abbrev orbitIncl (o : orbitRel.Quotient G S.V) : (orbitSet o).obj ⟶ S :=
  subIncl (orbitSub o)

instance (o : orbitRel.Quotient G S.V) : Mono (orbitIncl o) :=
  inferInstanceAs (Mono (subIncl (orbitSub o)))

/-- The restriction of a `G`-map to an orbit, as a map into the image orbit. -/
def orbitMapRestrict (f : S ⟶ T) (o : orbitRel.Quotient G S.V) :
    orbitSet o ⟶ orbitSet (OrbitFunction.map (BurnsideCat.toHom f) o) :=
  ObjectProperty.homMk (subLift (orbitIncl o ≫ f) _ fun s => by
    exact congrArg (OrbitFunction.map (BurnsideCat.toHom f)) (mem_orbitSub.1 s.2))

@[reassoc (attr := simp)]
theorem orbitMapRestrict_incl (f : S ⟶ T) (o : orbitRel.Quotient G S.V) :
    (orbitMapRestrict f o).hom ≫ orbitIncl (OrbitFunction.map (BurnsideCat.toHom f) o) =
      orbitIncl o ≫ f :=
  subLift_incl _ _ _

/-- For a transitive `G`-set the inclusion of an orbit is an isomorphism. -/
theorem isIso_orbitIncl (S : OrbitSets G) (o : orbitRel.Quotient G S.obj.V) :
    IsIso (orbitIncl o) := by
  have ho : ∀ t : S.obj.V, t ∈ orbitSub o := by
    obtain ⟨s, hs⟩ := S.property
    induction o using Quotient.inductionOn with
    | h x =>
      intro t
      obtain ⟨g, rfl⟩ := hs t
      obtain ⟨h, rfl⟩ := hs x
      rw [mem_orbitSub]
      refine Quotient.sound ⟨g * h⁻¹, ?_⟩
      change (g * h⁻¹) • h • s = g • s
      rw [smul_smul, inv_mul_cancel_right]
  exact ⟨subLift (𝟙 _) _ ho, MackeyFunctor.hom_ext_toHom fun s => rfl, subLift_incl _ _ _⟩

theorem subsingleton_orbits (S : OrbitSets G) : Subsingleton (orbitRel.Quotient G S.obj.V) := by
  obtain ⟨s, hs⟩ := S.property
  refine ⟨fun o o' => ?_⟩
  induction o using Quotient.inductionOn with
  | h x =>
  induction o' using Quotient.inductionOn with
  | h y =>
    obtain ⟨g, rfl⟩ := hs x
    obtain ⟨h, rfl⟩ := hs y
    refine Quotient.sound ⟨g * h⁻¹, ?_⟩
    change (g * h⁻¹) • h • s = g • s
    rw [smul_smul, inv_mul_cancel_right]

end FinGSet

namespace MackeyFunctor

open FinGSet

variable (M : MackeyFunctor.{u, v, u} G)

/-- The covariant part `M_*` as a functor into `ℤ`-modules. -/
def covariantModule : Action FintypeCat.{u} G ⥤ ModuleCat.{v} ℤ where
  obj S := ModuleCat.of ℤ (M.obj S)
  map f := ModuleCat.ofHom (M.push f).toIntLinearMap
  map_id S := by
    ext x
    exact M.push_id_apply S x
  map_comp f g := by
    ext x
    exact M.push_comp_apply f g x

/-- The contravariant part `M^*` as a functor into `ℤ`-modules. -/
def contravariantModule : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ where
  obj S := ModuleCat.of ℤ (M.obj S.unop)
  map f := ModuleCat.ofHom (M.pull f.unop).toIntLinearMap
  map_id S := by
    ext x
    exact M.pull_id_apply S.unop x
  map_comp f g := by
    ext x
    exact M.pull_comp_apply g.unop f.unop x

@[simp]
theorem covariantModule_map_apply {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : M.obj S) :
    M.covariantModule.map f x = M.push f x :=
  rfl

@[simp]
theorem contravariantModule_map_apply {S T : (Action FintypeCat.{u} G)ᵒᵖ} (f : S ⟶ T)
    (x : M.obj S.unop) : M.contravariantModule.map f x = M.pull f.unop x :=
  rfl

section Orbits

variable {S T : Action FintypeCat.{u} G}

/-- `(i_p)^* f_* (i_o)_* = (f|_o)_*` if `f o = p`. -/
theorem pull_push_orbitIncl (f : S ⟶ T) (o : orbitRel.Quotient G S.V)
    (x : M.obj (orbitSet o).obj) :
    M.pull (orbitIncl (OrbitFunction.map (BurnsideCat.toHom f) o))
        (M.push f (M.push (orbitIncl o) x)) = M.push (orbitMapRestrict f o).hom x := by
  rw [← M.push_comp_apply, ← orbitMapRestrict_incl, M.push_comp_apply, M.pull_push_of_mono]

/-- `(i_p)^* f_* (i_o)_* = 0` if `f o ≠ p`. -/
theorem pull_push_orbitIncl_of_ne (f : S ⟶ T) (o : orbitRel.Quotient G S.V)
    (p : orbitRel.Quotient G T.V) (h : OrbitFunction.map (BurnsideCat.toHom f) o ≠ p)
    (x : M.obj (orbitSet o).obj) :
    M.pull (orbitIncl p) (M.push f (M.push (orbitIncl o) x)) = 0 := by
  rw [← M.push_comp_apply]
  refine M.pull_push_of_disjoint _ _ (fun a b hab => h ?_) x
  have ha := mem_orbitSub.1 a.2
  have hb := mem_orbitSub.1 b.2
  rw [← ha, ← hb]
  exact congrArg (Quotient.mk _) hab.symm

theorem pull_push_orbitIncl_self (o : orbitRel.Quotient G S.V) (x : M.obj (orbitSet o).obj) :
    M.pull (orbitIncl o) (M.push (orbitIncl o) x) = x :=
  M.pull_push_of_mono _ x

theorem pull_push_orbitIncl_ne (o p : orbitRel.Quotient G S.V) (h : o ≠ p)
    (x : M.obj (orbitSet o).obj) :
    M.pull (orbitIncl p) (M.push (orbitIncl o) x) = 0 :=
  M.pull_push_of_disjoint _ _ (fun a b hab => h (by
    rw [← mem_orbitSub.1 a.2, ← mem_orbitSub.1 b.2]
    exact congrArg (Quotient.mk _) hab.symm)) x

/-- Two elements of `M(S)` with the same restrictions to the orbits of `S` are equal. -/
theorem ext_orbits {x y : M.obj S}
    (h : ∀ o : orbitRel.Quotient G S.V, M.pull (orbitIncl o) x = M.pull (orbitIncl o) y) :
    x = y := by
  have : Fintype (orbitRel.Quotient G S.V) := Fintype.ofFinite _
  rw [M.eq_sum_orbits x, M.eq_sum_orbits y]
  exact Finset.sum_congr rfl fun o _ => congrArg _ (h o)

end Orbits

/-! ### The tensor product -/

variable (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{a} ℤ)

/-- The class of `x ⊗ m` in `A ⊗ M_*`, for `x ∈ A(S)`, `m ∈ M(S)`. -/
def tensorMk (S : Action FintypeCat.{u} G) :
    A.obj (op S) →+ M.obj S →+ FunctorTensor A M.covariantModule :=
  FunctorTensor.mk A M.covariantModule S

/-- The relation `x f ⊗ m = x ⊗ f_* m` in `A ⊗ M_*`. -/
theorem tensorMk_map {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : A.obj (op T))
    (m : M.obj S) : M.tensorMk A S (A.map f.op x) m = M.tensorMk A T x (M.push f m) :=
  FunctorTensor.mk_balanced A M.covariantModule f x m

/-- The tensor product `A|_Or ⊗ M_*|_Or` over the category of transitive `G`-sets. -/
abbrev OrbitTensor : Type (max (u + 1) v a) :=
  FunctorTensor ((orbitInclusion G).op ⋙ A) (orbitInclusion G ⋙ M.covariantModule)

/-- The class of `x ⊗ m` in the tensor product over the transitive `G`-sets. -/
def orbitTensorMk (S : OrbitSets G) :
    A.obj (op S.obj) →+ M.obj S.obj →+ M.OrbitTensor A :=
  FunctorTensor.mk ((orbitInclusion G).op ⋙ A) (orbitInclusion G ⋙ M.covariantModule) S

theorem orbitTensorMk_map {S T : OrbitSets G} (f : S ⟶ T) (x : A.obj (op T.obj))
    (m : M.obj S.obj) :
    M.orbitTensorMk A S (A.map f.hom.op x) m = M.orbitTensorMk A T x (M.push f.hom m) :=
  FunctorTensor.mk_balanced ((orbitInclusion G).op ⋙ A) (orbitInclusion G ⋙ M.covariantModule)
    f x m

variable {M A} in
theorem tensor_ext {P : Type*} [AddCommGroup P] {φ ψ : FunctorTensor A M.covariantModule →+ P}
    (h : ∀ S x m, φ (M.tensorMk A S x m) = ψ (M.tensorMk A S x m)) : φ = ψ :=
  FunctorTensor.hom_ext h

variable {M A} in
theorem orbitTensor_ext {P : Type*} [AddCommGroup P] {φ ψ : M.OrbitTensor A →+ P}
    (h : ∀ S x m, φ (M.orbitTensorMk A S x m) = ψ (M.orbitTensorMk A S x m)) : φ = ψ :=
  FunctorTensor.hom_ext h

/-- The homomorphism out of `A ⊗ M_*` of a balanced family of biadditive maps. -/
def tensorLift {P : Type*} [AddCommGroup P]
    (β : ∀ S : Action FintypeCat.{u} G, A.obj (op S) →+ M.obj S →+ P)
    (hβ : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : A.obj (op T)) (m : M.obj S),
      β S (A.map f.op x) m = β T x (M.push f m)) : FunctorTensor A M.covariantModule →+ P :=
  FunctorTensor.lift (B := M.covariantModule) β hβ

@[simp]
theorem tensorLift_mk {P : Type*} [AddCommGroup P]
    (β : ∀ S : Action FintypeCat.{u} G, A.obj (op S) →+ M.obj S →+ P)
    (hβ : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : A.obj (op T)) (m : M.obj S),
      β S (A.map f.op x) m = β T x (M.push f m)) (S : Action FintypeCat.{u} G)
    (x : A.obj (op S)) (m : M.obj S) : M.tensorLift A β hβ (M.tensorMk A S x m) = β S x m :=
  FunctorTensor.lift_mk (B := M.covariantModule) β hβ S x m

/-- The summand `i_o^* x ⊗ i_o^* m` of the decomposition of `x ⊗ m` over the orbits. -/
def orbitTensorTerm (S : Action FintypeCat.{u} G) (o : orbitRel.Quotient G S.V) :
    A.obj (op S) →+ M.obj S →+ M.OrbitTensor A :=
  ((M.orbitTensorMk A (orbitSet o)).compr₂ (AddMonoidHom.id _)).compl₂ (M.pull (orbitIncl o))
    |>.comp (A.map (orbitIncl o).op).hom.toAddMonoidHom

theorem orbitTensorTerm_apply (S : Action FintypeCat.{u} G) (o : orbitRel.Quotient G S.V)
    (x : A.obj (op S)) (m : M.obj S) : M.orbitTensorTerm A S o x m =
      M.orbitTensorMk A (orbitSet o) (A.map (orbitIncl o).op x) (M.pull (orbitIncl o) m) :=
  rfl

/-- The decomposition of `x ⊗ m` over the orbits, `Σ_o i_o^* x ⊗ i_o^* m`. -/
def orbitTensorSum (S : Action FintypeCat.{u} G) :
    A.obj (op S) →+ M.obj S →+ M.OrbitTensor A :=
  haveI : Fintype (orbitRel.Quotient G S.V) := Fintype.ofFinite _
  ∑ o : orbitRel.Quotient G S.V, M.orbitTensorTerm A S o

theorem orbitTensorSum_apply (S : Action FintypeCat.{u} G) [Fintype (orbitRel.Quotient G S.V)]
    (x : A.obj (op S)) (m : M.obj S) :
    M.orbitTensorSum A S x m = ∑ o : orbitRel.Quotient G S.V,
      M.orbitTensorMk A (orbitSet o) (A.map (orbitIncl o).op x) (M.pull (orbitIncl o) m) := by
  rw [orbitTensorSum, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr (by congr!) fun o _ => rfl

theorem orbitTensorSum_balanced {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (x : A.obj (op T)) (m : M.obj S) :
    M.orbitTensorSum A S (A.map f.op x) m = M.orbitTensorSum A T x (M.push f m) := by
  classical
  have : Fintype (orbitRel.Quotient G S.V) := Fintype.ofFinite _
  have : Fintype (orbitRel.Quotient G T.V) := Fintype.ofFinite _
  rw [orbitTensorSum_apply, orbitTensorSum_apply]
  have hterm : ∀ p : orbitRel.Quotient G T.V, M.pull (orbitIncl p) (M.push f m) =
      ∑ o : orbitRel.Quotient G S.V,
        M.pull (orbitIncl p) (M.push f (M.push (orbitIncl o) (M.pull (orbitIncl o) m))) := by
    intro p
    conv_lhs => rw [M.eq_sum_orbits m]
    rw [map_sum, map_sum]
    rfl
  simp only [hterm, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_eq_single (OrbitFunction.map (BurnsideCat.toHom f) o)]
  · rw [M.pull_push_orbitIncl, ← M.orbitTensorMk_map, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp,
      orbitMapRestrict_incl]
  · intro p _ hp
    rw [M.pull_push_orbitIncl_of_ne f o p hp.symm, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The canonical map `A|_Or ⊗ M_*|_Or → A ⊗ M_*`. -/
def orbitTensorMap : M.OrbitTensor A →+ FunctorTensor A M.covariantModule :=
  FunctorTensor.restrict A M.covariantModule (orbitInclusion G)

@[simp]
theorem orbitTensorMap_mk (S : OrbitSets G) (x : A.obj (op S.obj)) (m : M.obj S.obj) :
    M.orbitTensorMap A (M.orbitTensorMk A S x m) = M.tensorMk A S.obj x m :=
  FunctorTensor.restrict_mk (A := A) (B := M.covariantModule) (orbitInclusion G) S x m

theorem tensorMk_eq_sum (S : Action FintypeCat.{u} G) (x : A.obj (op S)) (m : M.obj S) :
    M.orbitTensorMap A (M.orbitTensorSum A S x m) = M.tensorMk A S x m := by
  have : Fintype (orbitRel.Quotient G S.V) := Fintype.ofFinite _
  rw [orbitTensorSum_apply, map_sum]
  conv_rhs => rw [M.eq_sum_orbits m, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [orbitTensorMap_mk, M.tensorMk_map]
  rfl

theorem orbitTensorMk_eq_sum (S : OrbitSets G) (x : A.obj (op S.obj)) (m : M.obj S.obj) :
    M.orbitTensorSum A S.obj x m = M.orbitTensorMk A S x m := by
  have : Fintype (orbitRel.Quotient G S.obj.V) := Fintype.ofFinite _
  obtain ⟨s, -⟩ := S.property
  let o₀ : orbitRel.Quotient G S.obj.V := Quotient.mk _ s
  have := subsingleton_orbits S
  have := isIso_orbitIncl S o₀
  rw [orbitTensorSum_apply, Fintype.sum_subsingleton _ o₀]
  refine (M.orbitTensorMk_map A (ObjectProperty.homMk (orbitIncl o₀) : orbitSet o₀ ⟶ S) x
    (M.pull (orbitIncl o₀) m)).trans ?_
  exact congrArg _ (M.push_pull_of_isIso (orbitIncl o₀) m)

/-- **`A ⊗ M_*` is computed over the orbits**: the canonical map from the tensor product over the
category of transitive `G`-sets to the tensor product over all finite `G`-sets is an
isomorphism, for a Mackey functor `M` and every contravariant functor `A`. -/
def tensorOrbitEquiv : M.OrbitTensor A ≃+ FunctorTensor A M.covariantModule :=
  AddMonoidHom.toAddEquiv (M.orbitTensorMap A)
    (M.tensorLift A (M.orbitTensorSum A) (M.orbitTensorSum_balanced A))
    (orbitTensor_ext fun S x m => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, orbitTensorMap_mk, tensorLift_mk,
        orbitTensorMk_eq_sum])
    (tensor_ext fun S x m => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, tensorLift_mk, tensorMk_eq_sum])

@[simp]
theorem tensorOrbitEquiv_mk (S : OrbitSets G) (x : A.obj (op S.obj)) (m : M.obj S.obj) :
    M.tensorOrbitEquiv A (M.orbitTensorMk A S x m) = M.tensorMk A S.obj x m :=
  M.orbitTensorMap_mk A S x m

/-- The reduction to the orbits is natural in `A`. -/
theorem tensorOrbitEquiv_naturality {A A' : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{a} ℤ}
    (φ : A ⟶ A') (z : M.OrbitTensor A) :
    M.tensorOrbitEquiv A' (FunctorTensor.mapLeft (Functor.whiskerLeft (orbitInclusion G).op φ) z) =
      FunctorTensor.mapLeft φ (M.tensorOrbitEquiv A z) := by
  have : (M.orbitTensorMap A').comp
      (FunctorTensor.mapLeft (Functor.whiskerLeft (orbitInclusion G).op φ)) =
      (FunctorTensor.mapLeft φ).comp (M.orbitTensorMap A) :=
    orbitTensor_ext fun S x m => by
      have h1 : FunctorTensor.mapLeft (Functor.whiskerLeft (orbitInclusion G).op φ)
          (M.orbitTensorMk A S x m) = M.orbitTensorMk A' S (φ.app (op S.obj) x) m :=
        FunctorTensor.mapLeft_mk (A := (orbitInclusion G).op ⋙ A)
          (A' := (orbitInclusion G).op ⋙ A') (B := orbitInclusion G ⋙ M.covariantModule)
          (Functor.whiskerLeft (orbitInclusion G).op φ) S x m
      have h2 : FunctorTensor.mapLeft φ (M.tensorMk A S.obj x m) =
          M.tensorMk A' S.obj (φ.app (op S.obj) x) m :=
        FunctorTensor.mapLeft_mk (B := M.covariantModule) φ S.obj x m
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1, orbitTensorMap_mk,
        orbitTensorMap_mk, h2]
  exact DFunLike.congr_fun this z

/-! ### Natural transformations -/

/-- Restriction of natural transformations `A → M^*` to the orbits. -/
def homOrbitRestrict (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ) :
    (A ⟶ M.contravariantModule) →ₗ[ℤ]
      ((orbitInclusion G).op ⋙ A ⟶ (orbitInclusion G).op ⋙ M.contravariantModule) where
  toFun φ := Functor.whiskerLeft _ φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The extension of a natural transformation over the orbits, `x ↦ Σ_o (i_o)_* ψ(i_o^* x)`. -/
def homOrbitExtend (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ)
    (ψ : (orbitInclusion G).op ⋙ A ⟶ (orbitInclusion G).op ⋙ M.contravariantModule) (S) :
    A.obj S →ₗ[ℤ] M.obj S.unop :=
  haveI : Fintype (orbitRel.Quotient G S.unop.V) := Fintype.ofFinite _
  ∑ o : orbitRel.Quotient G S.unop.V, (M.push (orbitIncl o)).toIntLinearMap ∘ₗ
    (ψ.app (op (orbitSet o))).hom ∘ₗ (A.map (orbitIncl o).op).hom

theorem homOrbitExtend_apply (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ)
    (ψ : (orbitInclusion G).op ⋙ A ⟶ (orbitInclusion G).op ⋙ M.contravariantModule)
    (S : Action FintypeCat.{u} G) [Fintype (orbitRel.Quotient G S.V)] (x : A.obj (op S)) :
    M.homOrbitExtend A ψ (op S) x = ∑ o : orbitRel.Quotient G S.V,
      M.push (orbitIncl o) (ψ.app (op (orbitSet o)) (A.map (orbitIncl o).op x)) := by
  rw [homOrbitExtend, LinearMap.sum_apply]
  exact Finset.sum_congr (by congr!) fun o _ => rfl

theorem pull_homOrbitExtend (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ)
    (ψ : (orbitInclusion G).op ⋙ A ⟶ (orbitInclusion G).op ⋙ M.contravariantModule)
    (S : Action FintypeCat.{u} G) (o : orbitRel.Quotient G S.V) (x : A.obj (op S)) :
    M.pull (orbitIncl o) (M.homOrbitExtend A ψ (op S) x) =
      ψ.app (op (orbitSet o)) (A.map (orbitIncl o).op x) := by
  classical
  have : Fintype (orbitRel.Quotient G S.V) := Fintype.ofFinite _
  rw [homOrbitExtend_apply, map_sum, Finset.sum_eq_single o]
  · exact M.pull_push_orbitIncl_self o _
  · intro p _ hp
    exact M.pull_push_orbitIncl_ne p o hp _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`Hom(A, M^*)` is computed over the orbits**: restriction to the category of transitive
`G`-sets is an isomorphism on natural transformations `A → M^*`, for a Mackey functor `M` and
every contravariant functor `A`. -/
def homOrbitEquiv (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ) :
    (A ⟶ M.contravariantModule) ≃ₗ[ℤ]
      ((orbitInclusion G).op ⋙ A ⟶ (orbitInclusion G).op ⋙ M.contravariantModule) :=
  LinearEquiv.ofBijective (M.homOrbitRestrict A) ⟨fun φ φ' h => by
      refine NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      refine M.ext_orbits (S := S.unop) fun o => ?_
      have h1 := ConcreteCategory.congr_hom (φ.naturality (orbitIncl o).op) x
      have h2 := ConcreteCategory.congr_hom (φ'.naturality (orbitIncl o).op) x
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op (orbitSet o)))
        (A.map (orbitIncl o).op x)
      exact h1.symm.trans (h3.trans h2),
    fun ψ => by
      have hnat : ∀ {S T : (Action FintypeCat.{u} G)ᵒᵖ} (f : S ⟶ T) (x : A.obj S),
          M.homOrbitExtend A ψ T (A.map f x) = M.pull f.unop (M.homOrbitExtend A ψ S x) := by
        intro S T f x
        refine M.ext_orbits (S := T.unop) fun o => ?_
        rw [← M.pull_comp_apply, ← orbitMapRestrict_incl, M.pull_comp_apply]
        erw [M.pull_homOrbitExtend A ψ T.unop, M.pull_homOrbitExtend A ψ S.unop]
        have hn := ConcreteCategory.congr_hom (ψ.naturality (orbitMapRestrict f.unop o).op)
          (A.map (orbitIncl (OrbitFunction.map (BurnsideCat.toHom f.unop) o)).op x)
        refine Eq.trans ?_ hn
        change _ = (ψ.app (op (orbitSet o))) (A.map (orbitMapRestrict f.unop o).hom.op (A.map _ x))
        congr 1
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← A.map_comp,
          ← A.map_comp]
        exact congrArg (fun g => A.map g x) (congrArg Quiver.Hom.op
          (orbitMapRestrict_incl f.unop o).symm)
      refine ⟨⟨fun S => ModuleCat.ofHom (M.homOrbitExtend A ψ S), fun S T f =>
        ModuleCat.hom_ext (LinearMap.ext fun x => hnat f x)⟩, ?_⟩
      refine NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      induction S with
      | op S =>
        refine M.ext_orbits (S := S.obj) fun o => ?_
        exact (M.pull_homOrbitExtend A ψ S.obj o x).trans
          (ConcreteCategory.congr_hom (ψ.naturality
            (ObjectProperty.homMk (orbitIncl o) : orbitSet o ⟶ S).op) x)⟩

theorem homOrbitEquiv_apply (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{v} ℤ)
    (φ : A ⟶ M.contravariantModule) :
    M.homOrbitEquiv A φ = Functor.whiskerLeft (orbitInclusion G).op φ :=
  rfl

end MackeyFunctor

end TopComb
