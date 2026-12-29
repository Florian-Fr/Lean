module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TopComb.GraphAsymptotics.NaturalCone

/-!
# Split homology of cones of natural transformations

Let `φ : T ⟶ U` be a natural transformation between exact functors of abelian categories, and let
`K(C)` be the mapping cone of `T(C) ⟶ U(C)` for a chain complex `C`. If the functor `coker φ` is
exact, then the functors `ker φ` and `im φ` are exact, and the homology of `K(C)` is a direct sum
`H_{i+1}(K(C)) ≅ (coker φ)(H_{i+1}(C)) ⊕ (ker φ)(H_i(C))`:
the chain map `K(C) ⟶ (coker φ)(C)` gives a retraction in the long exact sequence.

## Main definitions

* `TopComb.GraphAsymptotics.kernelImageShort`, `TopComb.GraphAsymptotics.imageCokernelShort`: the
  sequences `0 ⟶ ker φ ⟶ T ⟶ im φ ⟶ 0` and `0 ⟶ im φ ⟶ U ⟶ coker φ ⟶ 0`.
* `TopComb.GraphAsymptotics.NatCommute φ R`: isomorphisms `T ∘ R ≅ R ∘ T` and `U ∘ R ≅ R ∘ U` that
  are compatible with `φ`.

## Main results

* `TopComb.GraphAsymptotics.kernel_isExact`, `TopComb.GraphAsymptotics.image_isExact`: the functors
  `ker φ` and `im φ` are exact.
* `TopComb.GraphAsymptotics.homologyNatConeSuccIso`,
  `TopComb.GraphAsymptotics.homologyNatConeZeroIso`: **the splitting of the homology of the cone**.
* `TopComb.GraphAsymptotics.NatCommute.natConeIso`: an additive functor that commutes with `φ`
  commutes with the cone.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace TopComb.GraphAsymptotics

universe v v' u u'

variable {𝒜 : Type u'} [Category.{v'} 𝒜] {ℬ : Type u} [Category.{v} ℬ] [Abelian ℬ]
  {T U : 𝒜 ⥤ ℬ} (φ : T ⟶ U)

/-! ### Kernel, image and cokernel -/

/-- The sequence `ker φ ⟶ T ⟶ im φ`. -/
abbrev kernelImageShort : ShortComplex (𝒜 ⥤ ℬ) :=
  ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) (by
    rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp])

/-- The sequence `im φ ⟶ U ⟶ coker φ`. -/
abbrev imageCokernelShort : ShortComplex (𝒜 ⥤ ℬ) :=
  ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (kernel.condition _)

theorem shortExact_kernelImageShort : (kernelImageShort φ).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (isKernelOfComp (Abelian.image.ι φ) φ (kernelIsKernel φ) (kernelImageShort φ).zero
      (Abelian.image.fac φ))

theorem shortExact_imageCokernelShort : (imageCokernelShort φ).ShortExact where
  exact := ShortComplex.exact_kernel _

/-- The value of a short exact sequence of functors. -/
theorem shortExact_app {S : ShortComplex (𝒜 ⥤ ℬ)} (hS : S.ShortExact) (M : 𝒜) :
    (S.map ((evaluation 𝒜 ℬ).obj M)).ShortExact := hS.map_of_exact _

@[reassoc]
theorem kernel_ι_app_comp (M : 𝒜) : (kernel.ι φ).app M ≫ φ.app M = 0 := by
  rw [← NatTrans.comp_app, kernel.condition, NatTrans.app_zero]

@[reassoc]
theorem comp_cokernel_π_app (M : 𝒜) : φ.app M ≫ (cokernel.π φ).app M = 0 := by
  rw [← NatTrans.comp_app, cokernel.condition, NatTrans.app_zero]

/-- The sequence `0 ⟶ ker φ ⟶ T ⟶ U` for one object. -/
theorem exact_kernel_app (M : 𝒜) :
    (ShortComplex.mk ((kernel.ι φ).app M) (φ.app M) (kernel_ι_app_comp φ M)).Exact :=
  ((ShortComplex.exact_kernel φ).map ((evaluation 𝒜 ℬ).obj M) :)

/-- The sequence `T ⟶ U ⟶ coker φ ⟶ 0` for one object. -/
theorem exact_cokernel_app (M : 𝒜) :
    (ShortComplex.mk (φ.app M) ((cokernel.π φ).app M) (comp_cokernel_π_app φ M)).Exact :=
  ((ShortComplex.exact_cokernel φ).map ((evaluation 𝒜 ℬ).obj M) :)

instance (M : 𝒜) : Mono ((kernel.ι φ).app M) :=
  inferInstanceAs (Mono (((evaluation 𝒜 ℬ).obj M).map (kernel.ι φ)))

instance (M : 𝒜) : Epi ((cokernel.π φ).app M) :=
  inferInstanceAs (Epi (((evaluation 𝒜 ℬ).obj M).map (cokernel.π φ)))

/-! ### Exactness -/

section Exact

variable [Abelian 𝒜]

/-- An additive functor of abelian categories is *exact* if it preserves finite limits and finite
colimits. -/
def IsExactFunctor (T : 𝒜 ⥤ ℬ) : Prop := PreservesFiniteLimits T ∧ PreservesFiniteColimits T

theorem isExactFunctor_iff [T.Additive] :
    IsExactFunctor T ↔ ∀ S : ShortComplex 𝒜, S.ShortExact → (S.map T).ShortExact :=
  ((Functor.exact_tfae T).out 1 4).symm

instance additive_kernel [T.Additive] : (kernel φ).Additive where
  map_add {M N f g} := by
    rw [← cancel_mono ((kernel.ι φ).app N), Preadditive.add_comp, (kernel.ι φ).naturality,
      (kernel.ι φ).naturality, (kernel.ι φ).naturality, T.map_add, Preadditive.comp_add]

instance additive_cokernel [U.Additive] : (cokernel φ).Additive where
  map_add {M N f g} := by
    rw [← cancel_epi ((cokernel.π φ).app M), Preadditive.comp_add, ← (cokernel.π φ).naturality,
      ← (cokernel.π φ).naturality, ← (cokernel.π φ).naturality, U.map_add, Preadditive.add_comp]

/-- The kernel of a natural transformation between exact functors is exact if it has the following
lifting property for monomorphisms. -/
private theorem isExactFunctor_kernel [T.Additive] [U.Additive] (hT : IsExactFunctor T)
    (hU : IsExactFunctor U) (h : ∀ {M N : 𝒜} (f : M ⟶ N) [Mono f] {A : ℬ} (x : A ⟶ U.obj M)
      (y : A ⟶ T.obj N), x ≫ U.map f = y ≫ φ.app N →
      ∃ (A' : ℬ) (p : A' ⟶ A) (_ : Epi p) (z : A' ⟶ T.obj M), p ≫ x = z ≫ φ.app M) :
    IsExactFunctor (kernel φ) := by
  rw [isExactFunctor_iff] at hT hU ⊢
  intro S hS
  have := hS.mono_f
  have hT := hT S hS
  have hU := hU S hS
  have := hT.mono_f
  have := hU.mono_f
  have := hT.epi_g
  have m1 : Mono (T.map S.f) := hT.mono_f
  have m2 : Mono (U.map S.f) := hU.mono_f
  have n1 := kernel_ι_app_comp φ
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A y hy
    replace hy : y ≫ (kernel φ).map S.g = 0 := hy
    obtain ⟨A', p, hp, x, hx⟩ := hT.exact.exact_up_to_refinements
      (y ≫ (kernel.ι φ).app S.X₂) (by
        change (y ≫ (kernel.ι φ).app S.X₂) ≫ T.map S.g = 0
        rw [Category.assoc, ← (kernel.ι φ).naturality, reassoc_of% hy, zero_comp])
    replace hx : p ≫ y ≫ (kernel.ι φ).app S.X₂ = x ≫ T.map S.f := hx
    have h1 : x ≫ φ.app S.X₁ = 0 := by
      rw [← cancel_mono (U.map S.f), Category.assoc, ← φ.naturality, ← reassoc_of% hx, n1,
        comp_zero, comp_zero, zero_comp]
    refine ⟨A', p, hp, (exact_kernel_app φ S.X₁).lift x h1, ?_⟩
    rw [← cancel_mono ((kernel.ι φ).app S.X₂), Category.assoc, hx, Category.assoc]
    change _ = _ ≫ (kernel φ).map S.f ≫ _
    rw [(kernel.ι φ).naturality, ← Category.assoc]
    exact congrArg (· ≫ T.map S.f) ((exact_kernel_app φ S.X₁).lift_f x h1).symm
  · have : Mono ((kernel φ).map S.f ≫ (kernel.ι φ).app S.X₂) := by
      rw [(kernel.ι φ).naturality]
      infer_instance
    exact mono_of_mono ((kernel φ).map S.f) ((kernel.ι φ).app S.X₂)
  · refine (epi_iff_surjective_up_to_refinements _).2 fun {A} z => ?_
    obtain ⟨A₁, p, hp, y, hy⟩ := (epi_iff_surjective_up_to_refinements (T.map S.g)).1 hT.epi_g
      (z ≫ (kernel.ι φ).app S.X₃)
    have h1 : (y ≫ φ.app S.X₂) ≫ U.map S.g = 0 := by
      rw [Category.assoc, ← φ.naturality, ← reassoc_of% hy, n1, comp_zero, comp_zero]
    let x := hU.exact.lift (y ≫ φ.app S.X₂) h1
    have hx : x ≫ U.map S.f = y ≫ φ.app S.X₂ := hU.exact.lift_f _ h1
    obtain ⟨A₂, p', hp', t, ht⟩ := h S.f x y hx
    have h2 : (p' ≫ y - t ≫ T.map S.f) ≫ φ.app S.X₂ = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, φ.naturality, ← reassoc_of% ht, hx,
        sub_self]
    refine ⟨A₂, p' ≫ p, epi_comp _ _, (exact_kernel_app φ S.X₂).lift _ h2, ?_⟩
    have h3 : (exact_kernel_app φ S.X₂).lift _ h2 ≫ (kernel.ι φ).app S.X₂ = _ :=
      (exact_kernel_app φ S.X₂).lift_f _ h2
    have h4 : T.map S.f ≫ T.map S.g = 0 := (S.map T).zero
    rw [← cancel_mono ((kernel.ι φ).app S.X₃), Category.assoc, Category.assoc, hy, Category.assoc]
    change _ = _ ≫ (kernel φ).map S.g ≫ _
    rw [(kernel.ι φ).naturality, reassoc_of% h3, Preadditive.sub_comp, Category.assoc,
      Category.assoc, h4, comp_zero, sub_zero]

/-- **Exactness of the kernel.** If `T`, `U` and `coker φ` are exact, then so is `ker φ`. -/
theorem kernel_isExact [T.Additive] [U.Additive] (hT : IsExactFunctor T) (hU : IsExactFunctor U)
    (hφ : IsExactFunctor (cokernel φ)) : IsExactFunctor (kernel φ) :=
  isExactFunctor_kernel φ hT hU fun {M N} f _ A x y hxy => by
    have := hφ.1
    refine (exact_cokernel_app φ M).exact_up_to_refinements x ?_
    change x ≫ (cokernel.π φ).app M = 0
    rw [← cancel_mono ((cokernel φ).map f), Category.assoc, ← (cokernel.π φ).naturality,
      reassoc_of% hxy, zero_comp, comp_cokernel_π_app, comp_zero]

/-- **Exactness of the image.** If `U` and `coker φ` are exact, then so is `im φ`. -/
theorem image_isExact [U.Additive] (hU : IsExactFunctor U) (hφ : IsExactFunctor (cokernel φ)) :
    IsExactFunctor (Abelian.image φ) :=
  isExactFunctor_kernel (cokernel.π φ) hU hφ fun {M _} _ _ _ x _ _ =>
    surjective_up_to_refinements_of_epi ((cokernel.π φ).app M) x

/-! ### The splitting -/

section Splitting

variable [T.Additive] [U.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits (cokernel φ)]
  [PreservesFiniteColimits (cokernel φ)] (C : ChainComplex 𝒜 ℕ)

/-- The chain map from the mapping cone of `T(C) ⟶ U(C)` to `(coker φ)(C)`. -/
def natConeToCokernel :
    (natCone φ).obj C ⟶ ((cokernel φ).mapHomologicalComplex (.down ℕ)).obj C :=
  homotopyCofiber.desc (natChainMap φ C) (natChainMap (cokernel.π φ) C) (Homotopy.ofEq (by
    ext i
    exact comp_cokernel_π_app φ (C.X i)))

/-- The retraction of the homology of the cone to `(coker φ)(H_i(C))`. -/
def natConeRetraction (i : ℕ) : ((natCone φ).obj C).homology i ⟶ (cokernel φ).obj (C.homology i) :=
  homologyMap (natConeToCokernel φ C) i ≫ (homologyObjIso (cokernel φ) C i).hom

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
theorem natConeι_retraction (i : ℕ) :
    natConeι φ C i ≫ natConeRetraction φ C i = (cokernel.π φ).app (C.homology i) := by
  have h : natConeInr φ C ≫ natConeToCokernel φ C = natChainMap (cokernel.π φ) C :=
    homotopyCofiber.inr_desc _ _ _
  rw [app_homology_eq, ← h, homologyMap_comp]
  simp [natConeι, natConeRetraction]

/-- The map `(coker φ)(H_i(C)) ⟶ H_i(K(C))`. -/
def natConeSection (i : ℕ) : (cokernel φ).obj (C.homology i) ⟶ ((natCone φ).obj C).homology i :=
  have : Epi (ShortComplex.mk _ _ (comp_cokernel_π_app φ (C.homology i))).g :=
    inferInstanceAs (Epi ((cokernel.π φ).app (C.homology i)))
  (exact_cokernel_app φ (C.homology i)).desc (natConeι φ C i) (comp_natConeι φ C i)

omit [PreservesFiniteLimits (cokernel φ)] [PreservesFiniteColimits (cokernel φ)] in
@[reassoc]
theorem π_natConeSection (i : ℕ) :
    (cokernel.π φ).app (C.homology i) ≫ natConeSection φ C i = natConeι φ C i :=
  have : Epi (ShortComplex.mk _ _ (comp_cokernel_π_app φ (C.homology i))).g :=
    inferInstanceAs (Epi ((cokernel.π φ).app (C.homology i)))
  (exact_cokernel_app φ (C.homology i)).g_desc _ _

theorem natConeSection_retraction (i : ℕ) :
    natConeSection φ C i ≫ natConeRetraction φ C i = 𝟙 _ := by
  rw [← cancel_epi ((cokernel.π φ).app (C.homology i)), π_natConeSection_assoc,
    natConeι_retraction, Category.comp_id]

/-- The map `H_{i+1}(K(C)) ⟶ (ker φ)(H_i(C))`. -/
def natConeToKernel (i : ℕ) :
    ((natCone φ).obj C).homology (i + 1) ⟶ (kernel φ).obj (C.homology i) :=
  have : Mono (ShortComplex.mk _ _ (kernel_ι_app_comp φ (C.homology i))).f :=
    inferInstanceAs (Mono ((kernel.ι φ).app (C.homology i)))
  (exact_kernel_app φ (C.homology i)).lift (natConeδ φ C i) (natConeδ_comp φ C i)

omit [PreservesFiniteLimits (cokernel φ)] [PreservesFiniteColimits (cokernel φ)] in
@[reassoc]
theorem natConeToKernel_ι (i : ℕ) :
    natConeToKernel φ C i ≫ (kernel.ι φ).app (C.homology i) = natConeδ φ C i :=
  have : Mono (ShortComplex.mk _ _ (kernel_ι_app_comp φ (C.homology i))).f :=
    inferInstanceAs (Mono ((kernel.ι φ).app (C.homology i)))
  (exact_kernel_app φ (C.homology i)).lift_f _ _

instance epi_natConeToKernel (i : ℕ) : Epi (natConeToKernel φ C i) :=
  (epi_iff_surjective_up_to_refinements _).2 fun {A} z => by
    obtain ⟨A', p, hp, x, hx⟩ := (natCone_exact₁ φ C i).exact_up_to_refinements
      (z ≫ (kernel.ι φ).app (C.homology i)) (by
        change (z ≫ _) ≫ φ.app _ = 0
        rw [Category.assoc, kernel_ι_app_comp, comp_zero])
    refine ⟨A', p, hp, x, ?_⟩
    rw [← cancel_mono ((kernel.ι φ).app (C.homology i)), Category.assoc, Category.assoc,
      natConeToKernel_ι]
    exact hx

/-- The sequence `(coker φ)(H_{i+1}(C)) ⟶ H_{i+1}(K(C)) ⟶ (ker φ)(H_i(C))`. -/
abbrev natConeSplitShort (i : ℕ) : ShortComplex ℬ :=
  ShortComplex.mk (natConeSection φ C (i + 1)) (natConeToKernel φ C i) (by
    rw [← cancel_epi ((cokernel.π φ).app (C.homology (i + 1))), π_natConeSection_assoc,
      ← cancel_mono ((kernel.ι φ).app (C.homology i)), Category.assoc, natConeToKernel_ι,
      natConeι_comp, comp_zero, zero_comp])

omit [PreservesFiniteLimits (cokernel φ)] [PreservesFiniteColimits (cokernel φ)] in
theorem exact_natConeSplitShort (i : ℕ) : (natConeSplitShort φ C i).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  obtain ⟨A', p, hp, y, hy⟩ := (natCone_exact₃ φ C i).exact_up_to_refinements x (by
    change x ≫ natConeδ φ C i = 0
    rw [← natConeToKernel_ι]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans zero_comp))
  refine ⟨A', p, hp, y ≫ (cokernel.π φ).app _, hy.trans ?_⟩
  exact ((Category.assoc _ _ _).trans (congrArg (y ≫ ·) (π_natConeSection φ C (i + 1)))).symm

/-- **The homology of the cone splits** in positive degrees:
`H_{i+1}(K(C)) ≅ (coker φ)(H_{i+1}(C)) ⊕ (ker φ)(H_i(C))`. -/
def homologyNatConeSuccIso (i : ℕ) : ((natCone φ).obj C).homology (i + 1) ≅
    (cokernel φ).obj (C.homology (i + 1)) ⊞ (kernel φ).obj (C.homology i) :=
  (ShortComplex.Splitting.ofExactOfRetraction (natConeSplitShort φ C i)
    (exact_natConeSplitShort φ C i) (natConeRetraction φ C (i + 1))
    (natConeSection_retraction φ C (i + 1)) (epi_natConeToKernel φ C i)).isoBinaryBiproduct

/-- **The homology of the cone** in degree zero: `H_0(K(C)) ≅ (coker φ)(H_0(C))`. -/
def homologyNatConeZeroIso :
    ((natCone φ).obj C).homology 0 ≅ (cokernel φ).obj (C.homology 0) where
  hom := natConeRetraction φ C 0
  inv := natConeSection φ C 0
  hom_inv_id := by
    have := epi_natConeι_zero φ C
    rw [← cancel_epi (natConeι φ C 0), ← Category.assoc, natConeι_retraction, π_natConeSection,
      Category.comp_id]
  inv_hom_id := natConeSection_retraction φ C 0

end Splitting

end Exact

/-! ### Functors that commute with a natural transformation -/

section Commute

variable {𝒜 : Type u} [Category.{v} 𝒜] {T U : 𝒜 ⥤ 𝒜} {φ : T ⟶ U} {R R' : 𝒜 ⥤ 𝒜}

variable (φ R) in
/-- The functor `R` *commutes with `φ`*: there are isomorphisms `T ∘ R ≅ R ∘ T` and `U ∘ R ≅ R ∘ U`
that are compatible with `φ`. -/
structure NatCommute where
  /-- The isomorphism for the source. -/
  source : R ⋙ T ≅ T ⋙ R
  /-- The isomorphism for the target. -/
  target : R ⋙ U ≅ U ⋙ R
  comm : Functor.whiskerLeft R φ ≫ target.hom = source.hom ≫ Functor.whiskerRight φ R

namespace NatCommute

@[reassoc]
theorem comm_app (h : NatCommute φ R) (M : 𝒜) :
    φ.app (R.obj M) ≫ h.target.hom.app M = h.source.hom.app M ≫ R.map (φ.app M) :=
  NatTrans.congr_app h.comm M

/-- A criterion for a natural transformation `ψ : A ⋙ K ⟶ K`, where `R` commutes with `A` and `K`.
-/
def ofComp {A K : 𝒜 ⥤ 𝒜} {ψ : A ⋙ K ⟶ K} (e : R ⋙ A ≅ A ⋙ R) (k : R ⋙ K ≅ K ⋙ R)
    (h : ∀ M, ψ.app (R.obj M) ≫ k.hom.app M =
      (K.map (e.hom.app M) ≫ k.hom.app (A.obj M)) ≫ R.map (ψ.app M)) : NatCommute ψ R where
  source := (Functor.isoWhiskerRight e K ≪≫ Functor.isoWhiskerLeft A k :)
  target := k
  comm := by
    ext M
    exact h M

/-- The composition of two functors that commute with `φ`. -/
def comp (h : NatCommute φ R) (h' : NatCommute φ R') : NatCommute φ (R ⋙ R') where
  source := (Functor.isoWhiskerLeft R h'.source ≪≫ Functor.isoWhiskerRight h.source R' :)
  target := (Functor.isoWhiskerLeft R h'.target ≪≫ Functor.isoWhiskerRight h.target R' :)
  comm := by
    ext M
    change φ.app (R'.obj (R.obj M)) ≫ h'.target.hom.app (R.obj M) ≫ R'.map (h.target.hom.app M) =
      (h'.source.hom.app (R.obj M) ≫ R'.map (h.source.hom.app M)) ≫ R'.map (R.map (φ.app M))
    rw [h'.comm_app_assoc, Category.assoc, ← R'.map_comp, ← R'.map_comp, h.comm_app]

/-- The transport along an isomorphism of functors. -/
def ofIso (h : NatCommute φ R) (e : R ≅ R') : NatCommute φ R' where
  source := Functor.isoWhiskerRight e.symm T ≪≫ h.source ≪≫ Functor.isoWhiskerLeft T e
  target := Functor.isoWhiskerRight e.symm U ≪≫ h.target ≪≫ Functor.isoWhiskerLeft U e
  comm := by
    ext M
    change φ.app (R'.obj M) ≫ U.map (e.inv.app M) ≫ h.target.hom.app M ≫ e.hom.app (U.obj M) =
      (T.map (e.inv.app M) ≫ h.source.hom.app M ≫ e.hom.app (T.obj M)) ≫ R'.map (φ.app M)
    rw [← φ.naturality_assoc, h.comm_app_assoc, Category.assoc, Category.assoc, e.hom.naturality]

/-- The transport along an isomorphism of natural transformations. -/
def ofIsoNat {T' U' : 𝒜 ⥤ 𝒜} {φ' : T' ⟶ U'} (h : NatCommute φ R) (e : T ≅ T') (e' : U ≅ U')
    (he : e.hom ≫ φ' = φ ≫ e'.hom) : NatCommute φ' R where
  source := Functor.isoWhiskerLeft R e.symm ≪≫ h.source ≪≫ Functor.isoWhiskerRight e R
  target := Functor.isoWhiskerLeft R e'.symm ≪≫ h.target ≪≫ Functor.isoWhiskerRight e' R
  comm := by
    ext M
    have h1 (M) : e.hom.app M ≫ φ'.app M = φ.app M ≫ e'.hom.app M := NatTrans.congr_app he M
    have h2 (M) : e.inv.app M ≫ φ.app M = φ'.app M ≫ e'.inv.app M := by
      rw [← cancel_epi (e.hom.app M), ← Category.assoc, Iso.hom_inv_id_app, reassoc_of% h1]
      simp
    change φ'.app (R.obj M) ≫ e'.inv.app (R.obj M) ≫ h.target.hom.app M ≫ R.map (e'.hom.app M) =
      (e.inv.app (R.obj M) ≫ h.source.hom.app M ≫ R.map (e.hom.app M)) ≫ R.map (φ'.app M)
    rw [← reassoc_of% h2, h.comm_app_assoc, Category.assoc, Category.assoc, ← R.map_comp,
      ← R.map_comp, h1]

section Abelian

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {T U : 𝒜 ⥤ 𝒜} {φ : T ⟶ U} {R : 𝒜 ⥤ 𝒜}
  (h : NatCommute φ R)

/-- An additive functor that commutes with `φ` commutes with the mapping cones for `φ`. -/
def natConeIso [T.Additive] [U.Additive] [R.Additive] (C : ChainComplex 𝒜 ℕ) :
    (natCone φ).obj ((R.mapHomologicalComplex _).obj C) ≅
      (R.mapHomologicalComplex _).obj ((natCone φ).obj C) :=
  homotopyCofiber.mapArrowIso (natChainMap φ ((R.mapHomologicalComplex _).obj C))
      ((R.mapHomologicalComplex _).map (natChainMap φ C)) chainRel
      (Arrow.isoMk ((NatIso.mapHomologicalComplex h.source _).app C)
        ((NatIso.mapHomologicalComplex h.target _).app C) (by
          ext i
          exact (h.comm_app (C.X i)).symm)) ≪≫
    (homotopyCofiber.mapHomologicalComplexObjIso (natChainMap φ C) R).symm

end Abelian

end NatCommute

end Commute

end TopComb.GraphAsymptotics
