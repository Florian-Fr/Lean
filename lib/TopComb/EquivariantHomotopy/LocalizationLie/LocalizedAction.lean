module

public import TopComb.EquivariantHomotopy.LocalizationLie.CohomologyTriangle
public import TopComb.EquivariantHomotopy.StableCohomotopy.LocalizedAction
public import TopComb.EquivariantHomotopy.StableTheoryLie.SuspensionLinearity

/-!
# Stable equivariant cohomotopy on localized cohomology groups, over a class of representations

Let `h` be a stable equivariant cohomology theory over a class `𝒜` of complex representations of a
group `G`, for instance the class of the continuous representations of a compact Lie group, and let
`S` be a class of complex representations which contains `0` and is closed under direct sums and
isomorphisms.

* `StableCohomologyTheoryOver.sphereOp`: for `V, W ∈ 𝒜` a pointed `G`-map `f : S^V → S^W` acts on
  `⨁ h^a(X)` by an operator of degree `W - V`, which is characterized by
  `σ^V(f · x) = (f ∧ id)^* σ^W(x)`. The operators depend only on the homotopy class of `f`, they
  are natural in `X`, compatible with compositions, and they commute with the multiplications with
  Euler classes. The inclusion `S⁰ → S^V` acts as the multiplication with the Euler class of `V`
  (`sphereOp_eq_euler`).
* `StableCohomologyTheoryOver.localizedSphereOp`: the operators on the localization `S⁻¹h^*(X)`.
  For `V ∈ S` the operator of `S⁰ → S^V` is an isomorphism (`bijective_localizedSphereOp`).
* `StableCohomologyTheoryOver.localizedStemModule`: the groups `(S⁻¹h^*(X))_a` are modules over the
  ring `ω₀ᴳ`, such that `s · (x / e(V)) = (s · x) / e(V)`. The canonical maps
  `h^a(X) → (S⁻¹h^*(X))_a` and the induced maps are linear.

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 194.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set unitInterval OnePoint DirectSum

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

open StableCohomologyTheory (sphereMapHom)

namespace StableCohomologyTheoryOver

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*}
  [AddCommGroup A] [DecidableEq A] (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)
  (hC : IsSuspensionStable C) {U V W : ComplexRep G}

/-- The suspension isomorphism `σ^V : ⨁ h^a(X) → ⨁ h^a(S^V ∧ X)` is bijective. -/
theorem susp_bijective {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Bijective (T.susp hC hV X) := by
  refine ⟨T.susp_injective hC hV X, fun y ↦ ?_⟩
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of b y =>
    obtain ⟨a, rfl⟩ : ∃ a, b = a + T.ρ (classOf hV) :=
      ⟨b - T.ρ (classOf hV), (sub_add_cancel _ _).symm⟩
    have := T.isIso_σRep V hV a X (hC.obj V X).property
    obtain ⟨x, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (T.σRep V hV a X (hC.obj V X).property)).2 y
    exact ⟨_, T.susp_of hC hV X a x⟩
  | add y y' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', map_add _ _ _⟩

/-- **The operator of a pointed `G`-map `f : S^V → S^W`** on `⨁ h^a(X)`. It has degree `W - V` and
is characterized by `σ^V(f · x) = (f ∧ id)^* σ^W(x)`, see `susp_sphereOp`. -/
def sphereOp (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory) :
    T.Total X →+ T.Total X :=
  (AddEquiv.ofBijective (T.susp hC hV X) (T.susp_bijective hC hV X)).symm.toAddMonoidHom.comp
    ((T.res (sphereMapHom hC f X)).comp (T.susp hC hW X))

/-- The characterization of the operator: `σ^V(f · x) = (f ∧ id)^* σ^W(x)`. -/
theorem susp_sphereOp (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X) :
    T.susp hC hV X (T.sphereOp hC hV hW f X x) =
      T.res (sphereMapHom hC f X) (T.susp hC hW X x) :=
  (AddEquiv.ofBijective (T.susp hC hV X) (T.susp_bijective hC hV X)).apply_symm_apply _

/-- The operator of `f : S^V → S^W` has degree `W - V`. -/
theorem exists_sphereOp_of (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory)
    (a : A)
    (x : (T.h a).obj (.op X)) : ∃ y : (T.h (a + T.ρ (classOf hW) - T.ρ (classOf hV))).obj (.op X),
      T.sphereOp hC hV hW f X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
        .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  have hs : ∀ (b c : A) (_ : b = c + T.ρ (classOf hV)) (z : (T.h b).obj (.op (hC.obj V X))),
      ∃ y, T.susp hC hV X (.of (fun a ↦ (T.h a).obj (.op X)) c y) =
        .of (fun a ↦ (T.h a).obj (.op (hC.obj V X))) b z := by
    rintro _ c rfl z
    have := T.isIso_σRep V hV c X (hC.obj V X).property
    obtain ⟨y, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (T.σRep V hV c X (hC.obj V X).property)).2 z
    exact ⟨y, T.susp_of hC hV X c y⟩
  obtain ⟨y, hy⟩ := hs _ _ (sub_add_cancel (a + T.ρ (classOf hW)) (T.ρ (classOf hV))).symm
    ((T.h _).map (sphereMapHom hC f X).op (T.σRep W hW a X (hC.obj W X).property x))
  refine ⟨y, T.susp_injective hC hV X ?_⟩
  rw [hy, susp_sphereOp, susp_of, res_of]

/-- Homotopic maps have the same operator. -/
theorem sphereOp_congr (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) {f f' : SphereMap V W} (X : C.FullSubcategory)
    (h : Homotopic (sphereMapSmash f X.obj) (sphereMapSmash f' X.obj)) :
    T.sphereOp hC hV hW f X = T.sphereOp hC hV hW f' X := by
  refine AddMonoidHom.ext fun x ↦ T.susp_injective hC hV X ?_
  rw [susp_sphereOp, susp_sphereOp]
  exact DFunLike.congr_fun (T.res_congr (f := sphereMapHom hC f X) (g := sphereMapHom hC f' X) h) _

/-- The operator of the identity is the identity. -/
theorem sphereOp_id (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x : T.Total X) :
    T.sphereOp hC hV hV (.id G ∞ : SphereMap V V) X x = x := by
  refine T.susp_injective hC hV X ((T.susp_sphereOp hC hV hV _ X x).trans ?_)
  refine Eq.trans ?_ (T.res_id _ _)
  exact congrArg (fun k : hC.obj V X ⟶ hC.obj V X ↦ T.res k (T.susp hC hV X x))
    (ObjectProperty.hom_ext _ (Smash.map_ext fun _ _ ↦ rfl))

/-- The operator of a composite is the composite of the operators. -/
theorem sphereOp_comp (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap U V) (k : SphereMap V W)
    (X : C.FullSubcategory)
    (x : T.Total X) :
    T.sphereOp hC hU hW (k.comp f) X x = T.sphereOp hC hU hV f X (T.sphereOp hC hV hW k X x) := by
  refine T.susp_injective hC hU X ?_
  rw [susp_sphereOp, susp_sphereOp, susp_sphereOp, ← res_comp]
  exact congrArg (fun l : hC.obj U X ⟶ hC.obj W X ↦ T.res l (T.susp hC hW X x))
    (ObjectProperty.hom_ext _ (Smash.map_ext fun _ _ ↦ rfl))

/-- The operators are natural in `X`. -/
theorem sphereOp_naturality (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) {X Y : C.FullSubcategory}
    (k : X ⟶ Y)
    (y : T.Total Y) : T.sphereOp hC hV hW f X (T.res k y) = T.res k (T.sphereOp hC hV hW f Y y) :=
      by
  refine T.susp_injective hC hV X ?_
  rw [susp_sphereOp, susp_naturality, susp_naturality, susp_sphereOp, ← res_comp, ← res_comp]
  exact congrArg (fun l : hC.obj V X ⟶ hC.obj W Y ↦ T.res l (T.susp hC hW Y y))
    (ObjectProperty.hom_ext _ (sphereMapSmash_naturality f k.hom).symm)

/-- Multiplication with the Euler class of `V` commutes with the suspension isomorphisms `σ^W`. -/
theorem susp_euler_comm {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (X : C.FullSubcategory)
    (x : T.Total X) :
    T.susp hC hW X (T.euler hC hV X x) = T.euler hC hV (hC.obj W X) (T.susp hC hW X x) := by
  rw [euler_apply, susp_naturality, susp_prod, euler_apply, susp_prod,
    ← T.susp_congr hC (prod_mem hW hV) (prod_mem hV hW) (StableHomologyTheory.swapEquiv W V)
      (fun _ _ ↦ rfl),
    ← res_comp, ← res_comp, ← res_comp, ← StableHomologyTheory.suspHom_zeroHom_comp, Category.assoc]

/-- **The operators commute with the multiplications with Euler classes.** -/
theorem sphereOp_euler (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W)
    (X : C.FullSubcategory) (x : T.Total X) :
    T.sphereOp hC hV hW f X (T.euler hC hU X x) = T.euler hC hU X (T.sphereOp hC hV hW f X x) := by
  refine T.susp_injective hC hV X ?_
  rw [susp_sphereOp, susp_euler_comm, susp_euler_comm, susp_sphereOp, euler_naturality]

/-- The operators commute with the action by Euler classes. -/
theorem sphereOp_op (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory)
    (n : 𝒜.toAddSubmonoid)
    (x : T.Total X) : T.sphereOp hC hV hW f X ((T.eulerAction hC X).op n x) =
      (T.eulerAction hC X).op n (T.sphereOp hC hV hW f X x) := by
  obtain ⟨U, hU, rfl⟩ := exists_classMk_eq n
  rw [eulerAction_op, eulerAction_op]
  exact T.sphereOp_euler hC hU hV hW f X x

/-- **The multiplication with the Euler class of `V` is the operator of the inclusion
`S⁰ → S^V`** (T. tom Dieck, *Transformation Groups*, p. 194). Here `S⁰` is the one-point
compactification of the representation `0`. -/
theorem sphereOp_eq_euler (hV : V ∈ 𝒜) (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) :
    OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V)) (X : C.FullSubcategory)
    (x : T.Total X) : T.sphereOp hC zero_mem hV f X x = T.euler hC hV X x := by
  refine T.susp_injective hC zero_mem X ?_
  have h1 : T.susp hC zero_mem X (T.euler hC hV X x) =
      T.res (suspHom hC (.zero G) (zeroHom hC V X) ≫
        sumHom hC (ComplexRep.zeroProdEquiv V) V.zeroProdEquiv_smul X) (T.susp hC hV X x) := by
    rw [euler_apply, susp_naturality, susp_prod, res_comp]
    refine congrArg (T.res (suspHom hC (.zero G) (zeroHom hC V X))) ?_
    refine (congrArg (T.res (prodHom hC (.zero G) V X)) (T.susp_congr hC (prod_mem zero_mem hV) hV
      V.zeroProdEquiv V.zeroProdEquiv_smul X x).symm).trans ?_
    refine (T.res_comp _ _ _).symm.trans ?_
    exact congrArg (fun k : hC.obj (.zero G) (hC.obj V X) ⟶ hC.obj V X ↦
      T.res k (T.susp hC hV X x)) (prodHom_comp_congrHom hC V.zeroProdEquiv V.zeroProdEquiv_smul X)
  rw [susp_sphereOp, h1]
  refine congrArg (fun k : hC.obj (.zero G) X ⟶ hC.obj V X ↦ T.res k (T.susp hC hV X x))
    (ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦ ?_))
  induction z using Smash.mk_induction with
  | h t x =>
    cases t with
    | infty =>
      refine (congrArg (fun z ↦ (Smash.mk z x : (suspension V).obj X.obj)) f.2).trans ?_
      exact (sphereSumHomeomorph_mk X.obj.smul_pt _ ∞ ((0 : V) : OnePoint V) x).symm
    | coe t =>
      obtain rfl : t = 0 := Subsingleton.elim (α := PUnit) _ _
      refine (congrArg (fun z ↦ (Smash.mk z x : (suspension V).obj X.obj)) hf).trans ?_
      exact (sphereSumHomeomorph_mk X.obj.smul_pt (V.zeroProdEquiv.restrictScalars ℝ)
        ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) ((0 : V) : OnePoint V) x).symm

/-! ### The operators on the localization -/

section Localized

variable (S : AddSubmonoid (ComplexRepClass G))

/-- **The operator of a pointed `G`-map `f : S^V → S^W` on the localization `S⁻¹h^*(X)`.** -/
def localizedSphereOp (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory) :
    T.Localized hC S X →+ T.Localized hC S X :=
  ((T.eulerAction hC X).localizedMap (S.within 𝒜) (T.eulerAction hC X) (T.sphereOp hC hV hW f X)
    (T.sphereOp_op hC hV hW f X)).toAddMonoidHom

/-- The operator on fractions: `f · (x / e(V)) = (f · x) / e(V)`. -/
theorem localizedSphereOp_frac (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X)
    (s : S.within 𝒜) : T.localizedSphereOp hC S hV hW f X ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC X).frac (T.sphereOp hC hV hW f X x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

/-- The operators on the localization are natural in `X`. -/
theorem localizedSphereOp_naturality (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W)
    {X Y : C.FullSubcategory} (k : X ⟶ Y)
    (z : T.Localized hC S Y) : T.localizedSphereOp hC S hV hW f X (T.localizedRes hC S k z) =
      T.localizedRes hC S k (T.localizedSphereOp hC S hV hW f Y z) := by
  obtain ⟨y, s, rfl⟩ := (T.eulerAction hC Y).exists_frac z
  rw [localizedRes_frac, localizedSphereOp_frac, localizedSphereOp_frac, localizedRes_frac,
    sphereOp_naturality]

/-- The operators on the localization are compatible with composition. -/
theorem localizedSphereOp_comp (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap U V)
    (k : SphereMap V W) (X : C.FullSubcategory)
    (z : T.Localized hC S X) : T.localizedSphereOp hC S hU hW (k.comp f) X z =
      T.localizedSphereOp hC S hU hV f X (T.localizedSphereOp hC S hV hW k X z) := by
  obtain ⟨x, s, rfl⟩ := (T.eulerAction hC X).exists_frac z
  rw [localizedSphereOp_frac, localizedSphereOp_frac, localizedSphereOp_frac, sphereOp_comp]

variable {S} in
/-- **For `V ∈ S` the inclusion `S⁰ → S^V` acts on the localization by an isomorphism.** -/
theorem bijective_localizedSphereOp (hV : V ∈ 𝒜) (hVS : .mk V ∈ S) (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory) : Function.Bijective (T.localizedSphereOp hC S zero_mem hV f X) :=
  (T.eulerAction hC X).bijective_localizedMap (T.sphereOp hC zero_mem hV f X)
    (T.sphereOp_op hC zero_mem hV f X)
    ⟨classMk hV, hVS⟩ (.id _) (fun x ↦ (T.sphereOp_eq_euler hC hV f hf X x).trans
      (T.eulerAction_op hC X hV x).symm)
      fun x ↦ (T.sphereOp_eq_euler hC hV f hf X x).trans (T.eulerAction_op hC X hV x).symm

end Localized

end StableCohomologyTheoryOver

/-! ### The module structure over the ring `ω₀ᴳ` -/

namespace StableCohomologyTheoryOver

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsSuspensionStable C)
  (hA : IsActionStable 𝒜 C) {A : Type*}
  [AddCommGroup A] (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- Multiplication with Euler classes is linear over `ω₀ᴳ`. -/
theorem eulerMap_stem_smul {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory)
    (s : StableStemOver 𝒜)
    (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hA a X
    letI := T.stemModule hA (a + T.ρ (classOf hV)) X
    T.eulerMap hC hV a X (s • x) = s • T.eulerMap hC hV a X x := by
  let _ := T.stemModule hA a X
  let _ := T.stemModule hA (a + T.ρ (classOf hV)) X
  let _ := T.stemModule hA (a + T.ρ (classOf hV)) (hC.obj V X)
  refine Eq.trans ?_ (T.map_stem_smul hA _ (zeroHom hC V X) s _)
  exact congrArg ((T.h _).map (zeroHom hC V X).op)
    (T.σRep_stem_smul hA a hV X s x)

variable [DecidableEq A]

/-- The action of `ω₀ᴳ` commutes with the action by Euler classes. -/
theorem scalar_op (X : C.FullSubcategory) (s : StableStemOver 𝒜) (n : 𝒜.toAddSubmonoid)
    (x : T.Total X) :
    letI := fun a ↦ T.stemModule hA a X
    GradedMonoidAction.scalar s ((T.eulerAction hC X).op n x) =
      (T.eulerAction hC X).op n (GradedMonoidAction.scalar s x) := by
  let _ := fun a ↦ T.stemModule hA a X
  obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
  rw [eulerAction_op, eulerAction_op]
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (GradedMonoidAction.scalar s).comp (T.euler hC hV X))
    (g := (T.euler hC hV X : T.Total X →+ T.Total X).comp
      (GradedMonoidAction.scalar s)) fun a x ↦ ?_) x
  refine (congrArg _ (T.euler_of hC hV X a x)).trans
    ((GradedMonoidAction.scalar_of s _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (T.euler hC hV X)
    (GradedMonoidAction.scalar_of (M := fun a ↦ (T.h a).obj (.op X)) s a x)).symm
  exact (congrArg _ (T.eulerMap_stem_smul hC hA hV a X s x).symm).trans
    (T.euler_of hC hV X a _).symm

variable (S : AddSubmonoid (ComplexRepClass G))

/-- **The groups `(S⁻¹h^*(X))_a` as modules over the ring `ω₀ᴳ`** (T. tom Dieck, *Transformation
Groups*, p. 194). The product is `s · (x / e(V)) = (s · x) / e(V)`, see `coe_stem_smul_frac`. -/
@[implicit_reducible]
def localizedStemModule (a : A) (X : C.FullSubcategory) :
    Module (StableStemOver 𝒜) (T.localizedPiece hC S X a) :=
  letI := fun a ↦ T.stemModule hA a X
  (T.eulerAction hC X).pieceModule (S.within 𝒜) (fun s n x ↦ T.scalar_op hC hA X s n x) a

/-- The product with a fraction: `s · (x / e(V)) = (s · x) / e(V)`. -/
theorem coe_stem_smul_frac (a : A) (X : C.FullSubcategory) (s : StableStemOver 𝒜) (d : S.within 𝒜)
    {b : A}
    (hb : b = a + (T.eulerAction hC X).deg d) (x : (T.h b).obj (.op X)) :
    letI := T.stemModule hA b X
    letI := T.localizedStemModule hC hA S a X
    ((s • (⟨_, (T.eulerAction hC X).frac_of_mem_piece d hb x⟩ :
      T.localizedPiece hC S X a) : T.localizedPiece hC S X a) :
        T.Localized hC S X) =
      (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj (.op X)) b (s • x)) d :=
  letI := fun a ↦ T.stemModule hA a X
  (T.eulerAction hC X).coe_piece_smul (S.within 𝒜) (fun s n x ↦ T.scalar_op hC hA X s n x) s d x hb

/-- **The canonical map `h^a(X) → (S⁻¹h^*(X))_a` is linear over `ω₀ᴳ`.** -/
theorem toLocalizedPiece_stem_smul (a : A) (X : C.FullSubcategory) (s : StableStemOver 𝒜)
    (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hA a X
    letI := T.localizedStemModule hC hA S a X
    T.toLocalizedPiece S hC X a (s • x) =
      s • T.toLocalizedPiece S hC X a x :=
  Subtype.ext (T.coe_stem_smul_frac hC hA S a X s 0 (by
    rw [ZeroMemClass.coe_zero, map_zero, add_zero]) x).symm

/-- **The maps `(S⁻¹h^*(Y))_a → (S⁻¹h^*(X))_a` are linear over `ω₀ᴳ`.** -/
theorem localizedPieceMap_stem_smul {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A)
    (s : StableStemOver 𝒜) (z : T.localizedPiece hC S Y a) :
    letI := T.localizedStemModule hC hA S a X
    letI := T.localizedStemModule hC hA S a Y
    T.localizedPieceMap S hC f a (s • z) =
      s • T.localizedPieceMap S hC f a z := by
  let _ := fun a ↦ T.stemModule hA a X
  let _ := fun a ↦ T.stemModule hA a Y
  let _ := T.localizedStemModule hC hA S a X
  let _ := T.localizedStemModule hC hA S a Y
  obtain ⟨_, d, y, rfl⟩ := z
  have h1 : T.localizedPieceMap S hC f a ⟨_, d, y, rfl⟩ =
      ⟨_, (T.eulerAction hC X).frac_of_mem_piece d rfl ((T.h _).map f.op y)⟩ :=
    Subtype.ext ((T.localizedRes_frac hC S f _ d).trans
      (congrArg (fun z ↦ (T.eulerAction hC X).frac z d) (T.res_of f _ y)))
  rw [h1]
  refine Subtype.ext (Eq.trans ?_ (T.coe_stem_smul_frac hC hA S a X s d rfl _).symm)
  refine (congrArg (T.localizedRes hC S f)
    (T.coe_stem_smul_frac hC hA S a Y s d rfl y)).trans ?_
  rw [localizedRes_frac, res_of]
  exact congrArg (fun z ↦ (T.eulerAction hC X).frac (.of _ _ z) d)
    (T.map_stem_smul hA _ f s y)

end StableCohomologyTheoryOver

end TopComb
