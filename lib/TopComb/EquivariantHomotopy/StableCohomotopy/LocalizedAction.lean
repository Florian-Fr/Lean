module

public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomologyTriangle
public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalAction
public import TopComb.EquivariantHomotopy.StableTheories.SuspensionCompatibility

/-!
# The action of stable equivariant cohomotopy on localized cohomology groups

Let `h` be a stable equivariant cohomology theory for a finite group `G` and let `S` be a class of
complex representations which contains `0` and is closed under direct sums and isomorphisms.

* `StableCohomologyTheory.sphereOp`: a pointed `G`-map `f : S^V → S^W` acts on `⨁ h^a(X)` by an
  operator of degree `W - V`, which is characterized by `σ^V(f · x) = (f ∧ id)^* σ^W(x)`. The
  operators depend only on the homotopy class of `f`, they are natural in `X`, compatible with
  compositions, and they commute with each other up to the order of the factors. The inclusion
  `S⁰ → S^V` acts as the multiplication with the Euler class of `V` (`sphereOp_eq_euler`).
* `StableCohomologyTheory.localizedSphereOp`: the operators on the localization `S⁻¹h^*(X)`. For
  `V ∈ S` the operator of `S⁰ → S^V` is an isomorphism (`bijective_localizedSphereOp`).
* `StableCohomologyTheory.localizedStemModule`: the groups `(S⁻¹h^*(X))_a` are modules over the ring
  `ω₀ᴳ`, such that `s · (x / e(V)) = (s · x) / e(V)`. The canonical maps `h^a(X) → (S⁻¹h^*(X))_a`
  and the induced maps are linear.

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 194.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set unitInterval OnePoint DirectSum

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Modules -/

namespace GradedMonoidAction

variable {N : Type*} [AddCommMonoid N] {A : Type*} [AddCommGroup A] [DecidableEq A]
  {M : A → Type*} [∀ a, AddCommGroup (M a)] (α : GradedMonoidAction N M) (S : AddSubmonoid N)
  {R : Type*} [Ring R] [∀ a, Module R (M a)]

/-- The multiplication with `r` on `⨁ M_a`. -/
def scalar (r : R) : (⨁ a, M a) →+ ⨁ a, M a := DirectSum.map fun _ ↦ DistribSMul.toAddMonoidHom _ r



omit [AddCommGroup A] in
theorem scalar_of (r : R) (a : A) (x : M a) :
    scalar r (.of M a x) = .of M a (r • x) := DirectSum.map_of _ _ _

variable (hR : ∀ (r : R) n x, scalar r (α.op n x) = α.op n (scalar r x))

include hR in
theorem scalar_eq_of {n : N} {a b : A} {x : M a} {y : M b} (h : α.op n (.of M a x) = .of M b y)
    (r : R) : α.op n (.of M a (r • x)) = .of M b (r • y) := by
  rw [← scalar_of, ← hR, h, scalar_of]

/-- **The localization as a module.** Let the groups `M_a` be modules over a ring `R`, such that the
operators are linear. Then `(S⁻¹M)_a` is an `R`-module with `r (x / s) = (r x) / s`. -/
@[implicit_reducible]
def pieceModule (a : A) : Module R (α.piece S a) where
  smul r := α.pieceMap S (scalar r) (hR r) rfl (fun b x ↦ ⟨r • x, scalar_of r b x⟩) a
  one_smul := by
    rintro ⟨_, s, x, rfl⟩
    refine Subtype.ext ((α.localizedMap_frac _ (hR 1) _ s).trans ?_)
    rw [scalar_of, one_smul]
  mul_smul := by
    rintro r r' ⟨_, s, x, rfl⟩
    refine Subtype.ext ((α.localizedMap_frac _ (hR (r * r')) _ s).trans (Eq.symm ?_))
    refine (congrArg (α.localizedMap S α (scalar r) (hR r))
      (α.localizedMap_frac _ (hR r') _ s)).trans ((α.localizedMap_frac _ (hR r) _ s).trans ?_)
    rw [scalar_of, scalar_of, scalar_of, mul_smul]
  smul_zero r := map_zero (α.pieceMap S (scalar r) (hR r) rfl _ a)
  smul_add r := map_add (α.pieceMap S (scalar r) (hR r) rfl _ a)
  add_smul := by
    rintro r r' ⟨_, s, x, rfl⟩
    refine Subtype.ext ((α.localizedMap_frac _ (hR (r + r')) _ s).trans (Eq.symm ?_))
    refine (congrArg₂ (· + ·) (α.localizedMap_frac _ (hR r) _ s)
      (α.localizedMap_frac _ (hR r') _ s)).trans ?_
    rw [← frac_add, scalar_of, scalar_of, scalar_of, add_smul, map_add]
  zero_smul := by
    rintro ⟨_, s, x, rfl⟩
    refine Subtype.ext ((α.localizedMap_frac _ (hR 0) _ s).trans ?_)
    rw [scalar_of, zero_smul, map_zero, frac_zero]
    rfl

/-- The product `r (x / s) = (r x) / s`. -/
theorem coe_piece_smul {a b : A} (r : R) (s : S) (x : M b) (h : b = a + α.deg s) :
    letI := α.pieceModule S hR a
    ((r • (⟨_, α.frac_of_mem_piece s h x⟩ : α.piece S a) : α.piece S a) : α.Localized S) =
      α.frac (.of M b (r • x)) s :=
  (α.localizedMap_frac _ (hR r) _ s).trans (congrArg (fun z ↦ α.frac z s) (scalar_of r b x))

end GradedMonoidAction

/-! ### The operators of maps of spheres -/

section SphereMaps

variable {G : Type u} [Group G]

/-- The pointed `G`-maps `S^V → S^W`. -/
abbrev SphereMap (V W : ComplexRep G) : Type _ :=
  PointedEquivariantMap G (OnePoint V) (OnePoint W) ∞ ∞

/-- The map `f ∧ id : S^V ∧ X → S^W ∧ X`. -/
def PointedGSpace.sphereMapSmash {V W : ComplexRep G} (f : SphereMap V W)
    (X : PointedGSpace.{u} G) : (suspension V).obj X ⟶ (suspension W).obj X :=
  smashLeft onePoint_smul_infty onePoint_smul_infty X.smul_pt f

theorem PointedGSpace.sphereMapSmash_mk {V W : ComplexRep G} (f : SphereMap V W)
    (X : PointedGSpace.{u} G) (v : OnePoint V) (x : X) :
    (sphereMapSmash f X).1 (Smash.mk v x) = Smash.mk (f.1 v) x := rfl

/-- The map `f ∧ id` is natural in `X`. -/
theorem PointedGSpace.sphereMapSmash_naturality {V W : ComplexRep G} (f : SphereMap V W)
    {X Y : PointedGSpace.{u} G} (k : X ⟶ Y) :
    (suspension V).map k ≫ sphereMapSmash f Y = sphereMapSmash f X ≫ (suspension W).map k := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using Smash.mk_induction with
  | h v x => rfl

/-- The isomorphism `0 ⊕ V ≅ V`. -/
def ComplexRep.zeroProdEquiv (V : ComplexRep G) : (ComplexRep.zero G × V) ≃ₗ[ℂ] V where
  toFun := Prod.snd
  invFun v := (0, v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Prod.ext (Subsingleton.elim (α := PUnit) _ _) rfl
  right_inv _ := rfl

theorem ComplexRep.zeroProdEquiv_smul (V : ComplexRep G) (g : G) (p : ComplexRep.zero G × V) :
    V.zeroProdEquiv (g • p) = g • V.zeroProdEquiv p := rfl

end SphereMaps

namespace StableCohomologyTheory

variable {G : Type u} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*}
  [AddCommGroup A] [DecidableEq A] (T : StableCohomologyTheory.{u, u, w} C A)
  (hC : IsSuspensionStable C) {U V W : ComplexRep G}

/-- The map `f ∧ id : S^V ∧ X → S^W ∧ X` as a morphism of `C`. -/
abbrev sphereMapHom (f : SphereMap V W) (X : C.FullSubcategory) : hC.obj V X ⟶ hC.obj W X :=
  ObjectProperty.homMk (sphereMapSmash f X.obj)

theorem susp_bijective (V : ComplexRep G) (X : C.FullSubcategory) :
    Function.Bijective (T.susp hC V X) := by
  refine ⟨T.susp_injective hC V X, fun y ↦ ?_⟩
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of b y =>
    obtain ⟨a, rfl⟩ : ∃ a, b = a + T.ρ V.repClass := ⟨b - T.ρ V.repClass, (sub_add_cancel _ _).symm⟩
    have := T.isIso_σRep V a X (hC.obj V X).property
    obtain ⟨x, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (T.σRep V a X (hC.obj V X).property)).2 y
    exact ⟨_, T.susp_of hC V X a x⟩
  | add y y' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', map_add _ _ _⟩

/-- **The operator of a pointed `G`-map `f : S^V → S^W`** on `⨁ h^a(X)`. It has degree `W - V` and
is characterized by `σ^V(f · x) = (f ∧ id)^* σ^W(x)`, see `susp_sphereOp`. -/
def sphereOp (f : SphereMap V W) (X : C.FullSubcategory) : T.Total X →+ T.Total X :=
  (AddEquiv.ofBijective (T.susp hC V X) (T.susp_bijective hC V X)).symm.toAddMonoidHom.comp
    ((T.res (sphereMapHom hC f X)).comp (T.susp hC W X))

theorem susp_sphereOp (f : SphereMap V W) (X : C.FullSubcategory) (x : T.Total X) :
    T.susp hC V X (T.sphereOp hC f X x) =
      T.res (sphereMapHom hC f X) (T.susp hC W X x) :=
  (AddEquiv.ofBijective (T.susp hC V X) (T.susp_bijective hC V X)).apply_symm_apply _

/-- The operator of `f : S^V → S^W` has degree `W - V`. -/
theorem exists_sphereOp_of (f : SphereMap V W) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj (.op X)) : ∃ y : (T.h (a + T.ρ W.repClass - T.ρ V.repClass)).obj (.op X),
      T.sphereOp hC f X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
        .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  have hs : ∀ (b c : A) (_ : b = c + T.ρ V.repClass) (z : (T.h b).obj (.op (hC.obj V X))),
      ∃ y, T.susp hC V X (.of (fun a ↦ (T.h a).obj (.op X)) c y) =
        .of (fun a ↦ (T.h a).obj (.op (hC.obj V X))) b z := by
    rintro _ c rfl z
    have := T.isIso_σRep V c X (hC.obj V X).property
    obtain ⟨y, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (T.σRep V c X (hC.obj V X).property)).2 z
    exact ⟨y, T.susp_of hC V X c y⟩
  obtain ⟨y, hy⟩ := hs _ _ (sub_add_cancel (a + T.ρ W.repClass) (T.ρ V.repClass)).symm
    ((T.h _).map (sphereMapHom hC f X).op (T.σRep W a X (hC.obj W X).property x))
  refine ⟨y, T.susp_injective hC V X ?_⟩
  rw [hy, susp_sphereOp, susp_of, res_of]

/-- Homotopic maps have the same operator. -/
theorem sphereOp_congr {f f' : SphereMap V W} (X : C.FullSubcategory)
    (h : Homotopic (sphereMapSmash f X.obj) (sphereMapSmash f' X.obj)) :
    T.sphereOp hC f X = T.sphereOp hC f' X := by
  refine AddMonoidHom.ext fun x ↦ T.susp_injective hC V X ?_
  rw [susp_sphereOp, susp_sphereOp]
  exact DFunLike.congr_fun (T.res_congr (f := sphereMapHom hC f X) (g := sphereMapHom hC f' X) h) _

/-- The operator of the identity is the identity. -/
theorem sphereOp_id (X : C.FullSubcategory) (x : T.Total X) :
    T.sphereOp hC (.id G ∞ : SphereMap V V) X x = x := by
  refine T.susp_injective hC V X ((T.susp_sphereOp hC _ X x).trans ?_)
  refine Eq.trans ?_ (T.res_id _ _)
  exact congrArg (fun k : hC.obj V X ⟶ hC.obj V X ↦ T.res k (T.susp hC V X x))
    (ObjectProperty.hom_ext _ (Smash.map_ext fun _ _ ↦ rfl))

/-- The operator of a composite is the composite of the operators. -/
theorem sphereOp_comp (f : SphereMap U V) (k : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X) :
    T.sphereOp hC (k.comp f) X x = T.sphereOp hC f X (T.sphereOp hC k X x) := by
  refine T.susp_injective hC U X ?_
  rw [susp_sphereOp, susp_sphereOp, susp_sphereOp, ← res_comp]
  exact congrArg (fun l : hC.obj U X ⟶ hC.obj W X ↦ T.res l (T.susp hC W X x))
    (ObjectProperty.hom_ext _ (Smash.map_ext fun _ _ ↦ rfl))

/-- The operators are natural in `X`. -/
theorem sphereOp_naturality (f : SphereMap V W) {X Y : C.FullSubcategory} (k : X ⟶ Y)
    (y : T.Total Y) : T.sphereOp hC f X (T.res k y) = T.res k (T.sphereOp hC f Y y) := by
  refine T.susp_injective hC V X ?_
  rw [susp_sphereOp, susp_naturality, susp_naturality, susp_sphereOp, ← res_comp, ← res_comp]
  exact congrArg (fun l : hC.obj V X ⟶ hC.obj W Y ↦ T.res l (T.susp hC W Y y))
    (ObjectProperty.hom_ext _ (sphereMapSmash_naturality f k.hom).symm)

/-- Multiplication with the Euler class of `V` commutes with the suspension isomorphisms `σ^W`. -/
theorem susp_euler_comm (V W : ComplexRep G) (X : C.FullSubcategory) (x : T.Total X) :
    T.susp hC W X (T.euler hC V X x) = T.euler hC V (hC.obj W X) (T.susp hC W X x) := by
  rw [euler_apply, susp_naturality, susp_prod, euler_apply, susp_prod,
    ← T.susp_congr hC (StableHomologyTheory.swapEquiv W V) (fun _ _ ↦ rfl),
    ← res_comp, ← res_comp, ← res_comp, ← StableHomologyTheory.suspHom_zeroHom_comp, Category.assoc]

/-- **The operators commute with the multiplications with Euler classes.** -/
theorem sphereOp_euler (f : SphereMap V W) (X : C.FullSubcategory) (x : T.Total X) :
    T.sphereOp hC f X (T.euler hC U X x) = T.euler hC U X (T.sphereOp hC f X x) := by
  refine T.susp_injective hC V X ?_
  rw [susp_sphereOp, susp_euler_comm, susp_euler_comm, susp_sphereOp, euler_naturality]

theorem sphereOp_op (f : SphereMap V W) (X : C.FullSubcategory) (n : ComplexRepClass G)
    (x : T.Total X) : T.sphereOp hC f X ((T.eulerAction hC X).op n x) =
      (T.eulerAction hC X).op n (T.sphereOp hC f X x) := by
  induction n using ComplexRepClass.induction with | _ U
  exact T.sphereOp_euler hC f X x

/-- **The multiplication with the Euler class of `V` is the operator of the inclusion
`S⁰ → S^V`** (T. tom Dieck, *Transformation Groups*, p. 194). Here `S⁰` is the one-point
compactification of the representation `0`. -/
theorem sphereOp_eq_euler (f : SphereMap (.zero G) V) (hf : f.1 ((0 : ComplexRep.zero G) :
    OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V)) (X : C.FullSubcategory)
    (x : T.Total X) : T.sphereOp hC f X x = T.euler hC V X x := by
  refine T.susp_injective hC (.zero G) X ?_
  have h1 : T.susp hC (.zero G) X (T.euler hC V X x) =
      T.res (suspHom hC (.zero G) (zeroHom hC V X) ≫
        sumHom hC (ComplexRep.zeroProdEquiv V) V.zeroProdEquiv_smul X) (T.susp hC V X x) := by
    rw [euler_apply, susp_naturality, susp_prod, res_comp]
    refine congrArg (T.res (suspHom hC (.zero G) (zeroHom hC V X))) ?_
    refine (congrArg (T.res (prodHom hC (.zero G) V X)) (T.susp_congr hC
      (U := (ComplexRep.zero G).prod V) V.zeroProdEquiv V.zeroProdEquiv_smul X x).symm).trans ?_
    refine (T.res_comp _ _ _).symm.trans ?_
    exact congrArg (fun k : hC.obj (.zero G) (hC.obj V X) ⟶ hC.obj V X ↦
      T.res k (T.susp hC V X x)) (prodHom_comp_congrHom hC V.zeroProdEquiv V.zeroProdEquiv_smul X)
  rw [susp_sphereOp, h1]
  refine congrArg (fun k : hC.obj (.zero G) X ⟶ hC.obj V X ↦ T.res k (T.susp hC V X x))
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
def localizedSphereOp (f : SphereMap V W) (X : C.FullSubcategory) :
    T.Localized hC S X →+ T.Localized hC S X :=
  ((T.eulerAction hC X).localizedMap S (T.eulerAction hC X) (T.sphereOp hC f X)
    (T.sphereOp_op hC f X)).toAddMonoidHom

theorem localizedSphereOp_frac (f : SphereMap V W) (X : C.FullSubcategory) (x : T.Total X)
    (s : S) : T.localizedSphereOp hC S f X ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC X).frac (T.sphereOp hC f X x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

/-- The operators on the localization are natural in `X`. -/
theorem localizedSphereOp_naturality (f : SphereMap V W) {X Y : C.FullSubcategory} (k : X ⟶ Y)
    (z : T.Localized hC S Y) : T.localizedSphereOp hC S f X (T.localizedRes hC S k z) =
      T.localizedRes hC S k (T.localizedSphereOp hC S f Y z) := by
  obtain ⟨y, s, rfl⟩ := (T.eulerAction hC Y).exists_frac z
  rw [localizedRes_frac, localizedSphereOp_frac, localizedSphereOp_frac, localizedRes_frac,
    sphereOp_naturality]

theorem localizedSphereOp_comp (f : SphereMap U V) (k : SphereMap V W) (X : C.FullSubcategory)
    (z : T.Localized hC S X) : T.localizedSphereOp hC S (k.comp f) X z =
      T.localizedSphereOp hC S f X (T.localizedSphereOp hC S k X z) := by
  obtain ⟨x, s, rfl⟩ := (T.eulerAction hC X).exists_frac z
  rw [localizedSphereOp_frac, localizedSphereOp_frac, localizedSphereOp_frac, sphereOp_comp]

variable {S} in
/-- **For `V ∈ S` the inclusion `S⁰ → S^V` acts on the localization by an isomorphism.** -/
theorem bijective_localizedSphereOp (hV : .mk V ∈ S) (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory) : Function.Bijective (T.localizedSphereOp hC S f X) :=
  (T.eulerAction hC X).bijective_localizedMap (T.sphereOp hC f X) (T.sphereOp_op hC f X)
    ⟨.mk V, hV⟩ (.id _) (fun x ↦ T.sphereOp_eq_euler hC f hf X x)
      fun x ↦ T.sphereOp_eq_euler hC f hf X x

end Localized

end StableCohomologyTheory

/-! ### The module structure over the ring `ω₀ᴳ` -/

namespace StableCohomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {A : Type*}
  [AddCommGroup A] (T : StableCohomologyTheory.{u, u, w} C A)

/-- Multiplication with Euler classes is linear over `ω₀ᴳ`. -/
theorem eulerMap_stem_smul (V : ComplexRep G) (a : A) (X : C.FullSubcategory) (s : StableStem G)
    (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC (a + T.ρ V.repClass) X
    T.eulerMap hC.suspension V a X (s • x) = s • T.eulerMap hC.suspension V a X x := by
  let _ := T.stemModule hC a X
  let _ := T.stemModule hC (a + T.ρ V.repClass) X
  let _ := T.stemModule hC (a + T.ρ V.repClass) (hC.suspension.obj V X)
  refine Eq.trans ?_ (T.map_stem_smul hC _ (zeroHom hC.suspension V X) s _)
  exact congrArg ((T.h _).map (zeroHom hC.suspension V X).op)
    (ConcreteCategory.congr_hom (T.stemMap_σRep hC.suspension a V X s) x)

variable [DecidableEq A]

theorem scalar_op (X : C.FullSubcategory) (s : StableStem G) (n : ComplexRepClass G)
    (x : T.Total X) :
    letI := fun a ↦ T.stemModule hC a X
    GradedMonoidAction.scalar s ((T.eulerAction hC.suspension X).op n x) =
      (T.eulerAction hC.suspension X).op n (GradedMonoidAction.scalar s x) := by
  let _ := fun a ↦ T.stemModule hC a X
  induction n using ComplexRepClass.induction with | _ V
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (GradedMonoidAction.scalar s).comp (T.euler hC.suspension V X))
    (g := (T.euler hC.suspension V X : T.Total X →+ T.Total X).comp
      (GradedMonoidAction.scalar s)) fun a x ↦ ?_) x
  refine (congrArg _ (T.euler_of hC.suspension V X a x)).trans
    ((GradedMonoidAction.scalar_of s _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (T.euler hC.suspension V X)
    (GradedMonoidAction.scalar_of (M := fun a ↦ (T.h a).obj (.op X)) s a x)).symm
  exact (congrArg _ (T.eulerMap_stem_smul hC V a X s x).symm).trans
    (T.euler_of hC.suspension V X a _).symm

variable (S : AddSubmonoid (ComplexRepClass G))

/-- **The groups `(S⁻¹h^*(X))_a` as modules over the ring `ω₀ᴳ`** (T. tom Dieck, *Transformation
Groups*, p. 194). The product is `s · (x / e(V)) = (s · x) / e(V)`, see `coe_stem_smul_frac`. -/
@[implicit_reducible]
def localizedStemModule (a : A) (X : C.FullSubcategory) :
    Module (StableStem G) (T.localizedPiece hC.suspension S X a) :=
  letI := fun a ↦ T.stemModule hC a X
  (T.eulerAction hC.suspension X).pieceModule S (fun s n x ↦ T.scalar_op hC X s n x) a

theorem coe_stem_smul_frac (a : A) (X : C.FullSubcategory) (s : StableStem G) (d : S) {b : A}
    (hb : b = a + (T.eulerAction hC.suspension X).deg d) (x : (T.h b).obj (.op X)) :
    letI := T.stemModule hC b X
    letI := T.localizedStemModule hC S a X
    ((s • (⟨_, (T.eulerAction hC.suspension X).frac_of_mem_piece d hb x⟩ :
      T.localizedPiece hC.suspension S X a) : T.localizedPiece hC.suspension S X a) :
        T.Localized hC.suspension S X) =
      (T.eulerAction hC.suspension X).frac (.of (fun a ↦ (T.h a).obj (.op X)) b (s • x)) d :=
  letI := fun a ↦ T.stemModule hC a X
  (T.eulerAction hC.suspension X).coe_piece_smul S (fun s n x ↦ T.scalar_op hC X s n x) s d x hb

/-- **The canonical map `h^a(X) → (S⁻¹h^*(X))_a` is linear over `ω₀ᴳ`.** -/
theorem toLocalizedPiece_stem_smul (a : A) (X : C.FullSubcategory) (s : StableStem G)
    (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hC a X
    letI := T.localizedStemModule hC S a X
    T.toLocalizedPiece S hC.suspension X a (s • x) =
      s • T.toLocalizedPiece S hC.suspension X a x :=
  Subtype.ext (T.coe_stem_smul_frac hC S a X s 0 (by
    rw [ZeroMemClass.coe_zero, map_zero, add_zero]) x).symm

/-- **The maps `(S⁻¹h^*(Y))_a → (S⁻¹h^*(X))_a` are linear over `ω₀ᴳ`.** -/
theorem localizedPieceMap_stem_smul {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A)
    (s : StableStem G) (z : T.localizedPiece hC.suspension S Y a) :
    letI := T.localizedStemModule hC S a X
    letI := T.localizedStemModule hC S a Y
    T.localizedPieceMap S hC.suspension f a (s • z) =
      s • T.localizedPieceMap S hC.suspension f a z := by
  let _ := fun a ↦ T.stemModule hC a X
  let _ := fun a ↦ T.stemModule hC a Y
  let _ := T.localizedStemModule hC S a X
  let _ := T.localizedStemModule hC S a Y
  obtain ⟨_, d, y, rfl⟩ := z
  have h1 : T.localizedPieceMap S hC.suspension f a ⟨_, d, y, rfl⟩ =
      ⟨_, (T.eulerAction hC.suspension X).frac_of_mem_piece d rfl ((T.h _).map f.op y)⟩ :=
    Subtype.ext ((T.localizedRes_frac hC.suspension S f _ d).trans
      (congrArg (fun z ↦ (T.eulerAction hC.suspension X).frac z d) (T.res_of f _ y)))
  rw [h1]
  refine Subtype.ext (Eq.trans ?_ (T.coe_stem_smul_frac hC S a X s d rfl _).symm)
  refine (congrArg (T.localizedRes hC.suspension S f)
    (T.coe_stem_smul_frac hC S a Y s d rfl y)).trans ?_
  rw [localizedRes_frac, res_of]
  exact congrArg (fun z ↦ (T.eulerAction hC.suspension X).frac (.of _ _ z) d)
    (T.map_stem_smul hC _ f s y)

end StableCohomologyTheory

end TopComb
