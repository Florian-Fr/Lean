module

public import TauCeti.CategoryTheory.Simple.Endomorphism
public import TopComb.KTheory.EquivariantPairs.TrivialDecomposition

/-!
# The invariant part of an equivariant bundle over a space with trivial action

Let `G` be a finite group and let `Y` be a space with trivial action of `G`. The average over `G` is
a natural idempotent endomorphism of every `G`-bundle on `Y`, and its image is the subbundle of the
invariant vectors. Taking invariants is additive and defines
`TopComb.BurnsideRing.invariantK : K_G(Y) → K_G(Y)`. On a product `[S] · κ(a)` of the class of a
simple representation and the class of a bundle with trivial action the value is `κ(a)` if `S` is
the trivial representation, and it is zero otherwise
(`TopComb.BurnsideRing.invariantK_smul_inflateK`).

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped MonoidalCategory Classical ZeroObject

namespace TauCeti.SplitK0

universe w₁ v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w₁} C] [Preadditive C]
  [HasBinaryBiproducts C] [IsIdempotentComplete C]

/-! ### Images of natural idempotents -/

/-- The image of an idempotent. -/
def idemImage {X : C} (e : X ⟶ X) (he : e ≫ e = e) : C :=
  (IsIdempotentComplete.idempotents_split X e he).choose

omit [EssentiallySmall.{w₁} C] [HasBinaryBiproducts C] [Preadditive C] in
theorem exists_idemImage {X : C} (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ (i : idemImage e he ⟶ X) (p : X ⟶ idemImage e he), i ≫ p = 𝟙 _ ∧ p ≫ i = e :=
  (IsIdempotentComplete.idempotents_split X e he).choose_spec

/-- The class of the image of an idempotent, computed from any splitting. -/
theorem of_idemImage {X Y : C} {e : X ⟶ X} (he : e ≫ e = e) {i : Y ⟶ X} {p : X ⟶ Y}
    (h1 : i ≫ p = 𝟙 Y) (h2 : p ≫ i = e) : (of (idemImage e he) : SplitK0.{w₁} C) = of Y := by
  obtain ⟨i', p', h1', h2'⟩ := exists_idemImage e he
  refine of_congr ⟨i' ≫ p, i ≫ p', ?_, ?_⟩
  · have h3 : e ≫ p' = p' := by
      refine (congrArg (· ≫ p') h2'.symm).trans ?_
      rw [Category.assoc, h1', Category.comp_id]
    rw [Category.assoc, reassoc_of% h2, h3, h1']
  · rw [Category.assoc, reassoc_of% h2', ← h2, Category.assoc, h1, Category.comp_id, h1]

/-- The image of a natural idempotent endomorphism of the identity functor, as an additive
invariant. -/
def imageInvariant (τ : ∀ X : C, X ⟶ X) (hn : ∀ {X Y : C} (f : X ⟶ Y), τ X ≫ f = f ≫ τ Y)
    (hτ : ∀ X, τ X ≫ τ X = τ X) : AdditiveInvariant C (SplitK0.{w₁} C) where
  obj X := of (idemImage (τ X) (hτ X))
  map_iso X Y e := by
    obtain ⟨i, p, h1, h2⟩ := exists_idemImage (τ Y) (hτ Y)
    refine of_idemImage (hτ X) (i := i ≫ e.inv) (p := e.hom ≫ p) ?_ ?_
    · rw [Category.assoc, e.inv_hom_id_assoc, h1]
    · rw [Category.assoc, reassoc_of% h2, hn, e.hom_inv_id_assoc]
  map_biprod X Y := by
    obtain ⟨i, p, h1, h2⟩ := exists_idemImage (τ X) (hτ X)
    obtain ⟨j, q, h3, h4⟩ := exists_idemImage (τ Y) (hτ Y)
    refine (of_idemImage (hτ (X ⊞ Y)) (i := biprod.map i j) (p := biprod.map p q) ?_ ?_).trans
      (of_biprod _ _)
    · refine biprod.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, h1, Category.id_comp]
        exact Category.comp_id _
      · rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, h3, Category.id_comp]
        exact Category.comp_id _
    · refine biprod.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, h2, hn]
      · rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, h4, hn]

end TauCeti.SplitK0

namespace TopComb.BurnsideRing

universe u v w

variable {G : Type u} [Group G]

/-! ### The average over the group -/

section Average

variable [Finite G]

/-- The projection of a representation onto its invariant part. -/
def avgEnd (V : FDRep ℂ G) : V ⟶ V where
  hom := (Nat.card G : ℂ)⁻¹ • ∑ᶠ h : G, actionHom V h
  comm g := by
    have := Fintype.ofFinite G
    change actionHom V g ≫ _ = _ ≫ actionHom V g
    rw [finsum_eq_sum_of_fintype, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
      Preadditive.sum_comp]
    congr 1
    refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ fun h ↦ ?_
    change _ = actionHom V (g⁻¹ * h * g⁻¹⁻¹) ≫ _
    rw [← actionHom_mul, ← actionHom_mul, inv_inv, mul_assoc, mul_inv_cancel_left]

theorem avgEnd_hom [Fintype G] (V : FDRep ℂ G) :
    (avgEnd V).hom = (Nat.card G : ℂ)⁻¹ • ∑ h : G, actionHom V h := by
  rw [← finsum_eq_sum_of_fintype]
  rfl

theorem avgEnd_naturality {V W : FDRep ℂ G} (f : V ⟶ W) : avgEnd V ≫ f = f ≫ avgEnd W := by
  have := Fintype.ofFinite G
  refine Action.Hom.ext ?_
  change (avgEnd V).hom ≫ f.hom = f.hom ≫ (avgEnd W).hom
  rw [avgEnd_hom, avgEnd_hom, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
      Preadditive.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ f.comm g

theorem avgEnd_hom_actionHom (V : FDRep ℂ G) (g : G) :
    (avgEnd V).hom ≫ actionHom V g = (avgEnd V).hom := by
  have := Fintype.ofFinite G
  rw [avgEnd_hom, Linear.smul_comp, Preadditive.sum_comp]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
  exact (actionHom_mul V g h).symm

theorem comp_avgEnd_hom {V : FDRep ℂ G} {A : FGModuleCat ℂ} (f : A ⟶ V.V)
    (hf : ∀ g, f ≫ actionHom V g = f) : f ≫ (avgEnd V).hom = f := by
  have := Fintype.ofFinite G
  rw [avgEnd_hom, Linear.comp_smul, Preadditive.comp_sum, Finset.sum_congr rfl fun g _ ↦ hf g,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

theorem avgEnd_idem (V : FDRep ℂ G) : avgEnd V ≫ avgEnd V = avgEnd V :=
  Action.Hom.ext (comp_avgEnd_hom _ (avgEnd_hom_actionHom V))

theorem avgEnd_of_trivial {V : FDRep ℂ G} (h : ∀ g, actionHom V g = 𝟙 V.V) : avgEnd V = 𝟙 V :=
  Action.Hom.ext ((Category.id_comp _).symm.trans
    (comp_avgEnd_hom (𝟙 V.V) fun g ↦ (Category.id_comp _).trans (h g)))

/-- The average on the tensor product with a representation with trivial action. -/
theorem avgEnd_tensor {S : FDRep ℂ G} {W : FGModuleCat ℂ} {ρ : G →* End (S.V ⊗ W)}
    (h : ∀ g, (ρ g).asHom = actionHom S g ▷ W) :
    (avgEnd (⟨S.V ⊗ W, ρ⟩ : FDRep ℂ G)).hom = (avgEnd S).hom ▷ W := by
  have := Fintype.ofFinite G
  rw [avgEnd_hom, avgEnd_hom, MonoidalLinear.smul_whiskerRight, sum_whiskerRight]
  exact congrArg _ (Finset.sum_congr rfl fun g _ ↦ h g)

variable (G) in
instance simple_unit : Simple (𝟙_ (FDRep ℂ G)) := by
  have (V : FDRep ℂ G) : Injective V := IsFiniteSemisimpleCategory.injective V
  refine simple_of_finrank_end_eq_one ℂ _ ?_
  have h0 : 𝟙 (𝟙_ (FDRep ℂ G)) ≠ 0 := fun h ↦ one_ne_zero (α := ℂ)
    (congrArg (fun m : 𝟙_ (FDRep ℂ G) ⟶ 𝟙_ (FDRep ℂ G) ↦ m.hom.hom.hom (1 : ℂ)) h)
  refine (finrank_eq_one_iff_of_ne_zero' _ h0).2 fun f ↦ ⟨f.hom.hom.hom (1 : ℂ), ?_⟩
  refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))
  exact mul_one (M := ℂ) (f.hom.hom.hom (1 : ℂ))

/-- A nontrivial simple representation has no invariant vectors. -/
theorem avgEnd_of_simple {S : FDRep ℂ G} [Simple S] (h : ¬ Nonempty (S ≅ 𝟙_ (FDRep ℂ G))) :
    avgEnd S = 0 := by
  by_contra h0
  have h1 : IsIso (avgEnd S) := isIso_of_hom_simple h0
  have h2 (g : G) : actionHom S g = 𝟙 S.V := by
    have h3 : (inv (avgEnd S)).hom ≫ (avgEnd S).hom = 𝟙 S.V :=
      congrArg Action.Hom.hom (IsIso.inv_hom_id (avgEnd S))
    rw [← Category.id_comp (actionHom S g), ← h3, Category.assoc, avgEnd_hom_actionHom]
  obtain ⟨v, hv⟩ : ∃ v : S.V, v ≠ 0 := by
    by_contra! h
    exact id_ne_zero S (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun v ↦ h v)))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  let f : S ⟶ 𝟙_ (FDRep ℂ G) := ⟨FGModuleCat.ofHom φ, fun g ↦ by
    change actionHom S g ≫ _ = _
    rw [h2]
    rfl⟩
  have hf : f ≠ 0 := fun h ↦ hφ (congrArg (fun m : S ⟶ 𝟙_ (FDRep ℂ G) ↦ m.hom.hom.hom v) h)
  have := isIso_of_hom_simple hf
  exact h ⟨asIso f⟩

end Average

/-! ### The invariant part of a bundle -/

section Bundles

open ContinuousBundle

variable {Y : Type v} [TopologicalSpace Y]

/-- The fibre of a bundle on a space with trivial action is a representation. -/
def fibreRep (E : ContinuousBundle G (TrivialGSpace G Y)) (y : TrivialGSpace G Y) : FDRep ℂ G where
  V := E.family.obj (ActionCategory.objEquiv G (TrivialGSpace G Y) y)
  ρ := {
    toFun := fun g ↦ .of (E.family.map (Functor.Elements.homMk g rfl))
    map_one' := by
      refine congrArg End.of ?_
      exact E.family.map_id _
    map_mul' := fun g h ↦ by
      refine congrArg End.of ?_
      exact E.family.map_comp (Functor.Elements.homMk h rfl) (Functor.Elements.homMk g rfl) }

/-- The value of a morphism of bundles, as a homomorphism of representations. -/
def fibreHom {E F : ContinuousBundle G (TrivialGSpace G Y)} (u : E ⟶ F) (y : TrivialGSpace G Y) :
    fibreRep E y ⟶ fibreRep F y where
  hom := onFibre u y
  comm g := u.val.naturality (Functor.Elements.homMk g rfl)

variable [Finite G]

/-- The average over the group, as an endomorphism of a bundle on a space with trivial action. -/
def avgBundle (E : ContinuousBundle G (TrivialGSpace G Y)) : E ⟶ E :=
  E.inclusion ≫ (trivial G _).map (avgEnd E.ambient) ≫ E.projection

theorem fibreHom_avgBundle (E : ContinuousBundle G (TrivialGSpace G Y)) (y : TrivialGSpace G Y) :
    fibreHom (avgBundle E) y = avgEnd (fibreRep E y) := by
  have h1 : fibreHom E.inclusion y ≫ fibreHom E.projection y = 𝟙 _ :=
    Action.Hom.ext (congrArg (fun m ↦ onFibre (X := TrivialGSpace G Y) m y) E.inclusion_projection)
  refine Eq.trans (b := fibreHom E.inclusion y ≫ avgEnd E.ambient ≫ fibreHom E.projection y) rfl ?_
  refine Eq.trans (b := fibreHom E.inclusion y ≫ fibreHom E.projection y ≫ avgEnd _)
    (congrArg _ (avgEnd_naturality (V := E.ambient) (fibreHom E.projection y))) ?_
  rw [← Category.assoc, h1, Category.id_comp]

theorem avgBundle_naturality {E F : ContinuousBundle G (TrivialGSpace G Y)} (u : E ⟶ F) :
    avgBundle E ≫ u = u ≫ avgBundle F := by
  refine hom_ext_onFibre fun y ↦ congrArg (fun m : fibreRep E y ⟶ fibreRep F y ↦ m.hom)
    (?_ : fibreHom (avgBundle E) y ≫ fibreHom u y = fibreHom u y ≫ fibreHom (avgBundle F) y)
  rw [fibreHom_avgBundle, fibreHom_avgBundle, avgEnd_naturality]

theorem avgBundle_idem (E : ContinuousBundle G (TrivialGSpace G Y)) :
    avgBundle E ≫ avgBundle E = avgBundle E := by
  refine hom_ext_onFibre fun y ↦ congrArg (fun m : fibreRep E y ⟶ fibreRep E y ↦ m.hom)
    (?_ : fibreHom (avgBundle E) y ≫ fibreHom (avgBundle E) y = fibreHom (avgBundle E) y)
  rw [fibreHom_avgBundle, avgEnd_idem]

variable (G Y) in
/-- **The invariant part**, as an additive map `K_G(Y) → K_G(Y)` for a space `Y` with trivial
action. -/
def invariantK : ContinuousK G (TrivialGSpace G Y) →+ ContinuousK G (TrivialGSpace G Y) :=
  SplitK0.lift (SplitK0.imageInvariant avgBundle avgBundle_naturality avgBundle_idem)

theorem invariantK_of (E : ContinuousBundle G (TrivialGSpace G Y)) :
    invariantK G Y (SplitK0.of E) =
      SplitK0.of (SplitK0.idemImage (avgBundle E) (avgBundle_idem E)) :=
  SplitK0.lift_of _ _

theorem invariantK_of_id {E : ContinuousBundle G (TrivialGSpace G Y)} (h : avgBundle E = 𝟙 E) :
    invariantK G Y (SplitK0.of E) = SplitK0.of E :=
  (invariantK_of E).trans (SplitK0.of_idemImage _ (Category.id_comp (𝟙 E))
    ((Category.id_comp (𝟙 E)).trans h.symm))

theorem invariantK_of_zero {E : ContinuousBundle G (TrivialGSpace G Y)} (h : avgBundle E = 0) :
    invariantK G Y (SplitK0.of E) = 0 := by
  refine (invariantK_of E).trans ((SplitK0.of_idemImage
    (Y := (0 : ContinuousBundle G (TrivialGSpace G Y))) _
    (i := 0) (p := 0) (Limits.HasZeroObject.from_zero_ext _ _) ?_).trans ?_)
  · rw [comp_zero, h]
  · exact SplitK0.of_eq_zero_of_isZero (isZero_zero _)

omit [Finite G] in
theorem smul_inflateK_of (V : FDRep ℂ G) (Q : ContinuousBundle Unit (TrivialGSpace Unit Y)) :
    (SplitK0.of V : repRing ℂ G) • inflateK G Y (SplitK0.of Q) =
      SplitK0.of ((trivial G (TrivialGSpace G Y)).obj V ⊗ (inflateFunctor G Y).obj Q) :=
  (Algebra.smul_def _ _).trans <|
    (congrArg₂ (· * ·) (productBundleK_of G _ V) (inflateK_of G Y Q)).trans
      (SplitK0.of_mul_of _ _)

theorem onFibre_avgBundle_tensor (V : FDRep ℂ G)
    (Q : ContinuousBundle Unit (TrivialGSpace Unit Y)) (y : TrivialGSpace G Y) :
    onFibre (avgBundle ((trivial G (TrivialGSpace G Y)).obj V ⊗ (inflateFunctor G Y).obj Q)) y =
      (avgEnd V).hom ▷ (fibreRep ((inflateFunctor G Y).obj Q) y).V := by
  let E := (trivial G (TrivialGSpace G Y)).obj V ⊗ (inflateFunctor G Y).obj Q
  let W := (fibreRep ((inflateFunctor G Y).obj Q) y).V
  have h1 : onFibre (avgBundle E) y = (avgEnd (fibreRep E y)).hom :=
    congrArg Action.Hom.hom (fibreHom_avgBundle E y)
  refine h1.trans (avgEnd_tensor (S := V) (W := W) (ρ := Action.ρ (fibreRep E y)) fun g ↦ ?_)
  refine Eq.trans (b := actionHom V g ⊗ₘ 𝟙 W) ?_ (MonoidalCategory.tensorHom_id _ _)
  exact congrArg (actionHom V g ⊗ₘ ·) (Q.family.map_id _)

theorem invariantK_smul_of_avgEnd_eq_id {V : FDRep ℂ G} (h : avgEnd V = 𝟙 V) (a : ComplexK Y) :
    invariantK G Y ((SplitK0.of V : repRing ℂ G) • inflateK G Y a) =
      (SplitK0.of V : repRing ℂ G) • inflateK G Y a := by
  have key (Q : ContinuousBundle Unit (TrivialGSpace Unit Y)) :
      invariantK G Y ((SplitK0.of V : repRing ℂ G) • inflateK G Y (SplitK0.of Q)) =
        (SplitK0.of V : repRing ℂ G) • inflateK G Y (SplitK0.of Q) := by
    rw [smul_inflateK_of]
    refine invariantK_of_id (hom_ext_onFibre fun y ↦ (onFibre_avgBundle_tensor V Q y).trans ?_)
    rw [h]
    exact MonoidalCategory.id_whiskerRight _ _
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub a
  rw [map_sub, smul_sub, map_sub, key, key]

theorem invariantK_smul_of_avgEnd_eq_zero {V : FDRep ℂ G} (h : avgEnd V = 0) (a : ComplexK Y) :
    invariantK G Y ((SplitK0.of V : repRing ℂ G) • inflateK G Y a) = 0 := by
  have key (Q : ContinuousBundle Unit (TrivialGSpace Unit Y)) :
      invariantK G Y ((SplitK0.of V : repRing ℂ G) • inflateK G Y (SplitK0.of Q)) = 0 := by
    rw [smul_inflateK_of]
    refine invariantK_of_zero (hom_ext_onFibre fun y ↦ (onFibre_avgBundle_tensor V Q y).trans ?_)
    rw [h]
    exact MonoidalPreadditive.zero_whiskerRight
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub a
  rw [map_sub, smul_sub, map_sub, key, key, sub_zero]

/-- **The invariant part of an isotypic bundle.** For a simple representation `S` and a bundle with
trivial action the invariant part of the tensor product is the bundle, if `S` is trivial, and zero
otherwise. -/
theorem invariantK_smul_inflateK (S : FDRep ℂ G) [Simple S] (a : ComplexK Y) :
    invariantK G Y ((SplitK0.of S : repRing ℂ G) • inflateK G Y a) =
      if Nonempty (S ≅ 𝟙_ (FDRep ℂ G)) then inflateK G Y a else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    have h4 : (SplitK0.of S : repRing ℂ G) = 1 := (SplitK0.of_congr e).trans SplitK0.one_def.symm
    have h5 : avgEnd S = 𝟙 S := by
      have h6 : avgEnd (𝟙_ (FDRep ℂ G)) = 𝟙 _ := avgEnd_of_trivial fun g ↦ rfl
      rw [← cancel_mono e.hom, avgEnd_naturality, h6, Category.comp_id, Category.id_comp]
    rw [invariantK_smul_of_avgEnd_eq_id h5, h4, one_smul]
  · exact invariantK_smul_of_avgEnd_eq_zero (avgEnd_of_simple h) a

end Bundles

end TopComb.BurnsideRing
