module

public import TopComb.Mackey.OrdinaryTheory.OrbitThom
public import TopComb.Mackey.RelativeThom.OpenThom

/-!
# The relative Thom isomorphism of product bundles

Let `V` be a real normed space of finite dimension `r ≥ 2`, let `w` be a generator of
`Hʳ(V, V₀; K)`, `V₀ = V ∖ 0`, and let `A` be an open subset of a space `X`. The relative cup product
with the pull-back of `w` to `X × V` is an isomorphism

`Hᵖ(X, A; M) → Hᵖ⁺ʳ(X × V, A × V ∪ X × V₀; M)`

(`TopComb.bijective_relativeThom_prod`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set TopPair unitInterval TauCeti Module

universe u

namespace TopComb

open OpenDouble

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {V : Type u} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {r : ℕ}

omit [NormedSpace ℝ V] in
variable (V) in
/-- The set `X × V₀ ⊆ X × V`. -/
abbrev offZero (X : Type u) : Set (X × V) :=
  {x | x.2 ≠ 0}

/-- The pull-back of a class of `H^r(V, V₀)` to `X × V`. -/
def prodFibreClass (X : Type u) [TopologicalSpace X]
    (w : (ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) r) :
    (ofSubset (X := TopCat.of (X × V)) (offZero V X)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) r :=
  TopPair.singularCohomologyMap (ofSubsetMap (X := TopCat.of (X × V)) (Y := TopCat.of V)
    (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) fun _ hx => hx) r w

omit [NormedSpace ℝ V] in
theorem prodFibreClass_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (w : (ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) r) (φ : TopCat.of (X × V) ⟶ TopCat.of (Y × V))
    (hφ : ∀ x, φ x = (f x.1, x.2)) (h : MapsTo φ (offZero V X) (offZero V Y)) :
    TopPair.singularCohomologyMap (ofSubsetMap φ h) r (prodFibreClass Y w) =
      prodFibreClass X w := by
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  refine congrArg (fun f => TopPair.singularCohomologyMap f r w) ?_
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
  refine (ofSubsetMap_fst_apply _ _ _).trans (Eq.trans ?_ (ofSubsetMap_fst_apply _ _ x).symm)
  refine (congrArg Prod.snd (ofSubsetMap_fst_apply φ h x)).trans (congrArg Prod.snd (hφ x))

/-- The Thom isomorphism of a product bundle. -/
theorem bijective_pullbackCup_prodFibreClass (hV : 2 ≤ finrank ℝ V)
    (w : (ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) (finrank ℝ V))
    (hw : Submodule.span R {w} = ⊤) (X : Type u) [TopologicalSpace X] {p m : ℕ}
    (h : p + finrank ℝ V = m) :
    Function.Bijective ((ofSubset (X := TopCat.of (X × V)) (offZero V X)).pullbackCup M
      (TopCat.ofHom ContinuousMap.fst) _ p m h (prodFibreClass X w)) := by
  have h0 : (TopCat.ofHom ContinuousMap.fst : TopCat.of (X × V) ⟶ TopCat.of X) =
      prodThomPairProj X V := TopCat.ext fun x => (prodThomPairProj_apply V x).symm
  suffices H : Function.Bijective ((prodThomPair X V).pullbackCup M (prodThomPairProj X V) _ p m h
      (prodFibreClass X w)) by
    rw [← h0] at H
    exact H
  refine bijective_pullbackCup_prodThomPair (B := X) (F := V) M hV _ (fun b => ?_) h
  let ρ : prodThomPair X V ⟶ ofSubset (X := TopCat.of V) ({0}ᶜ : Set V) :=
    ofSubsetMap (X := TopCat.of (X × V)) (Y := TopCat.of V) (B := offZero V X)
      (B' := ({0}ᶜ : Set V)) (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (fun _ hx => hx)
  have h1 : prodThomPairFiberMap V b ≫ ρ = 𝟙 _ := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : V) => ?_)
    refine (ofSubsetMap_fst_apply _ _ _).trans ?_
    exact congrArg Prod.snd (prodThomPairFiberMap_fst_apply (F := V) b x)
  have h2 : TopPair.singularCohomologyMap (prodThomPairFiberMap V b) (finrank ℝ V)
      (prodFibreClass X w) = w := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    refine (congrArg (fun f => TopPair.singularCohomologyMap f _ w) h1).trans ?_
    exact ConcreteCategory.congr_hom (singularCohomologyMap_id _ _) w
  rw [h2, hw]

/-- The double of `X × V` along `U × V` is the product of the double of `X` with `V`. -/
def doubleProdHomeo {X : Type u} [TopologicalSpace X] (U : Set X) :
    Space ((ContinuousMap.fst : C(X × V, X)) ⁻¹' U) ≃ₜ Space U × V where
  toFun p := (⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2)
  invFun p := ⟨((p.1.1.1, p.2), p.1.1.2), p.1.2⟩
  continuous_toFun := by
    have h := continuous_val ((ContinuousMap.fst : C(X × V, X)) ⁻¹' U)
    exact ((h.fst.fst.prodMk h.snd).subtype_mk _).prodMk h.fst.snd
  continuous_invFun := by
    have h := (continuous_val U).comp (continuous_fst (X := Space U) (Y := V))
    exact Continuous.subtype_mk ((h.fst.prodMk continuous_snd).prodMk h.snd) _

/-- **The relative Thom isomorphism of a product bundle** over an open pair `(X, A)`. -/
theorem bijective_relativeThom_prod (hV : 2 ≤ finrank ℝ V)
    (w : (ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) (finrank ℝ V))
    (hw : Submodule.span R {w} = ⊤) {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsOpen A)
    (hZ : IsOpen (offZero V X)) {p m : ℕ} (h : p + finrank ℝ V = m) :
    Function.Bijective (relativeThom M (E := TopCat.of (X × V)) (B := TopCat.of X)
      (TopCat.ofHom ContinuousMap.fst) (A := A) hA hZ (prodFibreClass X w) p m h) := by
  refine bijective_relativeThom ContinuousMap.fst hA hZ _ h
    (bijective_pullbackCup_prodFibreClass hV w hw X h).1 ?_
  have h1 := bijective_pullbackCup_prodFibreClass (M := M) hV w hw (Space A) h
  let e := doubleProdHomeo (V := V) A
  let φ₀ := ofSubsetMap (X := TopCat.of (Space ((ContinuousMap.fst : C(X × V, X)) ⁻¹' A)))
    (Y := TopCat.of (Space A × V)) (B := over _ (offZero V X)) (B' := offZero V (Space A))
      (TopCat.ofHom e) fun _ hx => hx
  have hφ (x : Space ((ContinuousMap.fst : C(X × V, X)) ⁻¹' A)) :
      TopPair.Hom.fst φ₀ x = e x :=
    ofSubsetMap_fst_apply (X := TopCat.of (Space ((ContinuousMap.fst : C(X × V, X)) ⁻¹' A)))
      (Y := TopCat.of (Space A × V)) (TopCat.ofHom e) _ x
  let φ := ofSubsetIso (X := TopCat.of (Space ((ContinuousMap.fst : C(X × V, X)) ⁻¹' A)))
    (Y := TopCat.of (Space A × V)) (B := over _ (offZero V X)) (B' := offZero V (Space A)) e
      fun _ => Iff.rfl
  have hφ₀ : φ.hom = φ₀ := ofSubsetIso_hom ..
  have : IsIso φ₀ := hφ₀ ▸ inferInstance
  have h2 := (bijective_pullbackCup_iff_of_isIso (M := M) φ₀ (𝟙 (TopCat.of (Space A)))
    (g := doubleMap ContinuousMap.fst A) (g' := TopCat.ofHom ContinuousMap.fst)
      (TopCat.ext fun x => congrArg Prod.fst (hφ x)) h
      (prodFibreClass (Space A) w)).2 h1
  have h3 : TopPair.singularCohomologyMap φ₀ _ (prodFibreClass (Space A) w) =
      doubleClass (prodFibreClass X w) ((ContinuousMap.fst : C(X × V, X)) ⁻¹' A) := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans
      (Eq.trans ?_ (singularCohomologyMap_comp_apply _ _ _ _))
    refine congrArg (fun f => TopPair.singularCohomologyMap f _ w) ?_
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
    refine (ofSubsetMap_fst_apply _ _ _).trans (Eq.trans ?_ (ofSubsetMap_fst_apply _ _ _).symm)
    exact (congrArg Prod.snd (hφ x)).trans
      (congrArg Prod.snd (ofSubsetMap_fst_apply (fold _) _ x)).symm
  rw [h3] at h2
  exact h2

end TopComb
