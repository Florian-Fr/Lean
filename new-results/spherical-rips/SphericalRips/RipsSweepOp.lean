import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
import TauCeti.AlgebraicTopology.Singular.CrossProduct

/-!
# The rotation sweep

Let a space `T` act on a space `X` through a continuous map `act : X × T → X`, written
`(x, k) ↦ k • x`, and let `κ ∈ H₁(T)`. The **sweep** of a class `x ∈ Hₚ(X)` is

`S(x) = act_* (x × κ) ∈ Hₚ₊₁(X)`,

the image of the cross product with `κ` (`SphericalRips.Sweep.sweep`). For a subset `B ⊆ X` with
`act (B × T) ⊆ B` the relative cross product gives the **relative sweep**
`S : Hₚ(X, B) → Hₚ₊₁(X, B)` (`SphericalRips.Sweep.sweepRel`). The manuscript (Section "The
rotation sweep") sweeps along a full rotation `γ` about an axis; the formalization takes `T = K`,
the group of rotations about the pole, and `κ = [K]` its fundamental class. In the proof of
`prop:Y9hom` the sweep of the boundary sphere `∂P_s` of the stack fibre is `∂₄` of three times a
generator of `H₄(Y⁽⁹⁾, Y⁽⁹⁾₀) ≅ ℤ/6`.

The cross products land in homology with coefficients `ℤ ⊗ ℤ`, identified with `ℤ` by the left
unitor (`SphericalRips.Sweep.coefRel`, `SphericalRips.Sweep.coefAbs`).

* `SphericalRips.Sweep.sweepRel_naturality`, `SphericalRips.Sweep.sweep_naturality`: the sweep
  commutes with equivariant maps (of pairs);
* `SphericalRips.Sweep.sweepRel_relπ`: it commutes with `Hₚ(X) → Hₚ(X, B)`;
* `SphericalRips.Sweep.sweepRel_relMap`: the sweep of the image of a class under a map
  `σ : (D, S) → (X, B)` is the image of its cross product with `κ` under `(d, k) ↦ k • σ d`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace SphericalRips.Sweep

/-- Integral singular homology of a space. -/
abbrev HAbs (X : Type) [TopologicalSpace X] (p : ℕ) : ModuleCat.{0} ℤ :=
  (TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) p

/-- Integral singular homology of the pair `(X, B)`. -/
abbrev HRel {X : Type} [TopologicalSpace X] (B : Set X) (p : ℕ) : ModuleCat.{0} ℤ :=
  (TopPair.ofSubset (X := TopCat.of X) B).singularHomology (ModuleCat.of ℤ ℤ) p

/-- The map of relative homology induced by a continuous map of pairs. -/
abbrev relMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X} {B' : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f B B') (p : ℕ) : HRel B p ⟶ HRel B' p :=
  TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) (ModuleCat.of ℤ ℤ) p

/-- The map of absolute homology induced by a continuous map. -/
abbrev absMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (p : ℕ) :
    HAbs X p ⟶ HAbs Y p :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) p

/-- The map `Hₚ(X) → Hₚ(X, B)`. -/
abbrev relπ {X : Type} [TopologicalSpace X] (B : Set X) (p : ℕ) : HAbs X p ⟶ HRel B p :=
  (TopPair.ofSubset (X := TopCat.of X) B).singularHomologyπ (ModuleCat.of ℤ ℤ) p

/-! ### The coefficient identification `ℤ ⊗ ℤ ≅ ℤ` -/

section Coef

local notation "Zc" => ModuleCat.of ℤ ℤ

/-- The coefficient identification `ℤ ⊗ ℤ → ℤ` on relative homology. -/
def coefRel (P : TopPair.{0}) (n : ℕ) :
    P.singularHomology (Zc ⊗ Zc) n ⟶ P.singularHomology Zc n :=
  HomologicalComplex.homologyMap (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map
    (λ_ Zc).hom).app (TopPair.toSSetPair.obj P)) n

/-- The coefficient identification `ℤ ⊗ ℤ → ℤ` on the homology of a simplicial set. -/
def coefS (S : SSet.{0}) (n : ℕ) : S.homology (Zc ⊗ Zc) n ⟶ S.homology Zc n :=
  HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
    (λ_ Zc).hom).app S) n

/-- The coefficient identification `ℤ ⊗ ℤ → ℤ` on absolute homology. -/
abbrev coefAbs (Y : TopCat.{0}) (n : ℕ) :
    (TopCat.toSSet.obj Y).homology (Zc ⊗ Zc) n ⟶ (TopCat.toSSet.obj Y).homology Zc n :=
  coefS (TopCat.toSSet.obj Y) n

instance isIso_coefRel (P : TopPair.{0}) (n : ℕ) : IsIso (coefRel P n) := by
  unfold coefRel
  infer_instance

@[reassoc]
theorem coefRel_naturality {P P' : TopPair.{0}} (f : P ⟶ P') (n : ℕ) :
    TopPair.singularHomologyMap f (Zc ⊗ Zc) n ≫ coefRel P' n =
      coefRel P n ≫ TopPair.singularHomologyMap f Zc n := by
  unfold coefRel
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map (λ_ Zc).hom).naturality
    (TopPair.toSSetPair.map f))

@[reassoc]
theorem coefAbs_naturality {Y Y' : TopCat.{0}} (f : Y ⟶ Y') (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map f) (Zc ⊗ Zc) n ≫ coefAbs Y' n =
      coefAbs Y n ≫ SSet.homologyMap (TopCat.toSSet.map f) Zc n := by
  unfold coefAbs coefS
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (λ_ Zc).hom).naturality
    (TopCat.toSSet.map f))

@[reassoc]
theorem coefS_π (P : TopPair.{0}) (n : ℕ) :
    coefS (TopPair.toSSetPair.obj P).right n ≫ P.singularHomologyπ Zc n =
      P.singularHomologyπ (Zc ⊗ Zc) n ≫ coefRel P n := by
  unfold coefS coefRel
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n)
    (TopPair.singularChainComplexπ_coefficient_naturality P (λ_ Zc).hom)

end Coef

/-! ### The cross product with a class of `T` -/

variable {X X' T : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace T]
  (κ : HAbs T 1)

/-- `x ↦ φ (x ⊗ κ)`, as a linear map. -/
def tmulRight {R : Type} [CommRing R] {M N P : ModuleCat.{0} R} (φ : M ⊗ N ⟶ P) (κ : N) :
    M →ₗ[R] P :=
  φ.hom ∘ₗ (TensorProduct.mk R M N).flip κ

theorem tmulRight_apply {R : Type} [CommRing R] {M N P : ModuleCat.{0} R} (φ : M ⊗ N ⟶ P)
    (κ : N) (x : M) : tmulRight φ κ x = φ.hom (x ⊗ₜ[R] κ) := rfl

/-- The cross product `x ↦ x × κ`, `Hₚ(X) → Hₚ₊₁(X × T)`. -/
def crossK (p : ℕ) : HAbs X p →ₗ[ℤ] HAbs (X × T) (p + 1) :=
  (coefAbs (TopCat.of (X × T)) (p + 1)).hom ∘ₗ tmulRight (TopCat.singularHomologyCross
    (TopCat.of X) (TopCat.of T) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl) κ

theorem crossK_apply (p : ℕ) (x : HAbs X p) :
    crossK κ p x = (coefAbs (TopCat.of (X × T)) (p + 1)).hom
      ((TopCat.singularHomologyCross (TopCat.of X) (TopCat.of T) (ModuleCat.of ℤ ℤ)
        (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl).hom (x ⊗ₜ[ℤ] κ)) := rfl

/-- The relative cross product `x ↦ x × κ`, `Hₚ(X, B) → Hₚ₊₁(X × T, B × T)`. -/
def crossRelK (B : Set X) (p : ℕ) :
    HRel B p →ₗ[ℤ] HRel (Prod.fst ⁻¹' B : Set (X × T)) (p + 1) :=
  (coefRel (TopPair.ofSubset (X := TopCat.of (X × T)) (Prod.fst ⁻¹' B)) (p + 1)).hom ∘ₗ
    tmulRight (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of T) B (ModuleCat.of ℤ ℤ)
      (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl) κ

theorem crossRelK_apply (B : Set X) (p : ℕ) (x : HRel B p) :
    crossRelK κ B p x = (coefRel (TopPair.ofSubset (X := TopCat.of (X × T)) (Prod.fst ⁻¹' B))
      (p + 1)).hom ((TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of T) B
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl).hom (x ⊗ₜ κ)) := rfl

/-- The product of a continuous map with the identity of `T`. -/
abbrev prodId (f : C(X, X')) : C(X × T, X' × T) := f.prodMap (ContinuousMap.id T)

theorem mapsTo_prodId {B : Set X} {B' : Set X'} {f : C(X, X')} (hf : Set.MapsTo f B B') :
    Set.MapsTo (prodId (T := T) f) (Prod.fst ⁻¹' B) (Prod.fst ⁻¹' B') :=
  fun _ h ↦ hf h

/-- **Naturality of the relative cross product** in maps of pairs of the first factor. -/
theorem crossRelK_naturality {B : Set X} {B' : Set X'} (f : C(X, X')) (hf : Set.MapsTo f B B')
    (p : ℕ) (x : HRel B p) :
    (relMap (prodId (T := T) f) (mapsTo_prodId hf) (p + 1)).hom (crossRelK κ B p x) =
      crossRelK κ B' p ((relMap f hf p).hom x) := by
  have hnat := TopCat.singularHomologyCrossRel_naturality (TopCat.of X) (TopCat.of T) B
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl (TopCat.ofHom f) hf (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at hnat
  have h := congrArg (fun φ ↦ (coefRel (TopPair.ofSubset (X := TopCat.of (X' × T))
    (Prod.fst ⁻¹' B')) (p + 1)).hom (φ.hom (x ⊗ₜ[ℤ] κ))) hnat
  have hc := congrArg (fun φ ↦ φ.hom ((TopCat.singularHomologyCrossRel (TopCat.of X)
    (TopCat.of T) B (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl).hom (x ⊗ₜ[ℤ] κ)))
    (coefRel_naturality (TopPair.ofSubsetMap (TopCat.ofHom (prodId (T := T) f))
      (mapsTo_prodId hf)) (p + 1))
  exact hc.symm.trans h.symm

/-- `Hₚ(X) → Hₚ(X, B)` commutes with the cross product with `κ`. -/
theorem crossRelK_relπ (B : Set X) (p : ℕ) (x : HAbs X p) :
    (relπ (Prod.fst ⁻¹' B : Set (X × T)) (p + 1)).hom (crossK κ p x) =
      crossRelK κ B p ((relπ B p).hom x) := by
  have h := congrArg (fun φ ↦ (coefRel (TopPair.ofSubset (X := TopCat.of (X × T))
    (Prod.fst ⁻¹' B)) (p + 1)).hom (φ.hom (x ⊗ₜ[ℤ] κ)))
    (TopCat.singularHomologyCross_comp_singularHomologyπ (TopCat.of X) (TopCat.of T) B
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl)
  have hc := congrArg (fun φ ↦ φ.hom ((TopCat.singularHomologyCross (TopCat.of X)
    (TopCat.of T) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl).hom (x ⊗ₜ[ℤ] κ)))
    (coefS_π (TopPair.ofSubset (X := TopCat.of (X × T)) (Prod.fst ⁻¹' B)) (p + 1))
  exact hc.trans h

/-! ### The sweep -/

/-- **The sweep** `S(x) = act_* (x × κ)`, `Hₚ(X) → Hₚ₊₁(X)`. -/
def sweep (act : C(X × T, X)) (p : ℕ) : HAbs X p →ₗ[ℤ] HAbs X (p + 1) :=
  (absMap act (p + 1)).hom ∘ₗ crossK κ p

/-- **The relative sweep** `S(x) = act_* (x × κ)`, `Hₚ(X, B) → Hₚ₊₁(X, B)`, for `B` invariant
under the action. -/
def sweepRel (act : C(X × T, X)) (B : Set X) (hB : Set.MapsTo act (Prod.fst ⁻¹' B) B)
    (p : ℕ) : HRel B p →ₗ[ℤ] HRel B (p + 1) :=
  (relMap act hB (p + 1)).hom ∘ₗ crossRelK κ B p

theorem sweepRel_apply (act : C(X × T, X)) (B : Set X) (hB : Set.MapsTo act (Prod.fst ⁻¹' B) B)
    (p : ℕ) (x : HRel B p) :
    sweepRel κ act B hB p x = (relMap act hB (p + 1)).hom (crossRelK κ B p x) := rfl

/-- **The sweep of the image of a class.** If `Ψ (d, k) = act (σ d, k)`, then the sweep of
`σ_* w` is `Ψ_* (w × κ)`. -/
theorem sweepRel_relMap {D : Type} [TopologicalSpace D] {S : Set D} (act : C(X × T, X))
    {B : Set X} (hB : Set.MapsTo act (Prod.fst ⁻¹' B) B) (σ : C(D, X)) (hσ : Set.MapsTo σ S B)
    (Ψ : C(D × T, X)) (hΨ : ∀ d k, Ψ (d, k) = act (σ d, k))
    (hΨS : Set.MapsTo Ψ (Prod.fst ⁻¹' S) B) (p : ℕ) (w : HRel S p) :
    sweepRel κ act B hB p ((relMap σ hσ p).hom w) = (relMap Ψ hΨS (p + 1)).hom
      (crossRelK κ S p w) := by
  rw [sweepRel_apply, ← crossRelK_naturality]
  have hcomp : relMap (prodId (T := T) σ) (mapsTo_prodId hσ) (p + 1) ≫ relMap act hB (p + 1) =
      relMap Ψ hΨS (p + 1) := by
    rw [← TopPair.singularHomologyMap_comp]
    congr 1
    exact TopPair.hom_ext_of_fst _ (by ext ⟨d, k⟩; exact (hΨ d k).symm)
  exact congrArg (fun φ ↦ φ.hom (crossRelK κ S p w)) hcomp

/-- **The sweep commutes with equivariant maps of pairs.** -/
theorem sweepRel_naturality (act : C(X × T, X)) (act' : C(X' × T, X')) {B : Set X}
    {B' : Set X'} (hB : Set.MapsTo act (Prod.fst ⁻¹' B) B)
    (hB' : Set.MapsTo act' (Prod.fst ⁻¹' B') B') (f : C(X, X')) (hf : Set.MapsTo f B B')
    (hfa : ∀ x k, f (act (x, k)) = act' (f x, k)) (p : ℕ) (x : HRel B p) :
    (relMap f hf (p + 1)).hom (sweepRel κ act B hB p x) =
      sweepRel κ act' B' hB' p ((relMap f hf p).hom x) := by
  rw [sweepRel_relMap κ act' hB' f hf (f.comp act) (fun d k ↦ hfa d k)
    (fun y hy ↦ hf (hB hy)), sweepRel_apply]
  have hcomp : relMap act hB (p + 1) ≫ relMap f hf (p + 1) =
      relMap (f.comp act) (fun y hy ↦ hf (hB hy)) (p + 1) := by
    rw [← TopPair.singularHomologyMap_comp]
    rfl
  exact congrArg (fun φ ↦ φ.hom (crossRelK κ B p x)) hcomp

/-- **The sweep commutes with `Hₚ(X) → Hₚ(X, B)`.** -/
theorem sweepRel_relπ (act : C(X × T, X)) (B : Set X) (hB : Set.MapsTo act (Prod.fst ⁻¹' B) B)
    (p : ℕ) (x : HAbs X p) :
    (relπ B (p + 1)).hom (sweep κ act p x) = sweepRel κ act B hB p ((relπ B p).hom x) := by
  rw [sweepRel_apply, ← crossRelK_relπ]
  exact congrArg (fun φ ↦ φ.hom (crossK κ p x))
    (TopPair.singularHomologyπ_naturality (TopPair.ofSubsetMap (TopCat.ofHom act) hB)
      (ModuleCat.of ℤ ℤ) (p + 1))

/-- **The sweep commutes with equivariant maps.** -/
theorem sweep_naturality (act : C(X × T, X)) (act' : C(X' × T, X')) (f : C(X, X'))
    (hfa : ∀ x k, f (act (x, k)) = act' (f x, k)) (p : ℕ) (x : HAbs X p) :
    (absMap f (p + 1)).hom (sweep κ act p x) = sweep κ act' p ((absMap f p).hom x) := by
  have hnat := TopCat.singularHomologyCross_naturality (C := ModuleCat.{0} ℤ)
    (TopCat.ofHom f) (𝟙 (TopCat.of T)) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl
  rw [CategoryTheory.Functor.map_id] at hnat
  have h := congrArg (fun φ ↦ (coefAbs (TopCat.of (X' × T)) (p + 1)).hom
    (φ.hom (x ⊗ₜ[ℤ] κ))) hnat
  have hc := congrArg (fun φ ↦ φ.hom ((TopCat.singularHomologyCross (TopCat.of X)
    (TopCat.of T) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl).hom (x ⊗ₜ[ℤ] κ)))
    (coefAbs_naturality (TopCat.ofHom (prodId (T := T) f)) (p + 1))
  have hcr : (absMap (prodId (T := T) f) (p + 1)).hom (crossK κ p x) =
      crossK κ p ((absMap f p).hom x) := hc.symm.trans h.symm
  have hcomp : absMap act (p + 1) ≫ absMap f (p + 1) =
      absMap (prodId (T := T) f) (p + 1) ≫ absMap act' (p + 1) := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 2
    ext ⟨y, k⟩
    exact hfa y k
  have := congrArg (fun φ ↦ φ.hom (crossK κ p x)) hcomp
  exact this.trans (congrArg (absMap act' (p + 1)).hom hcr)

end SphericalRips.Sweep
