module

public import TopComb.CechBorel.FibreAction
public import TopComb.CechBorel.GysinSequence

@[expose] public section

/-!
# Translations in the Gysin sequences of a cyclic group

Let `G` be a finite group and `V = (G → M)` the coinduced module. The map `λ_g : V → V`,
`(λ_g φ)(h) = φ(g h)`, commutes with the action of `G`, and under Shapiro's isomorphism
`Ȟⁿ_G(X, A; V) ≅ Ȟⁿ(X, A; M)` it corresponds to the map `g^*` of the translation `x ↦ g x`
(`CechBorel.leftTranslation_shapiroIso`). For a group of prime order `p` this determines two
composites in the Gysin sequences:

* `CechBorel.toCech_finiteTransfer`: the transfer `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ_G(X, A; ℤ_p)` followed by the
  restriction to the fibre is `∑_g g^*`;
* `CechBorel.kernelToCech_diffToKernel`: the composite
  `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ_G(X, A; I) → Ȟⁿ(X, A; ℤ_p)` is `g^* − 1`.

These are used for Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.2.2
(p. 376) and Theorem VII.9.1 (p. 416).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

universe u v

section Translation

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {R : Type v} [CommRing R] {M M' : ModuleCat.{max u v} R} {A : Set X}
  {ρ : Representation R G M}

/-- **Translations with coefficients in a representation**: the map along the trivial homomorphism
`1 → G` induced by `x ↦ g x` and `φ : M → M'` is the map induced by the identity of the space and
`φ ∘ g`. -/
theorem cohomologyInMap_smul_eq_coeff (g : G) (hA : A ⊆ (g • ·) ⁻¹' A)
    (φ φ' : CoeffHom (1 : PUnit.{1} →* G) ρ (trivialCoeff PUnit.{1} M'))
    (h : ∀ m, φ'.toLinearMap m = φ.toLinearMap (ρ g m)) (n : ℕ) :
    cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (g • · : X → X)) (continuous_const_smul g)
        (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) hA φ n =
      cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
        φ' n := by
  classical
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : PUnit.{1} →* G))
    (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) 𝒰
  have hp' : IsBorelProjection (1 : PUnit.{1} →* G) (g • · : X → X) _ 𝒰 fun V => g • p V :=
    ⟨fun V x hx => Set.smul_mem_smul_set (hp.isProjectionAlong V hx), fun u V => by
      rw [hp.map_smul u V, MonoidHom.one_apply, one_smul, one_smul]⟩
  refine (toCohomologyIn_cohomologyInMap _ _ hp' _ _ _ n).trans
    (Eq.trans (congrArg (· ≫ _) ?_) (toCohomologyIn_cohomologyInMap _ _ hp _ _ _ n).symm)
  have hf : ∀ (u : PUnit.{1}) w, g • Prod.map p (1 : PUnit.{1} →* G) (u • w) =
      (1 : PUnit.{1} →* G) u • g • Prod.map p (1 : PUnit.{1} →* G) w := fun u w => by
    exact (congrArg (g • ·) ((hp.map_borelVertex_smul u w).trans (one_smul G _))).trans
      (one_smul G _).symm
  have hc : ∀ {D : Set X}, D ⊆ (g • ·) ⁻¹' D → Contiguous (Prod.map (fun V => g • p V)
      (1 : PUnit.{1} →* G)) (fun w => g • Prod.map p (1 : PUnit.{1} →* G) w) (borelNerve _ D)
        (borelNerve 𝒰 D) := fun hD => contiguous_borelNerve fun s hs => by
    obtain ⟨-, x, hx, h⟩ := hs
    exact ⟨g • x, hD hx, fun w hw => ⟨hp'.isProjectionAlong w.1 (h w hw),
      hp'.isProjectionAlong w.1 (h w hw)⟩⟩
  have hr : ∀ {D : Set X}, D ⊆ (g • ·) ⁻¹' D → Carries (fun w => g • Prod.map p
      (1 : PUnit.{1} →* G) w) (borelNerve _ D) (borelNerve 𝒰 D) := fun hD _ hs =>
    let ⟨t, ht, h⟩ := hc hD hs
    ⟨t, ht, fun w hw => (h w hw).2⟩
  have hu : (Set.univ : Set X) ⊆ (g • ·) ⁻¹' Set.univ := fun _ _ => trivial
  refine (tupleCohomologyMap_eq_of_contiguous _ hf _ _ (hr hu) (hr hA)
    (hc hu) (hc hA) _ _ n).trans ?_
  refine congrArg (HomologicalComplex.homologyMap · n) (HomologicalComplex.hom_ext _ _ fun m =>
    ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (funext fun w => ?_)))
  exact (congrArg φ.toLinearMap (cochains_smul (show cochains _ _ _ m from c) g rfl)).trans
    (h _).symm

end Translation

section Coinduced

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {R : Type v} [CommRing R] {A : Set X}

variable (M : ModuleCat.{max u v} R) in
/-- **The translation of functions on the left**, `(λ_g φ)(h) = φ(g h)`. -/
def leftTranslation (g : G) :
    CoeffHom (MonoidHom.id G) (coinduced.{u} G M) (coinduced.{u} G M) :=
  ⟨LinearMap.funLeft R M (g * ·), fun k φ => funext fun h =>
    congrArg (φ : G → M) (mul_assoc g h k)⟩

variable [Finite G] [T2Space X] (M : ModuleCat.{max u v} R)

/-- **Left translations of the coefficients are translations of the space** under Shapiro's
isomorphism. -/
theorem leftTranslation_shapiroIso (hA : ∀ g : G, g • A ⊆ A) (g : G) (n : ℕ)
    (x : cohomology (G := G) A (coinduced G M) n) :
    (shapiroIso A hA M n).hom.hom
        ((coeffCohomologyMap Set.univ A (leftTranslation M g) n).hom x) =
      (smulCohomologyMap M n hA g).hom ((shapiroIso A hA M n).hom.hom x) := by
  have hg := subset_preimage_smul hA g
  have h₀ : coeffCohomologyMap Set.univ A (leftTranslation M g) n ≫
      cohomologyInMap (1 : PUnit.{1} →* G) (f := (id : X → X)) continuous_id
        smul_eq_one_smul (subset_refl Set.univ) (subset_refl A) (evalOne G M PUnit.{1}) n =
      cohomologyInMap (1 : PUnit.{1} →* G) (f := (id : X → X)) continuous_id
        smul_eq_one_smul (subset_refl Set.univ) (subset_refl A) (evalOne G M PUnit.{1}) n ≫
      cohomologyInMap (MonoidHom.id PUnit.{1}) (continuous_const_smul g) (fun _ _ => rfl)
        (Set.subset_univ _) hg (CoeffHom.id (trivialCoeff PUnit.{1} M)) n := by
    rw [← cohomologyInMap_eq_coeffCohomologyMap]
    refine (cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G) continuous_id
      smul_eq_one_smul continuous_id (fun _ _ => rfl) continuous_id smul_eq_one_smul
      subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl (leftTranslation M g)
      (evalOne G M PUnit.{1}) n).symm.trans ?_
    refine Eq.trans ?_ (cohomologyInMap_comp (α := MonoidHom.id PUnit.{1})
      (β := (1 : PUnit.{1} →* G))
      (f := (g • · : X → X)) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ)
      (A'' := Set.univ) (B := A) (B' := A) (B'' := A) (continuous_const_smul g) (fun _ _ => rfl)
      continuous_id smul_eq_one_smul (continuous_const_smul g)
      (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) hg
      subset_rfl subset_rfl (fun _ _ => trivial) hg (evalOne G M PUnit.{1})
      (CoeffHom.id _) n)
    refine (cohomologyInMap_smul_eq_coeff g hg _ _ (fun φ => ?_) n).symm
    exact congrArg (φ : G → M) ((mul_one g).trans (one_mul g).symm)
  have h₁ := trivialGroupIso_naturality (M := M) (A := A) (continuous_const_smul g) hg n
  have e : coeffCohomologyMap Set.univ A (leftTranslation M g) n ≫ (shapiroIso A hA M n).hom =
      (shapiroIso A hA M n).hom ≫ smulCohomologyMap M n hA g := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    exact (Category.assoc _ _ _).symm
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

end Coinduced

section Additive

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R] {A B : Set X} {M M' : ModuleCat.{max u v} R} {ρ : Representation R G M}
  {ρ' : Representation R G M'}

/-- **Maps of coefficients are additive in the coefficients.** -/
theorem coeffCohomologyMap_add_apply (φ ψ χ : CoeffHom (MonoidHom.id G) ρ ρ')
    (h : χ.toLinearMap = φ.toLinearMap + ψ.toLinearMap) (n : ℕ) (x : cohomologyIn A B ρ n) :
    (coeffCohomologyMap A B χ n).hom x =
      (coeffCohomologyMap A B φ n).hom x + (coeffCohomologyMap A B ψ n).hom x := by
  have key : coeffCohomologyMap A B χ n =
      coeffCohomologyMap A B φ n + coeffCohomologyMap A B ψ n := by
    refine cohomologyIn_hom_ext fun 𝒰 => ?_
    rw [Preadditive.comp_add, toCohomologyIn_coeffCohomologyMap, toCohomologyIn_coeffCohomologyMap,
      toCohomologyIn_coeffCohomologyMap, ← Preadditive.add_comp]
    refine congrArg (· ≫ _) ((congrArg (HomologicalComplex.homologyMap · n) ?_).trans
      (HomologicalComplex.homologyMap_add _ _ n))
    refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun c =>
      Subtype.ext (funext fun w => ?_))
    exact LinearMap.congr_fun h _
  rw [key]
  rfl

/-- The zero map of the coefficients induces zero. -/
theorem coeffCohomologyMap_zero_apply (χ : CoeffHom (MonoidHom.id G) ρ ρ')
    (h : χ.toLinearMap = 0) (n : ℕ) (x : cohomologyIn A B ρ n) :
    (coeffCohomologyMap A B χ n).hom x = 0 :=
  left_eq_add.1 (coeffCohomologyMap_add_apply χ χ χ (by rw [h, add_zero]) n x)

/-- The identity of the coefficients induces the identity. -/
theorem coeffCohomologyMap_id_apply (n : ℕ) (x : cohomologyIn A B ρ n) :
    (coeffCohomologyMap A B (CoeffHom.id ρ) n).hom x = x := by
  rw [← cohomologyInMap_eq_coeffCohomologyMap, cohomologyInMap_id]
  rfl

/-- **Finite sums of maps of coefficients.** -/
theorem coeffCohomologyMap_sum_apply {ι : Type*} (s : Finset ι)
    (φ : ι → CoeffHom (MonoidHom.id G) ρ ρ') (χ : CoeffHom (MonoidHom.id G) ρ ρ')
    (h : χ.toLinearMap = ∑ i ∈ s, (φ i).toLinearMap) (n : ℕ) (x : cohomologyIn A B ρ n) :
    (coeffCohomologyMap A B χ n).hom x = ∑ i ∈ s, (coeffCohomologyMap A B (φ i) n).hom x := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty => exact (coeffCohomologyMap_zero_apply χ h n x).trans Finset.sum_empty.symm
  | insert i s hi ih =>
    let ψ : CoeffHom (MonoidHom.id G) ρ ρ' := ⟨∑ i ∈ s, (φ i).toLinearMap, fun g m => by
      rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => (φ i).map_smul' g m⟩
    rw [Finset.sum_insert hi, ← ih ψ rfl]
    exact coeffCohomologyMap_add_apply _ _ _ (h.trans (Finset.sum_insert hi)) n x

end Additive

end TopComb.CechBorel
