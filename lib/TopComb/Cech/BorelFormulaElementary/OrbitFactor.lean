module

public import TopComb.Cech.BorelFormulaElementary.SubgroupShapiro
public import TopComb.CechBorel.OrbitSpace

@[expose] public section

/-!
# The orbit map of a factor in Čech–Borel cohomology

Let `C` and `D` be finite groups, `X` a paracompact Hausdorff space with an action of `C × D` and
`B ⊆ X` an invariant subset such that `C` acts freely outside `B`. The orbit space `X/C` is a
`D`-space, and for every representation `ρ` of `D` the projection `X → X/C` induces isomorphisms
`Ȟⁿ_D(X/C, B/C; ρ) ≅ Ȟⁿ_{C × D}(X, B; ρ)` (`CechBorel.bijective_orbitFactorMap`). For `D = 1` this
is `CechBorel.isIso_fromOrbits` (Bredon, *Introduction to Compact Transformation Groups*,
Proposition VII.1.1, p. 371).

**Proof.** For coefficients coinduced from the trivial group the left side is `Ȟⁿ(X/C, B/C; M)` by
Shapiro's lemma, the right side is `Ȟⁿ_C(X, B; M)` by Shapiro's lemma for the factor `C`, and the
two agree by the case `D = 1`. Every representation of `D` is contained in a coinduced one, and the
exact sequences of the coefficients give the general case by induction on the degree
(`CechBorel.bijective_pullbackMap_of_coinduced`).
-/

noncomputable section

open CategoryTheory Function TopComb.Smith TopComb.Cech
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Reduction

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {α : G₁ →* G₂} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {R : Type v} [CommRing R] {A : Set X}
  {B : Set Y} {f : X → Y}

/-- The identity of the coefficients, from a representation to its pullback along `α`. -/
def pullbackCoeff (α : G₁ →* G₂) {M : ModuleCat.{max u v} R} (ρ : Representation R G₂ M) :
    CoeffHom α ρ (MonoidHom.comp ρ α : Representation R G₁ M) :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

/-- The pullback along `α` of an equivariant map of coefficients. -/
def CoeffHom.pullback (α : G₁ →* G₂) {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₂ M₁}
    {ρ₂ : Representation R G₂ M₂} (φ : CoeffHom (MonoidHom.id G₂) ρ₁ ρ₂) :
    CoeffHom (MonoidHom.id G₁) (MonoidHom.comp ρ₁ α : Representation R G₁ M₁)
      (MonoidHom.comp ρ₂ α : Representation R G₁ M₂) :=
  ⟨φ.toLinearMap, fun g m => φ.map_smul' (α g) m⟩

theorem CoeffExact.pullback {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₂ M₁}
    {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₂ M₃}
    {i : CoeffHom (MonoidHom.id G₂) ρ₁ ρ₂} {q : CoeffHom (MonoidHom.id G₂) ρ₂ ρ₃}
    (h : CoeffExact i q) (α : G₁ →* G₂) : CoeffExact (i.pullback α) (q.pullback α) :=
  ⟨h.injective, h.exact, h.surjective⟩

/-- **The map of a map of pairs equivariant along `α`**, for a representation of `G₂` and its
pullback to `G₁`. -/
abbrev pullbackMap (hf : Continuous f) (hfe : ∀ (g : G₁) x, f (g • x) = α g • f x)
    (hAB : A ⊆ f ⁻¹' B) {M : ModuleCat.{max u v} R} (ρ : Representation R G₂ M) (n : ℕ) :
    cohomology (G := G₂) B ρ n ⟶
      cohomology (G := G₁) A (MonoidHom.comp ρ α : Representation R G₁ M) n :=
  cohomologyInMap α hf hfe (Set.subset_univ _) hAB (pullbackCoeff α ρ) n

variable (hf : Continuous f) (hfe : ∀ (g : G₁) x, f (g • x) = α g • f x) (hAB : A ⊆ f ⁻¹' B)

/-- Maps of spaces and changes of coefficients commute. -/
theorem pullbackMap_coeff {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₂ M₁}
    {ρ₂ : Representation R G₂ M₂} (φ : CoeffHom (MonoidHom.id G₂) ρ₁ ρ₂) (n : ℕ)
    (x : cohomology (G := G₂) B ρ₁ n) :
    (pullbackMap hf hfe hAB ρ₂ n).hom ((coeffCohomologyMap Set.univ B φ n).hom x) =
      (coeffCohomologyMap Set.univ A (φ.pullback α) n).hom
        ((pullbackMap hf hfe hAB ρ₁ n).hom x) := by
  have h₁ := cohomologyInMap_comp (α := α) (β := MonoidHom.id G₂)
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) hf hfe continuous_id
    (fun _ _ => rfl) hf hfe (Set.subset_univ Set.univ) hAB
    (subset_refl Set.univ) (subset_refl B) (Set.subset_univ Set.univ) hAB φ
    (pullbackCoeff α ρ₂) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id G₁) (β := α)
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) continuous_id
    (fun _ _ => rfl) hf hfe hf hfe (subset_refl Set.univ) (subset_refl A)
    (Set.subset_univ Set.univ) hAB (Set.subset_univ Set.univ) hAB (pullbackCoeff α ρ₁)
    (φ.pullback α) n
  rw [← cohomologyInMap_eq_coeffCohomologyMap, ← cohomologyInMap_eq_coeffCohomologyMap]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₁.symm.trans h₂)) x

/-- **Reduction to coinduced coefficients**: let `f : (X, A) → (Y, B)` be a map of pairs equivariant
along `α : G₁ → G₂`, with invariant `A` and `B`. If `f` induces bijections
`Ȟᵏ_{G₂}(Y, B; coind M) → Ȟᵏ_{G₁}(X, A; coind M)` for all `k ≤ n` and all modules `M`, `coind M` the
functions `G₂ → M`, it induces bijections `Ȟᵏ_{G₂}(Y, B; ρ) → Ȟᵏ_{G₁}(X, A; ρ)` for all `k ≤ n` and
all representations `ρ` of `G₂`. -/
theorem bijective_pullbackMap_of_coinduced (hA : ∀ g : G₁, g • A ⊆ A) (hB : ∀ g : G₂, g • B ⊆ B)
    {n : ℕ} (hc : ∀ (M : ModuleCat.{max u v} R) (k : ℕ), k ≤ n →
      Bijective (pullbackMap hf hfe hAB (coinduced.{u} G₂ M) k).hom) :
    ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M),
      Bijective (pullbackMap hf hfe hAB ρ n).hom := by
  have hu : ∀ {G : Type} [Group G] {Z : Type u} [MulAction G Z] (g : G),
      g • (Set.univ : Set Z) ⊆ Set.univ := fun _ => Set.subset_univ _
  have ex := fun {M : ModuleCat.{max u v} R} (ρ : Representation R G₂ M) =>
    (coeffExact_coindEmbedding ρ).pullback α
  have hδ : ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M) (k : ℕ)
      (z : cohomology (G := G₂) B (coindQuotient ρ) k),
      (pullbackMap hf hfe hAB ρ (k + 1)).hom
        ((coeffCohomologyConnecting Set.univ B (coeffExact_coindEmbedding ρ) hu hB k).hom z) =
      (coeffCohomologyConnecting Set.univ A (ex ρ) hu hA k).hom
        ((pullbackMap hf hfe hAB (coindQuotient ρ) k).hom z) := fun M ρ k z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (coeffCohomologyConnecting_naturality hf hfe
      (ex ρ) (coeffExact_coindEmbedding ρ) (Set.subset_univ _) hAB hu
      hA hu hB (pullbackCoeff α _) (pullbackCoeff α _) (pullbackCoeff α _) (fun _ => rfl)
      (fun _ => rfl) k)) z
  -- a class of `A` agrees with the image of a class of `B` in the coinduced coefficients
  have lift : ∀ k ≤ n, (∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M),
      Injective (pullbackMap hf hfe hAB ρ k).hom) →
        ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M)
          (y : cohomology (G := G₁) A (MonoidHom.comp ρ α : Representation R G₁ M) k),
            ∃ w : cohomology (G := G₂) B ρ k,
              (coeffCohomologyMap Set.univ A ((coindEmbedding ρ).pullback α) k).hom
                ((pullbackMap hf hfe hAB ρ k).hom w) =
                  (coeffCohomologyMap Set.univ A ((coindEmbedding ρ).pullback α) k).hom y := by
    intro k hk inj M ρ y
    obtain ⟨z, hz⟩ := (hc M k hk).2
      ((coeffCohomologyMap Set.univ A ((coindEmbedding ρ).pullback α) k).hom y)
    have hz₀ : (coeffCohomologyMap Set.univ B (coindProj ρ) k).hom z = 0 := by
      refine inj _ (coindQuotient ρ) ?_
      rw [pullbackMap_coeff, hz, map_zero]
      exact (exact_coeff_coeff (ex ρ) hu hA k).apply_apply_eq_zero y
    obtain ⟨w, rfl⟩ := (exact_coeff_coeff (coeffExact_coindEmbedding ρ) hu hB k z).1 hz₀
    exact ⟨w, (pullbackMap_coeff hf hfe hAB (coindEmbedding ρ) k w).symm.trans hz⟩
  have key : ∀ k ≤ n, ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M),
      Bijective (pullbackMap hf hfe hAB ρ k).hom := by
    intro k
    induction k with
    | zero =>
      intro hk
      have inj : ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M),
          Injective (pullbackMap hf hfe hAB ρ 0).hom := fun M ρ x x' hx =>
        injective_coeffCohomologyMap_zero _ (injective_coindEmbedding ρ)
          ((hc M 0 hk).1 (by rw [pullbackMap_coeff, pullbackMap_coeff, hx]))
      refine fun M ρ => ⟨inj M ρ, fun y => ?_⟩
      obtain ⟨w, hw⟩ := lift 0 hk inj M ρ y
      exact ⟨w, injective_coeffCohomologyMap_zero _ (ex ρ).injective hw⟩
    | succ k ih =>
      intro hk
      have ih := ih ((Nat.le_succ k).trans hk)
      have inj : ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G₂ M),
          Injective (pullbackMap hf hfe hAB ρ (k + 1)).hom := by
        refine fun M ρ => (injective_iff_map_eq_zero _).2 fun x hx => ?_
        have e := coeffExact_coindEmbedding ρ
        have hx₀ : (coeffCohomologyMap Set.univ B (coindEmbedding ρ) (k + 1)).hom x = 0 := by
          refine (hc M (k + 1) hk).1 ?_
          rw [pullbackMap_coeff, hx, map_zero, map_zero]
        obtain ⟨z, rfl⟩ := (exact_connecting_coeff e hu hB k x).1 hx₀
        rw [hδ] at hx
        obtain ⟨w, hw⟩ := (exact_coeff_connecting (ex ρ) hu hA k _).1 hx
        obtain ⟨w, rfl⟩ := (hc M k ((Nat.le_succ k).trans hk)).2 w
        rw [← pullbackMap_coeff] at hw
        obtain rfl := (ih _ _).1 hw
        exact (exact_coeff_connecting e hu hB k).apply_apply_eq_zero w
      refine fun M ρ => ⟨inj M ρ, fun y => ?_⟩
      obtain ⟨w, hw⟩ := lift (k + 1) hk inj M ρ y
      obtain ⟨c, hc'⟩ := (exact_connecting_coeff (ex ρ) hu hA k
        (y - (pullbackMap hf hfe hAB ρ (k + 1)).hom w)).1 (by rw [map_sub, hw, sub_self])
      obtain ⟨c, rfl⟩ := (ih _ _).2 c
      rw [← hδ] at hc'
      exact ⟨w + _, by rw [map_add, hc', add_sub_cancel]⟩
  exact key n le_rfl

end Reduction

section Factor

variable {C D : Type} [Group C] [Group D] {X : Type u} [TopologicalSpace X]
  [MulAction (C × D) X] [MulAction C X] (hX : ∀ (c : C) (x : X), c • x = ((c, 1) : C × D) • x)
  [MulAction D (MulAction.orbitRel.Quotient C X)] (hD : ∀ (d : D) (x : X),
    d • (Quotient.mk (MulAction.orbitRel C X) x) =
      Quotient.mk (MulAction.orbitRel C X) (((1, d) : C × D) • x))
  {R : Type v} [CommRing R]

omit [TopologicalSpace X] in
include hX hD in
/-- The projection `X → X/C` is equivariant along `C × D → D`. -/
theorem orbitFactor_smul (g : C × D) (x : X) :
    Quotient.mk (MulAction.orbitRel C X) (g • x) =
      MonoidHom.snd C D g • Quotient.mk (MulAction.orbitRel C X) x := by
  refine Eq.trans ?_ (hD g.2 x).symm
  refine Quotient.sound ⟨g.1, ?_⟩
  change g.1 • ((1, g.2) : C × D) • x = g • x
  rw [hX, smul_smul]
  exact congrArg (· • x) (Prod.ext (mul_one g.1) (one_mul g.2))

variable [Finite C] [Finite D] [ContinuousConstSMul (C × D) X] [ContinuousConstSMul C X]
  [ContinuousConstSMul D (MulAction.orbitRel.Quotient C X)] [ParacompactSpace X] [T2Space X]
  [T2Space (MulAction.orbitRel.Quotient C X)]

/-- **The orbit map of a factor**: let `X` be a paracompact Hausdorff space with an action of the
finite group `C × D`, and let `C` act freely outside the invariant set `B`. Then
`Ȟⁿ_D(X/C, B/C; ρ) → Ȟⁿ_{C × D}(X, B; ρ)` is bijective for every representation `ρ` of `D`. -/
theorem bijective_orbitFactorMap (B : Set X) (hB : ∀ g : C × D, g • B ⊆ B)
    (hB' : ∀ d : D, d • (Quotient.mk (MulAction.orbitRel C X) '' B) ⊆
      Quotient.mk (MulAction.orbitRel C X) '' B)
    (hfree : ∀ x ∉ B, ∀ c : C, c • x = x → c = 1) (M : ModuleCat.{max u v} R)
    (ρ : Representation R D M) (n : ℕ) :
    Bijective (pullbackMap (α := MonoidHom.snd C D) continuous_quotient_mk'
      (orbitFactor_smul hX hD) (Set.subset_preimage_image _ B) ρ n).hom := by
  have hBC : ∀ c : C, c • B ⊆ B := by
    rintro c _ ⟨x, hx, rfl⟩
    change c • x ∈ B
    rw [hX]
    exact hB _ ⟨x, hx, rfl⟩
  refine bijective_pullbackMap_of_coinduced _ _ _ hB hB' (fun M k _ => ?_) M ρ
  let π : X → MulAction.orbitRel.Quotient C X := Quotient.mk (MulAction.orbitRel C X)
  have hBπ : B ⊆ π ⁻¹' (π '' B) := Set.subset_preimage_image _ B
  -- both ways from `D`-classes of `X/C` to `C`-classes of `X`
  have h₁ := cohomologyInMap_comp (α := MonoidHom.inl C D) (β := MonoidHom.snd C D)
    (f := (id : X → X)) (f' := π) (A := Set.univ) (A' := Set.univ) (A'' := Set.univ)
    continuous_id (smul_eq_inl_smul hX) continuous_quotient_mk' (orbitFactor_smul hX hD)
    continuous_quotient_mk' (fun c x => (Quotient.sound ⟨c, rfl⟩ : π (c • x) = π x).trans
      (one_smul D (π x)).symm)
    (subset_refl Set.univ) (subset_refl B) (Set.subset_univ Set.univ) hBπ
    (Set.subset_univ Set.univ) hBπ (pullbackCoeff _ (coinduced.{u} D M)) (evalOneFactor C D M) k
  have h₂ := cohomologyInMap_comp (α := (1 : C →* PUnit.{1})) (β := (1 : PUnit.{1} →* D))
    (f := π) (f' := (id : MulAction.orbitRel.Quotient C X → _)) (A := Set.univ) (A' := Set.univ)
    (A'' := Set.univ) (B := B) (B' := π '' B) (B'' := π '' B) continuous_quotient_mk'
    (fun c _ => Quotient.sound ⟨c, rfl⟩) continuous_id
    smul_eq_one_smul continuous_quotient_mk' (fun c x => (Quotient.sound ⟨c, rfl⟩ :
      π (c • x) = π x).trans (one_smul D (π x)).symm)
    (Set.subset_univ Set.univ) hBπ (subset_refl Set.univ) (subset_refl (π '' B))
    (Set.subset_univ Set.univ) hBπ (evalOne D M PUnit.{1})
    (CoeffHom.ofTrivial _ LinearMap.id) k
  have i₁ := isIso_shapiro_factor (C := C) (D := D) hX M (A := Set.univ) (B := B)
    (fun _ => Set.subset_univ _) hB k
  have i₂ := isIso_shapiro (G := D) PUnit.{1} M (A := Set.univ) (B := π '' B)
    (fun _ => Set.subset_univ _) hB' k
  have i₃ : IsIso (cohomologyInMap (1 : C →* PUnit.{1}) (f := π) (A := Set.univ) (A' := Set.univ)
      continuous_quotient_mk' (fun c _ => Quotient.sound ⟨c, rfl⟩) (Set.subset_univ _) hBπ
      (CoeffHom.ofTrivial _ (LinearMap.id : M →ₗ[R] M)) k) := by
    have h : IsIso ((trivialGroupIso (π '' B) M k).inv ≫ _) :=
      isIso_fromOrbits (G := C) B hBC hfree M k
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h
  have h₃ := h₁.symm.trans h₂
  refine (ConcreteCategory.isIso_iff_bijective _).1 ?_
  have h₄ := IsIso.comp_isIso' i₂ i₃
  rw [← h₃] at h₄
  exact IsIso.of_isIso_comp_right _ (cohomologyInMap (MonoidHom.inl C D) (f := (id : X → X))
    continuous_id (smul_eq_inl_smul hX) (subset_refl Set.univ) (subset_refl B)
    (evalOneFactor C D M) k)

end Factor

end TopComb.CechBorel
