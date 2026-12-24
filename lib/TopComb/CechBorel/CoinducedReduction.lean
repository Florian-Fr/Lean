module

public import TopComb.CechBorel.Coinduced
public import TopComb.CechBorel.ClassifyingCohomology
public import TopComb.CechBorel.ConnectingNaturality

/-!
# Equivariant maps that induce isomorphisms without the group

Let `G` be a finite group and `f : (X, A) → (Y, B)` an equivariant map of pairs of Hausdorff
`G`-spaces with invariant subsets. If `f` induces bijections `Ȟᵏ(Y, B; M) → Ȟᵏ(X, A; M)` of the Čech
cohomology without the group action, for `k ≤ n` and all modules `M`, then it induces bijections
`Ȟᵏ_G(Y, B; ρ) → Ȟᵏ_G(X, A; ρ)` for `k ≤ n` and every representation `ρ` of `G`
(`CechBorel.bijective_equivariantMap_of_cech`).

**Proof.** For coefficients in a coinduced module this is Shapiro's lemma
(`CechBorel.isIso_shapiro`). Every representation `V` is contained in the coinduced module of its
underlying module by `v ↦ (g ↦ g v)`, and the exact sequences of the coefficients
`0 → V → coind V → Q → 0` give the general case by induction on the degree, for all representations
at once.

* `CechBorel.coindEmbedding ρ`: the map `V → coind V`;
* `CechBorel.coindQuotient ρ`: the quotient representation `Q`;
* `CechBorel.coeffExact_coindEmbedding ρ`: the exact sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Coefficients

variable {G : Type} [Group G] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  (ρ : Representation R G M)

/-- **The embedding of a representation in a coinduced module**: `v ↦ (g ↦ g v)`. -/
def coindEmbedding : CoeffHom (MonoidHom.id G) ρ (coinduced.{u} G M) :=
  ⟨LinearMap.pi fun g => ρ g, fun g m => funext fun h =>
    (LinearMap.congr_fun (map_mul ρ h g) m).symm⟩

theorem coindEmbedding_apply (m : M) (g : G) : ((coindEmbedding ρ).toLinearMap m : G → M) g =
    ρ g m :=
  rfl

theorem injective_coindEmbedding : Injective (coindEmbedding ρ).toLinearMap := fun m m' h => by
  have h' := congrFun h 1
  rwa [coindEmbedding_apply, coindEmbedding_apply, map_one] at h'

/-- The quotient of the coinduced module by the image of the representation. -/
abbrev coindQuotientModule : ModuleCat.{max u v} R :=
  ModuleCat.of.{max u v} R ((G → M) ⧸ LinearMap.range (coindEmbedding ρ).toLinearMap)

theorem range_coindEmbedding_le (g : G) : LinearMap.range (coindEmbedding ρ).toLinearMap ≤
    (LinearMap.range (coindEmbedding ρ).toLinearMap).comap (coinduced.{u} G M g) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨ρ g m, (coindEmbedding ρ).map_smul' g m⟩

/-- **The quotient representation** of the coinduced module by the image of the representation. -/
def coindQuotient : Representation R G (coindQuotientModule ρ) where
  toFun g := Submodule.mapQ _ _ (coinduced.{u} G M g) (range_coindEmbedding_le ρ g)
  map_one' := LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (coindEmbedding ρ).toLinearMap))
      (LinearMap.congr_fun (map_one (coinduced.{u} G M)) x)
  map_mul' g h := LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (coindEmbedding ρ).toLinearMap))
      (LinearMap.congr_fun (map_mul (coinduced.{u} G M) g h) x)

/-- The projection of the coinduced module to the quotient representation. -/
def coindProj : CoeffHom (MonoidHom.id G) (coinduced.{u} G M) (coindQuotient ρ) :=
  ⟨(LinearMap.range (coindEmbedding ρ).toLinearMap).mkQ, fun _ _ => rfl⟩

/-- **The exact sequence** `0 → V → coind V → Q → 0` of coefficients. -/
theorem coeffExact_coindEmbedding : CoeffExact (coindEmbedding ρ) (coindProj ρ) where
  injective := injective_coindEmbedding ρ
  exact := LinearMap.exact_iff.2 (Submodule.ker_mkQ _)
  surjective := Submodule.mkQ_surjective _

end Coefficients

section Reduction

variable {G : Type} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {R : Type v} [CommRing R] {A : Set X} {B : Set Y} {f : X → Y}

/-- The map of a pair of `G`-spaces for a representation. -/
abbrev equivariantMap (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    (hAB : A ⊆ f ⁻¹' B) {M : ModuleCat.{max u v} R} (ρ : Representation R G M) (n : ℕ) :
    cohomology (G := G) B ρ n ⟶ cohomology (G := G) A ρ n :=
  cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) hAB (CoeffHom.id ρ) n

variable (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x) (hAB : A ⊆ f ⁻¹' B)

/-- Maps of spaces and changes of coefficients commute. -/
theorem equivariantMap_coeff {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} (φ : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (n : ℕ)
    (x : cohomology (G := G) B ρ₁ n) :
    (equivariantMap hf hfe hAB ρ₂ n).hom ((coeffCohomologyMap Set.univ B φ n).hom x) =
      (coeffCohomologyMap Set.univ A φ n).hom ((equivariantMap hf hfe hAB ρ₁ n).hom x) := by
  have h₁ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) hf hfe continuous_id
    (fun _ _ => rfl) hf hfe (Set.subset_univ Set.univ) hAB
    (subset_refl Set.univ) (subset_refl B) (Set.subset_univ Set.univ) hAB φ (CoeffHom.id ρ₂) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) continuous_id
    (fun _ _ => rfl) hf hfe hf hfe (subset_refl Set.univ) (subset_refl A)
    (Set.subset_univ Set.univ) hAB (Set.subset_univ Set.univ) hAB (CoeffHom.id ρ₁) φ n
  rw [← cohomologyInMap_eq_coeffCohomologyMap, ← cohomologyInMap_eq_coeffCohomologyMap]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₁.symm.trans h₂)) x

variable [Finite G] [T2Space X] [T2Space Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **Coinduced coefficients**: Shapiro's isomorphisms carry the equivariant map to the map without
the group action. -/
theorem bijective_equivariantMap_coinduced (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B)
    (M : ModuleCat.{max u v} R) (n : ℕ) (h : Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel M n
      hf (fun _ _ => rfl) hAB).hom) :
    Bijective (equivariantMap hf hfe hAB (coinduced.{u} G M) n).hom := by
  have h₁ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) continuous_id
    smul_eq_one_smul hf hfe hf (fun _ x => (one_smul G (f x)).symm) (subset_refl Set.univ)
    (subset_refl A) (Set.subset_univ Set.univ) hAB (Set.subset_univ Set.univ) hAB
    (CoeffHom.id _) (evalOne G M PUnit.{1}) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) hf (fun _ _ => rfl)
    continuous_id smul_eq_one_smul hf (fun _ x => (one_smul G (f x)).symm)
    (Set.subset_univ Set.univ) hAB (subset_refl Set.univ) (subset_refl B)
    (Set.subset_univ Set.univ) hAB (evalOne G M PUnit.{1}) (CoeffHom.id _) n
  have e : ∀ x, (shapiroIso A hA M n).hom.hom
      ((equivariantMap hf hfe hAB (coinduced.{u} G M) n).hom x) =
        (Cech.cohomologyMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) hAB).hom
          ((shapiroIso B hB M n).hom.hom x) := fun x => by
    have h₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₁.symm.trans h₂)) x
    have h₄ := fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (trivialGroupIso_naturality (M := M) hf hAB n)) y
    exact (congrArg (trivialGroupIso A M n).hom.hom h₃).trans (h₄ _)
  refine (Bijective.of_comp_iff' (shapiroIso A hA M n).toLinearEquiv.bijective _).1 ?_
  exact (congrArg Bijective (funext e)).mpr
    (h.comp (shapiroIso B hB M n).toLinearEquiv.bijective)

/-- **Equivariant maps that induce isomorphisms without the group**: let `G` be a finite group and
`f : (X, A) → (Y, B)` an equivariant map of pairs of Hausdorff `G`-spaces, `A` and `B` invariant. If
`f` induces bijections `Ȟᵏ(Y, B; M) → Ȟᵏ(X, A; M)` for all `k ≤ n` and all modules `M`, it induces
bijections `Ȟᵏ_G(Y, B; ρ) → Ȟᵏ_G(X, A; ρ)` for all `k ≤ n` and all representations `ρ` of `G`. -/
theorem bijective_equivariantMap_of_cech (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B)
    {n : ℕ} (h : ∀ k ≤ n, ∀ M : ModuleCat.{max u v} R, Bijective (Cech.cohomologyMap
      (G := PUnit.{1}) .rel M k hf (fun _ _ => rfl) hAB).hom) :
    ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M),
      Bijective (equivariantMap hf hfe hAB ρ n).hom := by
  have hu : ∀ {Z : Type u} [MulAction G Z] (g : G), g • (Set.univ : Set Z) ⊆ Set.univ :=
    fun _ => Set.subset_univ _
  have hδ : ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M) (k : ℕ)
      (z : cohomology (G := G) B (coindQuotient ρ) k),
      (equivariantMap hf hfe hAB ρ (k + 1)).hom
        ((coeffCohomologyConnecting Set.univ B (coeffExact_coindEmbedding ρ) hu hB k).hom z) =
      (coeffCohomologyConnecting Set.univ A (coeffExact_coindEmbedding ρ) hu hA k).hom
        ((equivariantMap hf hfe hAB (coindQuotient ρ) k).hom z) := fun M ρ k z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (coeffCohomologyConnecting_naturality hf hfe
      (coeffExact_coindEmbedding ρ) (coeffExact_coindEmbedding ρ) (Set.subset_univ _) hAB hu
      hA hu hB (CoeffHom.id _) (CoeffHom.id _) (CoeffHom.id _) (fun _ => rfl) (fun _ => rfl) k)) z
  have hc : ∀ (M : ModuleCat.{max u v} R) (k : ℕ), k ≤ n →
      Bijective (equivariantMap hf hfe hAB (coinduced.{u} G M) k).hom := fun M k hk =>
    bijective_equivariantMap_coinduced hf hfe hAB hA hB M k (h k hk M)
  -- a class of `A` agrees with the image of a class of `B` in the coinduced coefficients
  have lift : ∀ k ≤ n, (∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M),
      Injective (equivariantMap hf hfe hAB ρ k).hom) →
        ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M)
          (y : cohomology (G := G) A ρ k), ∃ w : cohomology (G := G) B ρ k,
            (coeffCohomologyMap Set.univ A (coindEmbedding ρ) k).hom
              ((equivariantMap hf hfe hAB ρ k).hom w) =
                (coeffCohomologyMap Set.univ A (coindEmbedding ρ) k).hom y := by
    intro k hk inj M ρ y
    have e := coeffExact_coindEmbedding ρ
    obtain ⟨z, hz⟩ := (hc M k hk).2 ((coeffCohomologyMap Set.univ A (coindEmbedding ρ) k).hom y)
    have hz₀ : (coeffCohomologyMap Set.univ B (coindProj ρ) k).hom z = 0 := by
      refine inj _ (coindQuotient ρ) ?_
      rw [equivariantMap_coeff, hz, map_zero]
      exact (exact_coeff_coeff e hu hA k).apply_apply_eq_zero y
    obtain ⟨w, rfl⟩ := (exact_coeff_coeff e hu hB k z).1 hz₀
    exact ⟨w, (equivariantMap_coeff hf hfe hAB (coindEmbedding ρ) k w).symm.trans hz⟩
  have key : ∀ k ≤ n, ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M),
      Bijective (equivariantMap hf hfe hAB ρ k).hom := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hi : ∀ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] (C : Set Z)
          (M : ModuleCat.{max u v} R) (ρ : Representation R G M),
            Injective (coeffCohomologyMap Set.univ C (coindEmbedding ρ) 0).hom := fun C M ρ =>
        injective_coeffCohomologyMap_zero _ (injective_coindEmbedding ρ)
      have inj : ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M),
          Injective (equivariantMap hf hfe hAB ρ 0).hom := fun M ρ x x' hx =>
        hi B M ρ ((hc M 0 hk).1 (by rw [equivariantMap_coeff, equivariantMap_coeff, hx]))
      refine fun M ρ => ⟨inj M ρ, fun y => ?_⟩
      obtain ⟨w, hw⟩ := lift 0 hk inj M ρ y
      exact ⟨w, hi A M ρ hw⟩
    | succ k ih =>
      intro hk
      have ih := ih ((Nat.le_succ k).trans hk)
      have inj : ∀ (M : ModuleCat.{max u v} R) (ρ : Representation R G M),
          Injective (equivariantMap hf hfe hAB ρ (k + 1)).hom := by
        refine fun M ρ => (injective_iff_map_eq_zero _).2 fun x hx => ?_
        have e := coeffExact_coindEmbedding ρ
        have hx₀ : (coeffCohomologyMap Set.univ B (coindEmbedding ρ) (k + 1)).hom x = 0 := by
          refine (hc M (k + 1) hk).1 ?_
          rw [equivariantMap_coeff, hx, map_zero, map_zero]
        obtain ⟨z, rfl⟩ := (exact_connecting_coeff e hu hB k x).1 hx₀
        rw [hδ] at hx
        obtain ⟨w, hw⟩ := (exact_coeff_connecting e hu hA k _).1 hx
        obtain ⟨w, rfl⟩ := (hc M k ((Nat.le_succ k).trans hk)).2 w
        rw [← equivariantMap_coeff] at hw
        obtain rfl := (ih _ _).1 hw
        exact (exact_coeff_connecting e hu hB k).apply_apply_eq_zero w
      refine fun M ρ => ⟨inj M ρ, fun y => ?_⟩
      have e := coeffExact_coindEmbedding ρ
      obtain ⟨w, hw⟩ := lift (k + 1) hk inj M ρ y
      obtain ⟨c, hc'⟩ := (exact_connecting_coeff e hu hA k
        (y - (equivariantMap hf hfe hAB ρ (k + 1)).hom w)).1 (by rw [map_sub, hw, sub_self])
      obtain ⟨c, rfl⟩ := (ih _ _).2 c
      rw [← hδ] at hc'
      exact ⟨w + _, by rw [map_add, hc', add_sub_cancel]⟩
  exact key n le_rfl

end Reduction

end TopComb.CechBorel
