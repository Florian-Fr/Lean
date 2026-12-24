module

public import TopComb.CechBorel.InvariantSubspace

@[expose] public section

/-!
# Isomorphisms in Čech–Borel cohomology from cofinal pullbacks of coverings

Let `f : X → Y` be equivariant along `α : G₁ → G₂`. If the pairs of a `G₁`-covering of `X` and a
`G₂`-covering of `Y`, with a projection along `f` that induces an isomorphism in the cohomology of
the nerves, are cofinal in the pairs of coverings, then `f` induces an isomorphism
`Ȟⁿ_{G₂}(A', B'; ρ₂) ≅ Ȟⁿ_{G₁}(A, B; ρ₁)` (`CechBorel.isIso_cohomologyInMap_of_cofinal`).
-/

noncomputable section

open CategoryTheory Limits TopComb.Cech TopComb.Cech.GCovering

namespace TopComb.CechBorel

universe u v

/-- **Composites of maps of Borel projections**, on elements, for maps of coefficients with
`χ = φ ∘ ψ`. -/
theorem nerveMap_nerveMap_coeff {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G₁ X] [MulAction G₂ Y] [MulAction G₃ Z] {α : G₁ →* G₂} {β : G₂ →* G₃}
    {γ : G₁ →* G₃} {f : X → Y} {f' : Y → Z} {h : X → Z} {𝒱 : GCovering G₁ X}
    {𝒰 : GCovering G₂ Y} {𝒲 : GCovering G₃ Z} {p : 𝒱.Vertex → 𝒰.Vertex}
    {r : 𝒰.Vertex → 𝒲.Vertex} {s : 𝒱.Vertex → 𝒲.Vertex} (hr : IsBorelProjection β f' 𝒰 𝒲 r)
    (hp : IsBorelProjection α f 𝒱 𝒰 p) (hs : IsBorelProjection γ h 𝒱 𝒲 s) (hh : f' ∘ f = h)
    (hγ : β.comp α = γ) {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ f' ⁻¹' A'') (hB' : B' ⊆ f' ⁻¹' B'') (hA'' : A ⊆ h ⁻¹' A'')
    (hB'' : B ⊆ h ⁻¹' B'') {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}
    {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₃ M₃}
    (φ : CoeffHom α ρ₂ ρ₁) (ψ : CoeffHom β ρ₃ ρ₂) (χ : CoeffHom γ ρ₃ ρ₁)
    (hχ : χ.toLinearMap = φ.toLinearMap ∘ₗ ψ.toLinearMap) (n : ℕ)
    (y : nerveCohomology 𝒲 A'' B'' ρ₃ n) :
    (nerveMap hp hA hB φ n).hom ((nerveMap hr hA' hB' ψ n).hom y) =
      (nerveMap hs hA'' hB'' χ n).hom y := by
  subst hh hγ
  obtain ⟨χ, hχ'⟩ := χ
  subst hχ
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((nerveMap_comp hr hp hA' hB' hA hB hA''
    hB'' ψ φ n).symm.trans (nerveMap_eq (hr.comp hp) hs _ _ _ n))) y

section Cofinal

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {R : Type v} [CommRing R] {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
  {ρ₂ : Representation R G₂ M₂} {A B : Set X} {A' B' : Set Y}

/-- The map of `f` on the class of a covering, on elements. -/
theorem cohomologyInMap_toCohomologyIn (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    {𝒰 : GCovering G₂ Y} {𝒱 : GCovering G₁ X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) (y : nerveCohomology 𝒰 A' B' ρ₂ n) :
    (cohomologyInMap α hf hfe hA hB φ n).hom ((toCohomologyIn A' B' ρ₂ n 𝒰).hom y) =
      (toCohomologyIn A B ρ₁ n 𝒱).hom ((nerveMap hp hA hB φ n).hom y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap hf hfe hp hA hB φ n)) y

/-- The class of a covering and its pullback to a refinement. -/
theorem toCohomologyIn_nerveMap {𝒰 𝒱 : GCovering G₂ Y} (h : 𝒱.Refines 𝒰)
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsBorelProjection (MonoidHom.id G₂) id 𝒱 𝒰 p) (n : ℕ)
    (y : nerveCohomology 𝒰 A' B' ρ₂ n) : (toCohomologyIn A' B' ρ₂ n 𝒱).hom
      ((nerveMap hp subset_rfl subset_rfl (CoeffHom.id ρ₂) n).hom y) =
        (toCohomologyIn A' B' ρ₂ n 𝒰).hom y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (nerveMap_toCohomologyIn h hp subset_rfl subset_rfl)) y

/-- **Isomorphisms from cofinal pairs of coverings**: if every `G₁`-covering `𝒱` of `X` and
`G₂`-covering `𝒰` of `Y` have refinements `𝒱'` and `𝒰'` with a projection of `𝒱'` to `𝒰'` along `f`
that induces an isomorphism in the cohomology of the nerves, then `f` induces an isomorphism. -/
theorem isIso_cohomologyInMap_of_cofinal (hf : Continuous f)
    (hfe : ∀ g x, f (g • x) = α g • f x) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ)
    (hiso : ∀ (𝒱 : GCovering G₁ X) (𝒰 : GCovering G₂ Y), ∃ (𝒱' : GCovering G₁ X)
      (𝒰' : GCovering G₂ Y), 𝒱'.Refines 𝒱 ∧ 𝒰'.Refines 𝒰 ∧ ∃ (p : 𝒱'.Vertex → 𝒰'.Vertex)
        (hp : IsBorelProjection α f 𝒱' 𝒰' p), IsIso (nerveMap hp hA hB φ n)) :
    IsIso (cohomologyInMap α hf hfe hA hB φ n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := α) hf hfe 𝒰
    have hx' := (cohomologyInMap_toCohomologyIn hf hfe hp hA hB φ n y).symm.trans hx
    obtain ⟨𝒱, h𝒱, hy⟩ := exists_refines_nerveMap_eq_zero _ hx'
    obtain ⟨𝒱₁, 𝒰₁, h₂, h₁, p₁, hp₁, hiso₁⟩ := hiso 𝒱 𝒰
    have hq := isBorelProjection_projection h𝒱
    have hq₁ := isBorelProjection_projection h₁
    have hq₂ := isBorelProjection_projection h₂
    have hz : (nerveMap hq₁ subset_rfl subset_rfl (CoeffHom.id ρ₂) n).hom y = 0 := by
      refine ((ConcreteCategory.isIso_iff_bijective _).1 hiso₁).1 (Eq.trans ?_ (map_zero _).symm)
      have e₁ := nerveMap_nerveMap_coeff hq₁ hp₁ (hq₁.comp hp₁) rfl rfl hA hB subset_rfl
        subset_rfl hA hB φ (CoeffHom.id ρ₂) φ rfl n y
      have e₂ := nerveMap_nerveMap_coeff hp (hq.comp hq₂) (hq₁.comp hp₁) rfl rfl subset_rfl
        subset_rfl hA hB hA hB (CoeffHom.id ρ₁) φ φ rfl n y
      have e₃ := nerveMap_nerveMap_coeff hq hq₂ (hq.comp hq₂) rfl rfl subset_rfl subset_rfl
        subset_rfl subset_rfl subset_rfl subset_rfl (CoeffHom.id ρ₁) (CoeffHom.id ρ₁)
        (CoeffHom.id ρ₁) rfl n ((nerveMap hp hA hB φ n).hom y)
      exact e₁.trans (e₂.symm.trans (e₃.symm.trans ((congrArg _ hy).trans
        (map_zero (nerveMap hq₂ _ _ (CoeffHom.id ρ₁) n).hom))))
    refine (toCohomologyIn_nerveMap h₁ hq₁ n y).symm.trans ?_
    exact (congrArg _ hz).trans (map_zero (toCohomologyIn A' B' ρ₂ n 𝒰₁).hom)
  · obtain ⟨𝒱, y, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨𝒱₁, 𝒰₁, h₁, -, p, hp, hiso₁⟩ := hiso 𝒱 (topCovering G₂ Y)
    obtain ⟨y', hy'⟩ := exists_toCohomologyIn_eq_of_refines h₁ y
    obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hiso₁).2 y'
    exact ⟨_, (cohomologyInMap_toCohomologyIn hf hfe hp hA hB φ n z).trans
      ((congrArg _ hz).trans hy')⟩

end Cofinal

end TopComb.CechBorel
