module

public import TopComb.CechBorel.ConnectingLinear

@[expose] public section

/-!
# The connecting maps of coefficients: naturality and products

The connecting map of a short exact sequence of coefficients is natural
(`CechBorel.coeffCohomologyConnecting_naturality`), and `δ(a ∪ x) = δa ∪ x` for a class `a` of the
first factor (`CechBorel.coeffCohomologyConnecting_cup_right`). In particular the product with a
class `δa ∈ H^*(BG)` is `x ↦ δ(a ∪ x)`.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Tuples

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R} {ρ : Representation R G M}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {ρ₁' : Representation R G M₁'} {ρ₂' : Representation R G M₂'} {ρ₃' : Representation R G M₃'}
  {K L L₀ : PreAbstractSimplicialComplex W}

/-- **The connecting map of coefficients and products from the right** on tuples:
`δ(a ∪ y) = δa ∪ y`. -/
theorem coeffConnecting_cup_right (i : M₁ →ₗ[R] M₂) (hi : ∀ (g : G) m, i (ρ₁ g m) = ρ₂ g (i m))
    (q : M₂ →ₗ[R] M₃) (hq : ∀ (g : G) m, q (ρ₂ g m) = ρ₃ g (q m))
    (i' : M₁' →ₗ[R] M₂') (hi' : ∀ (g : G) m, i' (ρ₁' g m) = ρ₂' g (i' m))
    (q' : M₂' →ₗ[R] M₃') (hq' : ∀ (g : G) m, q' (ρ₂' g m) = ρ₃' g (q' m))
    (hinj : Function.Injective i) (hexact : Function.Exact i q) (hsurj : Function.Surjective q)
    (hinj' : Function.Injective i') (hexact' : Function.Exact i' q')
    (hsurj' : Function.Surjective q')
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
    (hL₀ : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L₀ w → Spans L₀ (g • w))
    (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → g • w = w → g = 1)
    (μ₁ : CoeffPairing ρ₁ ρ ρ₁') (μ₂ : CoeffPairing ρ₂ ρ ρ₂') (μ₃ : CoeffPairing ρ₃ ρ ρ₃')
    (h₁₂ : ∀ a m, i' (μ₁.toLinearMap a m) = μ₂.toLinearMap (i a) m)
    (h₂₃ : ∀ a m, q' (μ₂.toLinearMap a m) = μ₃.toLinearMap (q a) m) (hc : CupSpans L₀ L L)
    {p r n : ℕ} (h : p + r = n) (h' : (p + 1) + r = n + 1) (x : tupleCohomology K L₀ ρ₃ p)
    (y : tupleCohomology K L ρ r) :
    (coeffConnecting i' hi' q' hq' hinj' hexact' hsurj' hK hL
      (fun g _ _ hw _ => hfree g hw) n).hom (tupleCohomologyCup μ₃ hc h x y) =
      tupleCohomologyCup μ₁ hc h' ((coeffConnecting i hi q hq hinj hexact hsurj hK hL₀
        (fun g _ _ hw _ => hfree g hw) p).hom x) y := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  obtain ⟨d, rfl⟩ := exists_cocycleClass y
  obtain ⟨b, e, hb, he⟩ := exists_coeff_lift i hi q hq hinj hexact hsurj hK hL₀
    (fun g _ _ hw _ => hfree g hw) c
  rw [coeffConnecting_cocycleClass i hi q hq hinj hexact hsurj hK hL₀ _ c b hb e he,
    tupleCohomologyCup_cocycleClass, tupleCohomologyCup_cocycleClass]
  refine coeffConnecting_cocycleClass i' hi' q' hq' hinj' hexact' hsurj' hK hL _ _
    (cupCochain μ₂ hc h b d.1) (fun w => ?_) _ fun w => ?_
  · exact (h₂₃ _ _).trans (congrArg (fun m => μ₃.toLinearMap m _) (hb _))
  · rw [coboundary_cupCochain, mem_cocycles.1 d.2, map_zero, smul_zero, add_zero]
    refine (h₁₂ _ _).trans ?_
    exact congrArg (fun m => μ₂.toLinearMap m (d.1.1 (w.comp (backPos h'))))
      (he (w.comp (frontPos h')))

end Tuples

section Space

variable {R : Type v} [CommRing R]

/-- **Naturality of the connecting map of coefficients** for equivariant maps and maps of
sequences of coefficients. -/
theorem coeffCohomologyConnecting_naturality {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂}
    {f : X → Y} {M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
    {ρ₂ : Representation R G₁ M₂} {ρ₃ : Representation R G₁ M₃} {ρ₁' : Representation R G₂ M₁'}
    {ρ₂' : Representation R G₂ M₂'} {ρ₃' : Representation R G₂ M₃'} {A B : Set X} {A' B' : Set Y}
    (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    {i : CoeffHom (MonoidHom.id G₁) ρ₁ ρ₂} {q : CoeffHom (MonoidHom.id G₁) ρ₂ ρ₃}
    {i' : CoeffHom (MonoidHom.id G₂) ρ₁' ρ₂'} {q' : CoeffHom (MonoidHom.id G₂) ρ₂' ρ₃'}
    (h : CoeffExact i q) (h' : CoeffExact i' q') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (hAinv : ∀ g : G₁, g • A ⊆ A) (hBinv : ∀ g : G₁, g • B ⊆ B)
    (hAinv' : ∀ g : G₂, g • A' ⊆ A') (hBinv' : ∀ g : G₂, g • B' ⊆ B') (φ₁ : CoeffHom α ρ₁' ρ₁)
    (φ₂ : CoeffHom α ρ₂' ρ₂) (φ₃ : CoeffHom α ρ₃' ρ₃)
    (h₁₂ : ∀ m, φ₂.toLinearMap (i'.toLinearMap m) = i.toLinearMap (φ₁.toLinearMap m))
    (h₂₃ : ∀ m, φ₃.toLinearMap (q'.toLinearMap m) = q.toLinearMap (φ₂.toLinearMap m)) (n : ℕ) :
    coeffCohomologyConnecting A' B' h' hAinv' hBinv' n ≫
        cohomologyInMap α hf hfe hA hB φ₁ (n + 1) =
      cohomologyInMap α hf hfe hA hB φ₃ n ≫ coeffCohomologyConnecting A B h hAinv hBinv n := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  rw [toCohomologyIn_coeffConnecting_assoc, toCohomologyIn_cohomologyInMap hf hfe hp,
    toCohomologyIn_cohomologyInMap_assoc hf hfe hp, toCohomologyIn_coeffConnecting,
    ← Category.assoc, ← Category.assoc,
    nerveMap_coeffConnecting hp h h' hA hB hAinv hBinv hAinv' hBinv' φ₁ φ₂ φ₃ h₁₂ h₂₃]

variable {G : Type} [Group G] {X : Type u} [MulAction G X] [TopologicalSpace X] {A B : Set X}

/-- **The connecting map of coefficients and products from the right**: `δ(a ∪ y) = δa ∪ y` for
`a ∈ Ȟᵖ_G(A; ρ₃)` and `y ∈ Ȟʳ_G(A, B; ρ)`, and pairings that commute with the maps of the two
sequences of coefficients. -/
theorem coeffCohomologyConnecting_cup_right {M M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R}
    {ρ : Representation R G M} {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    {ρ₃ : Representation R G M₃} {ρ₁' : Representation R G M₁'} {ρ₂' : Representation R G M₂'}
    {ρ₃' : Representation R G M₃'} {i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂}
    {q : CoeffHom (MonoidHom.id G) ρ₂ ρ₃} {i' : CoeffHom (MonoidHom.id G) ρ₁' ρ₂'}
    {q' : CoeffHom (MonoidHom.id G) ρ₂' ρ₃'} (e : CoeffExact i q) (e' : CoeffExact i' q')
    (μ₁ : CoeffPairing ρ₁ ρ ρ₁') (μ₂ : CoeffPairing ρ₂ ρ ρ₂') (μ₃ : CoeffPairing ρ₃ ρ ρ₃')
    (h₁₂ : ∀ a m, i'.toLinearMap (μ₁.toLinearMap a m) = μ₂.toLinearMap (i.toLinearMap a) m)
    (h₂₃ : ∀ a m, q'.toLinearMap (μ₂.toLinearMap a m) = μ₃.toLinearMap (q.toLinearMap a) m)
    (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B) (h₀ : ∀ g : G, g • (∅ : Set X) ⊆ ∅)
    {p r n : ℕ} (h : p + r = n) (h' : (p + 1) + r = n + 1) (a : cohomologyIn A ∅ ρ₃ p)
    (y : cohomologyIn A B ρ r) :
    (coeffCohomologyConnecting A B e' hA hB n).hom (cup μ₃ A Set.subset_union_right h a y) =
      cup μ₁ A Set.subset_union_right h' ((coeffCohomologyConnecting A ∅ e hA h₀ p).hom a) y := by
  obtain ⟨𝒰, a, y, rfl, rfl⟩ := exists_toCohomologyIn_eq_pair a y
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_coeffConnecting e hA h₀ p 𝒰)) a
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e₂
  rw [e₂, cup_toCohomologyIn, cup_toCohomologyIn]
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_coeffConnecting e' hA hB n 𝒰)) (nerveCup μ₃ 𝒰 A Set.subset_union_right h a y)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e₃
  refine e₃.trans (congrArg (toCohomologyIn A B ρ₁' (n + 1) 𝒰).hom ?_)
  exact coeffConnecting_cup_right i.toLinearMap i.map_smul' q.toLinearMap q.map_smul'
    i'.toLinearMap i'.map_smul' q'.toLinearMap q'.map_smul' e.injective e.exact e.surjective
    e'.injective e'.exact e'.surjective (fun g _ _ => spans_borelNerve_smul hA g)
    (fun g _ _ => spans_borelNerve_smul hB g) (fun g _ _ => spans_borelNerve_smul h₀ g)
    (fun g _ w _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) μ₁ μ₂ μ₃ h₁₂ h₂₃
    (cupSpans_borelNerve 𝒰 Set.subset_union_right) h h' a y

end Space

end TopComb.CechBorel
