module

public import TopComb.EquivariantHomotopy.StableSplitting.GeometricFixedPoints
public import TopComb.EquivariantHomotopy.AdmissibleStable.GroupChange

/-!
# The fixed point map on stable groups over a class of representations

Let `φ : K → W` be a surjective homomorphism of groups with kernel `H`, for example the projection
`NH → NH/H`, and let `𝒜` and `ℬ` be classes of complex representations of `K` and of `W` such that
the fixed vectors `V^H` of a representation `V ∈ 𝒜` form a representation in `ℬ`
(`TopComb.AdmissibleReps.HasFixedReps`). Then the passage to the fixed points of `H` is a natural
map

`ω₀ᴷ(T; Y) → ω₀ᵂ(T^H; Y^H)` (`TopComb.StableClassesOver.fixedPoints`)

for the stable groups over `𝒜` and `ℬ`. If `K → W` is a quotient homomorphism of topological groups,
then the condition holds for the continuous representations
(`TopComb.AdmissibleReps.hasFixedReps_continuous`). For all representations the map is
`TopComb.StableClasses.fixedPoints`. Compare T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, Section II.7.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v v'

namespace TopComb

variable {K : Type v} {W : Type v'} [Group K] [Group W] {φ : K →* W}

/-! ### Classes of representations -/

/-- The fixed vectors of the kernel of `φ : K → W` in the representations of the class `𝒜` form
representations of `W` in the class `ℬ`. -/
def AdmissibleReps.HasFixedReps (φ : K →* W) (𝒜 : AdmissibleReps K) (ℬ : AdmissibleReps W) :
    Prop :=
  ∀ (V : ComplexRep K) (U : ComplexRep W) (ι : U →ₗ[ℂ] V), IsFixedRep φ ι → V ∈ 𝒜 → U ∈ ℬ

/-- For a quotient homomorphism `K → W` of topological groups the fixed vectors of a continuous
representation of `K` form a continuous representation of `W`. -/
theorem AdmissibleReps.hasFixedReps_continuous [TopologicalSpace K] [TopologicalSpace W]
    (hφ : IsOpenQuotientMap φ) : HasFixedReps φ (continuous K) (continuous W) := by
  intro V U ι hι hV
  have : ContinuousSMul K V := mem_continuous_iff.1 hV
  refine mem_continuous_iff.2 ⟨?_⟩
  refine (hφ.prodMap (IsOpenQuotientMap.id (X := U))).isQuotientMap.continuous_iff.2 ?_
  refine (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hι.injective)).isEmbedding.continuous_iff.2 ?_
  have h : Continuous fun p : K × U ↦ p.1 • ι p.2 :=
    continuous_fst.smul (ι.continuous_of_finiteDimensional.comp continuous_snd)
  exact h.congr fun p ↦ (hι.map_smul p.1 p.2).symm

namespace StableClassesOver

variable {𝒜 : AdmissibleReps K} {ℬ : AdmissibleReps W}
  {T₀ T : Type*} [TopologicalSpace T₀] [MulAction W T₀] [TopologicalSpace T] [MulAction K T]
  {t₀' : T₀} {t₀ : T} {ht₀' : ∀ w : W, w • t₀' = t₀'} {ht₀ : ∀ k : K, k • t₀ = t₀}
  {Y₀ Y : Type*} [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y]
  {y₀' : Y₀} {y₀ : Y} {hy₀' : ∀ w : W, w • y₀' = y₀'} {hy₀ : ∀ k : K, k • y₀ = y₀}

/-- Representatives of the same stable `K`-map have fixed point maps which represent the same stable
`W`-map. -/
theorem _root_.TopComb.IsFixedMap.stableClassOver_eq (hφ : Function.Surjective φ)
    (h𝒜 : AdmissibleReps.HasFixedReps φ 𝒜 ℬ) {j : FixedModel φ t₀' t₀} {i : FixedModel φ y₀' y₀}
    {U U' : ComplexRep W} {V V' : ComplexRep K} {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι}
    {ι' : U' →ₗ[ℂ] V'} {hι' : IsFixedRep φ ι'} {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {hU : U ∈ ℬ}
    {hU' : U' ∈ ℬ}
    {f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base}
    {f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base} (hf : IsFixedMap j i hι f f₀)
    {f' : PointedEquivariantMap K (RepSuspension K V' ht₀) (RepSuspension K V' hy₀) Smash.base
      Smash.base}
    {f₀' : PointedEquivariantMap W (RepSuspension W U' ht₀') (RepSuspension W U' hy₀') Smash.base
      Smash.base} (hf' : IsFixedMap j i hι' f' f₀')
    (h : (stableClassOver hV (.mk f) : StableClassesOver 𝒜 ht₀ hy₀) =
      stableClassOver hV' (.mk f')) :
    (stableClassOver hU (.mk f₀) : StableClassesOver ℬ ht₀' hy₀') =
      stableClassOver hU' (.mk f₀') := by
  obtain ⟨P, P', L, hL, e, e', hs⟩ := stableClassOver_eq_iff.1 h
  obtain ⟨M, ιP, hP⟩ := exists_fixedRep hφ P
  obtain ⟨M', ιP', hP'⟩ := exists_fixedRep hφ P'
  have h1 := hP.sum hι e.map_smul
  have h2 := hP'.sum hι' e'.map_smul
  obtain ⟨θ, hθ, hθW⟩ := h1.exists_equiv h2 hφ
  have h3 := hf.stab h2 hθW e.map_smul (fun p u ↦ hθ (p, u))
  have h4 := hf'.stab (e₀ := LinearEquiv.refl ℂ (M'.toRep × U')) h2 (fun _ _ ↦ rfl) e'.map_smul
    (fun p u ↦ rfl)
  have h5 := FixedModel.homotopic_of hφ _ _ (Quotient.exact hs) h3 h4
  have hW : M'.toRep.prod U' ∈ ℬ := h𝒜 L _ _ h2 hL
  exact stableClassOver_eq_iff.2 ⟨M.toRep, M'.toRep, M'.toRep.prod U', hW, ⟨θ, hθW⟩, .refl _,
    Quotient.sound h5⟩

/-- Each stable class is represented by a `K`-map `f` on a suspension for which there is a `W`-map
`f₀` of the fixed points; the class of `f₀` is a fixed point class of the given class. -/
theorem exists_fixedPoints (hφ : Function.Surjective φ)
    (h𝒜 : AdmissibleReps.HasFixedReps φ 𝒜 ℬ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) (z : StableClassesOver 𝒜 ht₀ hy₀) :
    ∃ y : StableClassesOver ℬ ht₀' hy₀', ∃ (V : ComplexRep K) (hV : V ∈ 𝒜) (U : ComplexRep W)
      (hU : U ∈ ℬ) (ι : U →ₗ[ℂ] V) (hι : IsFixedRep φ ι) (f : PointedEquivariantMap K
        (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base Smash.base)
      (f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀')
        Smash.base Smash.base), IsFixedMap j i hι f f₀ ∧ stableClassOver hV (.mk f) = z ∧
          stableClassOver hU (.mk f₀) = y := by
  induction z using stableClassOver_induction with | _ V hV c
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ V
  induction c using Quotient.inductionOn with
  | h f =>
    obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hι f
    exact ⟨_, V, hV, N.toRep, h𝒜 V N.toRep ι hι hV, ι, hι, f, f₀, hf₀, rfl, rfl⟩

variable (ht₀' hy₀') in
/-- **The fixed point map** `ω₀ᴷ(T; Y) → ω₀ᵂ(T^H; Y^H)`, for `W = K/H`: it sends the class of
`f : S^V ∧ T → S^V ∧ Y` to the class of the map `f^H` between the fixed point sets of `H`. -/
def fixedPoints (hφ : Function.Surjective φ) (h𝒜 : AdmissibleReps.HasFixedReps φ 𝒜 ℬ)
    (j : FixedModel φ t₀' t₀) (i : FixedModel φ y₀' y₀)
    (z : StableClassesOver 𝒜 ht₀ hy₀) : StableClassesOver ℬ ht₀' hy₀' :=
  (exists_fixedPoints hφ h𝒜 j i z).choose

variable {hφ : Function.Surjective φ} {h𝒜 : AdmissibleReps.HasFixedReps φ 𝒜 ℬ}

/-- **The fixed point map on representatives.** -/
theorem fixedPoints_stableClassOver {j : FixedModel φ t₀' t₀} {i : FixedModel φ y₀' y₀}
    {V : ComplexRep K} {hV : V ∈ 𝒜} {U : ComplexRep W} {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι}
    {f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base}
    {f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base} (hf : IsFixedMap j i hι f f₀) :
    fixedPoints ht₀' hy₀' hφ h𝒜 j i (stableClassOver hV (.mk f)) =
      stableClassOver (h𝒜 V U ι hι hV) (.mk f₀) := by
  have h := (exists_fixedPoints (ht₀' := ht₀') (hy₀' := hy₀') hφ h𝒜 j i
    (stableClassOver hV (.mk f))).choose_spec
  obtain ⟨M, hM, N, hN, ι', hι', g, g₀, hg, h1, h2⟩ := h
  exact h2.symm.trans (hg.stableClassOver_eq hφ h𝒜 hf h1)

variable {T₁ T' : Type*} [TopologicalSpace T₁] [MulAction W T₁] [TopologicalSpace T']
  [MulAction K T'] {t₁' : T₁} {t₁ : T'} {ht₁' : ∀ w : W, w • t₁' = t₁'}
  {ht₁ : ∀ k : K, k • t₁ = t₁}
  {Y₁ Y' : Type*} [TopologicalSpace Y₁] [MulAction W Y₁] [TopologicalSpace Y']
  [MulAction K Y'] {y₁' : Y₁} {y₁ : Y'} {hy₁' : ∀ w : W, w • y₁' = y₁'}
  {hy₁ : ∀ k : K, k • y₁ = y₁}

/-- **Naturality of the fixed point map** in both variables. -/
theorem fixedPoints_mapHom (j : FixedModel φ t₀' t₀) (i : FixedModel φ y₀' y₀)
    (j' : FixedModel φ t₁' t₁) (i' : FixedModel φ y₁' y₁)
    (α : PointedEquivariantMap K T' T t₁ t₀) (β : PointedEquivariantMap K Y Y' y₀ y₁)
    (α₀ : PointedEquivariantMap W T₁ T₀ t₁' t₀') (β₀ : PointedEquivariantMap W Y₀ Y₁ y₀' y₁')
    (hα : ∀ t, j.toMap (α₀.1 t) = α.1 (j'.toMap t)) (hβ : ∀ y, i'.toMap (β₀.1 y) = β.1 (i.toMap y))
    (z : StableClassesOver 𝒜 ht₀ hy₀) :
    fixedPoints ht₁' hy₁' hφ h𝒜 j' i' (mapHom α β z : StableClassesOver 𝒜 ht₁ hy₁) =
      mapHom α₀ β₀ (fixedPoints ht₀' hy₀' hφ h𝒜 j i z) := by
  induction z using stableClassOver_induction with | _ V hV c
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ V
  have hN : IsFixedRep (U := N.toRep) φ ι := hι
  induction c using Quotient.inductionOn with
  | h f =>
    obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hN f
    refine Eq.trans ?_ (congrArg _ (fixedPoints_stableClassOver (h𝒜 := h𝒜) hf₀).symm)
    rw [mapHom_stableClassOver]
    refine Eq.trans (congrArg _ (mapHom_stableClassOver α β hV (.mk f))) ?_
    refine fixedPoints_stableClassOver (hι := hN) fun z ↦ ?_
    have h1 : ∀ z, (hN.susp hy₁' hy₁ i').toMap ((repSmashMap hy₀' hy₁' N.toRep β₀).1 z) =
        (repSmashMap hy₀ hy₁ V β).1 ((hN.susp hy₀' hy₀ i).toMap z) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h u y => exact congrArg (Smash.mk (OnePoint.map ι u)) (hβ y)
    have h2 : ∀ z, (hN.susp ht₀' ht₀ j).toMap ((repSmashMap ht₁' ht₀' N.toRep α₀).1 z) =
        (repSmashMap ht₁ ht₀ V α).1 ((hN.susp ht₁' ht₁ j').toMap z) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h u y => exact congrArg (Smash.mk (OnePoint.map ι u)) (hα y)
    exact (h1 _).trans (congrArg _ ((hf₀ _).trans (congrArg _ (h2 z))))

/-- **The fixed point map after inflation is the identity.** -/
theorem fixedPoints_inflHom {𝒞 : AdmissibleReps W} (h : 𝒞 ≤ 𝒜.comap φ) (hℬ : 𝒞 ≤ ℬ)
    (ht : IsClosed ({t₀'} : Set T₀)) (hy : IsClosed ({y₀'} : Set Y₀))
    (z : StableClassesOver 𝒞 ht₀' hy₀') :
    fixedPoints ht₀' hy₀' hφ h𝒜 (FixedModel.infl φ ht) (FixedModel.infl φ hy) (inflHom φ h z) =
      inclusion hℬ z := by
  induction z using stableClassOver_induction with | _ V hV c
  induction c using Quotient.inductionOn with
  | h f =>
    let ι : V →ₗ[ℂ] V.res φ := LinearMap.id (M := V)
    have hι : IsFixedRep (U := V) (V := V.res φ) φ ι := (IsFixedRep.infl φ V.carrier :)
    have hf : IsFixedMap (U := V) (V := V.res φ) (ι := ι) (FixedModel.infl φ ht)
        (FixedModel.infl φ hy) hι (inflMap (V := V.carrier) φ f) f :=
      fun z ↦ (StableClasses.susp_infl hy V _).trans ((inflMap_toInfl φ f z).symm.trans
        (congrArg _ (StableClasses.susp_infl ht V z).symm))
    have h1 : inflHom φ h (stableClassOver hV (.mk f) : StableClassesOver 𝒞 ht₀' hy₀') =
        (stableClassOver (V := V.res φ) (AdmissibleReps.mem_comap.1 (h hV))
          (.mk (inflMap (V := V.carrier) φ f)) :
          StableClassesOver 𝒜 (Inflated.fix (φ := φ) ht₀') (Inflated.fix (φ := φ) hy₀')) :=
      inflHom_stableClassOver φ h hV _
    refine (congrArg _ h1).trans ((fixedPoints_stableClassOver (U := V) (V := V.res φ)
      (ι := ι) (hι := hι) hf).trans ?_)
    exact (inclusion_stableClassOver hℬ hV (.mk f)).symm

/-- For the class of the continuous representations or another class with
`V ∈ ℬ ⇒ φ^*V ∈ 𝒜` the fixed point map after inflation is the identity. -/
theorem fixedPoints_inflHom_self (h : ℬ ≤ 𝒜.comap φ) (ht : IsClosed ({t₀'} : Set T₀))
    (hy : IsClosed ({y₀'} : Set Y₀)) (z : StableClassesOver ℬ ht₀' hy₀') :
    fixedPoints ht₀' hy₀' hφ h𝒜 (FixedModel.infl φ ht) (FixedModel.infl φ hy) (inflHom φ h z) =
      z := by
  rw [fixedPoints_inflHom h le_rfl]
  induction z using stableClassOver_induction with | _ V hV c
  exact inclusion_stableClassOver le_rfl hV c

/-- **Comparison** with the fixed point map for the stable groups over all representations. -/
theorem toStableClasses_fixedPoints (j : FixedModel φ t₀' t₀) (i : FixedModel φ y₀' y₀)
    (z : StableClassesOver 𝒜 ht₀ hy₀) :
    toStableClasses ℬ ht₀' hy₀' (fixedPoints ht₀' hy₀' hφ h𝒜 j i z) =
      StableClasses.fixedPoints ht₀' hy₀' hφ j i (toStableClasses 𝒜 ht₀ hy₀ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ V
  have hN : IsFixedRep (U := N.toRep) φ ι := hι
  induction c using Quotient.inductionOn with
  | h f =>
    obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hN f
    refine (congrArg _ (fixedPoints_stableClassOver (h𝒜 := h𝒜) hf₀)).trans ?_
    refine (toStableClasses_stableClassOver _ _).trans ?_
    refine (StableClasses.fixedPoints_stableClass hφ hf₀).symm.trans ?_
    exact congrArg _ (toStableClasses_stableClassOver hV (.mk f)).symm

end StableClassesOver

end TopComb
