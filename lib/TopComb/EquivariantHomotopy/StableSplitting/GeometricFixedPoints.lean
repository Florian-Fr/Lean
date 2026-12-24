module

public import TopComb.EquivariantHomotopy.StableSplitting.FixedModel

/-!
# The fixed point map on stable equivariant homotopy

Let `φ : K → W` be a surjective homomorphism of groups with kernel `H`, for example the projection
`NH → NH/H`. A pointed `K`-map `f : S^V ∧ T → S^V ∧ Y`, for a complex representation `V` of `K`,
induces the pointed `W`-map `f^H : S^{V^H} ∧ T^H → S^{V^H} ∧ Y^H` between the fixed point spaces of
`H`. This defines a natural map

`ω₀ᴷ(T; Y) → ω₀ᵂ(T^H; Y^H)` (`TopComb.StableClasses.fixedPoints`).

The fixed point spaces enter in the form of models `T₀ → T`, `Y₀ → Y`, see `TopComb.FixedModel`. For
a `W`-space the composite of inflation and the fixed point map is the identity
(`TopComb.StableClasses.fixedPoints_infl`). Compare T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, Section II.7, where these maps are used on the level of adjacent families.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {K W : Type*} [Group K] [Group W] {φ : K →* W}

section Rep

variable {Y₀ Y : Type*} [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y]
  {y₀' : Y₀} {y₀ : Y} {hy₀' : ∀ w : W, w • y₀' = y₀'} {hy₀ : ∀ k : K, k • y₀ = y₀}
  {T₀ T : Type*} [TopologicalSpace T₀] [MulAction W T₀] [TopologicalSpace T] [MulAction K T]
  {t₀' : T₀} {t₀ : T} {ht₀' : ∀ w : W, w • t₀' = t₀'} {ht₀ : ∀ k : K, k • t₀ = t₀}
  {P₀ P U V L₀ L : Type*}
  [NormedAddCommGroup P₀] [NormedSpace ℂ P₀] [FiniteDimensional ℂ P₀] [DistribMulAction W P₀]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U]
  [NormedAddCommGroup L₀] [NormedSpace ℂ L₀] [FiniteDimensional ℂ L₀] [DistribMulAction W L₀]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [DistribMulAction K P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L] [DistribMulAction K L]

variable (hy₀' hy₀) in
/-- The model `S^{V^H} ∧ Y₀ → S^V ∧ Y` of the fixed points of a suspension. -/
def IsFixedRep.susp {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (i : FixedModel φ y₀' y₀) :
    FixedModel φ (Smash.base : RepSuspension W U hy₀') (Smash.base : RepSuspension K V hy₀) :=
  hι.model.smash i hy₀' hy₀

theorem IsFixedRep.susp_mk {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (i : FixedModel φ y₀' y₀)
    (u : OnePoint U) (y : Y₀) : (hι.susp hy₀' hy₀ i).toMap (Smash.mk u y) =
      Smash.mk (OnePoint.map ι u) (i.toMap y) := rfl

/-- The models of the suspensions are compatible with translations. -/
theorem IsFixedRep.susp_translate {ιP : P₀ →ₗ[ℂ] P} {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι)
    {ιL : L₀ →ₗ[ℂ] L} (hL : IsFixedRep φ ιL) (i : FixedModel φ y₀' y₀) (e₀ : (P₀ × U) ≃ₗ[ℂ] L₀)
    (e : (P × V) ≃ₗ[ℂ] L) (he : ∀ p u, ιL (e₀ (p, u)) = e (ιP p, ι u)) (p : P₀)
    (z : RepSuspension W U hy₀') :
    (hL.susp hy₀' hy₀ i).toMap (translate hy₀' (e₀.restrictScalars ℝ) p z) =
      translate hy₀ (e.restrictScalars ℝ) (ιP p) ((hι.susp hy₀' hy₀ i).toMap z) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [translate_base, (hL.susp hy₀' hy₀ i).map_base, (hι.susp hy₀' hy₀ i).map_base,
      translate_base]
  | hmk v y =>
    rw [translate_mk]
    refine Eq.trans ?_ (translate_mk hy₀ (e.restrictScalars ℝ) (ιP p) (ι v) (i.toMap y)).symm
    exact congrArg (fun l : L ↦ (Smash.mk (l : OnePoint L) (i.toMap y) : RepSuspension K L hy₀))
      (he p v)

/-- The pointed `W`-map `f₀` is the restriction of the pointed `K`-map `f` to the fixed points. -/
def IsFixedMap (j : FixedModel φ t₀' t₀) (i : FixedModel φ y₀' y₀) {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep φ ι)
    (f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base)
    (f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base) : Prop :=
  ∀ z, (hι.susp hy₀' hy₀ i).toMap (f₀.1 z) = f.1 ((hι.susp ht₀' ht₀ j).toMap z)

/-- Stabilization is compatible with the passage to fixed points. -/
theorem IsFixedMap.stab {j : FixedModel φ t₀' t₀} {i : FixedModel φ y₀' y₀}
    {ιP : P₀ →ₗ[ℂ] P} {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι} {ιL : L₀ →ₗ[ℂ] L}
    (hL : IsFixedRep φ ιL) {e₀ : (P₀ × U) ≃ₗ[ℂ] L₀} (he₀ : ∀ (w : W) p, e₀ (w • p) = w • e₀ p)
    {e : (P × V) ≃ₗ[ℂ] L} (he : ∀ (k : K) p, e (k • p) = k • e p)
    (h : ∀ p u, ιL (e₀ (p, u)) = e (ιP p, ι u))
    {f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base}
    {f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base} (hf : IsFixedMap j i hι f f₀) :
    IsFixedMap j i hL (stabMap (e.restrictScalars ℝ) he f)
      (stabMap (e₀.restrictScalars ℝ) he₀ f₀) := fun z ↦ by
  obtain ⟨p, z, rfl⟩ := exists_translate_eq ht₀' (e₀.restrictScalars ℝ) z
  refine (congrArg (hL.susp hy₀' hy₀ i).toMap (stabMap_translate ht₀' hy₀' _ he₀ f₀ p z)).trans ?_
  refine (hι.susp_translate hL i e₀ e h p _).trans ?_
  refine (congrArg _ (hf z)).trans ?_
  refine (stabMap_translate ht₀ hy₀ (e.restrictScalars ℝ) he f _ _).symm.trans ?_
  exact congrArg _ (hι.susp_translate hL j e₀ e h p z).symm

theorem IsFixedMap.exists (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι)
    (f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base) :
    ∃ f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base, IsFixedMap j i hι f f₀ :=
  FixedModel.exists_map hφ _ _ f

end Rep

/-- The fixed vectors of a sum of representations. -/
theorem IsFixedRep.sum {P₀ P U V L : Type*}
    [NormedAddCommGroup P₀] [NormedSpace ℂ P₀] [DistribMulAction W P₀]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [DistribMulAction W U]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [DistribMulAction K P]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction K V]
    [NormedAddCommGroup L] [NormedSpace ℂ L] [DistribMulAction K L]
    {ιP : P₀ →ₗ[ℂ] P} (hP : IsFixedRep φ ιP) {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι)
    {e : (P × V) ≃ₗ[ℂ] L} (he : ∀ (k : K) p, e (k • p) = k • e p) :
    IsFixedRep φ ((e : (P × V) →ₗ[ℂ] L) ∘ₗ (ιP.prodMap ι)) where
  injective := e.injective.comp (hP.injective.prodMap hι.injective)
  map_smul k p := by
    change e (ιP (φ k • p.1), ι (φ k • p.2)) = k • e (ιP p.1, ι p.2)
    rw [hP.map_smul, hι.map_smul, ← he]
    rfl
  exists_eq l hl := by
    obtain ⟨⟨p, v⟩, rfl⟩ := e.surjective l
    have h : ∀ k, φ k = 1 → (k • p, k • v) = (p, v) := fun k hk ↦
      e.injective ((he k (p, v)).trans (hl k hk))
    obtain ⟨p, rfl⟩ := hP.exists_eq p fun k hk ↦ congrArg Prod.fst (h k hk)
    obtain ⟨v, rfl⟩ := hι.exists_eq v fun k hk ↦ congrArg Prod.snd (h k hk)
    exact ⟨(p, v), rfl⟩

section Stable

variable {T₀ T : Type*} [TopologicalSpace T₀] [MulAction W T₀] [TopologicalSpace T] [MulAction K T]
  {t₀' : T₀} {t₀ : T} {ht₀' : ∀ w : W, w • t₀' = t₀'} {ht₀ : ∀ k : K, k • t₀ = t₀}
  {Y₀ Y : Type*} [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y]
  {y₀' : Y₀} {y₀ : Y} {hy₀' : ∀ w : W, w • y₀' = y₀'} {hy₀ : ∀ k : K, k • y₀ = y₀}
  {U U' V V' : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U]
  [SMulCommClass W ℂ U] [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U']
  [DistribMulAction W U'] [SMulCommClass W ℂ U']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V]
  [SMulCommClass K ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  [DistribMulAction K V'] [SMulCommClass K ℂ V']

/-- Representatives of the same stable `K`-map have fixed point maps which represent the same stable
`W`-map. -/
theorem IsFixedMap.stableClass_eq (hφ : Function.Surjective φ) {j : FixedModel φ t₀' t₀}
    {i : FixedModel φ y₀' y₀} {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι} {ι' : U' →ₗ[ℂ] V'}
    {hι' : IsFixedRep φ ι'}
    {f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base}
    {f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base} (hf : IsFixedMap j i hι f f₀)
    {f' : PointedEquivariantMap K (RepSuspension K V' ht₀) (RepSuspension K V' hy₀) Smash.base
      Smash.base}
    {f₀' : PointedEquivariantMap W (RepSuspension W U' ht₀') (RepSuspension W U' hy₀') Smash.base
      Smash.base} (hf' : IsFixedMap j i hι' f' f₀')
    (h : (stableClass (.mk f) : StableClasses ht₀ hy₀) = stableClass (.mk f')) :
    (stableClass (.mk f₀) : StableClasses ht₀' hy₀') = stableClass (.mk f₀') := by
  obtain ⟨L, P, P', e, he, e', he', hs⟩ := stableClass_eq_iff.1 h
  obtain ⟨P₀, ιP, hP⟩ := exists_fixedRep hφ P.Space
  obtain ⟨P₀', ιP', hP'⟩ := exists_fixedRep hφ P'.Space
  have h1 := hP.sum hι he
  have h2 := hP'.sum hι' he'
  obtain ⟨θ, hθ, hθW⟩ := h1.exists_equiv h2 hφ
  have h3 := hf.stab h2 hθW he (fun p u ↦ hθ (p, u))
  have h4 := hf'.stab (e₀ := LinearEquiv.refl ℂ (P₀'.Space × U')) h2 (fun _ _ ↦ rfl) he'
    (fun p u ↦ rfl)
  have h5 := FixedModel.homotopic_of hφ _ _ (Quotient.exact hs) h3 h4
  rw [← stableClass_stab hθW (.mk f₀), ← stableClass_stab
    (φ := LinearEquiv.refl ℂ (P₀'.Space × U')) (fun _ _ ↦ rfl) (.mk f₀')]
  exact congrArg stableClass (Quotient.sound h5)

namespace StableClasses

theorem exists_fixedPoints (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) (z : StableClasses ht₀ hy₀) :
    ∃ y : StableClasses ht₀' hy₀', ∃ (M : ComplexModule K) (N : ComplexModule W)
      (ι : N.Space →ₗ[ℂ] M.Space) (hι : IsFixedRep φ ι) (f : PointedEquivariantMap K
        (RepSuspension K M.Space ht₀) (RepSuspension K M.Space hy₀) Smash.base Smash.base)
      (f₀ : PointedEquivariantMap W (RepSuspension W N.Space ht₀') (RepSuspension W N.Space hy₀')
        Smash.base Smash.base), IsFixedMap j i hι f f₀ ∧ stableClass (.mk f) = z ∧
          stableClass (.mk f₀) = y := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ M.Space
  induction c using Quotient.inductionOn with
  | h f =>
    obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hι f
    exact ⟨_, M, N, ι, hι, f, f₀, hf₀, rfl, rfl⟩

variable (ht₀' hy₀') in
/-- **The fixed point map** `ω₀ᴷ(T; Y) → ω₀ᵂ(T^H; Y^H)`, for `W = K/H`: it sends the class of
`f : S^V ∧ T → S^V ∧ Y` to the class of the map `f^H` between the fixed point sets of `H`. -/
def fixedPoints (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀) (i : FixedModel φ y₀' y₀)
    (z : StableClasses ht₀ hy₀) : StableClasses ht₀' hy₀' :=
  (exists_fixedPoints hφ j i z).choose

/-- The fixed point map on representatives. -/
theorem fixedPoints_stableClass (hφ : Function.Surjective φ) {j : FixedModel φ t₀' t₀}
    {i : FixedModel φ y₀' y₀} {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι}
    {f : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base}
    {f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base} (hf : IsFixedMap j i hι f f₀) :
    fixedPoints ht₀' hy₀' hφ j i (stableClass (.mk f)) = stableClass (.mk f₀) := by
  have h := (exists_fixedPoints (ht₀' := ht₀') (hy₀' := hy₀') hφ j i
    (stableClass (.mk f))).choose_spec
  obtain ⟨M, N, ι', hι', g, g₀, hg, h1, h2⟩ := h
  exact h2.symm.trans (hg.stableClass_eq hφ hf h1)

variable {T₁ T' : Type*} [TopologicalSpace T₁] [MulAction W T₁] [TopologicalSpace T']
  [MulAction K T']
  {t₁' : T₁} {t₁ : T'} {ht₁' : ∀ w : W, w • t₁' = t₁'} {ht₁ : ∀ k : K, k • t₁ = t₁}
  {Y₁ Y' : Type*} [TopologicalSpace Y₁] [MulAction W Y₁] [TopologicalSpace Y']
  [MulAction K Y'] {y₁' : Y₁} {y₁ : Y'} {hy₁' : ∀ w : W, w • y₁' = y₁'}
  {hy₁ : ∀ k : K, k • y₁ = y₁}

/-- **Naturality of the fixed point map** in both variables. -/
theorem fixedPoints_map (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) (j' : FixedModel φ t₁' t₁) (i' : FixedModel φ y₁' y₁)
    (α : PointedEquivariantMap K T' T t₁ t₀) (β : PointedEquivariantMap K Y Y' y₀ y₁)
    (α₀ : PointedEquivariantMap W T₁ T₀ t₁' t₀') (β₀ : PointedEquivariantMap W Y₀ Y₁ y₀' y₁')
    (hα : ∀ t, j.toMap (α₀.1 t) = α.1 (j'.toMap t)) (hβ : ∀ y, i'.toMap (β₀.1 y) = β.1 (i.toMap y))
    (z : StableClasses ht₀ hy₀) :
    fixedPoints ht₁' hy₁' hφ j' i' (StableClasses.map α β z : StableClasses ht₁ hy₁) =
      StableClasses.map α₀ β₀ (fixedPoints ht₀' hy₀' hφ j i z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ M.Space
  induction c using Quotient.inductionOn with
  | h f =>
    obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hι f
    refine Eq.trans ?_ (congrArg _ (fixedPoints_stableClass hφ hf₀).symm)
    rw [map_stableClass]
    refine Eq.trans (congrArg _ (map_stableClass α β (.mk f))) ?_
    refine fixedPoints_stableClass hφ (hι := hι) fun z ↦ ?_
    have h1 : ∀ z, (hι.susp hy₁' hy₁ i').toMap ((repSmashMap hy₀' hy₁' N.Space β₀).1 z) =
        (repSmashMap hy₀ hy₁ M.Space β).1 ((hι.susp hy₀' hy₀ i).toMap z) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h u y => exact congrArg (Smash.mk (OnePoint.map ι u)) (hβ y)
    have h2 : ∀ z, (hι.susp ht₀' ht₀ j).toMap ((repSmashMap ht₁' ht₀' N.Space α₀).1 z) =
        (repSmashMap ht₁ ht₀ M.Space α).1 ((hι.susp ht₁' ht₁ j').toMap z) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h u y => exact congrArg (Smash.mk (OnePoint.map ι u)) (hα y)
    refine (h1 _).trans (congrArg _ ((hf₀ _).trans (congrArg _ (h2 z))))

/-- The fixed vectors of an inflated representation. -/
theorem _root_.TopComb.IsFixedRep.infl (φ : K →* W) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [DistribMulAction W V] :
    IsFixedRep (U := V) (V := Inflated φ V) φ (LinearMap.id (M := V)) :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun v _ ↦ ⟨v, rfl⟩⟩

theorem susp_infl {Q : Type*} [TopologicalSpace Q] [MulAction W Q] {q₀ : Q}
    {hq₀ : ∀ w : W, w • q₀ = q₀} (hq : IsClosed ({q₀} : Set Q)) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction W V] (z : RepSuspension W V hq₀) :
    ((IsFixedRep.infl φ V).susp hq₀ (Inflated.fix (φ := φ) hq₀) (FixedModel.infl φ hq)).toMap z =
      (toInfl φ hq₀ V).1 (Inflated.of φ z) := by
  induction z using RepSuspension.induction with
  | hbase => rfl
  | hmk v x => rfl

/-- **The fixed point map after inflation is the identity.** -/
theorem fixedPoints_infl (hφ : Function.Surjective φ) (ht : IsClosed ({t₀'} : Set T₀))
    (hy : IsClosed ({y₀'} : Set Y₀)) (z : StableClasses ht₀' hy₀') :
    fixedPoints ht₀' hy₀' hφ (FixedModel.infl φ ht) (FixedModel.infl φ hy) (infl φ z) = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  induction c using Quotient.inductionOn with
  | h f =>
    refine (congrArg _ (infl_stableClass φ _)).trans
      (fixedPoints_stableClass hφ (hι := IsFixedRep.infl φ M.Space) fun z ↦ ?_)
    rw [susp_infl, susp_infl]
    exact (inflMap_toInfl φ f z).symm

end StableClasses

end Stable

end TopComb
