module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.EvaluationDegrees
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.FibreRetracts
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.OrbitMaps

/-!
# The values of a stable map and the fibres of a compact `G`-ENR

Let `K` be a closed subgroup of a compact Lie group `G`, let `Y` be a `G`-space such that the
path components of the fixed point sets are open, and let `b = (p, r) : Z → G/K × Y` be a compact
`G`-ENR. Let `z ∈ ω₀ᴳ((G/K)⁺; Y⁺)` be a stable map whose value at `eK` is the image of the class of
the fibre `p⁻¹(eK) → Y` under `U(K; Y) → ω₀ᴷ(Y⁺)`. Then for each closed subgroup `M` of a closed
subgroup `H` of `G` and each point `x ∈ (G/K)^M` the value of `z` at `x` is the image of the class
of the fibre `p⁻¹(x) → Y` under `U(M; Y) → ω₀ᴹ(Y⁺)`
(`TopComb.LiePlusClasses.evaluation_eq_toLieClasses_fibre`).

The two elements of `ω₀ᴹ(Y⁺)` have the same degrees `d_{L,C}`, which are Euler characteristics of
parts of the fixed point sets of the fibres.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 3, p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

namespace LiePlusClasses

open AdmissibleReps StableClassesOver RetractClassGroupOver

/-- Translation with `g` maps the path components of `Y^L` to those of `Y^{L'}`, `L' = g L g⁻¹`. -/
theorem joinedIn_fixedSet_smul {Γ Γ' G Y : Type*} [Group Γ] [Group Γ'] [Group G]
    [TopologicalSpace Y] [MulAction Γ Y] [MulAction Γ' Y] [MulAction G Y] [ContinuousConstSMul G Y]
    {L : Subgroup Γ} {L' : Subgroup Γ'} (g : G)
    (hL : ∀ y : Y, y ∈ fixedSet L Y → g • y ∈ fixedSet L' Y) {y y' : Y}
    (h : JoinedIn (fixedSet L Y) y y') : JoinedIn (fixedSet L' Y) (g • y) (g • y') :=
  (h.map (continuous_const_smul g).continuousOn).mono (by rintro _ ⟨u, hu, rfl⟩; exact hL u hu)

/-- Two subspaces of `Z` which are related by a homeomorphism of `Z` are homeomorphic. -/
def homeomorphOfIsEmbedding {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] {i : A → Z} {j : B → Z} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (σ : Z ≃ₜ Z) (h : σ '' range i = range j) : A ≃ₜ B :=
  hi.toHomeomorph.trans ((σ.image _).trans ((Homeomorph.setCongr h).trans hj.toHomeomorph.symm))

/-- The inclusion of `{w ∈ F^L | f(w) ∈ C}` into `Z`, for a fibre `F` of a `G`-map `Z → G/K` and a
map `f : F → Y`, is an embedding. -/
theorem isEmbedding_fixedFiberOver {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (φ : Γ →ₜ* G) {K : Subgroup G}
    {Z : GSpaceCat.{0} G} (p : Z ⟶ cosetSpace K) (q : G ⧸ K) (hq : ∀ γ : Γ, φ γ • q = q)
    {Y : GSpaceCat.{0} Γ} (f : orbitFibre φ p q hq ⟶ Y) (L : Subgroup Γ) (y : Y) :
    IsEmbedding fun w : fixedFiberOver L y f ↦ fibreInclusion φ p q hq w.1.1 := by
  have h1 : IsEmbedding (fibreInclusion φ p q hq) :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : {z : Z | p.toFun z = q} → Z))
  have h2 : IsEmbedding fun w : FixedCopy L (orbitFibre φ p q hq) ↦ w.1 :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : fixedPoints L (orbitFibre φ p q hq) → _))
  have h3 : IsEmbedding fun w : fixedFiberOver L y f ↦
      (w.1 : FixedCopy L (orbitFibre φ p q hq)) := IsEmbedding.subtypeVal
  exact h1.comp (h2.comp h3)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {H K : Subgroup G} {M : Subgroup H}
  [CompactSpace K] [hKL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]
  [CompactSpace M] [hML : Fact (TopologicalGroup.IsFiniteDimRealLieGroup M)]
  {Y : GSpaceCat.{0} G} [T2Space Y]

/-- The inclusion of a subgroup `M` of a subgroup `H` of `G`. -/
abbrev subgroupInclusionHom₂ (M : Subgroup H) : M →ₜ* G :=
  (subgroupInclusionHom H).comp (subgroupInclusionHom M)

/-- **The values of a stable map and the fibres**: let `b = (p, r) : Z → G/K × Y` be a compact
`G`-ENR and `z ∈ ω₀ᴳ((G/K)⁺; Y⁺)` a stable map whose value at `eK` is the image of the class of
`p⁻¹(eK) → Y` in `ω₀ᴷ(Y⁺)`. Then for closed subgroups `M ⊆ H ⊆ G` and `x ∈ (G/K)^M` the value of `z`
at `x` is the image of the class of `p⁻¹(x) → Y` in `ω₀ᴹ(Y⁺)`. -/
theorem evaluation_eq_toLieClasses_fibre (hY : HasOpenFixedComponents G Y)
    (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) (hM : IsClosed (M : Set H))
    (b : CompactGENROver (orbitProduct K Y))
    (z : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))
      (AddBasepoint.smul_base (G := G) (Z := Y)))
    (hz : evaluation K ((1 : G) : G ⧸ K) smul_unitCoset z =
      toLieClasses (GSpaceCat.res (subgroupInclusionHom K) Y)
        (of (b.fibre (subgroupInclusionHom K) hK _ smul_unitCoset)))
    (x : G ⧸ K) (hx : ∀ m : M, m • x = x) :
    evaluation (X := G ⧸ K) (Y := Y) M x hx (resHomSubgroup H z : StableClassesOver (continuous H)
      (AddBasepoint.smul_base (G := H) (Z := G ⧸ K)) (AddBasepoint.smul_base (G := H) (Z := Y))) =
        toLieClasses (GSpaceCat.res (subgroupInclusionHom M)
          (GSpaceCat.res (subgroupInclusionHom H) Y))
            (of (b.fibre (subgroupInclusionHom₂ M) hK x hx)) := by
  have hYM : HasOpenFixedComponents M Y := (hY.subgroup H).subgroup M
  have hYK : HasOpenFixedComponents K Y := hY.subgroup K
  let YM := GSpaceCat.res (subgroupInclusionHom M) (GSpaceCat.res (subgroupInclusionHom H) Y)
  let YK := GSpaceCat.res (subgroupInclusionHom K) Y
  have : T2Space YM := inferInstanceAs (T2Space Y)
  have : T2Space YK := inferInstanceAs (T2Space Y)
  refine eq_of_lieDegree (X := YM) hYM fun L hL (y : Y) hy ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let L₀ : Subgroup G := (L.map M.subtype).map H.subtype
  let L' : Subgroup K := (L₀.comap (MulAut.conj g).toMonoidHom).comap K.subtype
  have hmem (l' : K) : l' ∈ L' ↔ ∃ l ∈ L, ((l : H) : G) = g * l' * g⁻¹ := by
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
      exact ⟨l, hl, h⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨_, ⟨l, hl, rfl⟩, h⟩
  have hL' : IsClosed (L' : Set K) := by
    have h1 : IsClosed (L₀ : Set G) := isClosed_map_subtype hH (isClosed_map_subtype hM hL)
    exact h1.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hLL' (l : M) (hl : l ∈ L) : ∃ l' ∈ L', (l' : G) = g⁻¹ * ((l : H) : G) * g := by
    have h1 : ((l : H) : G) • ((g : G) : G ⧸ K) = g := hx l
    have h2 : g⁻¹ * ((l : H) : G) * g ∈ K := by
      have h3 : g⁻¹ * (((l : H) : G) * g) ∈ K :=
        QuotientGroup.eq.1 (Eq.symm (h1 : ((((l : H) : G) * g : G) : G ⧸ K) = g))
      rwa [← mul_assoc] at h3
    exact ⟨⟨_, h2⟩, (hmem _).2 ⟨l, hl, by group⟩, rfl⟩
  have hf1 (u : Y) (hu : u ∈ fixedSet L YM) : g⁻¹ • u ∈ fixedSet L' YK := fun l' hl' ↦ by
    obtain ⟨l, hl, e⟩ := (hmem l').1 hl'
    have h5 : ((l : H) : G) • u = u := hu l hl
    change (l' : G) • g⁻¹ • u = g⁻¹ • u
    rw [smul_smul, ← (show g⁻¹ * ((l : H) : G) = l' * g⁻¹ by rw [e]; group), mul_smul, h5]
  have hf2 (u : Y) (hu : u ∈ fixedSet L' YK) : g • u ∈ fixedSet L YM := fun l hl ↦ by
    obtain ⟨l', hl', e⟩ := hLL' l hl
    have h5 : (l' : G) • u = u := hu l' hl'
    change ((l : H) : G) • g • u = g • u
    rw [smul_smul, ← (show g * (l' : G) = ((l : H) : G) * g by rw [e]; group), mul_smul, h5]
  have hj (u : Y) : JoinedIn (fixedSet L YM) y (g • u) ↔ JoinedIn (fixedSet L' YK) (g⁻¹ • y) u := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := joinedIn_fixedSet_smul (Y := Y) g⁻¹ hf1 h
      rwa [inv_smul_smul] at h1
    · have h1 := joinedIn_fixedSet_smul (Y := Y) g hf2 h
      rwa [smul_inv_smul] at h1
  have hg : ((g : G) : G ⧸ K) = g • ((1 : G) : G ⧸ K) := congrArg QuotientGroup.mk (mul_one g).symm
  refine (lieDegree_evaluation_eq (Y := Y) z g hLL' (fun l' hl' ↦ (hmem l').1 hl') smul_unitCoset
    hx hg _ (isClopen_fixedPathComponent hYK (hf1 y hy)) fun u u' h ↦ ?_).trans ?_
  · change JoinedIn (fixedSet L YM) y u.1 ↔ JoinedIn (fixedSet L' YK) (g⁻¹ • y) u'.1
    rw [h]
    exact hj u'.1
  rw [hz]
  refine (lieDegree_toLieClasses (X := YK) hYK hL' (hf1 y hy) _).trans
    (Eq.trans ?_ (lieDegree_toLieClasses (X := YM) hYM hL hy _).symm)
  have := b.isGENR.continuousSMul
  let p := b.map ≫ orbitProduct.fst K Y
  have hp1 (w : b.space) : p.toFun w = ((1 : G) : G ⧸ K) ↔ p.toFun (g • w) = (g : G ⧸ K) := by
    rw [p.map_smul, hg]
    exact (MulAction.injective g).eq_iff.symm
  refine Cech.eulerChar_eq_of_homeomorph (homeomorphOfIsEmbedding
    (isEmbedding_fixedFiberOver (subgroupInclusionHom K) p _ smul_unitCoset
      (b.fibre (subgroupInclusionHom K) hK _ smul_unitCoset).map L' (g⁻¹ • y))
    (isEmbedding_fixedFiberOver (subgroupInclusionHom₂ M) p _ hx
      (b.fibre (subgroupInclusionHom₂ M) hK _ hx).map L y) (Homeomorph.smul g) ?_) rfl
  have hr (w : b.space) : (b.map.toFun (g • w)).2 = g • (b.map.toFun w).2 :=
    (congrArg Prod.snd (b.map.map_smul g w) :)
  ext w
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    let v : b.space := u.1.1.1
    have h1 : p.toFun v = ((1 : G) : G ⧸ K) := u.1.1.2
    have h2 (l' : K) (hl' : l' ∈ L') : (l' : G) • v = v :=
      congrArg Subtype.val (u.1.2 ⟨l', hl'⟩)
    have h3 : JoinedIn (fixedSet L' YK) (g⁻¹ • y) (b.map.toFun v).2 := u.2
    have h4 (l : L) : (((l : M) : H) : G) • g • v = g • v := by
      obtain ⟨l', hl', e⟩ := hLL' l l.2
      rw [smul_smul, ← (show g * (l' : G) = (((l : M) : H) : G) * g by rw [e]; group), mul_smul,
        h2 l' hl']
    refine ⟨⟨⟨⟨g • v, (hp1 v).1 h1⟩, fun l ↦ Subtype.ext (h4 l)⟩, ?_⟩, rfl⟩
    change JoinedIn (fixedSet L YM) y (b.map.toFun (g • v)).2
    rw [hr]
    exact (hj _).2 h3
  · rintro ⟨u, rfl⟩
    let v : b.space := u.1.1.1
    have hv : g • g⁻¹ • v = v := smul_inv_smul g v
    have h1 : p.toFun v = (g : G ⧸ K) := u.1.1.2
    have h2 (l : M) (hl : l ∈ L) : ((l : H) : G) • v = v :=
      congrArg Subtype.val (u.1.2 ⟨l, hl⟩)
    have h3 : JoinedIn (fixedSet L YM) y (b.map.toFun v).2 := u.2
    have h4 (l' : L') : ((l' : K) : G) • g⁻¹ • v = g⁻¹ • v := by
      obtain ⟨l, hl, e⟩ := (hmem l').1 l'.2
      rw [smul_smul, ← (show g⁻¹ * ((l : H) : G) = ((l' : K) : G) * g⁻¹ by rw [e]; group),
        mul_smul, h2 l hl]
    refine ⟨_, ⟨⟨⟨⟨g⁻¹ • v, (hp1 _).2 (by rw [hv]; exact h1)⟩, fun l ↦ Subtype.ext (h4 l)⟩, ?_⟩,
      rfl⟩, hv⟩
    change JoinedIn (fixedSet L' YK) (g⁻¹ • y) (b.map.toFun (g⁻¹ • v)).2
    refine (hj _).1 ?_
    rw [← hr, hv]
    exact h3

end LiePlusClasses

end TopComb
