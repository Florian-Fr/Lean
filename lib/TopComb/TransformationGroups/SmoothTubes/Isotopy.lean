module

public import TopComb.TransformationGroups.SmoothTubes.GBundle
public import TopComb.TransformationGroups.SmoothTubes.Rescaling
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Invariant tubular neighbourhoods and their isotopies

Let `f : A → M` be an equivariant map of `G`-manifolds. An open invariant tube of `f` is a smooth
`G`-vector bundle `ξ` over `A` with an equivariant diffeomorphism `φ` of `E(ξ)` onto an open subset
of `M` that is `f` on the zero section. For the inclusion `f` of a closed invariant submanifold this
is an open invariant tubular neighbourhood in the sense of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 306. An isotopy (p. 309) from the tube
`ψ : E(η) → M` to the tube `φ : E(ξ) → M` is a smooth family `Φ_t : E(ξ) → M` of tubes with
`Φ_1 = φ` and `Φ_0 = ψ ∘ θ` for a smooth vector bundle equivalence `θ : E(ξ) → E(η)`.

* `TopComb.IsInvariantTube G IA IM f φ`: the map `φ : E(ξ) → M` is an open invariant tube;
* `TopComb.SmoothBundleEquiv`: smooth vector bundle equivalences;
* `TopComb.TubeIsotopic G IA IM f φ ψ θ`: the existence of an isotopy with the equivalence `θ`;
* `TopComb.TubeIsotopic.symm`, `TopComb.TubeIsotopic.trans`: inverse and composite;
* `TopComb.IsInvariantTube.exists_tubeIsotopic_of_range_subset`: two tubes of which one has its
  image in the image of the other are isotopic.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function Manifold

open scoped Topology ContDiff Manifold

namespace TopComb

section BundleEquiv

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA)
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ξ : A → Type*) [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ]
  (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℝ F']
  (η : A → Type*) [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {ζ : A → Type*} [TopologicalSpace (TotalSpace F'' ζ)]
  [∀ x, TopologicalSpace (ζ x)] [∀ x, AddCommGroup (ζ x)] [∀ x, Module ℝ (ζ x)]
  [FiberBundle F'' ζ]

/-- **Smooth vector bundle equivalence.** Linear isomorphisms `ξ x ≃ η x` for which the maps of
total spaces in both directions are smooth. -/
structure SmoothBundleEquiv where
  /-- The linear isomorphisms of the fibres. -/
  toEquiv : ∀ x, ξ x ≃ₗ[ℝ] η x
  /-- The map `E(ξ) → E(η)` is smooth. -/
  contMDiff_toFun : ContMDiff (IA.prod 𝓘(ℝ, F)) (IA.prod 𝓘(ℝ, F')) ∞
    (fun p : TotalSpace F ξ ↦ (⟨p.proj, toEquiv p.proj p.2⟩ : TotalSpace F' η))
  /-- The map `E(η) → E(ξ)` is smooth. -/
  contMDiff_invFun : ContMDiff (IA.prod 𝓘(ℝ, F')) (IA.prod 𝓘(ℝ, F)) ∞
    (fun p : TotalSpace F' η ↦ (⟨p.proj, (toEquiv p.proj).symm p.2⟩ : TotalSpace F ξ))

variable {IA F ξ F' η}

namespace SmoothBundleEquiv

/-- The diffeomorphism of total spaces of a smooth vector bundle equivalence. -/
def total (θ : SmoothBundleEquiv IA F ξ F' η) :
    TotalSpace F ξ ≃ₘ⟮IA.prod 𝓘(ℝ, F), IA.prod 𝓘(ℝ, F')⟯ TotalSpace F' η where
  toFun p := ⟨p.proj, θ.toEquiv p.proj p.2⟩
  invFun p := ⟨p.proj, (θ.toEquiv p.proj).symm p.2⟩
  left_inv p := by obtain ⟨x, v⟩ := p; simp
  right_inv p := by obtain ⟨x, v⟩ := p; simp
  contMDiff_toFun := θ.contMDiff_toFun
  contMDiff_invFun := θ.contMDiff_invFun

theorem total_apply (θ : SmoothBundleEquiv IA F ξ F' η) (p : TotalSpace F ξ) :
    θ.total p = ⟨p.proj, θ.toEquiv p.proj p.2⟩ := rfl

theorem total_mk (θ : SmoothBundleEquiv IA F ξ F' η) (x : A) (v : ξ x) :
    θ.total ⟨x, v⟩ = ⟨x, θ.toEquiv x v⟩ := rfl

/-- The inverse of a smooth vector bundle equivalence. -/
def symm (θ : SmoothBundleEquiv IA F ξ F' η) : SmoothBundleEquiv IA F' η F ξ where
  toEquiv x := (θ.toEquiv x).symm
  contMDiff_toFun := θ.contMDiff_invFun
  contMDiff_invFun := θ.contMDiff_toFun

theorem symm_total_apply (θ : SmoothBundleEquiv IA F ξ F' η) (p : TotalSpace F' η) :
    θ.symm.total p = θ.total.symm p := rfl

@[simp]
theorem total_symm_total (θ : SmoothBundleEquiv IA F ξ F' η) (p : TotalSpace F ξ) :
    θ.symm.total (θ.total p) = p :=
  θ.total.symm_apply_apply p

@[simp]
theorem total_total_symm (θ : SmoothBundleEquiv IA F ξ F' η) (p : TotalSpace F' η) :
    θ.total (θ.symm.total p) = p :=
  θ.total.apply_symm_apply p

/-- The composite of two smooth vector bundle equivalences. -/
def trans (θ : SmoothBundleEquiv IA F ξ F' η) (θ' : SmoothBundleEquiv IA F' η F'' ζ) :
    SmoothBundleEquiv IA F ξ F'' ζ where
  toEquiv x := (θ.toEquiv x).trans (θ'.toEquiv x)
  contMDiff_toFun := θ'.contMDiff_toFun.comp θ.contMDiff_toFun
  contMDiff_invFun := θ.contMDiff_invFun.comp θ'.contMDiff_invFun

theorem trans_total_apply (θ : SmoothBundleEquiv IA F ξ F' η)
    (θ' : SmoothBundleEquiv IA F' η F'' ζ) (p : TotalSpace F ξ) :
    (θ.trans θ').total p = θ'.total (θ.total p) := rfl

end SmoothBundleEquiv

end BundleEquiv

section Tubes

variable (G : Type*) [Group G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA)
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [MulAction G A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [MulAction G (TotalSpace F ξ)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {η : A → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η] [MulAction G (TotalSpace F' η)]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {ζ : A → Type*} [TopologicalSpace (TotalSpace F'' ζ)]
  [∀ x, TopologicalSpace (ζ x)] [∀ x, AddCommGroup (ζ x)] [∀ x, Module ℝ (ζ x)]
  [FiberBundle F'' ζ] [MulAction G (TotalSpace F'' ζ)]

/-- **Open invariant tube.** The map `φ : E(ξ) → M` is an equivariant diffeomorphism onto an open
subset of `M` (an injective local diffeomorphism) and it is `f` on the zero section. -/
structure IsInvariantTube (f : A → M) (φ : TotalSpace F ξ → M) : Prop where
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, F)) IM ∞ φ
  /-- The map is injective. -/
  injective : Injective φ
  /-- The map is equivariant. -/
  map_smul : ∀ (g : G) (p : TotalSpace F ξ), φ (g • p) = g • φ p
  /-- On the zero section the map is `f`. -/
  map_zero : ∀ x : A, φ ⟨x, 0⟩ = f x

/-- **Isotopy of tubes.** There is a smooth map `Φ : ℝ × E(ξ) → M` such that every `Φ_t` is an open
invariant tube, `Φ_t = φ` for `t ≥ 2/3` and `Φ_t = ψ ∘ θ` for `t ≤ 1/3`. The restriction to
`0 ≤ t ≤ 1` is an isotopy that is constant near `0` and near `1`. -/
def TubeIsotopic (f : A → M) (φ : TotalSpace F ξ → M) (ψ : TotalSpace F' η → M)
    (θ : SmoothBundleEquiv IA F ξ F' η) : Prop :=
  ∃ Φ : ℝ × TotalSpace F ξ → M,
    ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) IM ∞ Φ ∧
    (∀ t, IsInvariantTube G IA IM f fun p ↦ Φ (t, p)) ∧
    (∀ t p, t ≤ 1 / 3 → Φ (t, p) = ψ (θ.total p)) ∧ ∀ t p, 2 / 3 ≤ t → Φ (t, p) = φ p

variable {G IA IM} {f : A → M} {φ : TotalSpace F ξ → M} {ψ : TotalSpace F' η → M}
  {χ : TotalSpace F'' ζ → M}

namespace IsInvariantTube

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
/-- The image of an open tube is open. -/
theorem isOpen_range (hφ : IsInvariantTube G IA IM f φ) : IsOpen (range φ) :=
  hφ.isLocalDiffeomorph.isOpen_range

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
theorem contMDiff (hφ : IsInvariantTube G IA IM f φ) :
    ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ φ :=
  hφ.isLocalDiffeomorph.contMDiff

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
/-- The image of the zero section lies in the image of the tube. -/
theorem range_subset_range (hφ : IsInvariantTube G IA IM f φ) : range f ⊆ range φ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hφ.map_zero x⟩

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
/-- A left inverse of an open tube is smooth on the image of the tube. -/
theorem contMDiffAt_leftInverse (hφ : IsInvariantTube G IA IM f φ) {k : M → TotalSpace F ξ}
    (hk : LeftInverse k φ) (p : TotalSpace F ξ) :
    ContMDiffAt IM (IA.prod 𝓘(ℝ, F)) ∞ k (φ p) := by
  have h1 := hφ.isLocalDiffeomorph p
  refine h1.contMDiffAt_localInverse.congr_of_eventuallyEq ?_
  filter_upwards [h1.localInverse_eventuallyEq_right] with y hy
  change φ (h1.localInverse y) = y at hy
  rw [← hy, hk, hy]

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] [(x : A) → Module ℝ (η x)] in
/-- An equivalence between the bundles of two tubes through which they agree is equivariant. -/
theorem equivariant_of_comp (hψ : IsInvariantTube G IA IM f ψ)
    {θ : TotalSpace F ξ → TotalSpace F' η}
    (h : IsInvariantTube G IA IM f fun p ↦ ψ (θ p)) (g : G) (p : TotalSpace F ξ) :
    θ (g • p) = g • θ p :=
  hψ.injective ((h.map_smul g p).trans (hψ.map_smul g _).symm)

omit [MulAction G A] in
/-- The composite of a tube with an equivariant vector bundle equivalence is a tube. -/
theorem comp_total (hψ : IsInvariantTube G IA IM f ψ) (θ : SmoothBundleEquiv IA F ξ F' η)
    (hθ : ∀ (g : G) p, θ.total (g • p) = g • θ.total p) :
    IsInvariantTube G IA IM f fun p ↦ ψ (θ.total p) where
  isLocalDiffeomorph p :=
    (θ.total.isLocalDiffeomorph p).comp _ _ (hψ.isLocalDiffeomorph (θ.total p))
  injective := hψ.injective.comp θ.total.injective
  map_smul g p := by rw [hθ, hψ.map_smul]
  map_zero x := by rw [θ.total_mk, LinearEquiv.map_zero, hψ.map_zero]

end IsInvariantTube

section Normalize

/-- A smooth step function, equal to `0` for `t ≤ 1/3` and to `1` for `t ≥ 2/3`. -/
def tubeStep (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t - 1)

theorem contDiff_tubeStep : ContDiff ℝ ∞ tubeStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem tubeStep_nonneg (t : ℝ) : 0 ≤ tubeStep t := Real.smoothTransition.nonneg _

theorem tubeStep_le_one (t : ℝ) : tubeStep t ≤ 1 := Real.smoothTransition.le_one _

theorem tubeStep_of_le {t : ℝ} (ht : t ≤ 1 / 3) : tubeStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem tubeStep_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : tubeStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

omit [MulAction G A] [MulAction G (TotalSpace F' η)] in
/-- **Reparametrization.** A smooth family of tubes `Φ_t` for `0 ≤ t ≤ 1` from `ψ ∘ θ` to `φ` gives
an isotopy that is constant near the ends. The family is defined for all real numbers `t`, and it
need only be smooth at the points with `0 ≤ t ≤ 1`. -/
theorem tubeIsotopic_of_family {θ : SmoothBundleEquiv IA F ξ F' η} {Φ : ℝ × TotalSpace F ξ → M}
    (hΦ : ∀ t p, 0 ≤ t → t ≤ 1 → ContMDiffAt (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) IM ∞ Φ (t, p))
    (hT : ∀ t, 0 ≤ t → t ≤ 1 → IsInvariantTube G IA IM f fun p ↦ Φ (t, p))
    (h0 : ∀ p, Φ (0, p) = ψ (θ.total p)) (h1 : ∀ p, Φ (1, p) = φ p) :
    TubeIsotopic G IA IM f φ ψ θ := by
  refine ⟨fun z ↦ Φ (tubeStep z.1, z.2), fun z ↦ ?_, fun t ↦ ?_, fun t p ht ↦ ?_, fun t p ht ↦ ?_⟩
  · refine ContMDiffAt.comp z (f := fun z : ℝ × TotalSpace F ξ ↦ (tubeStep z.1, z.2))
      (hΦ _ _ (tubeStep_nonneg _) (tubeStep_le_one _)) ?_
    exact (contDiff_tubeStep.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd
  · exact hT _ (tubeStep_nonneg t) (tubeStep_le_one t)
  · simp only [tubeStep_of_le ht, h0]
  · simp only [tubeStep_of_ge ht, h1]

end Normalize

namespace TubeIsotopic

variable {θ : SmoothBundleEquiv IA F ξ F' η} {θ' : SmoothBundleEquiv IA F' η F'' ζ}

omit [MulAction G A] [MulAction G (TotalSpace F' η)] in
/-- The end `φ` of an isotopy is a tube. -/
theorem isInvariantTube_left (H : TubeIsotopic G IA IM f φ ψ θ) : IsInvariantTube G IA IM f φ := by
  obtain ⟨Φ, -, h2, -, h4⟩ := H
  exact (funext fun p ↦ h4 1 p (by norm_num) : (fun p ↦ Φ (1, p)) = φ) ▸ h2 1

omit [MulAction G A] [MulAction G (TotalSpace F' η)] in
/-- The end `ψ ∘ θ` of an isotopy is a tube. -/
theorem isInvariantTube_comp (H : TubeIsotopic G IA IM f φ ψ θ) :
    IsInvariantTube G IA IM f fun p ↦ ψ (θ.total p) := by
  obtain ⟨Φ, -, h2, h3, -⟩ := H
  exact (funext fun p ↦ h3 0 p (by norm_num) : (fun p ↦ Φ (0, p)) = _) ▸ h2 0

omit [MulAction G A] in
/-- The equivalence of an isotopy is equivariant. -/
theorem equivariant (H : TubeIsotopic G IA IM f φ ψ θ) (hψ : IsInvariantTube G IA IM f ψ) (g : G)
    (p : TotalSpace F ξ) : θ.total (g • p) = g • θ.total p :=
  hψ.equivariant_of_comp H.isInvariantTube_comp g p

omit [MulAction G A] in
/-- **Inverse of an isotopy.** -/
theorem symm (H : TubeIsotopic G IA IM f φ ψ θ) (hψ : IsInvariantTube G IA IM f ψ) :
    TubeIsotopic G IA IM f ψ φ θ.symm := by
  have hθ := H.equivariant hψ
  have hθ' : ∀ (g : G) p, θ.symm.total (g • p) = g • θ.symm.total p := fun g p ↦ by
    apply θ.total.injective
    change θ.total (θ.symm.total (g • p)) = θ.total (g • θ.symm.total p)
    rw [θ.total_total_symm, hθ, θ.total_total_symm]
  obtain ⟨Φ, h1, h2, h3, h4⟩ := H
  refine tubeIsotopic_of_family (Φ := fun z ↦ Φ (1 - z.1, θ.symm.total z.2)) (fun t p _ _ ↦ ?_)
    (fun t _ _ ↦ (h2 (1 - t)).comp_total θ.symm hθ') (fun p ↦ ?_) fun p ↦ ?_
  · refine (h1.comp (ContMDiff.prodMk (f := fun z : ℝ × TotalSpace F' η ↦ 1 - z.1)
      (g := fun z : ℝ × TotalSpace F' η ↦ θ.symm.total z.2) ?_ ?_)) (t, p)
    · exact ContMDiff.comp (g := fun t : ℝ ↦ 1 - t)
        (contDiff_const.sub contDiff_id).contMDiff contMDiff_fst
    · exact θ.symm.total.contMDiff.comp contMDiff_snd
  · exact h4 _ _ (by norm_num)
  · change Φ (1 - 1, θ.symm.total p) = ψ p
    rw [h3 _ _ (by norm_num), θ.total_total_symm]

omit [MulAction G A] in
omit [MulAction G (TotalSpace F'' ζ)] in
/-- **Composite of two isotopies.** -/
theorem trans (H : TubeIsotopic G IA IM f φ ψ θ) (H' : TubeIsotopic G IA IM f ψ χ θ')
    (hψ : IsInvariantTube G IA IM f ψ) :
    TubeIsotopic G IA IM f φ χ (θ.trans θ') := by
  have hθ := H.equivariant hψ
  obtain ⟨Φ, h1, h2, h3, h4⟩ := H
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := H'
  let Ω : ℝ × TotalSpace F ξ → M := fun z ↦
    if z.1 < 1 / 2 then Ψ (2 * z.1, θ.total z.2) else Φ (2 * z.1 - 1, z.2)
  have hΩ1 : ∀ z : ℝ × TotalSpace F ξ, z.1 < 1 / 2 → Ω z = Ψ (2 * z.1, θ.total z.2) :=
    fun z hz ↦ ite_eq_left hz
  have hΩ2 : ∀ z : ℝ × TotalSpace F ξ, 1 / 3 < z.1 → Ω z = Φ (2 * z.1 - 1, z.2) := fun z hz ↦ by
    by_cases h : z.1 < 1 / 2
    · rw [hΩ1 z h, k4 _ _ (by linarith), h3 _ _ (by linarith)]
    · exact ite_eq_right h
  refine tubeIsotopic_of_family (Φ := Ω) (fun t p _ _ ↦ ?_) (fun t _ _ ↦ ?_) (fun p ↦ ?_)
    fun p ↦ ?_
  · have hfst : Tendsto (Prod.fst : ℝ × TotalSpace F ξ → ℝ) (𝓝 (t, p)) (𝓝 t) :=
      continuous_fst.tendsto (t, p)
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun z : ℝ × TotalSpace F ξ ↦ Ψ (2 * z.1, θ.total z.2)) ?_ ?_
      · refine (k1.comp (ContMDiff.prodMk (f := fun z : ℝ × TotalSpace F ξ ↦ 2 * z.1)
          (g := fun z : ℝ × TotalSpace F ξ ↦ θ.total z.2) ?_ ?_)) (t, p)
        · exact ContMDiff.comp (g := fun t : ℝ ↦ 2 * t)
            (contDiff_const.mul contDiff_id).contMDiff contMDiff_fst
        · exact θ.total.contMDiff.comp contMDiff_snd
      · filter_upwards [hfst.eventually (Iio_mem_nhds ht)] with z hz
        exact hΩ1 z hz
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun z : ℝ × TotalSpace F ξ ↦ Φ (2 * z.1 - 1, z.2)) ?_ ?_
      · refine (h1.comp (ContMDiff.prodMk (f := fun z : ℝ × TotalSpace F ξ ↦ 2 * z.1 - 1)
          (g := fun z : ℝ × TotalSpace F ξ ↦ z.2) ?_ contMDiff_snd)) (t, p)
        exact ContMDiff.comp (g := fun t : ℝ ↦ 2 * t - 1)
          ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff contMDiff_fst
      · filter_upwards [hfst.eventually (Ioi_mem_nhds (show (1 : ℝ) / 3 < t by linarith))] with z hz
        exact hΩ2 z hz
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [show (fun p ↦ Ω (t, p)) = fun p ↦ Ψ (2 * t, θ.total p) from funext fun p ↦ hΩ1 (t, p) ht]
      exact (k2 (2 * t)).comp_total θ hθ
    · rw [show (fun p ↦ Ω (t, p)) = fun p ↦ Φ (2 * t - 1, p) from
        funext fun p ↦ hΩ2 (t, p) (by change 1 / 3 < t; linarith)]
      exact h2 (2 * t - 1)
  · rw [hΩ1 _ (by norm_num), k3 _ _ (by norm_num), θ.trans_total_apply]
  · rw [hΩ2 _ (by norm_num), h4 _ _ (by norm_num)]

end TubeIsotopic

section Core

variable [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IA]
  [VectorBundle ℝ F' η] [ContMDiffVectorBundle ∞ F' η IA]
  [IA.Boundaryless] [IsManifold IA ∞ A] [CompleteSpace F] [CompleteSpace F']
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G]

omit [IA.Boundaryless] [IsManifold IA ∞ A] [CompleteSpace F] [VectorBundle ℝ F ξ]
  [ContMDiffVectorBundle ∞ F ξ IA] in
/-- The action on a `G`-vector bundle commutes with the multiplication in the fibres. -/
theorem IsSmoothGVectorBundle.smul_fiberScale (h : IsSmoothGVectorBundle I IA G F ξ) (g : G)
    (c : ℝ) (p : TotalSpace F ξ) : g • fiberScale c p = fiberScale c (g • p) := by
  obtain ⟨x, v⟩ := p
  rw [fiberScale_mk, h.smul_mk_smul, h.smul_mk, fiberScale_mk]

/-- **Uniqueness of tubes, the case of a tube in a tube.** Let `φ : E(ξ) → M` and `ψ : E(η) → M` be
open invariant tubes of `f : A → M` and let the image of `φ` lie in the image of `ψ`. Then
`ψ ∘ θ`, with the derivative `θ` of `ψ⁻¹ ∘ φ` in the direction of the fibres, is isotopic to `φ`,
through the tubes `v ↦ ψ (t⁻¹ (ψ⁻¹ φ (t v)))` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 310). -/
theorem IsInvariantTube.exists_tubeIsotopic_of_range_subset [T2Space M]
    [ContinuousConstSMul G M] (hξ : IsSmoothGVectorBundle I IA G F ξ)
    (hη : IsSmoothGVectorBundle I IA G F' η) (hφ : IsInvariantTube G IA IM f φ)
    (hψ : IsInvariantTube G IA IM f ψ) (hsub : range φ ⊆ range ψ) :
    ∃ θ : SmoothBundleEquiv IA F ξ F' η, TubeIsotopic G IA IM f φ ψ θ := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · have hE : IsEmpty (TotalSpace F ξ) := ⟨fun p ↦ hA.false p.proj⟩
    have hE' : IsEmpty (TotalSpace F' η) := ⟨fun p ↦ hA.false p.proj⟩
    refine ⟨⟨fun x ↦ (hA.false x).elim, fun p ↦ (hE.false p).elim, fun p ↦ (hE'.false p).elim⟩,
      tubeIsotopic_of_family (Φ := fun z ↦ (hE.false z.2).elim) (fun t p ↦ (hE.false p).elim)
        (fun t _ _ ↦ ⟨fun p ↦ (hE.false p).elim, fun p ↦ (hE.false p).elim,
          fun _ p ↦ (hE.false p).elim, fun x ↦ (hA.false x).elim⟩)
        (fun p ↦ (hE.false p).elim) fun p ↦ (hE.false p).elim⟩
  have : Nonempty (TotalSpace F ξ) := ⟨⟨a₀, 0⟩⟩
  have : Nonempty (TotalSpace F' η) := ⟨⟨a₀, 0⟩⟩
  obtain ⟨kφ, hkφ⟩ := hφ.injective.hasLeftInverse
  obtain ⟨kψ, hkψ⟩ := hψ.injective.hasLeftInverse
  let h : TotalSpace F ξ → TotalSpace F' η := fun p ↦ kψ (φ p)
  let k : TotalSpace F' η → TotalSpace F ξ := fun q ↦ kφ (ψ q)
  have hψh : ∀ p, ψ (h p) = φ p := fun p ↦ by
    obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
    change ψ (kψ (φ p)) = φ p
    rw [← hq, hkψ]
  have hsm : ContMDiff (IA.prod 𝓘(ℝ, F)) (IA.prod 𝓘(ℝ, F')) ∞ h := fun p ↦ by
    refine ContMDiffAt.comp p (g := kψ) ?_ (hφ.contMDiff p)
    rw [← hψh p]
    exact hψ.contMDiffAt_leftInverse hkψ (h p)
  have h0 : ∀ x : A, h ⟨x, 0⟩ = ⟨x, 0⟩ := fun x ↦ by
    apply hψ.injective
    rw [hψh, hφ.map_zero, hψ.map_zero]
  have hh := fun x : A ↦ hsm ⟨x, 0⟩
  have hk : ∀ x : A, ContMDiffAt (IA.prod 𝓘(ℝ, F')) (IA.prod 𝓘(ℝ, F)) ∞ k ⟨x, 0⟩ := fun x ↦ by
    refine ContMDiffAt.comp (⟨x, 0⟩ : TotalSpace F' η) (g := kφ) ?_ (hψ.contMDiff _)
    rw [hψ.map_zero, ← hφ.map_zero]
    exact hφ.contMDiffAt_leftInverse hkφ _
  have k0 : ∀ x : A, k ⟨x, 0⟩ = ⟨x, 0⟩ := fun x ↦ by
    change kφ (ψ ⟨x, 0⟩) = _
    rw [hψ.map_zero, ← hφ.map_zero, hkφ]
  have hkh : ∀ p, k (h p) = p := fun p ↦ by
    change kφ (ψ (h p)) = p
    rw [hψh, hkφ]
  have hhk : ∀ x : A, ∀ᶠ q in 𝓝 (⟨x, 0⟩ : TotalSpace F' η), h (k q) = q := fun x ↦ by
    have h1 : range φ ∈ 𝓝 (ψ ⟨x, 0⟩) :=
      hφ.isOpen_range.mem_nhds ⟨⟨x, 0⟩, by rw [hφ.map_zero, hψ.map_zero]⟩
    filter_upwards [(hψ.contMDiff.continuous.tendsto _).eventually h1]
    rintro q ⟨p, hp⟩
    change kψ (φ (kφ (ψ q))) = q
    rw [← hp, hkφ, hp, hkψ]
  -- The equivalence `θ` is the derivative of `h`, with the derivative of `k` as inverse.
  let θ : SmoothBundleEquiv IA F ξ F' η :=
    { toEquiv := fun x ↦ LinearEquiv.ofLinearMap (verticalDerivLinear hh h0 x)
        (verticalDerivLinear hk k0 x)
        (LinearMap.ext fun v ↦ verticalDeriv_comp hk k0 hh h0 hhk x v)
        (LinearMap.ext fun v ↦ verticalDeriv_comp hh h0 hk k0 (fun x ↦ .of_forall hkh) x v)
      contMDiff_toFun := contMDiff_verticalDeriv hh h0
      contMDiff_invFun := contMDiff_verticalDeriv hk k0 }
  have hθ : ∀ p, rescale h (0, p) = θ.total p := fun p ↦ rescale_zero h p
  -- The rescaling is smooth everywhere.
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) (IA.prod 𝓘(ℝ, F')) ∞ (rescale h) := by
    rintro ⟨t, p⟩
    rcases eq_or_ne t 0 with rfl | ht
    · exact contMDiffAt_rescale_zero hh h0 p
    · exact contMDiffAt_rescale ht (hsm _)
  let Φ : ℝ × TotalSpace F ξ → M := fun z ↦ ψ (rescale h z)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) IM ∞ Φ := hψ.contMDiff.comp hK
  have hhsmul : ∀ (g : G) p, h (g • p) = g • h p := fun g p ↦ by
    apply hψ.injective
    rw [hψh, hφ.map_smul, hψ.map_smul, hψh]
  -- The equivariance of `Φ_0` is a limit of the equivariance of `Φ_t`.
  have hΦsmul : ∀ (g : G) (t : ℝ) p, Φ (t, g • p) = g • Φ (t, p) := fun g t p ↦ by
    have h1 : Continuous fun t : ℝ ↦ Φ (t, g • p) :=
      hΦ.continuous.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun t : ℝ ↦ g • Φ (t, p) :=
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).const_smul g
    refine congrFun (h1.ext_on (dense_compl_singleton (0 : ℝ)) h2 fun s hs ↦ ?_) t
    change ψ (rescale h (s, g • p)) = g • ψ (rescale h (s, p))
    rw [rescale_of_ne h hs, rescale_of_ne h hs, ← hξ.smul_fiberScale, hhsmul,
      ← hη.smul_fiberScale, hψ.map_smul]
  refine ⟨θ, tubeIsotopic_of_family (Φ := Φ) (fun t p _ _ ↦ hΦ (t, p)) (fun t _ _ ↦ ?_)
    (fun p ↦ congrArg ψ (hθ p)) fun p ↦ ?_⟩
  · refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_, fun g p ↦ hΦsmul g t p, fun x ↦ ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · rw [show (fun p ↦ Φ (0, p)) = ψ ∘ θ.total from funext fun p ↦ congrArg ψ (hθ p)]
        exact (θ.total.isLocalDiffeomorph p).comp _ _ (hψ.isLocalDiffeomorph _)
      · have h1 : IsLocalDiffeomorphAt (IA.prod 𝓘(ℝ, F)) (IA.prod 𝓘(ℝ, F')) ∞ h
            (fiberScaleDiffeomorph IA ht p) :=
          IsLocalDiffeomorphAt.of_comp_left (f := ψ)
            ((funext hψh : ψ ∘ h = φ) ▸ hφ.isLocalDiffeomorph _) (hψ.isLocalDiffeomorph _)
            (hsm _).continuousAt
        rw [show (fun p ↦ Φ (t, p)) = ψ ∘ fiberScaleDiffeomorph IA (inv_ne_zero ht) ∘ h ∘
          fiberScaleDiffeomorph IA ht from funext fun p ↦ congrArg ψ (rescale_of_ne h ht p)]
        exact ((((fiberScaleDiffeomorph IA ht).isLocalDiffeomorph p).comp _ _ h1).comp _ _
          ((fiberScaleDiffeomorph IA (inv_ne_zero ht)).isLocalDiffeomorph _)).comp _ _
          (hψ.isLocalDiffeomorph _)
    · have h1 : rescale h (t, p) = rescale h (t, q) := hψ.injective hpq
      rcases eq_or_ne t 0 with rfl | ht
      · rw [hθ, hθ] at h1
        exact θ.total.injective h1
      · rw [rescale_of_ne h ht, rescale_of_ne h ht] at h1
        have h2 := congrArg (fiberScale t) h1
        rw [fiberScale_cancel_inv ht, fiberScale_cancel_inv ht] at h2
        have h3 := congrArg k h2
        rw [hkh, hkh] at h3
        rw [← fiberScale_inv_cancel ht p, h3, fiberScale_inv_cancel ht]
    · change ψ (rescale h (t, ⟨x, 0⟩)) = f x
      rw [← hψ.map_zero]
      congr 1
      rcases eq_or_ne t 0 with rfl | ht
      · rw [hθ, θ.total_mk, LinearEquiv.map_zero]
      · rw [rescale_of_ne h ht, fiberScale_mk_zero, h0, fiberScale_mk_zero]
  · change ψ (rescale h (1, p)) = φ p
    rw [rescale_one, hψh]

end Core

end Tubes

end TopComb
