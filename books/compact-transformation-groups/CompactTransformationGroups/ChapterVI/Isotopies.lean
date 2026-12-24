module

public import TopComb.Smooth.IsotopyPolynomial
public import TopComb.Smooth.IsotopyRealAction
public import TopComb.Smooth.IsotopyLocalHomeomorph
public import TopComb.Smooth.IsotopyEquivariant
public import TopComb.Smooth.IsotopyFixedPoints
public import TopComb.TransformationGroups.LocallySmoothDifferentiable

/-!
# Smooth actions: Lemma VI.1.1, Section VI.2.3–2.4, Section VI.3 and Lemma VI.11.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Lemma VI.1.1 (p. 300), Lemma VI.2.3 (p. 307), Corollary VI.2.4 (p. 308), Theorem VI.3.1
(p. 313), Corollary VI.3.2 (p. 314) and Lemma VI.11.7 (p. 365).

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space, and a smooth action on a smooth manifold `M`
(Hausdorff, without boundary) is `ContMDiffSMul I IM ∞ G M`. An action of the additive group of
the reals is an `AddAction ℝ M` with `ContMDiffVAdd`. An isotopy of `M` starting at the identity
is a diffeotopy (`TauCeti.Diffeotopy`): a diffeomorphism `Φ` of `[0, 1] × M` over `[0, 1]` with
`Φ_0 = id`; as in Bredon's definition (Section VI.3), it is independent of `t` for `t < ε` and
for `t > 1 - ε`, for some `ε > 0`. An isotopy `φ` with an arbitrary diffeomorphism `φ_0 = f` is
written `φ_t = Φ_t ∘ f` with `Φ` a diffeotopy. The subspace of equivariance of `φ` is
`φ^G = {x | φ_t(g x) = g φ_t(x) for all t and g}`, and the fixed point set is
`MulAction.fixedPoints G M`.
-/

@[expose] public section

open Set MulAction TopComb TauCeti Polynomial

open scoped ContDiff Manifold

namespace CompactTransformationGroups

/-! ### Lemma VI.1.1 -/

/-- **Lemma VI.1.1** (p. 300). If the additive group of the reals acts smoothly on a manifold `M`,
the fixed point set `M^ℝ` is the set of points `p` at which the curve `τ_p(t) = t + p` has zero
tangent vector (at `t = 0`). -/
theorem lemma_VI_1_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [AddAction ℝ M] [ContMDiffVAdd 𝓘(ℝ, ℝ) I ∞ ℝ M] :
    {p : M | ∀ t : ℝ, t +ᵥ p = p} =
      {p : M | mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ t +ᵥ p) 0 = 0} := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) h1
  have : ContMDiffVAdd 𝓘(ℝ, ℝ) I 1 ℝ M := ContMDiffVAdd.of_le h1
  exact setOf_forall_vadd_eq_eq_setOf_mfderiv_eq_zero

/-! ### Lemma VI.2.3 and Corollary VI.2.4 -/

/-- **Lemma VI.2.3** (p. 307). Let `f : X → Y` be a local homeomorphism of metric spaces which is
one-to-one on a subspace `A ⊆ X` with `f⁻¹(f(A)) = A`. Then `A` has an open neighborhood `U` on
which `f` is a homeomorphism onto the open set `f(U)`. -/
theorem lemma_VI_2_3 {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) {A : Set X} (hinj : InjOn f A) (hA : f ⁻¹' (f '' A) = A) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ IsOpen (f '' U) ∧ Topology.IsOpenEmbedding (U.domRestrict f) :=
  exists_isOpenEmbedding_restrict_of_isLocalHomeomorph hf hinj hA

/-- **Corollary VI.2.4** (p. 308). A smooth action of a compact Lie group on a smooth manifold `M`
(Hausdorff, second countable, without boundary) is locally smooth. -/
theorem corollary_VI_2_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [IM.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M] :
    IsLocallySmooth G M :=
  isLocallySmooth_of_contMDiffSMul I IM G M

/-! ### Section VI.3: integration of isotopies -/

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul J I ∞ G M]

include J

/-- **Theorem VI.3.1** (p. 313). Let a compact Lie group `G` act smoothly on `M`, and let
`φ_t = Φ_t ∘ f` be an isotopy of `M` (`Φ` a diffeotopy independent of `t` for `t < ε` and for
`t > 1 - ε`) whose initial diffeomorphism `φ_0 = f` is equivariant. If the complement of the
subspace of equivariance `φ^G` has compact closure, there is an equivariant isotopy
`ψ_t = Ψ_t ∘ f` (with `Ψ` an equivariant diffeotopy independent of `t` for `t < ε` and for
`t > 1 - ε`), so that `ψ_0 = φ_0`, which coincides with `φ` on `[0, 1] × φ^G`. -/
theorem theorem_VI_3_1 (Φ : Diffeotopy I ∞ M) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t : unitInterval, (t : ℝ) < ε → ∀ x, Φ (t, x) = x)
    (h1 : ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ x, Φ (t, x) = Φ (1, x))
    (f : M ≃ₘ^∞⟮I, I⟯ M) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x)
    (hK : IsCompact
      (closure {x | ∀ (t : unitInterval) (g : G), Φ (t, f (g • x)) = g • Φ (t, f x)}ᶜ)) :
    ∃ Ψ : Diffeotopy I ∞ M,
      (∀ (t : unitInterval) (g : G) (x : M), Ψ (t, f (g • x)) = g • Ψ (t, f x)) ∧
      (∀ x ∈ {x | ∀ (t : unitInterval) (g : G), Φ (t, f (g • x)) = g • Φ (t, f x)},
        ∀ t : unitInterval, Ψ (t, f x) = Φ (t, f x)) ∧
      (∀ t : unitInterval, (t : ℝ) < ε → ∀ x, Ψ (t, x) = x) ∧
      (∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ x, Ψ (t, x) = Ψ (1, x)) := by
  set S := {x | ∀ (t : unitInterval) (g : G), Φ (t, f (g • x)) = g • Φ (t, f x)}
  set S' := {y | ∀ (t : unitInterval) (g : G), Φ (t, g • y) = g • Φ (t, y)}
  -- The subspace of equivariance of `Φ` is the image of that of `φ = Φ ∘ f`.
  have hmem : ∀ x, f x ∈ S' ↔ x ∈ S := fun x ↦ by simp only [S, S', mem_ofPred_eq, hf]
  have hSS' : S'ᶜ = f.toHomeomorph '' Sᶜ := by
    ext y
    constructor
    · intro hy
      refine ⟨f.symm y, fun h ↦ hy ?_, f.apply_symm_apply y⟩
      have h' := (hmem (f.symm y)).2 h
      rwa [f.apply_symm_apply] at h'
    · rintro ⟨x, hx, rfl⟩ h
      exact hx ((hmem x).1 h)
  have hK' : IsCompact (closure S'ᶜ) := by
    rw [hSS', ← Homeomorph.image_closure]
    exact hK.image f.toHomeomorph.continuous
  obtain ⟨Ψ, hequi, hcoin, hΨ0, hΨ1⟩ := exists_equivariant_diffeotopy (J := J) Φ hε h0 h1 hK'
  refine ⟨Ψ, fun t g x ↦ by rw [hf, hequi], fun x hx t ↦ hcoin (f x) (fun s g ↦ ?_) t,
    hΨ0, hΨ1⟩
  rw [← hf]
  exact hx s g

/-- **Corollary VI.3.2** (p. 314). Let a compact Lie group `G` act smoothly on `M`, and let `x` and
`y` be points in the same component of the fixed point set `M^G`. Then there is an equivariant
isotopy `ψ` of `M` (a diffeotopy independent of `t` for `t < ε` and for `t > 1 - ε`) with
`ψ_0 = id` and `ψ_1(x) = y`, which is constant in `t` outside a compact set. -/
theorem corollary_VI_3_2 [J.Boundaryless] {x y : M}
    (hy : y ∈ connectedComponentIn (fixedPoints G M) x) :
    ∃ Ψ : Diffeotopy I ∞ M,
      (∀ (t : unitInterval) (g : G) (z : M), Ψ (t, g • z) = g • Ψ (t, z)) ∧
      (∃ C : Set M, IsCompact C ∧ ∀ (t : unitInterval) (z : M), z ∉ C → Ψ (t, z) = z) ∧
      (∃ ε > (0 : ℝ), (∀ t : unitInterval, (t : ℝ) < ε → ∀ z, Ψ (t, z) = z) ∧
        ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ z, Ψ (t, z) = Ψ (1, z)) ∧
      Ψ (1, x) = y :=
  exists_equivariant_diffeotopy_apply_eq (J := J) hy

end Integration

/-! ### Lemma VI.11.7 -/

/-- **Lemma VI.11.7** (p. 365). A polynomial `f(t)` (with coefficients in an integral domain of
characteristic zero) is divisible by `(1 - t)^k` if and only if `f(t^q)` is divisible by
`(1 - t)^k`, for every `q ≥ 1`. -/
theorem lemma_VI_11_7 {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {f : R[X]} {k q : ℕ}
    (hq : 0 < q) : (1 - X) ^ k ∣ f ↔ (1 - X) ^ k ∣ f.comp (X ^ q) :=
  one_sub_X_pow_dvd_comp_X_pow_iff hq

end CompactTransformationGroups
