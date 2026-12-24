module

public import TopComb.KTheory.UnitaryHomotopyReal
public import TopComb.TransformationGroups.EquivariantJoinMapsFixedDimension
public import TopComb.TransformationGroups.InvolutionRepresentations

@[expose] public section

/-!
# The tangent representations at two fixed points of a smooth involution

Let the group `G` of order two act smoothly on the simply connected manifold `M` with the fixed
points `x` and `y`, let `H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ k - 1`, and let `Φ(n)` be the number of
the integers `1 ≤ i ≤ n` which are congruent to `0`, `1`, `2` or `4` modulo `8`.

* `TopComb.two_pow_dvd_tangentDifference`: `Θ_x - Θ_y` is divisible by `2 ^ Φ(k - 1)`;
* `TopComb.two_pow_dvd_of_pullback_isStablyDivisible`: if the pull-back of the tangent bundle along
  every map of a `k`-sphere is stably divisible by `2`, then `Θ_x - Θ_y` is divisible by `2 ^ Φ(k)`;
* `TopComb.two_pow_dvd_of_isStablyDivisible`: the same for a manifold with a CW-structure if the
  tangent bundle is stably divisible by `2` over the `k`-skeleton;
* `TopComb.two_pow_dvd_finrank_sub`, `TopComb.two_pow_dvd_finrank_sub_of_isStablyDivisible`: the
  same divisibility for the difference of the dimensions of the fixed point set at `x` and at `y`;
* `TopComb.exists_traceHom_tangentDifference_of_pathConnected`: the case `k = 1` for a path
  connected manifold.

By the vanishing of the cohomology groups there is an equivariant map `ψ : S S^{k-1} → M` with the
values `x` and `y` in the vertices, where `G` acts on `S^{k-1}` by the antipodal map. The first
statement follows from the kernel of `RO(G) → KO_G(S^{k-1})`. For the second statement let the class
of `ψ*(TM)` in `KO(S S^{k-1})` be the sum of `2 a` and of a multiple of `1`. For even `k` the
translation of `S S^{k-1}` is homotopic to the identity, and `2 a` is the image of the class of a
bundle of permutation type, on which `β` vanishes. For odd `k` the element `2 a` is a multiple of
`1`, since the complexification of `a` is a multiple of `1`. In both cases `Θ_y - Θ_x = β(z)` for an
element `z ∈ KO_G(S S^{k-1})` whose image in `KO(S S^{k-1})` is a multiple of `1`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.6 (p. 363).
-/

noncomputable section

open TauCeti (adamsCliffordExp)
open Bundle Set Topology CategoryTheory Function Metric Module
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### The antipodal action -/

section Action

variable {G : Type} [Group G] [TopologicalSpace G] [Finite G] {χ : G →ₜ* Circle}

variable (χ) in
/-- An injective character of a group of order two as a homomorphism to the real numbers of absolute
value one. -/
def realCharacter (hG : Nat.card G = 2) (hχ : Injective χ) : G →* sphere (0 : ℝ) 1 where
  toFun g := ⟨(χ g : ℂ).re, by
    rw [mem_sphere_zero_iff_norm]
    by_cases hg : g = 1
    · rw [hg, map_one, Circle.coe_one, Complex.one_re, norm_one]
    · rw [character_eq_neg_one hG hχ hg, Complex.neg_re, Complex.one_re, norm_neg, norm_one]⟩
  map_one' := Subtype.ext (by
    change (χ 1 : ℂ).re = 1
    rw [map_one, Circle.coe_one, Complex.one_re])
  map_mul' g h := Subtype.ext (by
    have h1 : (χ g : ℂ).im = 0 := by
      by_cases hg : g = 1
      · rw [hg, map_one, Circle.coe_one, Complex.one_im]
      · rw [character_eq_neg_one hG hχ hg, Complex.neg_im, Complex.one_im, neg_zero]
    change (χ (g * h) : ℂ).re = (χ g : ℂ).re * (χ h : ℂ).re
    rw [map_mul, Circle.coe_mul, Complex.mul_re, h1, zero_mul, sub_zero])

omit [Finite G] in
theorem continuous_realCharacter (hG : Nat.card G = 2) (hχ : Injective χ) :
    Continuous (realCharacter χ hG hχ) :=
  .subtype_mk (Complex.continuous_re.comp (continuous_subtype_val.comp χ.continuous)) _

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (χ) in
/-- The action of a group of order two on the unit sphere by the antipodal map. -/
abbrev antipodalAction (hG : Nat.card G = 2) (hχ : Injective χ) : MulAction G (sphere (0 : E) 1) :=
  .compHom _ (realCharacter χ hG hχ)

omit [Finite G] in
theorem continuousSMul_antipodalAction (hG : Nat.card G = 2) (hχ : Injective χ) :
    letI := antipodalAction χ E hG hχ
    ContinuousSMul G (sphere (0 : E) 1) :=
  letI := antipodalAction χ E hG hχ
  ⟨((continuous_realCharacter hG hχ).comp continuous_fst).smul continuous_snd⟩

omit [Finite G] in
theorem antipodalAction_smul (hG : Nat.card G = 2) (hχ : Injective χ) {g : G} (hg : g ≠ 1)
    (x : sphere (0 : E) 1) :
    letI := antipodalAction χ E hG hχ
    g • x = -x := by
  refine Subtype.ext ?_
  change ((χ g : ℂ).re) • (x : E) = -(x : E)
  rw [character_eq_neg_one hG hχ hg, Complex.neg_re, Complex.one_re, neg_one_smul]

end Action

/-! ### Equivariant maps of the suspension of a sphere -/

section Join

variable {G : Type} [Group G] [TopologicalSpace G] [Finite G] {χ : G →ₜ* Circle}

/-- The equivariant map of the unit sphere of `ℂᵐ × ℝ` to the skeleton of dimension `2m`. -/
theorem exists_map_cyclicSkeleton (hG : Nat.card G = 2) (hχ : Injective χ) (m : ℕ) :
    ∃ f : C(sphere (0 : WithLp 2 (EuclideanSpace ℂ (Fin m) × ℝ)) 1, CyclicSkeleton χ m),
      ∀ g : G, g ≠ 1 → ∀ z, f (-z) = g • f z := by
  let S := sphere (0 : WithLp 2 (EuclideanSpace ℂ (Fin m) × ℝ)) 1
  have hz (z : S) : ‖z.1.fst‖ ^ 2 + z.1.snd ^ 2 = 1 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 z.1
    rw [mem_sphere_zero_iff_norm.1 z.2, Real.norm_eq_abs, sq_abs] at h1
    rw [← h1, one_pow]
  let v (z : S) : CDisk m := ⟨z.1.fst, by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
    nlinarith [hz z, sq_nonneg z.1.snd]⟩
  have hc (z : S) : coheight (v z) = |z.1.snd| := by
    rw [← sq_eq_sq₀ (coheight_nonneg _) (abs_nonneg _), coheight_sq, sq_abs]
    change 1 - ‖z.1.fst‖ ^ 2 = _
    linarith [hz z]
  let F (z : S) : CSphere (m + 1) :=
    ⟨WithLp.toLp 2 (Fin.cons (z.1.snd : ℂ) z.1.fst.ofLp : Fin (m + 1) → ℂ), by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        norm_toLp_cons, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_comm]
      exact hz z⟩
  have hFc : Continuous F := by
    refine .subtype_mk (continuous_toLp_cons ?_ ?_) _
    · exact Complex.continuous_ofReal.comp
        ((WithLp.prod_continuous_ofLp 2 _ _).snd.comp continuous_subtype_val)
    · exact (WithLp.prod_continuous_ofLp 2 _ _).fst.comp continuous_subtype_val
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hF (z : S) :
      F z ∈ range fun q : CDisk m × G => diskJoinMap m (q.1, unitCharacter χ q.2) := by
    rcases le_total 0 z.1.snd with h | h
    · refine ⟨(v z, 1), Subtype.ext (congrArg (WithLp.toLp 2) (congrArg₂ Fin.cons ?_ rfl))⟩
      rw [hc, abs_of_nonneg h, map_one]
      exact mul_one _
    · refine ⟨(v z, g₀), Subtype.ext (congrArg (WithLp.toLp 2) (congrArg₂ Fin.cons ?_ rfl))⟩
      rw [hc, abs_of_nonpos h]
      change ((-z.1.snd : ℝ) : ℂ) * (χ g₀ : ℂ) = _
      rw [character_eq_neg_one hG hχ hg₀]
      push_cast
      ring
  refine ⟨⟨fun z => ⟨F z, hF z⟩, hFc.subtype_mk _⟩, fun g hg z => Subtype.ext (Subtype.ext ?_)⟩
  change WithLp.toLp 2 (Fin.cons (((-z.1.snd : ℝ)) : ℂ) (-z.1.fst).ofLp : Fin (m + 1) → ℂ) =
    (χ g : ℂ) • WithLp.toLp 2 (Fin.cons (z.1.snd : ℂ) z.1.fst.ofLp : Fin (m + 1) → ℂ)
  rw [character_eq_neg_one hG hχ hg]
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · change ((-z.1.snd : ℝ) : ℂ) = -1 * (z.1.snd : ℂ)
    push_cast
    ring
  · change (-z.1.fst) i = -1 * z.1.fst i
    rw [PiLp.neg_apply, neg_one_mul]

variable {M : Type} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {x y : M}
  [SimplyConnectedSpace M] [ContinuousConstSMul G M]

omit [ContinuousSMul G M] in
/-- **Joining two fixed points of an involution, even dimensions.** If `H^i(G; π_i(M)) = 0` for
`2 ≤ i ≤ 2n - 1`, then two fixed points are joined by an equivariant map of the suspension of the
unit sphere of `ℂⁿ`, `n ≥ 1`, with the antipodal action (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.10.2 (p. 355)). -/
theorem exists_antipodal_join_even (hG : Nat.card G = 2) (hχ : Injective χ)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {n : ℕ} (hn : n ≠ 0)
    (hM : ∀ i, i + 2 ≤ 2 * n - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    ∃ F : C(CSphere n × I, M), (∀ g : G, g ≠ 1 → ∀ z s, F (-z, s) = g • F (z, s)) ∧
      (∀ z, F (z, 0) = x) ∧ ∀ z, F (z, 1) = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  obtain ⟨F, hF, h0, h1⟩ := joinedOverSphere_of_cohomology (injective_unitCharacter hχ) hx hy k
    fun i hi => hM i (by omega)
  refine ⟨F, fun g hg z s => (congrArg (fun w => F (w, s)) (Subtype.ext ?_)).trans (hF g z s),
    h0, h1⟩
  change -(z : EuclideanSpace ℂ (Fin (k + 1))) = (χ g : ℂ) • (z : EuclideanSpace ℂ (Fin (k + 1)))
  rw [character_eq_neg_one hG hχ hg, neg_one_smul]

/-- **Joining two fixed points of an involution, odd dimensions.** If `H^i(G; π_i(M)) = 0` for
`2 ≤ i ≤ 2m`, then two fixed points are joined by an equivariant map of the suspension of the unit
sphere of `ℂᵐ × ℝ` with the antipodal action (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.10.2 (p. 355)). -/
theorem exists_antipodal_join_odd (hG : Nat.card G = 2) (hχ : Injective χ)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (m : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * m → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    ∃ F : C(sphere (0 : WithLp 2 (EuclideanSpace ℂ (Fin m) × ℝ)) 1 × I, M),
      (∀ g : G, g ≠ 1 → ∀ z s, F (-z, s) = g • F (z, s)) ∧
        (∀ z, F (z, 0) = x) ∧ ∀ z, F (z, 1) = y := by
  obtain ⟨F, hF, h0, h1⟩ := (joinedOverDisk_of_cohomology (injective_unitCharacter hχ) hx hy m
    hM).exists_map hχ hx hy
  obtain ⟨f, hf⟩ := exists_map_cyclicSkeleton hG hχ m
  refine ⟨F.comp ⟨fun p => (f p.1, p.2), by fun_prop⟩, fun g hg z s => ?_, fun z => h0 _,
    fun z => h1 _⟩
  exact (congrArg (fun w => F (w, s)) (hf g hg z)).trans (hF g _ s)

end Join

/-! ### Maps of spheres into a CW-complex -/

section Cellular

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The suspension of the unit sphere of a Euclidean space of dimension `k ≥ 1` is a sphere of
dimension `k`. -/
theorem nonempty_suspension_sphere_homeomorph {k : ℕ} (hE : finrank ℝ E = k) (hk : k ≠ 0) :
    Nonempty (Suspension (sphere (0 : E) 1) ≃ₜ TopCat.diskBoundary.{0} (k + 1)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := nonempty_sphere_homeomorph (E := WithLp 2 (E × ℝ))
    (F := EuclideanSpace ℝ (ULift.{0} (Fin (k + 1)))) (by
      rw [finrank_withLp_prod_real, hE]
      simp)
  exact ⟨((Suspension.sphereHomeomorph E).trans e).trans
    (TauCeti.diskBoundaryHomeomorph (k + 1)).symm⟩

variable {W : Type} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]

/-- Every map of the suspension of the unit sphere of a Euclidean space of dimension `k ≥ 1` into a
CW-complex is homotopic to a map into the `k`-skeleton. -/
theorem exists_homotopic_mapsTo_skeleton_sphere {k : ℕ} (hE : finrank ℝ E = k) (hk : k ≠ 0)
    (f : C(Suspension (sphere (0 : E) 1), W)) :
    ∃ g : C(Suspension (sphere (0 : E) 1), (CWComplex.skeleton (univ : Set W) k : Set W)),
      f.Homotopic (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ g) := by
  obtain ⟨e⟩ := nonempty_suspension_sphere_homeomorph E hE hk
  obtain ⟨g, hg, h⟩ :=
    (f.comp ⟨e.symm, e.symm.continuous⟩).exists_homotopic_mapsTo_skeletonLT_diskBoundary
  have h2 : ∀ z, g (e z) ∈ (CWComplex.skeleton (univ : Set W) k : Set W) := fun z => by
    exact_mod_cast h (e z)
  refine ⟨⟨fun z => ⟨g (e z), h2 z⟩, (g.continuous.comp e.continuous).subtype_mk _⟩, ?_⟩
  have h1 := hg.comp (ContinuousMap.Homotopic.refl ⟨e, e.continuous⟩)
  have h3 : (f.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨e, e.continuous⟩ = f :=
    ContinuousMap.ext fun z => congrArg f (e.symm_apply_apply z)
  rwa [h3] at h1

end Cellular

/-! ### Elements of `KO_G(S Sⁿ)` with stably divisible underlying class -/

section Divisible

variable {G : Type} [Group G] [TopologicalSpace G] [Finite G] {χ : G →ₜ* Circle}

omit [Finite G] in
/-- The translations of the suspension of the unit sphere of `ℂⁿ` with the antipodal action are
homotopic to the identity. -/
theorem homotopic_translation_antipodal (hG : Nat.card G = 2) (hχ : Injective χ) {n : ℕ} (g : G) :
    letI := antipodalAction χ (EuclideanSpace ℂ (Fin n)) hG hχ
    haveI := continuousSMul_antipodalAction (EuclideanSpace ℂ (Fin n)) hG hχ
    (translation g : C(Suspension (CSphere n), Suspension (CSphere n))).Homotopic (.id _) := by
  let _ := antipodalAction χ (EuclideanSpace ℂ (Fin n)) hG hχ
  have := continuousSMul_antipodalAction (EuclideanSpace ℂ (Fin n)) hG hχ
  refine homotopic_translation_suspension (χ := χ) (fun g z => ?_) g
  by_cases hg : g = 1
  · rw [hg, one_smul, map_one, one_smul]
  · refine (antipodalAction_smul _ hG hχ hg z).trans (Subtype.ext ?_)
    change -(z : EuclideanSpace ℂ (Fin n)) = (χ g : ℂ) • (z : EuclideanSpace ℂ (Fin n))
    rw [character_eq_neg_one hG hχ hg, neg_one_smul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MulAction G (sphere (0 : E) 1)] [ContinuousSMul G (sphere (0 : E) 1)]

include χ in
/-- **Stably divisible classes over the suspension of a sphere.** Let the group `G` of order two act
on the unit sphere `S` of the Euclidean space `E` of dimension `k ≥ 1` by the antipodal map. If `k`
is even, let the translation of `S S` be homotopic to the identity. If the image of
`x ∈ KO_G(S S)` in `KO(S S)` is the sum of an element of `2 KO(S S)` and of a multiple of `1`, then
the value of the character of `β(x)` at the element of order two is divisible by `2 · 2 ^ Φ(k)`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.6 (p. 363)). -/
theorem exists_traceHom_eq_of_divisible (hG : Nat.card G = 2) (hχ : Injective χ) {k : ℕ}
    (hE : finrank ℝ E = k) (hk : k ≠ 0)
    (hact : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x = -x)
    (hh : Even k → ∀ g : G, (translation g :
      C(Suspension (sphere (0 : E) 1), Suspension (sphere (0 : E) 1))).Homotopic (.id _))
    (x : haveI := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
      KGroup.{0, 0, 0, 0} ℝ G (Suspension (sphere (0 : E) 1)))
    (hx : ∃ (a : TopVectorBundle.KGroup.{0, 0, 0} ℝ (Suspension (sphere (0 : E) 1))) (m : ℤ),
      forgetGroup ℝ G _ x =
        2 • a + m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _)) {g : G} (hg : g ≠ 1) :
    haveI := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
    ∃ z : ℤ, traceHom g (complexGroup G (suspensionBeta ℝ G _ x)) =
      2 * 2 ^ adamsCliffordExp k * z := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨_, _⟩ := lieGroup_of_injective_character χ hχ
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hg2 : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
  obtain ⟨a, m, hm⟩ := hx
  rcases Nat.even_or_odd k with hk2 | ⟨n, hn⟩
  · have : Fintype G := Fintype.ofFinite G
    obtain ⟨b, hb, hb'⟩ := exists_forgetGroup_eq_card_smul (G := G) (hh hk2) a
    obtain ⟨z, hz⟩ := exists_traceHom_eq_of_forgetGroup (𝓡 0) hE hk hg2 (hact g hg) (x - b)
      ⟨m, by rw [map_sub, hb, hm, hG, add_sub_cancel_left]⟩
    exact ⟨z, by rw [← hz, map_sub, hb', sub_zero]⟩
  · obtain ⟨m', hm'⟩ := exists_two_nsmul_eq_suspension
      (isStablyTrivial_suspension_sphere E (hE.trans hn)) a
    exact exists_traceHom_eq_of_forgetGroup (𝓡 0) hE hk hg2 (hact g hg) x
      ⟨m' + m, by rw [hm, hm', add_smul]⟩

end Divisible

/-! ### Theorem VI.11.6 -/

section Tangent

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [Finite G]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {χ : G →ₜ* Circle}

omit [FiniteDimensional ℝ EG] [J.Boundaryless] [Finite G] in
/-- `Θ_x - Θ_y` as the complexification of a real virtual representation. -/
theorem complexGroup_tangentRep_sub : complexGroup G (GrothendieckAddGroup.of
    (tangentRep J IM hx).cls - GrothendieckAddGroup.of (tangentRep J IM hy).cls) =
      tangentDifference J IM hx hy := by
  rw [map_sub, complexGroup_of, complexGroup_of, tangentDifference]

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- The divisibility of `Θ_x - Θ_y` in terms of the character. -/
theorem two_pow_dvd_tangentDifference_of_traceHom (hG : Nat.card G = 2) (hχ : Injective χ) {g : G}
    (hg : g ≠ 1) {e : ℕ}
    (h : ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) = 2 * 2 ^ e * z) :
    (2 : CyclicRepRing (Nat.card G)) ^ e ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  refine two_pow_dvd_of_traceHom hG hχ hg _ ?_ ?_
  · rw [AddEquiv.apply_symm_apply]
    exact traceHom_one_tangentDifference J IM hx hy
  · rwa [AddEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- The divisibility of the difference of the dimensions of the fixed point set in terms of the
character. -/
theorem two_pow_dvd_finrank_sub_of_traceHom (hG : Nat.card G = 2) {g : G} (hg : g ≠ 1) {e : ℕ}
    (h : ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) = 2 * 2 ^ e * z) :
    (2 : ℤ) ^ e ∣ (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨z, hz⟩ := h
  have hu : ({1, g} : Finset G) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [← Nat.card_eq_fintype_card, hG, Finset.card_pair hg.symm])
  have hs := sum_traceHom_tangentDifference J IM hx hy
  rw [← hu, Finset.sum_pair hg.symm, traceHom_one_tangentDifference J IM hx hy, zero_add, hz, hG,
    mul_assoc] at hs
  exact ⟨z, by exact_mod_cast (mul_left_cancel₀ two_ne_zero hs).symm⟩

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- **The character of `Θ_x - Θ_y` for an equivariant map of the suspension of a sphere.** Let
`F : S × I → M` be an equivariant map with the values `x` and `y` for `s = 0, 1`, where `S` is the
unit sphere of the Euclidean space `E` of dimension `k ≥ 1` with the antipodal action, and let the
pull-backs of the tangent bundle of `M` along the maps `S S → M` be stably divisible by `2`. For
even `k` let the translations of `S S` be homotopic to the identity. Then the value of the character
of `Θ_x - Θ_y` at the element of order two is divisible by `2 · 2 ^ Φ(k)`. -/
theorem exists_traceHom_tangentDifference_of_map (hG : Nat.card G = 2) (hχ : Injective χ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    (hk : k ≠ 0) (hE : finrank ℝ E = k) (F : C(sphere (0 : E) 1 × I, M))
    (hF : ∀ g : G, g ≠ 1 → ∀ z s, F (-z, s) = g • F (z, s)) (h0 : ∀ z, F (z, 0) = x)
    (h1 : ∀ z, F (z, 1) = y)
    (hh : letI := antipodalAction χ E hG hχ
      haveI := continuousSMul_antipodalAction E hG hχ
      Even k → ∀ g : G, (translation g :
      C(Suspension (sphere (0 : E) 1), Suspension (sphere (0 : E) 1))).Homotopic (.id _))
    (hT : ∀ ψ : C(Suspension (sphere (0 : E) 1), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible 2) {g : G} (hg : g ≠ 1) :
    ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) = 2 * 2 ^ adamsCliffordExp k * z := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  let _ := antipodalAction χ E hG hχ
  have := continuousSMul_antipodalAction E hG hχ
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨a, ψ, ha, hb⟩ := exists_suspension_class IM J hx hy F (fun g z s => by
    by_cases h : g = 1
    · rw [h, one_smul, one_smul]
    · rw [antipodalAction_smul E hG hχ h]
      exact hF g h z s) h0 h1
  obtain ⟨z, hz⟩ := exists_traceHom_eq_of_divisible hG hχ hE hk
    (fun g hg => antipodalAction_smul E hG hχ hg) hh a
    (by rw [ha]; exact (hT ψ).exists_of_eq) hg
  refine ⟨-z, ?_⟩
  rw [hb, ← neg_sub, map_neg, map_neg, complexGroup_tangentRep_sub] at hz
  rw [← neg_neg (traceHom g _), hz]
  push_cast
  ring

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- **Connected manifolds.** Let the group `G` of order two act smoothly on the path connected
manifold `M` with the fixed points `x` and `y`, and let the pull-backs of the tangent bundle along
the maps of circles to `M` be stably divisible by `2`. Then the value of the character of
`Θ_x - Θ_y` at the element of order two is divisible by `4`. A path from `x` to `y` and its image
under the element of order two are an equivariant map of `S S⁰`. -/
theorem exists_traceHom_tangentDifference_of_pathConnected [PathConnectedSpace M]
    (hG : Nat.card G = 2) (hχ : Injective χ)
    (hT : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = 1 → ∀ ψ : C(Suspension (sphere (0 : E) 1), M),
        ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible 2) {g : G} (hg : g ≠ 1) :
    ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) = 2 * 2 ^ adamsCliffordExp 1 * z := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have hg2 : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
  have hu : ∀ g' : G, g' ≠ 1 → g' = g := fun g' hg' => by
    by_contra h
    classical
    have : Fintype G := Fintype.ofFinite G
    have h3 := Finset.card_le_univ ({1, g, g'} : Finset G)
    rw [Finset.card_eq_three.2 ⟨1, g, g', hg.symm, hg'.symm, Ne.symm h, rfl⟩,
      ← Nat.card_eq_fintype_card, hG] at h3
    omega
  obtain ⟨γ⟩ : Nonempty (Path x y) := (PathConnectedSpace.joined x y)
  let S := sphere (0 : ℝ) 1
  have hS (z : S) : z.1 = 1 ∨ z.1 = -1 := by
    have h := mem_sphere_zero_iff_norm.1 z.2
    rwa [Real.norm_eq_abs, abs_eq zero_le_one] at h
  have hd : DiscreteTopology S :=
    have : Finite S := Set.Finite.to_subtype ((Set.toFinite ({1, -1} : Set ℝ)).subset fun z hz =>
      hS ⟨z, hz⟩)
    inferInstance
  let c (z : S) : G := if z.1 = 1 then 1 else g
  let F : C(S × I, M) := ⟨fun p => c p.1 • γ p.2, by
    refine continuous_prod_of_discrete_left.2 fun z => ?_
    exact (continuous_const_smul (c z)).comp γ.continuous⟩
  refine exists_traceHom_tangentDifference_of_map IM J hx hy hG hχ one_ne_zero (E := ℝ)
    (finrank_self ℝ) F (fun g' hg' z s => ?_) (fun z => ?_) (fun z => ?_)
    (fun h => absurd h (by decide)) (hT ℝ (finrank_self ℝ)) hg
  · rw [hu g' hg']
    change c (-z) • γ s = g • c z • γ s
    rw [smul_smul]
    congr 1
    change (if (-z.1 : ℝ) = 1 then 1 else g) = g * if z.1 = 1 then 1 else g
    rcases hS z with h | h <;> rw [h] <;> norm_num [hg2]
  · exact (congrArg (c z • ·) γ.source).trans (hx _)
  · exact (congrArg (c z • ·) γ.target).trans (hy _)

variable [SimplyConnectedSpace M] [ContinuousConstSMul G M]

/-- The character of `Θ_x - Θ_y` at the element of order two. -/
theorem exists_traceHom_tangentDifference (hG : Nat.card G = 2) (hχ : Injective χ) {k : ℕ}
    (hk : k ≠ 0)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    {g : G} (hg : g ≠ 1) :
    ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) =
      2 * 2 ^ adamsCliffordExp (k - 1) * z := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have hg2 : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
  -- the conclusion for an equivariant map of the suspension of a sphere
  have key (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (hE : finrank ℝ E = k) (F : C(sphere (0 : E) 1 × I, M))
      (hF : ∀ g : G, g ≠ 1 → ∀ z s, F (-z, s) = g • F (z, s)) (h0 : ∀ z, F (z, 0) = x)
      (h1 : ∀ z, F (z, 1) = y) :
      ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) =
        2 * 2 ^ adamsCliffordExp (k - 1) * z := by
    let _ := antipodalAction χ E hG hχ
    have := continuousSMul_antipodalAction E hG hχ
    have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
    rw [← complexGroup_tangentRep_sub]
    refine exists_traceHom_eq_of_pointPullback J (E := E) (by omega) hg2
      (antipodalAction_smul E hG hχ hg)
      (pointPullback_tangentRep_eq_zero J IM hx hy F (fun g z s => ?_) h0 h1)
    by_cases h : g = 1
    · rw [h, one_smul, one_smul]
    · rw [antipodalAction_smul E hG hχ h]
      exact hF g h z s
  rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨m, hm⟩
  · obtain ⟨F, hF, h0, h1⟩ := exists_antipodal_join_even hG hχ hx hy (n := n) (by omega)
      fun i hi => hM i (by omega)
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := .complexToReal
    exact key _ (by
      rw [← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
        finrank_euclideanSpace_fin, hn, two_mul]) F hF h0 h1
  · obtain ⟨F, hF, h0, h1⟩ := exists_antipodal_join_odd hG hχ hx hy m fun i hi => hM i (by omega)
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin m)) := .complexToReal
    exact key _ (by
      rw [finrank_withLp_prod_real, ← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin m)),
        Complex.finrank_real_complex, finrank_euclideanSpace_fin, hm]) F hF h0 h1

/-- **Theorem VI.11.6, first part.** Let the group `G` of order two act smoothly on the simply
connected manifold `M` with the fixed points `x` and `y`, and let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ k - 1`. Then `Θ_x - Θ_y` is divisible by `2 ^ Φ(k - 1)`, where `Φ(n)` is the number of the
integers `1 ≤ i ≤ n` which are congruent to `0`, `1`, `2` or `4` modulo `8` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.11.6 (p. 363)). -/
theorem two_pow_dvd_tangentDifference (hG : Nat.card G = 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (2 : CyclicRepRing (Nat.card G)) ^ adamsCliffordExp (k - 1) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine two_pow_dvd_tangentDifference_of_traceHom IM J hx hy hG hχ hg ?_
  obtain ⟨z, hz⟩ := exists_traceHom_tangentDifference IM J hx hy hG hχ (k := max k 1) (by omega)
    (fun i hi => hM i (by omega)) hg
  exact ⟨z, by rw [hz, show max k 1 - 1 = k - 1 by omega]⟩

include J hy in
/-- **Theorem VI.11.6, first part, for the dimensions.** In the situation of
`TopComb.two_pow_dvd_tangentDifference` the difference of the dimensions of the fixed point set at
`x` and at `y` is divisible by `2 ^ Φ(k - 1)` (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.11.6 (p. 363)). -/
theorem two_pow_dvd_finrank_sub (hG : Nat.card G = 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (2 : ℤ) ^ adamsCliffordExp (k - 1) ∣ (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine two_pow_dvd_finrank_sub_of_traceHom IM J hx hy hG hg ?_
  obtain ⟨z, hz⟩ := exists_traceHom_tangentDifference IM J hx hy hG hχ (k := max k 1) (by omega)
    (fun i hi => hM i (by omega)) hg
  exact ⟨z, by rw [hz, show max k 1 - 1 = k - 1 by omega]⟩

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- The character of `Θ_x - Θ_y` at the element of order two for a manifold with a stably divisible
tangent bundle. -/
theorem exists_traceHom_tangentDifference_of_isStablyDivisible (hG : Nat.card G = 2)
    (hχ : Injective χ) {k : ℕ} (hk : k ≠ 0)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = k → ∀ ψ : C(Suspension (sphere (0 : E) 1), M),
        ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible 2) {g : G} (hg : g ≠ 1) :
    ∃ z : ℤ, traceHom g (tangentDifference J IM hx hy) = 2 * 2 ^ adamsCliffordExp k * z := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨m, hm⟩
  · obtain ⟨F, hF, h0, h1⟩ := exists_antipodal_join_even hG hχ hx hy (n := n) (by omega)
      fun i hi => hM i (by omega)
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := .complexToReal
    exact exists_traceHom_tangentDifference_of_map IM J hx hy hG hχ hk (by
      rw [← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
        finrank_euclideanSpace_fin, hn, two_mul]) F hF h0 h1
      (fun _ => homotopic_translation_antipodal hG hχ) (hT _ (by
        rw [← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
          finrank_euclideanSpace_fin, hn, two_mul])) hg
  · obtain ⟨F, hF, h0, h1⟩ := exists_antipodal_join_odd hG hχ hx hy m fun i hi => hM i (by omega)
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin m)) := .complexToReal
    exact exists_traceHom_tangentDifference_of_map IM J hx hy hG hχ hk (by
      rw [finrank_withLp_prod_real, ← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin m)),
        Complex.finrank_real_complex, finrank_euclideanSpace_fin, hm]) F hF h0 h1
      (fun h => absurd h (Nat.not_even_iff_odd.2 ⟨m, hm⟩)) (hT _ (by
        rw [finrank_withLp_prod_real, ← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin m)),
          Complex.finrank_real_complex, finrank_euclideanSpace_fin, hm])) hg

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- **Theorem VI.11.6, second part, for spheres.** Let the group `G` of order two act smoothly on
the simply connected manifold `M` with the fixed points `x` and `y`, let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ k - 1`, and let the pull-back of the tangent bundle along every map of a `k`-sphere to `M`
be stably divisible by `2`. Then `Θ_x - Θ_y` is divisible by `2 ^ Φ(k)` (G. E. Bredon, *Introduction
to Compact Transformation Groups*, Theorem VI.11.6 (p. 363)). -/
theorem two_pow_dvd_of_pullback_isStablyDivisible (hG : Nat.card G = 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = k → ∀ ψ : C(Suspension (sphere (0 : E) 1), M),
        ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible 2) :
    (2 : CyclicRepRing (Nat.card G)) ^ adamsCliffordExp k ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show adamsCliffordExp 0 = 0 from TauCeti.adamsCliffordExp_zero, pow_zero]
    exact one_dvd _
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact two_pow_dvd_tangentDifference_of_traceHom IM J hx hy hG hχ hg
    (exists_traceHom_tangentDifference_of_isStablyDivisible IM J hx hy hG hχ hk hM hT hg)

/-- A tangent bundle which is stably divisible by `2` over the `k`-skeleton of a CW-structure has
stably divisible pull-backs along the maps of `k`-spheres. -/
theorem isStablyDivisible_pullback_of_skeleton {IM : ModelWithCorners ℝ EM HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [T2Space M] [CWComplex (univ : Set M)] {k p : ℕ} (hk : k ≠ 0)
    (hT : ((tangentBundleOf IM M).pullback (Y := (CWComplex.skeleton (univ : Set M) k : Set M))
      ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible p) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = k)
    (ψ : C(Suspension (sphere (0 : E) 1), M)) :
    ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible p := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨g, hg⟩ := exists_homotopic_mapsTo_skeleton_sphere E hE hk ψ
  obtain ⟨i⟩ := (tangentBundleOf IM M).nonempty_pullback_iso_of_homotopic hg
  exact (hT.pullback g).of_iso (TopVectorBundle.pullbackPullbackIso _ _ _ ≪≫ i.symm)

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- **Theorem VI.11.6, second part.** Let the group `G` of order two act smoothly on the simply
connected manifold `M` with the fixed points `x` and `y`, and let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ k - 1`. If the tangent bundle of `M` is stably divisible by `2` over the `k`-skeleton of a
CW-structure of `M`, then `Θ_x - Θ_y` is divisible by `2 ^ Φ(k)`, where `Φ(k)` is the number of the
integers `1 ≤ i ≤ k` which are congruent to `0`, `1`, `2` or `4` modulo `8` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.11.6 (p. 363)). -/
theorem two_pow_dvd_of_isStablyDivisible [T2Space M] [CWComplex (univ : Set M)]
    (hG : Nat.card G = 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ((tangentBundleOf IM M).pullback (Y := (CWComplex.skeleton (univ : Set M) k : Set M))
      ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible 2) :
    (2 : CyclicRepRing (Nat.card G)) ^ adamsCliffordExp k ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show adamsCliffordExp 0 = 0 from TauCeti.adamsCliffordExp_zero, pow_zero]
    exact one_dvd _
  exact two_pow_dvd_of_pullback_isStablyDivisible IM J hx hy hG hχ k hM
    fun E _ _ _ hE ψ => isStablyDivisible_pullback_of_skeleton hk hT E hE ψ

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
include J hy in
/-- **Theorem VI.11.6, second part, for the dimensions.** In the situation of
`TopComb.two_pow_dvd_of_isStablyDivisible` the difference of the dimensions of the fixed point set
at `x` and at `y` is divisible by `2 ^ Φ(k)` (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.11.6 (p. 363)). -/
theorem two_pow_dvd_finrank_sub_of_isStablyDivisible [T2Space M] [CWComplex (univ : Set M)]
    (hG : Nat.card G = 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ((tangentBundleOf IM M).pullback (Y := (CWComplex.skeleton (univ : Set M) k : Set M))
      ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible 2) :
    (2 : ℤ) ^ adamsCliffordExp k ∣ (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show adamsCliffordExp 0 = 0 from TauCeti.adamsCliffordExp_zero, pow_zero]
    exact one_dvd _
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact two_pow_dvd_finrank_sub_of_traceHom IM J hx hy hG hg
    (exists_traceHom_tangentDifference_of_isStablyDivisible IM J hx hy hG hχ hk hM
      (fun E _ _ _ hE ψ => isStablyDivisible_pullback_of_skeleton hk hT E hE ψ) hg)

end Tangent

end TopComb
