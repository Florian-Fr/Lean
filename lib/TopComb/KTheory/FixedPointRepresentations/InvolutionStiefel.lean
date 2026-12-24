module

public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Geometry.Manifold.Instances.Stiefel.Homogeneous
public import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast
public import TopComb.KTheory.FixedPointRepresentations.InvolutionSeparation
public import TopComb.KTheory.IsolatedFixedPoints.OrderThreeSpheres
public import TopComb.TransformationGroups.InvolutionCylinder
public import TopComb.TransformationGroups.InvolutionSphereProducts

@[expose] public section

/-!
# Isolated fixed points of smooth involutions

* `TopComb.isolated_fixedPoints_of_involution`: let `M` be a closed `(k - 1)`-connected manifold,
  `k ≥ 2`, with stably trivial tangent bundle and of dimension at most `2 ^ Φ(k) + 1`. If a smooth
  involution of `M` has an isolated fixed point, then all its fixed points are isolated.
* `TopComb.isStablyTrivial_tangentBundleOf_stiefel_two`: the tangent bundle of the Stiefel manifold
  `V_{n,2}` is stably trivial.
* `TopComb.isolated_fixedPoints_stiefel_two`: the first statement for `V_{n,2}`, `n ≥ 10`, and for
  each manifold diffeomorphic to it (G. E. Bredon, *Introduction to Compact Transformation Groups*,
  Exercise VI.10 (p. 367)).

The dimension of the fixed point set at a fixed point is divisible by `2 ^ Φ(k)` (Theorem VI.11.6),
so it is `0`, `dim M` or `dim M - 1`; the last case is excluded by
`TopComb.finrank_fixedTangentSubspace_ne_of_isolated`.
-/

noncomputable section

open Set Topology Function MulAction Module Metric TauCeti
open scoped Manifold ContDiff RealInnerProductSpace

namespace TopComb

/-! ### Manifolds with stably trivial tangent bundle -/

section Involution

/-- The group of order two is a Lie group of dimension zero. -/
theorem exists_lieGroup_units_int : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ,
    LieGroup (𝓡 0) ∞ ℤˣ :=
  ⟨ChartedSpace.ofDiscreteTopology, by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ := ChartedSpace.ofDiscreteTopology
    exact
      { toIsManifold := IsManifold.of_discreteTopology _
        contMDiff_mul := contMDiff_of_discreteTopology
        contMDiff_inv := contMDiff_of_discreteTopology }⟩

/-- A point with an open neighbourhood `{x}` is locally Euclidean of dimension zero. -/
theorem isLocallyEuclideanAt_zero_of_isOpen_singleton {X : Type*} [TopologicalSpace X] {x : X}
    (h : IsOpen ({x} : Set X)) : IsLocallyEuclideanAt x 0 := by
  refine ⟨fun _ => x, ⟨⟨⟨?_⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩, 0, rfl⟩
  · exact Subsingleton.elim _ _
  · rwa [range_const]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]

/-- **Isolated fixed points of smooth involutions**: let `M` be a closed `(k - 1)`-connected
manifold, `k ≥ 2`, with stably trivial tangent bundle, of dimension at most `2 ^ Φ(k) + 1`. If the
smooth involution `T` of `M` has an isolated fixed point `x`, then each fixed point of `T` is
isolated. -/
theorem isolated_fixedPoints_of_involution [SimplyConnectedSpace M] {k : ℕ} (hk : 2 ≤ k)
    (hM : ∀ i, i + 2 ≤ k - 1 → ∀ x : M, Subsingleton (HomotopyGroup (Fin (i + 2)) M x))
    (hB : (tangentBundleOf 𝓘(ℝ, E) M).IsStablyTrivial)
    (hd : finrank ℝ E ≤ 2 ^ adamsCliffordExp k + 1) {T : M → M}
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T) (hT : Involutive T) {x : M} (hx : T x = x)
    (hiso : ∃ U ∈ 𝓝 x, ∀ z ∈ U, T z = z → z = x) {y : M} (hy : T y = y) :
    ∃ U ∈ 𝓝 y, ∀ z ∈ U, T z = z → z = y := by
  obtain ⟨_, _⟩ := exists_lieGroup_units_int
  let _ : MulAction ℤˣ M := involutionAction T hT
  have hneg (z : M) : (-1 : ℤˣ) • z = T z := ite_eq_right (by decide)
  have hG : Nat.card ℤˣ = 2 := by simp
  have hfix (z : M) : z ∈ fixedPoints ℤˣ M ↔ T z = z :=
    (mem_fixedPoints_iff_of_card_two hG (by decide : (-1 : ℤˣ) ≠ 1)).trans (by rw [hneg])
  have : ContMDiffSMul (𝓡 0) 𝓘(ℝ, E) ∞ ℤˣ M := ⟨fun p => by
    have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : M => p.1 • z := by
      rcases Int.units_eq_one_or p.1 with h | h <;> rw [h]
      · simpa only [one_smul] using! contMDiff_id
      · simpa only [hneg] using! hs
    refine ((h1.comp contMDiff_snd) p).congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : ℤˣ × M in 𝓝 p, q.1 = p.1 :=
      continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
    exact h.mono fun q hq => by simp [hq]⟩
  have : ContinuousSMul ℤˣ M := ContMDiffSMul.continuousSMul (I := 𝓡 0) (I' := 𝓘(ℝ, E)) ∞
  have hxF := (hfix x).2 hx
  have hyF := (hfix y).2 hy
  have hE := isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul 𝓘(ℝ, E) (𝓡 0) (G := ℤˣ) (M := M)
  -- the dimension at `x`
  have hx0 : IsLocallyEuclideanAt (⟨x, hxF⟩ : fixedPoints ℤˣ M) 0 := by
    refine isLocallyEuclideanAt_zero_of_isOpen_singleton ?_
    obtain ⟨U, hU, h⟩ := hiso
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain rfl := hz
    exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
      fun w hw => Subtype.ext (h w.1 hw ((hfix w.1).1 w.2))
  have hdx := (hE ⟨x, hxF⟩).eq hx0
  -- divisibility
  obtain ⟨χ, hχ⟩ := exists_injective_character ℤˣ
  have hdvd : (2 : ℤ) ^ adamsCliffordExp k ∣
      (finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E) ℤˣ y) : ℤ) := by
    have h := two_pow_dvd_finrank_sub_of_traceHom 𝓘(ℝ, E) (𝓡 0) hyF hxF hG
      (by decide : (-1 : ℤˣ) ≠ 1) (exists_traceHom_tangentDifference_of_isStablyDivisible
        𝓘(ℝ, E) (𝓡 0) hyF hxF hG hχ (by omega : k ≠ 0) (fun i hi => by
          have := hM i hi y
          exact subsingleton_groupCohomology_homotopyRep hyF)
        (fun _ _ _ _ _ ψ => (hB.isStablyDivisible two_ne_zero).pullback ψ) (by decide))
    rwa [show finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E) ℤˣ x) = 0 from hdx, Nat.cast_zero,
      sub_zero] at h
  have hdvd' : 2 ^ adamsCliffordExp k ∣ finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E) ℤˣ y) := by
    exact_mod_cast hdvd
  have hle : finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E) ℤˣ y) ≤ finrank ℝ E :=
    Submodule.finrank_le _
  have hEy := hE ⟨y, hyF⟩
  have hne := fun j (hj : finrank ℝ E = j + 1) (hj0 : j ≠ 0) =>
    finrank_fixedTangentSubspace_ne_of_isolated (𝓡 0) hG hj hj0 hxF (by
      obtain ⟨U, hU, h⟩ := hiso
      exact ⟨U, hU, fun z hz hzF => h z hz ((hfix z).1 hzF)⟩) ⟨y, hyF⟩
  generalize finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E) ℤˣ y) = d at hdvd' hle hEy hne
  have hpow : 2 ≤ 2 ^ adamsCliffordExp k := by
    have h1 : 1 ≤ adamsCliffordExp k := by
      have := monotone_adamsCliffordExp (show 1 ≤ k by omega)
      rwa [adamsCliffordExp_one] at this
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos h1
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · -- the point `y` is isolated
    have h1 := isOpen_singleton_of_isLocallyEuclideanAt_zero hEy
    obtain ⟨U, hU, h2⟩ := isOpen_induced_iff.1 h1
    have h3 (z : fixedPoints ℤˣ M) : z.1 ∈ U ↔ z = ⟨y, hyF⟩ := Set.ext_iff.1 h2 z
    exact ⟨U, hU.mem_nhds ((h3 _).2 rfl), fun z hz hzT =>
      congrArg Subtype.val ((h3 ⟨z, (hfix z).2 hzT⟩).1 hz)⟩
  exfalso
  have hdk : d = 2 ^ adamsCliffordExp k := by
    obtain ⟨c, rfl⟩ := hdvd'
    generalize 2 ^ adamsCliffordExp k = a at *
    have : c < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left a h
      omega
    interval_cases c <;> omega
  rcases (show finrank ℝ E = d ∨ finrank ℝ E = d + 1 by omega) with h | h
  · -- a component of full dimension
    obtain ⟨φ, hφ, -⟩ := hEy
    have hj : IsOpenEmbedding (Subtype.val ∘ φ : EuclideanSpace ℝ (Fin d) → M) :=
      (continuous_subtype_val.comp hφ.continuous).isOpenEmbedding_of_injective
        (E := EuclideanSpace ℝ (Fin d)) (F := E) (Subtype.val_injective.comp hφ.injective)
        (by rw [finrank_euclideanSpace_fin, h])
    have hs' : ∀ a : ℤˣ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : M => a • z := fun a =>
      (contMDiff_smul (I := 𝓡 0) (n := ∞)).comp (contMDiff_const.prodMk contMDiff_id)
    have hF := (interior_fixedPoints_eq_empty_or hG hs').resolve_left (Nonempty.ne_empty
      ⟨_, interior_maximal (by rintro _ ⟨v, rfl⟩; exact (φ v).2) hj.isOpen_range
        (mem_range_self 0)⟩)
    have h1 : IsOpenEmbedding (Subtype.val : fixedPoints ℤˣ M → M) :=
      (hF ▸ isOpen_univ : IsOpen (fixedPoints ℤˣ M)).isOpenEmbedding_subtypeVal
    have h2 : IsLocallyEuclideanAt x (finrank ℝ E) := isLocallyEuclideanAt_of_chartedSpace x
    have h3 := h2.eq (hx0.map h1)
    omega
  · exact hne d h hd0.ne' rfl

end Involution

/-! ### The Stiefel manifold of orthonormal pairs -/

section Stiefel

/-- **The tangent bundle of the Stiefel manifold `V_{n,2}`** is stably trivial: the normal space of
`V_{n,2} ⊆ (ℝⁿ)²` at `(v₀, v₁)` is spanned by `(v₀, 0)`, `(v₁, v₀)` and `(0, v₁)`. -/
theorem isStablyTrivial_tangentBundleOf_stiefel_two (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (tangentBundleOf 𝓘(ℝ, Fin (2 * finrank ℝ E - (2 + 1).choose 2) → ℝ)
      (stiefel E 2)).IsStablyTrivial := by
  let P (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let ν (v : stiefel E 2) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → E := LinearMap.pi
    ![(P 0).smulRight (v.1 0) + (P 1).smulRight (v.1 1),
      (P 1).smulRight (v.1 0) + (P 2).smulRight (v.1 1)]
  have hν0 (v : stiefel E 2) (c : Fin 3 → ℝ) : ν v c 0 = c 0 • v.1 0 + c 1 • v.1 1 := rfl
  have hν1 (v : stiefel E 2) (c : Fin 3 → ℝ) : ν v c 1 = c 1 • v.1 0 + c 2 • v.1 1 := rfl
  refine isStablyTrivial_tangentBundleOf _ (contMDiff_coe_stiefel E 2) ν ?_ fun v => ?_
  · refine continuous_pi fun i => ?_
    have h (i : Fin 2) : Continuous fun q : stiefel E 2 × (Fin 3 → ℝ) => q.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have h' (i : Fin 3) : Continuous fun q : stiefel E 2 × (Fin 3 → ℝ) => q.2 i :=
      (continuous_apply i).comp continuous_snd
    fin_cases i
    · exact ((h' 0).smul (h 0)).add ((h' 1).smul (h 1))
    · exact ((h' 1).smul (h 0)).add ((h' 2).smul (h 1))
  obtain ⟨h0, h1, h01⟩ := mem_stiefel_two_iff.1 v.2
  have h00 : ⟪v.1 0, v.1 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0, one_pow]
  have h11 : ⟪v.1 1, v.1 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h10 : ⟪v.1 1, v.1 0⟫ = 0 := by rw [real_inner_comm, h01]
  -- the vectors `a` and `ν c` have the same image under the derivative of the Gram matrix
  have hg (a : Fin 2 → E) (c : Fin 3 → ℝ) : gramSym2Deriv E 2 v a = gramSym2Deriv E 2 v (ν v c) ↔
      c 0 = ⟪v.1 0, a 0⟫ ∧ 2 * c 1 = ⟪v.1 0, a 1⟫ + ⟪v.1 1, a 0⟫ ∧ c 2 = ⟪v.1 1, a 1⟫ := by
    have h2 : ⟪a 0, v.1 0⟫ = ⟪v.1 0, a 0⟫ := real_inner_comm _ _
    have h3 : ⟪a 1, v.1 0⟫ = ⟪v.1 0, a 1⟫ := real_inner_comm _ _
    have h4 : ⟪a 0, v.1 1⟫ = ⟪v.1 1, a 0⟫ := real_inner_comm _ _
    have h5 : ⟪a 1, v.1 1⟫ = ⟪v.1 1, a 1⟫ := real_inner_comm _ _
    simp only [funext_iff, Sym2.forall, Fin.forall_fin_two, gramSym2Deriv_apply_mk, hν0, hν1,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00, h11, h01,
      h10, h2, h3, h4, h5]
    constructor
    · rintro ⟨⟨e0, e1⟩, -, e2⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨e0, e1, e2⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  constructor
  · rintro ⟨w, c⟩ ⟨w', c'⟩ h
    have hD (w : TangentSpace _ v) (c : Fin 3 → ℝ) :
        gramSym2Deriv E 2 v ((show Fin 2 → E from mfderiv 𝓘(ℝ, Fin (2 * finrank ℝ E -
          (2 + 1).choose 2) → ℝ) 𝓘(ℝ, Fin 2 → E) Subtype.val v w) + ν v c) =
          gramSym2Deriv E 2 v (ν v c) :=
      (map_add _ _ _).trans (add_eq_right.2 (gramSym2Deriv_mfderiv_coe_stiefel v w))
    have h2 := (hD w c).symm.trans ((congrArg (gramSym2Deriv E 2 v) h).trans (hD w' c'))
    obtain ⟨e0, e1, e2⟩ := (hg _ _).1 h2.symm
    obtain ⟨e0', e1', e2'⟩ := (hg (ν v c') c').1 rfl
    obtain rfl : c = c' := by
      ext i
      fin_cases i
      · exact e0.trans e0'.symm
      · exact mul_left_cancel₀ two_ne_zero (e1.trans e1'.symm)
      · exact e2.trans e2'.symm
    exact Prod.ext (injective_mfderiv_coe_stiefel v (add_right_cancel (G := Fin 2 → E) h)) rfl
  · intro a
    let c : Fin 3 → ℝ := ![⟪v.1 0, a 0⟫, (⟪v.1 0, a 1⟫ + ⟪v.1 1, a 0⟫) / 2, ⟪v.1 1, a 1⟫]
    have h2 := (hg a c).2 ⟨rfl, mul_div_cancel₀ _ two_ne_zero, rfl⟩
    have h3 : a - ν v c ∈ (gramSym2Deriv E 2 v).ker :=
      LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 h2))
    rw [← range_mfderiv_coe_stiefel v] at h3
    obtain ⟨w, hw⟩ := h3
    exact ⟨(w, c), eq_sub_iff_add_eq.1 hw⟩

/-- The Stiefel manifold `V_{n,2}` is `(n - 3)`-connected. -/
theorem subsingleton_homotopyGroup_stiefel_two {n i : ℕ} (h : i + 2 < n)
    (v : stiefel (EuclideanSpace ℝ (Fin n)) 2) :
    Subsingleton (HomotopyGroup (Fin i) (stiefel (EuclideanSpace ℝ (Fin n)) 2) v) := by
  let e := (stiefel.finiteOrthonormalFrameHomeomorph 2 n).toHomotopyEquiv
  have : Subsingleton (HomotopyGroup (Fin i) (finiteOrthonormalFrame ℝ 2 n) (e v)) :=
    finiteOrthonormalFrame.subsingleton_homotopyGroup (by rwa [Nat.card_fin]) _
  exact (HomotopyGroup.equivOfHomotopyEquiv e v).subsingleton

/-- The Stiefel manifold `V_{n,2}` is simply connected for `n ≥ 4`. -/
theorem simplyConnectedSpace_stiefel_two {n : ℕ} (hn : 4 ≤ n) :
    SimplyConnectedSpace (stiefel (EuclideanSpace ℝ (Fin n)) 2) := by
  obtain ⟨v, hv⟩ : (stiefel (EuclideanSpace ℝ (Fin n)) 2).Nonempty :=
    nonempty_stiefel.2 (by rw [finrank_euclideanSpace_fin]; omega)
  refine simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.2 ⟨?_, fun w => ?_⟩
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero ⟨v, hv⟩).2
      (subsingleton_homotopyGroup_stiefel_two (by omega) _)
  · have := subsingleton_homotopyGroup_stiefel_two (i := 1) (by omega : 1 + 2 < n) w
    exact HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton

/-- **Smooth involutions on `V_{n,2}` with an isolated fixed point** (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Exercise VI.10 (p. 367)): let `T` be a smooth involution of the
Stiefel manifold `V_{n,2}` of orthonormal pairs in `ℝⁿ`, `n ≥ 10`, with an isolated fixed point `x`.
Then each fixed point of `T` is isolated. -/
theorem isolated_fixedPoints_stiefel_two {n : ℕ} (hn : 10 ≤ n)
    {T : stiefel (EuclideanSpace ℝ (Fin n)) 2 → stiefel (EuclideanSpace ℝ (Fin n)) 2}
    (hs : ContMDiff 𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ) ∞ T)
    (hT : Involutive T) {x : stiefel (EuclideanSpace ℝ (Fin n)) 2} (hx : T x = x)
    (hiso : ∃ U ∈ 𝓝 x, ∀ z ∈ U, T z = z → z = x)
    {y : stiefel (EuclideanSpace ℝ (Fin n)) 2} (hy : T y = y) :
    ∃ U ∈ 𝓝 y, ∀ z ∈ U, T z = z → z = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have := simplyConnectedSpace_stiefel_two (n := m + 2) (by omega)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine isolated_fixedPoints_of_involution (k := m) (by omega)
    (fun i hi v => subsingleton_homotopyGroup_stiefel_two (by omega) v)
    (isStablyTrivial_tangentBundleOf_stiefel_two _) ?_ hs hT hx hiso hy
  rw [finrank_stiefelTwoModel (n := m)]
  exact Nat.succ_le_succ (two_mul_le_two_pow_adamsCliffordExp (by omega))

/-- **Smooth involutions on manifolds diffeomorphic to `V_{n,2}`**: the statement of
`TopComb.isolated_fixedPoints_stiefel_two` for a smooth involution `T` of a manifold `M` with a
diffeomorphism `Φ : M ≅ V_{n,2}`, `n ≥ 10`. -/
theorem isolated_fixedPoints_of_diffeomorph_stiefel_two {n : ℕ} (hn : 10 ≤ n) {EM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (Φ : M ≃ₘ⟮IM, 𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ)⟯
      stiefel (EuclideanSpace ℝ (Fin n)) 2) {T : M → M} (hs : ContMDiff IM IM ∞ T)
    (hT : Involutive T) {x : M} (hx : T x = x) (hiso : ∃ U ∈ 𝓝 x, ∀ z ∈ U, T z = z → z = x)
    {y : M} (hy : T y = y) : ∃ U ∈ 𝓝 y, ∀ z ∈ U, T z = z → z = y := by
  let T' : stiefel (EuclideanSpace ℝ (Fin n)) 2 → stiefel (EuclideanSpace ℝ (Fin n)) 2 :=
    fun v => Φ (T (Φ.symm v))
  have hT' (z : M) : T' (Φ z) = Φ (T z) := by simp only [T', Φ.symm_apply_apply]
  obtain ⟨U, hU, h⟩ := hiso
  have h1 : ∃ U ∈ 𝓝 (Φ x), ∀ v ∈ U, T' v = v → v = Φ x := by
    refine ⟨Φ.symm ⁻¹' U, Φ.symm.continuous.continuousAt.preimage_mem_nhds
      (by rwa [Φ.symm_apply_apply]), fun v hv hv' => ?_⟩
    rw [← h (Φ.symm v) hv (Φ.injective (hv'.trans (Φ.apply_symm_apply v).symm)),
      Φ.apply_symm_apply]
  obtain ⟨V, hV, h'⟩ := isolated_fixedPoints_stiefel_two hn (T := T') (y := Φ y)
    (Φ.contMDiff.comp (hs.comp Φ.symm.contMDiff))
    (fun v => by simp only [T', Φ.symm_apply_apply, hT (Φ.symm v), Φ.apply_symm_apply])
    (by rw [hT', hx]) h1 (by rw [hT', hy])
  exact ⟨Φ ⁻¹' V, Φ.continuous.continuousAt.preimage_mem_nhds hV, fun z hz hz' =>
    Φ.injective (h' (Φ z) hz (by rw [hT', hz']))⟩

end Stiefel

end TopComb
