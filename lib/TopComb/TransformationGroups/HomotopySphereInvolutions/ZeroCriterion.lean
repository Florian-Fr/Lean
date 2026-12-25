module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.ContractibleFilling
public import TopComb.TransformationGroups.SphereInvolutions.PolarExtension

/-!
# Involutions that extend to contractible manifolds

Let `A` be an involution of a closed simply connected `n`-manifold `M`, `n ≥ 5`, `0 < k < n`. The
following are equivalent:

* `A` is `L`-equivalent to the linear involution of `Sⁿ`;
* `M` is diffeomorphic to `Sⁿ`, and `A` extends to a smooth involution of a disc with boundary `M`,
  that is, there is a smooth involution of `ℝⁿ⁺¹` that is `A` on all large spheres;
* `A` extends to a smooth involution of a contractible manifold with boundary `M`. The interior of
  such a manifold is a contractible manifold with a product end `M × ℝ`.

* `TopComb.SmoothInvolution.IsFilling`: an involution of a manifold with product end `M × ℝ`;
* `TopComb.SmoothInvolution.IsFilling.lEquivalent_linear`: the involution at the end is
  `L`-equivalent to the linear one, if the manifold is contractible;
* `TopComb.SmoothInvolution.lEquivalent_linear_iff`: the criterion with involutions of `ℝⁿ⁺¹`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology

namespace TopComb

/-- **The fixed set of a smooth involution of a contractible manifold is orientable.** -/
theorem nonempty_fixedOrientation_contractible {N k : ℕ} [NeZero k] {X : Type} [TopologicalSpace X]
    [ChartedSpace (Euc N) X] [IsManifold (𝓡 N) ∞ X] [ContractibleSpace X] [T2Space X]
    [SecondCountableTopology X] {T : X → X} (hT : Involutive T) (hs : ContMDiff (𝓡 N) (𝓡 N) ∞ T)
    {x : X} (hx : T x = x) {b : Fin k → TangentSpace (𝓡 N) x} (hb : IsFixedFrame (𝓡 N) T x b) :
    Nonempty (FixedOrientation (𝓡 N) T k) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡 N)
  have h1 := isModCohomologyDisk_fixed (N := N) hT hs.continuous
  have := h1.connectedSpace
  have hF : IsPreconnected {x | T x = x} := isPreconnected_iff_preconnectedSpace.2 inferInstance
  exact nonempty_fixedOrientation hT hs
    (fun _ => exists_isFixedFrame_of_isPreconnected hT hs hF hx hb)
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
      (Smith.subsingleton_of_rankENat_eq_zero ((h1 1).trans (by simp))))

/-- The map `t ↦ c + exp(t)` of the line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_add_exp (c : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => c + Real.exp t := fun t =>
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
    { toFun := fun t => c + Real.exp t
      invFun := fun s => Real.log (s - c)
      source := univ
      target := Ioi c
      map_source' := fun t _ => lt_add_of_pos_right c (Real.exp_pos t)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun t _ => by simp only [add_sub_cancel_left, Real.log_exp]
      right_inv' := fun s hs => by
        simp only [Real.exp_log (sub_pos.2 hs), add_sub_cancel]
      open_source := isOpen_univ
      open_target := isOpen_Ioi
      contMDiffOn_toFun := (contDiff_const.add Real.contDiff_exp).contMDiff.contMDiffOn
      contMDiffOn_invFun := ContDiffOn.contMDiffOn
        ((contDiff_id.sub contDiff_const).contDiffOn.log fun _ hs => (sub_pos.2 hs).ne') })
    (mem_univ t) fun _ _ => rfl

namespace SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Extensions to manifolds with product end.** Let `Y` be a manifold without boundary of
dimension `n + 1` with a smooth involution `J`, and let `e : M × ℝ → Y` be an open embedding that
carries `A × id` to `J`, such that `e(M × [s, ∞))` is closed and the complement of `e(M × (s, ∞))`
is compact for all `s`. Such data are given by a smooth involution of a compact manifold with
boundary `M` that extends `A`: `Y` is the interior and `e` is an equivariant collar. -/
structure IsFilling (A : SmoothInvolution n k M) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Euc (n + 1)) Y] (J : Y → Y) (e : M × ℝ → Y) : Prop where
  contMDiff : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ J
  involutive : Involutive J
  isLocalDiffeomorph : IsLocalDiffeomorph (modelQ n) (𝓡 (n + 1)) ∞ e
  injective : Injective e
  apply_eq : ∀ x t, e (A x, t) = J (e (x, t))
  isClosed_image : ∀ s, IsClosed (e '' {p | s ≤ p.2})
  isCompact_compl : ∀ s, IsCompact (e '' {p | s < p.2})ᶜ

variable {A : SmoothInvolution n k M}

/-- **Involutions that extend to contractible manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, p. 338). Let `A` be an involution of a closed simply connected manifold `M`
of dimension `n ≥ 5`, with fixed set of dimension `k`, `0 < k < n`. If `A` extends to a smooth
involution of a contractible manifold with boundary `M`, then `A` is `L`-equivalent to the linear
involution of `Sⁿ`. -/
theorem IsFilling.lEquivalent_linear [CompactSpace M] [T2Space M] [SimplyConnectedSpace M]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (Euc (n + 1)) Y] [IsManifold (𝓡 (n + 1)) ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [ContractibleSpace Y] {J : Y → Y} {e : M × ℝ → Y}
    (h : A.IsFilling J e) (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    (hF : IsPreconnected {x | A x = x}) :
    A.LEquivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero k := ⟨hk0⟩
  have hJd := h.contMDiff.mdifferentiable (by simp)
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  have key : ∀ {T : M → M} {S : Y → Y} {m : ℕ} [NeZero m] (_ : FixedOrientation (𝓡 n) T m),
      MDifferentiable (𝓡 n) (𝓡 n) T → ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ S → Involutive S →
      (∀ x t, e (T x, t) = S (e (x, t))) → T x = x →
      Nonempty (FixedOrientation (𝓡 (n + 1)) S (m + 1)) := by
    intro T S m _ α hT hS hSi hTS hx
    obtain ⟨c, hc⟩ := α.exists_positive hx
    have h1 : (α.prodLine hT).Positive (x, 0) (consFrame (0, 1) c) := ⟨c, hc, .refl _⟩
    have h2 := (isFixedFrame_map_iff (h.isLocalDiffeomorph (x, 0))
      ((hT.prodMap mdifferentiable_id) _) (hS.mdifferentiable (by simp) _)
      (show Prod.map T id (x, (0 : ℝ)) = (x, 0) from Prod.ext hx rfl)
      (.of_forall fun p => hTS p.1 p.2)).2 h1.isFixedFrame
    exact nonempty_fixedOrientation_contractible hSi hS
      ((hTS x 0).symm.trans (by rw [hx])) h2
  obtain ⟨o⟩ := key A.orientation mdifferentiable_id contMDiff_id (fun _ => rfl)
    (fun _ _ => rfl) rfl
  obtain ⟨o'⟩ := key A.fixedOrientation A.mdifferentiable h.contMDiff h.involutive h.apply_eq hx
  obtain ⟨o₁, o₁', h1⟩ := exists_isEnd_orientation A hF hJd h.isLocalDiffeomorph h.injective
    h.apply_eq o o'
  exact lEquivalent_linear_of_end h5 hk0 hk finrank_euclideanSpace_fin h.contMDiff h.involutive
    (h1.mono (subset_univ _)) (fun s _ => h.isClosed_image s) fun s _ => h.isCompact_compl s

/-- **Extensions to `ℝⁿ⁺¹`.** An involution of `ℝⁿ⁺¹` that is given on all large spheres by `A` and
a diffeomorphism `h : M ≅ Sⁿ`. -/
theorem isFilling_euclidean {h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} {J : Euc (n + 1) → Euc (n + 1)} {R : ℝ}
    (hJ : ContDiff ℝ ∞ J) (hi : Involutive J)
    (hA : ∀ x, ∀ r > R, J (r • (h x : Euc (n + 1))) = r • (h (A x) : Euc (n + 1))) :
    A.IsFilling J (expPolar n ∘ Prod.map h fun t => Real.log (max R 1) + Real.exp t) := by
  set c := Real.log (max R 1) with hc
  have h0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hexp : Real.exp c = max R 1 := Real.exp_log h0
  have hinj : Injective fun t => c + Real.exp t := fun s t hst =>
    Real.exp_injective (add_left_cancel hst)
  have him : ∀ (P : ℝ → Prop) (Q : ℝ → Prop), (∀ s, Q s ↔ ∃ t, P t ∧ c + Real.exp t = s) →
      (expPolar n ∘ Prod.map h fun t => c + Real.exp t) '' {p | P p.2} =
        {y | y ≠ 0 ∧ Q (Real.log ‖y‖)} := fun P Q hPQ => by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨expPolar_ne_zero _, (hPQ _).2 ⟨p.2, hp, ?_⟩⟩
      rw [comp_apply, norm_expPolar, Real.log_exp]
      rfl
    · rintro ⟨hy, hQ⟩
      obtain ⟨t, ht, hty⟩ := (hPQ _).1 hQ
      refine ⟨(h.symm (sphNormalize n y), t), ht, ?_⟩
      have h1 : Prod.map h (fun t => c + Real.exp t) (h.symm (sphNormalize n y), t) =
          (sphNormalize n y, Real.log ‖y‖) := Prod.ext (h.apply_symm_apply _) hty
      rw [comp_apply, h1, expPolar_sphNormalize hy]
  have hsol : ∀ (s t : ℝ), c + Real.exp s ≤ t → ∃ t', c + Real.exp t' = t := fun s t hst =>
    ⟨Real.log (t - c), by rw [Real.exp_log (by linarith [Real.exp_pos s]), add_sub_cancel]⟩
  refine ⟨hJ.contMDiff, hi, fun p => ?_, injective_expPolar.comp (h.injective.prodMap hinj),
    fun x t => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((h.isLocalDiffeomorph _).prodMap (isLocalDiffeomorph_add_exp c _)).comp
      (hg := isLocalDiffeomorph_expPolar _)
  · refine (hA x _ ?_).symm
    refine lt_of_le_of_lt (le_max_left R 1) ?_
    rw [← hexp]
    exact Real.exp_lt_exp.2 (lt_add_of_pos_right _ (Real.exp_pos t))
  · rw [him (s ≤ ·) (c + Real.exp s ≤ ·) fun t => ⟨fun ht => ?_, ?_⟩]
    · have h1 : {y : Euc (n + 1) | y ≠ 0 ∧ c + Real.exp s ≤ Real.log ‖y‖} =
          {y | Real.exp (c + Real.exp s) ≤ ‖y‖} := by
        ext y
        refine ⟨fun hy => (Real.le_log_iff_exp_le (norm_pos_iff.2 hy.1)).1 hy.2, fun hy => ?_⟩
        have h2 : 0 < ‖y‖ := (Real.exp_pos _).trans_le hy
        exact ⟨norm_pos_iff.1 h2, (Real.le_log_iff_exp_le h2).2 hy⟩
      rw [h1]
      exact isClosed_le continuous_const continuous_norm
    · obtain ⟨t', rfl⟩ := hsol s t ht
      exact ⟨t', Real.exp_le_exp.1 (le_of_add_le_add_left ht), rfl⟩
    · rintro ⟨t', ht', rfl⟩
      exact add_le_add_right (Real.exp_le_exp.2 ht') c
  · rw [him (s < ·) (c + Real.exp s < ·) fun t => ⟨fun ht => ?_, ?_⟩]
    · have h1 : {y : Euc (n + 1) | y ≠ 0 ∧ c + Real.exp s < Real.log ‖y‖}ᶜ =
          closedBall 0 (Real.exp (c + Real.exp s)) := by
        ext y
        rw [mem_closedBall_zero_iff, mem_compl_iff, ← not_lt, not_iff_not]
        refine ⟨fun hy => (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hy.1)).1 hy.2, fun hy => ?_⟩
        have h2 : 0 < ‖y‖ := (Real.exp_pos _).trans hy
        exact ⟨norm_pos_iff.1 h2, (Real.lt_log_iff_exp_lt h2).2 hy⟩
      rw [h1]
      exact isCompact_closedBall _ _
    · obtain ⟨t', rfl⟩ := hsol s t ht.le
      exact ⟨t', Real.exp_lt_exp.1 (lt_of_add_lt_add_left ht), rfl⟩
    · rintro ⟨t', ht', rfl⟩
      exact add_lt_add_right (Real.exp_lt_exp.2 ht') c

/-- **Extensions of involutions that are `L`-equivalent to the linear one**: `M` is diffeomorphic to
`Sⁿ`, and there is a smooth involution of `ℝⁿ⁺¹` that is given by `A` on all large spheres. -/
theorem LEquivalent.exists_involution [T2Space M] [CompactSpace M] {hk0 : k ≠ 0} {hk : k ≤ n}
    (h : A.LEquivalent (SphereInvolution.linear hk0 hk).toSmoothInvolution) :
    ∃ (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (J : Euc (n + 1) → Euc (n + 1)) (R : ℝ), 0 < R ∧
      ContDiff ℝ ∞ J ∧ Involutive J ∧
      ∀ x, ∀ r ≥ R, J (r • (h x : Euc (n + 1))) = r • (h (A x) : Euc (n + 1)) := by
  obtain ⟨L', B', ⟨g, hg⟩, ⟨f, hf⟩, ⟨K'⟩⟩ := (LEquivalent.symm h).cylEquivalent
  have hg' := hg.symm
  let K := K'.transport hg' (isEquivalence_conj B' g.symm) 0
  have hlo : ∀ x, ∀ t ≤ K.lo, K (x, t) = (linS n (k + 1) x, t) := K.eq_lo
  refine ⟨f.trans g.symm, polarExt (k + 1) K, Real.exp K.hi, Real.exp_pos _,
    (contMDiff_polarExt hlo K.contMDiff).contDiff, involutive_polarExt hlo K.involutive,
    fun x r hr => ?_⟩
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hr
  have h1 : ∀ y : USph n, r • (y : Euc (n + 1)) = expPolar n (y, Real.log r) := fun y => by
    change _ = Real.exp (Real.log r) • (y : Euc (n + 1))
    rw [Real.exp_log hr0]
  rw [h1, h1, polarExt_polar, K.eq_hi _ _ ((Real.le_log_iff_exp_le hr0).2 hr)]
  exact congrArg (fun y => expPolar n (y, Real.log r))
    ((hf.trans (isEquivalence_conj B' g.symm)).apply_eq x).symm

/-- **Involutions that are `L`-equivalent to the linear involution** (Bredon, *Introduction to
Compact Transformation Groups*, p. 338). Let `A` be an involution of a closed simply connected
manifold `M` of dimension `n ≥ 5` with connected fixed set of dimension `k`, `0 < k < n`. Then `A`
is `L`-equivalent to the linear involution of `Sⁿ` if and only if there are a diffeomorphism
`h : M ≅ Sⁿ` and a smooth involution `J` of `ℝⁿ⁺¹` such that `J(r h(x)) = r h(A x)` for all `x` and
all large `r`. -/
theorem lEquivalent_linear_iff [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (h5 : 5 ≤ n)
    (hk0 : k ≠ 0) (hk : k < n) (hF : IsPreconnected {x | A x = x}) :
    A.LEquivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution ↔
      ∃ (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (J : Euc (n + 1) → Euc (n + 1)) (R : ℝ),
        ContDiff ℝ ∞ J ∧ Involutive J ∧
        ∀ x, ∀ r > R, J (r • (h x : Euc (n + 1))) = r • (h (A x) : Euc (n + 1)) := by
  constructor
  · intro h
    obtain ⟨h, J, R, -, h1, h2, h3⟩ := h.exists_involution
    exact ⟨h, J, R, h1, h2, fun x r hr => h3 x r (le_of_lt hr)⟩
  · rintro ⟨h, J, R, h1, h2, h3⟩
    exact (isFilling_euclidean h1 h2 h3).lEquivalent_linear h5 hk0 hk hF

/-- **Fixed points of the extension.** If `A` is `L`-equivalent to the linear involution, there are
a diffeomorphism `h : M ≅ Sⁿ` and a smooth involution `J` of `ℝⁿ⁺¹` such that for all large `r` the
point `r h(x)` is fixed by `J` if and only if `x` is fixed by `A`. -/
theorem LEquivalent.exists_involution_fixed_iff [T2Space M] [CompactSpace M] {hk0 : k ≠ 0}
    {hk : k ≤ n} (h : A.LEquivalent (SphereInvolution.linear hk0 hk).toSmoothInvolution) :
    ∃ (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (J : Euc (n + 1) → Euc (n + 1)), ContDiff ℝ ∞ J ∧
      Involutive J ∧ ∃ R : ℝ, ∀ x, ∀ r > R,
        (J (r • (h x : Euc (n + 1))) = r • (h x : Euc (n + 1)) ↔ A x = x) := by
  obtain ⟨h, J, R, hR, h1, h2, h3⟩ := h.exists_involution
  refine ⟨h, J, h1, h2, R, fun x r hr => ?_⟩
  rw [h3 x r (le_of_lt hr)]
  exact ⟨fun h4 => h.injective (Subtype.ext (smul_right_injective _ (hR.trans hr).ne' h4)),
    fun h4 => by rw [h4]⟩

end SmoothInvolution

end TopComb
