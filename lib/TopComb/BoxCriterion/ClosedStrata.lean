module

public import TopComb.BoxCriterion.Criterion
public import TopComb.BoxCriterion.StrataInjectivity

/-!
# Equivariant maps to spheres and closed strata

Let `G` be a finite elementary abelian `p`-group, `V` an orthogonal representation of `G` of
dimension `N ≥ 3`, and `T` a compact `G`-space with the Čech cohomology (coefficients in `𝔽_p`) of a
point in the degrees below `N`. Let `(w_v)` be a finite family of vectors of `V`. For a unit vector
`y` let `U_y` be the set of the indices `v` with `⟨y, w_v⟩ ≤ 0`. The stratum of a fixed unit vector
`y` is the set of the fixed unit vectors `z` with `U_z = U_y`.

Let `φ : T → S(V)` be an equivariant map whose fibres, embedded in a contractible space, depend
monotonically on `U_y`. The main result `TopComb.BoxCriterion.false_of_closed_strata` says that not
all fibres over fixed points have the cohomology of a point in the degrees below `N - 2` such that
those over closed strata have this also in the degree `N - 2`. This is the topological part of the
proof of Theorem 2.3 of arXiv:2611.41670.

If the stratum of `y` is not closed, there is a point `y'` of its closure that does not belong to
it, and `U_y` is a proper subset of `U_{y'}`. The normalized segment from `y` to `y'` is a path `γ`
with `U_y ⊆ U_{γ(t)}`, as needed for `TopComb.BoxCriterion.injective_borelPullback_of_paths`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Module unitInterval
open TopComb.BorelCech hiding cohomology
open TopComb.OrbitDegree (fixedVec)

namespace TopComb.BoxCriterion

/-- The normalized segment between two points of a unit sphere is a path if the segment does not
contain zero. -/
theorem exists_segment_path {H V : Type} [Group H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {θ : H →* (V ≃ₗᵢ[ℝ] V)} {y y' : RepSphere θ}
    (h : ∀ t : I, (1 - (t : ℝ)) • RepSphere.val θ y + (t : ℝ) • RepSphere.val θ y' ≠ 0) :
    ∃ γ : Path y y', ∀ t : I, ∃ s : ℝ, 0 < s ∧ RepSphere.val θ (γ t) =
      s • ((1 - (t : ℝ)) • RepSphere.val θ y + (t : ℝ) • RepSphere.val θ y') := by
  let f (t : I) : V := (1 - (t : ℝ)) • RepSphere.val θ y + (t : ℝ) • RepSphere.val θ y'
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = RepSphere.val θ y := by simp [f]
  have h1 : f 1 = RepSphere.val θ y' := by simp [f]
  refine ⟨⟨⟨fun t => RepSphere.mk (‖f t‖⁻¹ • f t) (norm_smul_inv_norm (𝕜 := ℝ) (h t)),
    ((hf.norm.inv₀ fun t => norm_ne_zero_iff.2 (h t)).smul hf).subtype_mk _⟩, ?_, ?_⟩,
    fun t => ⟨‖f t‖⁻¹, inv_pos.2 (norm_pos_iff.2 (h t)), rfl⟩⟩
  · refine RepSphere.val_injective ?_
    change ‖f 0‖⁻¹ • f 0 = _
    rw [h0, RepSphere.norm_val, inv_one, one_smul]
  · refine RepSphere.val_injective ?_
    change ‖f 1‖⁻¹ • f 1 = _
    rw [h1, RepSphere.norm_val, inv_one, one_smul]

/-- Let `θ` be an orthogonal representation and `(w_v)` a family of vectors. For a unit vector `y`
let `U_y` be the set of the indices `v` with `⟨y, w_v⟩ ≤ 0`. Let `y` be a fixed unit vector with
`⟨y, w_v⟩ < 0` for some `v`, such that the set of the fixed unit vectors `z` with `U_z = U_y` is not
closed. Then there are a fixed unit vector `y'` with `U_y ⊂ U_{y'}` and a path `γ` of fixed unit
vectors from `y` to `y'` with `U_y ⊆ U_{γ(t)}`. -/
theorem exists_path_of_not_isClosed_nonpos {H V X : Type} [Group H] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {θ : H →* (V ≃ₗᵢ[ℝ] V)} (w : X → V) {y : FixedSphere θ}
    (h : ∃ v, inner ℝ (RepSphere.val θ (fixedIncl θ y)) (w v) < 0)
    (hy : ¬ IsClosed {z : V | ‖z‖ = 1 ∧ (∀ g : H, θ g z = z) ∧ {v | inner ℝ z (w v) ≤ 0} =
      {v | inner ℝ (RepSphere.val θ (fixedIncl θ y)) (w v) ≤ 0}}) :
    ∃ (y' : FixedSphere θ) (γ : Path y y'),
      {v | inner ℝ (RepSphere.val θ (fixedIncl θ y)) (w v) ≤ 0} ⊂
        {v | inner ℝ (RepSphere.val θ (fixedIncl θ y')) (w v) ≤ 0} ∧
      ∀ t, {v | inner ℝ (RepSphere.val θ (fixedIncl θ y)) (w v) ≤ 0} ⊆
        {v | inner ℝ (RepSphere.val θ (fixedIncl θ (γ t))) (w v) ≤ 0} := by
  let u : fixedVec θ ⊤ := RepSphere.val _ y
  have hu1 : ‖u‖ = 1 := RepSphere.norm_val y
  change ∃ v, inner ℝ (u : V) (w v) < 0 at h
  let U : Set X := {v | inner ℝ (u : V) (w v) ≤ 0}
  let A : Set V := {z : V | ‖z‖ = 1 ∧ (∀ g : H, θ g z = z) ∧ {v | inner ℝ z (w v) ≤ 0} = U}
  -- a point of the closure
  obtain ⟨x, hx, hxU⟩ : ∃ x ∈ closure A, x ∉ A := by
    by_contra! h0
    exact hy (isClosed_of_closure_subset h0)
  have hsub : A ⊆ {z | ‖z‖ = 1} ∩ ({z | ∀ g : H, θ g z = z} ∩ ⋂ v ∈ U, {z | inner ℝ z (w v) ≤ 0}) :=
    fun z hz => ⟨hz.1, hz.2.1, Set.mem_iInter₂.2 fun v hv => hz.2.2.ge hv⟩
  have hcl : IsClosed ({z : V | ‖z‖ = 1} ∩ ({z | ∀ g : H, θ g z = z} ∩
      ⋂ v ∈ U, {z | inner ℝ z (w v) ≤ 0})) := by
    refine (isClosed_eq continuous_norm continuous_const).inter (.inter ?_
      (isClosed_biInter fun v _ => isClosed_le (by fun_prop) continuous_const))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (θ g).continuous continuous_id
  obtain ⟨hx1, hxG, hxU'⟩ := closure_minimal hsub hcl hx
  have hUx : ∀ v ∈ U, inner ℝ x (w v) ≤ 0 := fun v hv => Set.mem_iInter₂.1 hxU' v hv
  let x' : fixedVec θ ⊤ := ⟨x, fun g _ => hxG g⟩
  have hx1' : ‖x'‖ = 1 := hx1
  have hne : ∀ t : I, (1 - (t : ℝ)) • u + (t : ℝ) • x' ≠ 0 := by
    intro t h0
    have h1 : (1 - (t : ℝ)) • u = -((t : ℝ) • x') := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, hu1, hx1', mul_one, mul_one, Real.norm_of_nonneg t.2.1,
      Real.norm_of_nonneg (by linarith [t.2.2])] at h2
    have ht : (t : ℝ) = 1 / 2 := by linarith
    have h3 : (u : V) = -x := by
      have h4 : (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • (-x') := by
        rw [smul_neg, ← ht, ← h1, ht]; norm_num
      exact congrArg Subtype.val (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h4)
    obtain ⟨v, hv⟩ := h
    have h5 : inner ℝ x (w v) ≤ 0 := hUx v hv.le
    rw [h3, inner_neg_left] at hv
    linarith
  obtain ⟨γ, hγ⟩ := exists_segment_path (y := y) (y' := RepSphere.mk x' hx1') hne
  refine ⟨RepSphere.mk x' hx1', γ, LE.le.ssubset_of_ne hUx fun h0 =>
    hxU ⟨hx1, hxG, h0.symm⟩, fun t v hv => ?_⟩
  obtain ⟨s, hs, h0⟩ := hγ t
  have h1 : inner ℝ (u : V) (w v) ≤ 0 := hv
  have h2 : inner ℝ x (w v) ≤ 0 := hUx v hv
  have h3 : RepSphere.val θ (fixedIncl θ (γ t)) = s • ((1 - (t : ℝ)) • (u : V) + (t : ℝ) • x) :=
    congrArg Subtype.val h0
  change inner ℝ (RepSphere.val θ (fixedIncl θ (γ t))) (w v) ≤ 0
  rw [h3, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hs.le (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2]) h1)
    (mul_nonpos_of_nonneg_of_nonpos t.2.1 h2))

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {θ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Type} [TopologicalSpace T] [MulAction G T] {C : Type}
  [TopologicalSpace C] [MulAction G C] [Finite G] [CompactSpace T] [T2Space T]
  [ContinuousConstSMul G T] [FiniteDimensional ℝ V] [CompactSpace C] [T2Space C]
  [ContractibleSpace C] [ContinuousConstSMul G C] {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]

/-- **Equivariant maps and closed strata.** Let `G` be a finite elementary abelian `p`-group, `V` an
orthogonal representation of `G` of dimension `N ≥ 3`, and `T` a compact Hausdorff `G`-space with
the Čech cohomology of a point in the degrees below `N`. Let `C` be a contractible compact Hausdorff
`G`-space and let `φ : T → S(V)` and `ψ : T → C` be equivariant maps that separate the points of
`T`. Let `(w_v)` be a finite family of vectors and `U_y` the set of the indices `v` with
`⟨y, w_v⟩ ≤ 0`. Suppose that `ψ(φ⁻¹(y)) ⊆ ψ(φ⁻¹(y'))` if `U_y ⊆ U_{y'}`. Then it is not possible
that

* for every fixed unit vector `y` the fibre over `y` has the cohomology of a point in the degrees
  below `N - 2`, and
* for every fixed unit vector `y` such that `⟨y, w_v⟩ ≥ 0` for all `v`, or such that the set of the
  fixed unit vectors `z` with `U_z = U_y` is closed, this holds also in the degree `N - 2`. -/
theorem false_of_closed_strata (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hN : 3 ≤ finrank ℝ V) (hT : ∀ n < finrank ℝ V,
      IsIso (pointCohomologyMap T (Smith.fieldCoeff.{0, 0} (ZMod p)) n))
    (φ : C(T, RepSphere θ)) (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x)
    (ψ : C(T, C)) (hψ : ∀ (g : G) (x : T), ψ (g • x) = g • ψ x)
    (hinj : ∀ t t', φ t = φ t' → ψ t = ψ t' → t = t') (w : X → V)
    (hmono : ∀ y y' : RepSphere θ, {v | inner ℝ (RepSphere.val θ y) (w v) ≤ 0} ⊆
      {v | inner ℝ (RepSphere.val θ y') (w v) ≤ 0} → fibreIn φ ψ y ⊆ fibreIn φ ψ y')
    (hfib : ∀ z : RepSphere θ, (∀ g : G, g • z = z) → ∀ n < finrank ℝ V - 2,
      IsIso (pointCohomologyMap ↥(φ ⁻¹' {z}) (Smith.fieldCoeff.{0, 0} (ZMod p)) n))
    (hclosed : ∀ y : RepSphere θ, (∀ g : G, g • y = y) →
      ((∀ v, 0 ≤ inner ℝ (RepSphere.val θ y) (w v)) ∨
        IsClosed {z : V | ‖z‖ = 1 ∧ (∀ g : G, θ g z = z) ∧ {v | inner ℝ z (w v) ≤ 0} =
          {v | inner ℝ (RepSphere.val θ y) (w v) ≤ 0}}) →
      IsIso (pointCohomologyMap ↥(φ ⁻¹' {y}) (Smith.fieldCoeff.{0, 0} (ZMod p))
        (finrank ℝ V - 2))) : False := by
  refine false_of_injective_borelPullback hcomm hexp (by omega) hT φ hφ fun _ => ?_
  have := compactSpace_overFixed φ hφ
  have := continuousConstSMul_overFixed φ hφ
  have hfix (y : FixedSphere θ) (g : G) : g • fixedIncl θ y = fixedIncl θ y := by
    rw [← fixedIncl_smul]; exact congrArg _ (RepSphere.val_injective rfl)
  let φ₀ := toFixedSphere φ hφ
  let ψ₀ : C(overFixed φ hφ, C) := ψ.comp ⟨Subtype.val, continuous_subtype_val⟩
  let U (y : FixedSphere θ) : Set X := {v | inner ℝ (RepSphere.val θ (fixedIncl θ y)) (w v) ≤ 0}
  have hfibre (y : FixedSphere θ) : fibreIn φ₀ ψ₀ y = fibreIn φ ψ (fixedIncl θ y) := by
    ext c
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (fixedIncl_toFixedSphere φ hφ t).symm.trans (congrArg _ ht), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' : φ t = fixedIncl θ y := ht
      exact ⟨⟨t, fun g => by rw [ht', hfix]⟩, RepSphere.val_injective (Subtype.ext
        (congrArg (RepSphere.val θ) ht')), rfl⟩
  have h := injective_borelPullback_of_paths (E := FreeJoin G (finrank ℝ V)) (n := finrank ℝ V - 2)
    (M := Smith.fieldCoeff.{0, 0} (ZMod p)) FreeJoin.eq_one_of_smul_eq φ₀ (toFixedSphere_smul φ hφ)
    ψ₀ (fun g t => hψ g t) (by omega) (fun t t' h₁ h₂ => Subtype.ext (hinj _ _
      (by rw [← fixedIncl_toFixedSphere φ hφ t, ← fixedIncl_toFixedSphere φ hφ t']
          exact congrArg _ h₁) h₂))
    (fun y k hk => isIso_pointCohomologyMap_of_homeo _ (fibreOverFixedHomeomorph φ hφ y)
      (hfib _ (hfix y) k hk)) (fun y => (U y)ᶜ.ncard) fun y => ?_
  · rwa [show finrank ℝ V - 1 = finrank ℝ V - 2 + 1 by omega]
  · by_cases hy : (∀ v, 0 ≤ inner ℝ (RepSphere.val θ (fixedIncl θ y)) (w v)) ∨
        IsClosed {z : V | ‖z‖ = 1 ∧ (∀ g : G, θ g z = z) ∧ {v | inner ℝ z (w v) ≤ 0} = U y}
    · exact .inl (isIso_pointCohomologyMap_of_homeo _ (fibreOverFixedHomeomorph φ hφ y)
        (hclosed _ (hfix y) hy))
    · push Not at hy
      obtain ⟨y', γ, h₁, h₂⟩ := exists_path_of_not_isClosed_nonpos w hy.1 hy.2
      refine .inr ⟨y', γ, Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 h₁) (Set.toFinite _),
        fun t => ?_⟩
      rw [hfibre, hfibre]
      exact hmono _ _ (h₂ t)

end TopComb.BoxCriterion
