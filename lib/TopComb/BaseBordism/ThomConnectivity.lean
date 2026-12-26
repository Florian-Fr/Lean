module

public import TopComb.BaseBordism.NullHomotopies
public import TopComb.FramedManifolds.LoopCopies

@[expose] public section

/-!
# The homotopy groups of a Thom space below the rank

Let `P` be a bounded family of projections of rank `r` of a space `E` of finite dimension, over an
arbitrary space `K`. The Thom space of `P` is `(r - 1)`-connected: `π_k(Th(P)) = 0` for `k < r`
(`TopComb.BaseBordism.subsingleton_homotopyGroup_thomSpace`). A map `c : ℝᵏ → Th(P)` is homotopic to
a map that does not meet the zero section, since a section that is transverse to zero over an open
subset of `ℝᵏ` has no zeros, `k < r`
(`TopComb.BaseBordism.exists_nonvanishing_section`); and the complement of the zero section
contracts to the point `∞`.
-/

noncomputable section

open Set Function Topology TauCeti Module Filter
open TopComb.FramedManifolds
open scoped ContDiff unitInterval

namespace TopComb.BaseBordism

/-- **Maps to the Thom space from maps to the total space**: a continuous map `u` from an open set
`D` to the total space extends to the Thom space by the value `∞`, if the sets `‖u‖ ≤ R` are closed.
-/
theorem ThomSpace.exists_extension {K E Y : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace Y] {P : C(K, E →L[ℝ] E)} {D : Set Y} (hD : IsOpen D)
    (u : C(D, Tot P)) (hu : ∀ R : ℝ, IsClosed {y | ∃ h : y ∈ D, ‖(u ⟨y, h⟩).vec‖ ≤ R}) :
    ∃ c : C(Y, ThomSpace P), (∀ y : D, c y = .coe (u y)) ∧ ∀ y ∉ D, c y = .infty := by
  classical
  let c₀ : Y → ThomSpace P := fun y => if h : y ∈ D then .coe (u ⟨y, h⟩) else .infty
  have h₀ (y : D) : c₀ y = .coe (u y) := dite_eq_left y.2
  have h₁ (y) (h : y ∉ D) : c₀ y = .infty := dite_eq_right h
  have h₂ (y) (h : c₀ y ≠ .infty) : y ∈ D := by
    by_contra h'
    exact h (h₁ y h')
  refine ⟨⟨c₀, ThomSpace.continuous_iff.2 ⟨fun a ha => ?_, fun R => ?_⟩⟩, h₀, h₁⟩
  · refine (hD.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨a, h₂ a ha⟩)).1 ?_
    exact ((ThomSpace.continuous_coe.comp u.continuous).congr fun y => (h₀ y).symm).continuousAt
  · convert hu R using 1
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hy : y ∈ D := h₂ y (hzy ▸ ThomSpace.coe_ne_infty z)
      obtain rfl := ThomSpace.coe_injective (hzy.trans (h₀ ⟨y, hy⟩))
      exact ⟨hy, hz⟩
    · rintro ⟨hy, hz⟩
      exact ⟨u ⟨y, hy⟩, hz, (h₀ ⟨y, hy⟩).symm⟩

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nonvanishing sections**: a section `s` over an open set of dimension less than the rank `r` of
the projections `q` has a nonvanishing section `v` near it: the difference is at most
`B + ‖s‖ / 2`. -/
theorem exists_nonvanishing_section {O : Set W} (hO : IsOpen O) {q : W → E →L[ℝ] E} {s : W → E}
    (hq : ContinuousOn q O) (hs : ContinuousOn s O) (hqi : ∀ p ∈ O, IsIdempotentElem (q p))
    (hqs : ∀ p ∈ O, q p (s p) = s p) {C : ℝ} (hC : ∀ p ∈ O, ‖q p‖ ≤ C)
    (hr : ∀ p ∈ O, finrank ℝ W < finrank ℝ (LinearMap.range (q p : E →ₗ[ℝ] E))) :
    ∃ (v : W → E) (B : ℝ), ContinuousOn v O ∧ ∀ p ∈ O, q p (v p) = v p ∧ v p ≠ 0 ∧
      ‖v p - s p‖ ≤ B + ‖s p‖ / 2 := by
  have hproper : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  let K : Set (E →L[ℝ] E) := {a | a * a = a} ∩ Metric.closedBall 0 C
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
  have hqK (p) (hp : p ∈ O) : q p ∈ K := ⟨hqi p hp, mem_closedBall_zero_iff.2 (hC p hp)⟩
  let C' : ℝ := |C| + 1
  have hC' : 1 ≤ C' := le_add_of_nonneg_left (abs_nonneg C)
  have hqC (p) (hp : p ∈ O) : ‖q p‖ ≤ C' :=
    (hC p hp).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  let δ : ℝ := 1 / (2 * C')
  have hδ : 0 < δ := by positivity
  have hδC : C' * δ = 1 / 2 := by
    change C' * (1 / (2 * C')) = 1 / 2
    field_simp
  have hδ₁ : δ < 1 := by nlinarith
  obtain ⟨ρ, ε, hε, -, hρK⟩ := exists_uniform_retraction hK (fun a ha => ha.1) hδ
  obtain ⟨A, hA⟩ := exists_smooth_approx hO (τ := fun _ => 0) continuous_const hq
    (fun p _ h => absurd h (lt_irrefl _)) hε
  obtain ⟨s', h'⟩ := exists_smooth_approx hO (τ := fun _ => 0) continuous_const hs
    (fun p _ h => absurd h (lt_irrefl _)) one_pos
  let Q : W → E →L[ℝ] E := fun p => ρ (A p)
  have hQi (p) (hp : p ∈ O) : IsIdempotentElem (Q p) := (hρK _ (hqK p hp) _ (hA p hp).2.1).1
  have hQs (p) (hp : p ∈ O) : ContDiffAt ℝ ∞ Q p :=
    (hρK _ (hqK p hp) _ (hA p hp).2.1).2.1.comp p (hA p hp).1
  have hQq (p) (hp : p ∈ O) : dist (Q p) (q p) < δ := (hρK _ (hqK p hp) _ (hA p hp).2.1).2.2
  obtain ⟨b, hb⟩ := exists_regular_vector (χ := fun _ => 1) hQs hQi (fun p hp => (h' p hp).1)
    fun p _ => contDiffAt_const
  let S : W → E := fun p => Q p (s' p + (1 : ℝ) • b)
  have hSc : ContinuousOn S O := fun p hp => ((hQs p hp).clm_apply
    ((h' p hp).1.add contDiffAt_const)).continuousAt.continuousWithinAt
  have hQQ (p) (hp : p ∈ O) (x : E) : Q p (Q p x) = Q p x :=
    congrArg (fun φ : E →L[ℝ] E => φ x) (hQi p hp)
  have hqq (p) (hp : p ∈ O) (x : E) : q p (q p x) = q p x :=
    congrArg (fun φ : E →L[ℝ] E => φ x) (hqi p hp)
  -- the section has no zeros, because the dimension is less than the rank
  have hS₀ (p) (hp : p ∈ O) : S p ≠ 0 := fun h₀ => by
    have h₁ : finrank ℝ (LinearMap.range (q p : E →ₗ[ℝ] E)) ≤
        finrank ℝ (LinearMap.range (Q p : E →ₗ[ℝ] E)) :=
      finrank_range_le_of_dist_lt_one ((hQq p hp).trans hδ₁) (hqi p hp)
    have h₂ : LinearMap.range (Q p : E →ₗ[ℝ] E) ≤
        LinearMap.range ((Q p).comp (fderiv ℝ S p) : W →ₗ[ℝ] E) := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨ξ, hξ⟩ := hb p hp one_ne_zero h₀ z
      exact ⟨ξ, hξ⟩
    have h₃ := Submodule.finrank_mono h₂
    have h₄ := LinearMap.finrank_range_le ((Q p).comp (fderiv ℝ S p) : W →ₗ[ℝ] E)
    have h₅ := hr p hp
    omega
  refine ⟨fun p => q p (S p), C' * ((C' + 1) * (1 + ‖b‖)), hq.clm_apply hSc, fun p hp =>
    ⟨hqq p hp _, fun h₀ => hS₀ p hp (eq_zero_of_dist_lt_one (q := Q p) ?_ (hQQ p hp _) h₀), ?_⟩⟩
  · rw [dist_comm]
    exact (hQq p hp).trans hδ₁
  · have h₁ : q p (S p) - s p = q p (Q p (s' p - s p + (1 : ℝ) • b)) + q p ((Q p - q p) (s p)) := by
      have h₂ : (Q p - q p) (s p) = Q p (s p) - s p := by
        change Q p (s p) - q p (s p) = _
        rw [hqs p hp]
      have h₃ : S p = Q p (s' p - s p + (1 : ℝ) • b) + Q p (s p) := by
        rw [← map_add]
        exact congrArg (Q p) (by abel)
      rw [h₂, h₃, map_add, map_sub, hqs p hp]
      abel
    have hQC : ‖Q p‖ ≤ C' + 1 := by
      have h₂ := norm_le_norm_add_norm_sub' (Q p) (q p)
      have h₃ := (hQq p hp).trans hδ₁
      rw [dist_eq_norm] at h₃
      linarith [hqC p hp]
    have h₂ : ‖s' p - s p + (1 : ℝ) • b‖ ≤ 1 + ‖b‖ := by
      rw [one_smul]
      exact (norm_add_le _ _).trans (add_le_add_left (dist_eq_norm (s' p) (s p) ▸
        (h' p hp).2.1.le) _)
    have h₃ : ‖(Q p - q p) (s p)‖ ≤ δ * ‖s p‖ :=
      (Q p - q p).le_of_opNorm_le (dist_eq_norm (Q p) (q p) ▸ (hQq p hp).le) _
    rw [h₁]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (q p).le_of_opNorm_le_of_le (hqC p hp) ((Q p).le_of_opNorm_le_of_le hQC h₂)
    · refine ((q p).le_of_opNorm_le_of_le (hqC p hp) h₃).trans_eq ?_
      rw [← mul_assoc, hδC]
      ring

section Contraction

variable {K E X : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : C(K, E →L[ℝ] E)}

/-- **Maps of small dimension to a Thom space are null-homotopic**: there are a homotopy `H₁` from
`c` to a map without zeros and a homotopy `H₂` from this map to the constant map `∞`, both with the
value `∞` at the points `x` with `c(x) = ∞`. -/
theorem exists_nullHomotopy (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ X < finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)))
    (c : C(X, ThomSpace P)) :
    ∃ H₁ H₂ : C(I × X, ThomSpace P), (∀ x, H₁ (0, x) = c x) ∧ (∀ x, H₂ (0, x) = H₁ (1, x)) ∧
      (∀ x, H₂ (1, x) = ThomSpace.infty) ∧ ∀ t x, c x = ThomSpace.infty →
        H₁ (t, x) = ThomSpace.infty ∧ H₂ (t, x) = ThomSpace.infty := by
  let O : Set X := finiteSet c
  have hO : IsOpen O := isOpen_finiteSet c
  have hq (p : O) : P (baseMap c p) = (c p).proj := apply_baseMap c p
  have hvec : ContinuousOn (fun x => (c x).vec) O :=
    ThomSpace.continuousOn_vec.comp c.continuous.continuousOn fun p hp => hp
  obtain ⟨v, B, hv, hv'⟩ := exists_nonvanishing_section hO (q := fun x => (c x).proj)
    (s := fun x => (c x).vec)
    (ThomSpace.continuousOn_proj.comp c.continuous.continuousOn fun p hp => hp) hvec
    (fun p hp => hq ⟨p, hp⟩ ▸ hP _) (fun p _ => (c p).proj_vec) (C := C)
    (fun p hp => hq ⟨p, hp⟩ ▸ hC _) fun p hp => hq ⟨p, hp⟩ ▸ hr _
  have hPv (p : O) : P (baseMap c p) (v p) = v p := by
    rw [hq]
    exact (hv' p p.2).1
  have hPc (p : O) : P (baseMap c p) (c p).vec = (c p).vec := by
    rw [hq]
    exact (c p).proj_vec
  have hv₀ : Continuous fun p : O => v p := continuousOn_iff_continuous_domRestrict.1 hv
  have hvec₀ : Continuous fun p : O => (c p).vec := continuousOn_iff_continuous_domRestrict.1 hvec
  -- a closed set on which the vectors are bounded
  let T (R : ℝ) : Set (I × X) := {z | c z.2 ≠ ThomSpace.infty ∧ ‖(c z.2).vec‖ ≤ R}
  have hT (R) : IsClosed (T R) := (isClosed_vec_le c R).preimage continuous_snd
  have hTO (R) : MapsTo (Prod.snd : I × X → X) (T R) O := fun _ hz => hz.1
  -- the first homotopy
  let D₁ : Set (I × X) := Prod.snd ⁻¹' O
  let w (z : I × X) : E := (c z.2).vec + (z.1 : ℝ) • (v z.2 - (c z.2).vec)
  have hw (z) (hz : z ∈ D₁) : ‖(c z.2).vec‖ ≤ 2 * (‖w z‖ + B) := by
    have h₁ := norm_sub_le (w z) ((z.1 : ℝ) • (v z.2 - (c z.2).vec))
    have h₂ : w z - (z.1 : ℝ) • (v z.2 - (c z.2).vec) = (c z.2).vec := add_sub_cancel_right _ _
    have h₃ : ‖(z.1 : ℝ) • (v z.2 - (c z.2).vec)‖ ≤ ‖v z.2 - (c z.2).vec‖ := by
      rw [norm_smul, Real.norm_of_nonneg z.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) z.1.2.2
    rw [h₂] at h₁
    linarith [(hv' z.2 hz).2.2]
  have hwc : ContinuousOn w D₁ :=
    (hvec.comp continuousOn_snd fun _ h => h).add ((by fun_prop : ContinuousOn
      (fun z : I × X => (z.1 : ℝ)) D₁).smul ((hv.comp continuousOn_snd fun _ h => h).sub
        (hvec.comp continuousOn_snd fun _ h => h)))
  let pr₁ : C(D₁, O) := ⟨fun z => ⟨z.1.2, z.2⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let u₁ : C(D₁, Tot P) := ⟨fun z => .of (baseMap c (pr₁ z)) (w z) (by
      change P (baseMap c (pr₁ z)) ((c (pr₁ z)).vec + (z.1.1 : ℝ) •
        (v (pr₁ z) - (c (pr₁ z)).vec)) = _
      rw [map_add, map_smul, map_sub, hPv, hPc]
      rfl), Tot.continuous_iff.2 ⟨(baseMap c).continuous.comp pr₁.continuous,
        continuousOn_iff_continuous_domRestrict.1 hwc⟩⟩
  obtain ⟨H₁, h₁, h₁'⟩ := ThomSpace.exists_extension (hO.preimage continuous_snd) u₁ fun R => by
    convert ((hwc.mono (hTO (2 * (R + B)))).norm.preimage_isClosed_of_isClosed
      (hT (2 * (R + B))) (isClosed_Iic (a := R))) using 1
    ext z
    constructor
    · rintro ⟨h, h'⟩
      have h₂ : ‖w z‖ ≤ R := h'
      exact ⟨⟨h, by linarith [hw z h]⟩, h₂⟩
    · rintro ⟨h, h'⟩
      exact ⟨h.1, h'⟩
  -- the second homotopy
  let D₂ : Set (I × X) := {z | z.2 ∈ O ∧ (z.1 : ℝ) < 1}
  have hD₂ : IsOpen D₂ :=
    (hO.preimage continuous_snd).inter (isOpen_lt
      (continuous_subtype_val.comp continuous_fst) continuous_const)
  let pr₂ : C(D₂, O) := ⟨fun z => ⟨z.1.2, z.2.1⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let u₂ : C(D₂, Tot P) := ⟨fun z => .of (baseMap c (pr₂ z)) ((1 - (z.1.1 : ℝ))⁻¹ • v (pr₂ z)) (by
      rw [map_smul, hPv]), Tot.continuous_iff.2 ⟨(baseMap c).continuous.comp pr₂.continuous,
        (Continuous.inv₀ (by fun_prop) fun z => (sub_pos.2 z.2.2).ne').smul
          (hv₀.comp pr₂.continuous)⟩⟩
  obtain ⟨H₂, h₂, h₂'⟩ := ThomSpace.exists_extension hD₂ u₂ fun R => by
    have h₃ : ContinuousOn (fun z : I × X => R * (1 - (z.1 : ℝ)) - ‖v z.2‖) (T (2 * (|R| + B))) :=
      (by fun_prop : ContinuousOn (fun z : I × X => R * (1 - (z.1 : ℝ))) _).sub
        (hv.comp continuousOn_snd (hTO _)).norm
    convert h₃.preimage_isClosed_of_isClosed (hT _) (isClosed_Ici (a := (0 : ℝ))) using 1
    ext z
    have key (hz : (z.1 : ℝ) < 1) : ‖(1 - (z.1 : ℝ))⁻¹ • v z.2‖ ≤ R ↔
        0 ≤ R * (1 - (z.1 : ℝ)) - ‖v z.2‖ := by
      have h₄ : 0 < 1 - (z.1 : ℝ) := sub_pos.2 hz
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h₄.le, inv_mul_le_iff₀ h₄, sub_nonneg, mul_comm]
    constructor
    · rintro ⟨h, h'⟩
      have h₅ := (key h.2).1 h'
      refine ⟨⟨h.1, ?_⟩, h₅⟩
      have h₆ := (hv' z.2 h.1).2.2
      have h₇ := norm_sub_norm_le (c z.2).vec (v z.2)
      rw [norm_sub_rev] at h₇
      have h₈ : R * (1 - (z.1 : ℝ)) ≤ |R| := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self R) (sub_nonneg.2 z.1.2.2)).trans ?_
        exact mul_le_of_le_one_right (abs_nonneg R) (by linarith [z.1.2.1])
      linarith
    · rintro ⟨h, h'⟩
      have h₅ : (z.1 : ℝ) < 1 := by
        refine lt_of_le_of_ne z.1.2.2 fun h₆ => (hv' z.2 h.1).2.1 ?_
        have h₇ : 0 ≤ R * (1 - (z.1 : ℝ)) - ‖v z.2‖ := h'
        rw [h₆, sub_self, mul_zero, zero_sub, neg_nonneg] at h₇
        exact norm_le_zero_iff.1 h₇
      exact ⟨⟨h.1, h₅⟩, (key h₅).2 h'⟩
  refine ⟨H₁, H₂, fun x => ?_, fun x => ?_, fun x => h₂' _ fun h => lt_irrefl _ h.2,
    fun t x hx => ⟨h₁' _ fun h => h hx, h₂' _ fun h => h.1 hx⟩⟩
  · by_cases hx : x ∈ O
    · rw [h₁ ⟨(0, x), hx⟩]
      refine Eq.trans ?_ (coe_finiteMap c ⟨x, hx⟩)
      refine congrArg _ (Tot.ext rfl ?_)
      refine Eq.trans ?_ (ThomSpace.vec_toTot _ hx).symm
      change (c x).vec + (0 : ℝ) • _ = _
      rw [zero_smul, add_zero]
    · rw [h₁' _ hx]
      exact (not_not.1 hx).symm
  · by_cases hx : x ∈ O
    · rw [h₁ ⟨(1, x), hx⟩, h₂ ⟨(0, x), hx, zero_lt_one⟩]
      refine congrArg _ (Tot.ext rfl ?_)
      change (1 - (0 : ℝ))⁻¹ • v x = (c x).vec + (1 : ℝ) • (v x - (c x).vec)
      rw [sub_zero, inv_one, one_smul, one_smul, add_sub_cancel]
    · rw [h₁' _ hx, h₂' _ fun h => hx h.1]

/-- **The Thom space is `(r - 1)`-connected**: `π_k(Th(P), ∞) = 0` for `k` less than the rank of the
projections. -/
theorem subsingleton_homotopyGroup_thomSpace (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ}
    (hC : ∀ x, ‖P x‖ ≤ C) {k : ℕ}
    (hr : ∀ x, k < finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E))) :
    Subsingleton (HomotopyGroup (Fin k) (ThomSpace P) ThomSpace.infty) := by
  have key (γ : GenLoop (Fin k) (ThomSpace P) ThomSpace.infty) :
      GenLoop.Homotopic γ GenLoop.const := by
    let c : C(Fin k → ℝ, ThomSpace P) := (γ : C(Fin k → I, ThomSpace P)).comp (clamp k)
    obtain ⟨H₁, H₂, h₀, h₁, h₂, h₃⟩ := exists_nullHomotopy hP hC
      (fun x => by rw [finrank_fin_fun]; exact hr x) c
    let j : C(Fin k → I, Fin k → ℝ) := ⟨fun t i => (t i : ℝ), by fun_prop⟩
    have hj (t) : clamp k (j t) = t := funext fun i => projIcc_val zero_le_one (t i)
    have hc (t) : c (j t) = γ t := congrArg γ (hj t)
    have hb (t) (ht : t ∈ Cube.boundary (Fin k)) : c (j t) = ThomSpace.infty :=
      (hc t).trans (GenLoop.boundary γ t ht)
    let γ' : GenLoop (Fin k) (ThomSpace P) ThomSpace.infty :=
      ⟨⟨fun t => H₁ (1, j t), by fun_prop⟩, fun t ht => (h₃ 1 _ (hb t ht)).1⟩
    refine GenLoop.Homotopic.trans (g := γ') ⟨?_⟩ ⟨?_⟩
    · exact
        { toFun := fun z => H₁ (z.1, j z.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun t => (h₀ _).trans (hc t)
          map_one_left := fun t => rfl
          prop' := fun s t ht => ((h₃ s _ (hb t ht)).1).trans (GenLoop.boundary γ t ht).symm }
    · exact
        { toFun := fun z => H₂ (z.1, j z.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun t => h₁ _
          map_one_left := fun t => h₂ _
          prop' := fun s t ht => ((h₃ s _ (hb t ht)).2).trans (h₃ 1 _ (hb t ht)).1.symm }
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ a
  induction b using Quotient.inductionOn with | _ b
  exact Quotient.sound ((key a).trans (key b).symm)

end Contraction

end TopComb.BaseBordism
