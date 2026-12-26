module

public import TopComb.IndexClasses.Morphisms
public import TopComb.BaseBordism.TransverseSections

@[expose] public section

/-!
# Thickenings

Let `ξ` be a normalized bundle over `K`, given by a family `P` of projections of `E`. The
*thickening* of `ξ` (`TopComb.IndexClasses.OrBundle.thick`) is the bundle over `K × B`, for the ball
`B` of radius `1/2` around the identity in the operators of `E`, that is given by the projections
`u P(x) u⁻¹`.

* `TopComb.IndexClasses.exists_isCubeCycle`: each element of `π_L(Th(ξ̃), ∞)` is the class
  of a cube cycle: the projections in the thickening can be replaced by a smooth family.
* `TopComb.IndexClasses.exists_smooth_section`: the approximation of a section of a continuous
  family of projections by a transverse section of a smooth family.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped unitInterval ContDiff

namespace TopComb.IndexClasses

/-! ### The ball of operators -/

section Ball

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operators at distance less than `1/2` from the identity. -/
abbrev OpBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type :=
  Metric.ball (1 : E →L[ℝ] E) (1 / 2)

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem OpBall.norm_sub_lt (u : OpBall E) : ‖1 - (u : E →L[ℝ] E)‖ < 1 / 2 := by
  have := u.2
  rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at this

/-- The operators of the ball as units. -/
def OpBall.unit (u : OpBall E) : (E →L[ℝ] E)ˣ :=
  Units.oneSub (1 - (u : E →L[ℝ] E)) (u.norm_sub_lt.trans (by norm_num))

theorem OpBall.coe_unit (u : OpBall E) : (u.unit : E →L[ℝ] E) = u := by
  rw [OpBall.unit, Units.val_oneSub, sub_sub_cancel]

/-- The inverses of the operators of the ball. -/
def OpBall.inv : C(OpBall E, E →L[ℝ] E) :=
  ⟨fun u ↦ Ring.inverse (u : E →L[ℝ] E), continuous_iff_continuousAt.2 fun u ↦ by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ continuous_subtype_val.continuousAt
    rw [← u.coe_unit]
    exact NormedRing.inverse_continuousAt u.unit⟩

theorem OpBall.apply_inv (u : OpBall E) (v : E) : (u : E →L[ℝ] E) (OpBall.inv u v) = v := by
  have h : (u : E →L[ℝ] E) * Ring.inverse (u : E →L[ℝ] E) = 1 := by
    rw [← u.coe_unit, Ring.inverse_unit, Units.mul_inv]
  exact congrArg (fun φ : E →L[ℝ] E ↦ φ v) h

theorem OpBall.inv_apply (u : OpBall E) (v : E) : OpBall.inv u ((u : E →L[ℝ] E) v) = v := by
  have h : Ring.inverse (u : E →L[ℝ] E) * (u : E →L[ℝ] E) = 1 := by
    rw [← u.coe_unit, Ring.inverse_unit, Units.inv_mul]
  exact congrArg (fun φ : E →L[ℝ] E ↦ φ v) h

omit [CompleteSpace E] in
theorem OpBall.norm_le (u : OpBall E) (v : E) : ‖(u : E →L[ℝ] E) v‖ ≤ 2 * ‖v‖ := by
  have h : ‖(u : E →L[ℝ] E) v - v‖ ≤ 1 / 2 * ‖v‖ :=
    ((u : E →L[ℝ] E) - 1).le_of_opNorm_le (dist_eq_norm (u : E →L[ℝ] E) 1 ▸ u.2.le) v
  have := norm_le_norm_add_norm_sub' ((u : E →L[ℝ] E) v) v
  linarith [norm_nonneg v]

omit [CompleteSpace E] in
theorem OpBall.le_norm (u : OpBall E) (v : E) : ‖v‖ ≤ 2 * ‖(u : E →L[ℝ] E) v‖ := by
  have h : ‖(u : E →L[ℝ] E) v - v‖ ≤ 1 / 2 * ‖v‖ :=
    ((u : E →L[ℝ] E) - 1).le_of_opNorm_le (dist_eq_norm (u : E →L[ℝ] E) 1 ▸ u.2.le) v
  have := norm_le_norm_add_norm_sub ((u : E →L[ℝ] E) v) v
  linarith [norm_nonneg v]

theorem OpBall.norm_inv_le (u : OpBall E) (v : E) : ‖OpBall.inv u v‖ ≤ 2 * ‖v‖ := by
  have := u.le_norm (OpBall.inv u v)
  rwa [u.apply_inv] at this

/-- The identity. -/
def OpBall.one : OpBall E := ⟨1, Metric.mem_ball_self (by norm_num)⟩

theorem OpBall.inv_one (v : E) : OpBall.inv (OpBall.one : OpBall E) v = v :=
  OpBall.inv_apply OpBall.one v

/-- The segments in the ball. -/
def OpBall.path : C(I × OpBall E × OpBall E, OpBall E) :=
  ⟨fun z ↦ ⟨(1 - (z.1 : ℝ)) • (z.2.1 : E →L[ℝ] E) + (z.1 : ℝ) • (z.2.2 : E →L[ℝ] E),
    convex_ball _ _ z.2.1.2 z.2.2.2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)⟩, by
    fun_prop⟩

omit [CompleteSpace E] in
theorem OpBall.path_zero (u v : OpBall E) : OpBall.path (0, u, v) = u := Subtype.ext (by
  change (1 - (0 : ℝ)) • (u : E →L[ℝ] E) + (0 : ℝ) • (v : E →L[ℝ] E) = u
  rw [sub_zero, one_smul, zero_smul, add_zero])

omit [CompleteSpace E] in
theorem OpBall.path_one (u v : OpBall E) : OpBall.path (1, u, v) = v := Subtype.ext (by
  change (1 - (1 : ℝ)) • (u : E →L[ℝ] E) + (1 : ℝ) • (v : E →L[ℝ] E) = v
  rw [sub_self, one_smul, zero_smul, zero_add])

end Ball

/-! ### The thickening -/

section Thick

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- The projections `u P(x) u⁻¹`. -/
def thickProj (P : C(K, E →L[ℝ] E)) : C(K × OpBall E, E →L[ℝ] E) :=
  ⟨fun z ↦ ((z.2 : E →L[ℝ] E).comp (P z.1)).comp (OpBall.inv z.2), by fun_prop⟩

theorem thickProj_apply (P : C(K, E →L[ℝ] E)) (z : K × OpBall E) (v : E) :
    thickProj P z v = (z.2 : E →L[ℝ] E) (P z.1 (OpBall.inv z.2 v)) := rfl

theorem isIdempotentElem_thickProj {P : C(K, E →L[ℝ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (z : K × OpBall E) : IsIdempotentElem (thickProj P z) := ContinuousLinearMap.ext fun v ↦ by
  change (z.2 : E →L[ℝ] E) (P z.1 (OpBall.inv z.2 ((z.2 : E →L[ℝ] E) (P z.1 _)))) = _
  rw [OpBall.inv_apply]
  exact congrArg (z.2 : E →L[ℝ] E) (congrArg (fun φ : E →L[ℝ] E ↦ φ _) (hP z.1))

/-- The ranges of the projections `u P(x) u⁻¹` and `P(x)` are isomorphic. -/
def thickIso (P : C(K, E →L[ℝ] E)) : FibreIso (thickProj P) P ContinuousMap.fst where
  T := OpBall.inv.comp .snd
  T' := ⟨fun z ↦ (z.2 : E →L[ℝ] E), by fun_prop⟩
  proj_apply z v := by
    change P z.1 v = OpBall.inv z.2 ((z.2 : E →L[ℝ] E) (P z.1 (OpBall.inv z.2
      ((z.2 : E →L[ℝ] E) v))))
    rw [OpBall.inv_apply, OpBall.inv_apply]
  inv_apply z v _ := OpBall.apply_inv z.2 v
  bounded := ⟨2, fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (by norm_num) z.2.norm_le⟩

theorem exists_bound_thickProj {P : C(K, E →L[ℝ] E)} (hP : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C) :
    ∃ C : ℝ, ∀ z, ‖thickProj P z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨2 * (|C| * 2), fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  refine (z.2.norm_le _).trans ?_
  have h₁ : ‖P z.1 (OpBall.inv z.2 v)‖ ≤ |C| * (2 * ‖v‖) :=
    (P z.1).le_of_opNorm_le_of_le ((hC z.1).trans (le_abs_self C)) (z.2.norm_inv_le v)
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_eq (by ring)

/-- **The thickening** of a normalized bundle. -/
def OrBundle.thick (ξ : OrBundle K) : OrBundle (K × OpBall ξ.E) :=
  ξ.back (thickIso ξ.P) (isIdempotentElem_thickProj ξ.idem) (exists_bound_thickProj ξ.exists_bound)

/-- The inclusion of the base in the base of the thickening. -/
def thickIncl (K E : Type) [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(K, K × OpBall E) := (ContinuousMap.id K).prodMk (.const _ OpBall.one)

end Thick

/-! ### Approximation -/

/-- **Smooth transverse sections near a continuous section**: let `q` be a continuous bounded family
of projections of `E` over an open set `O` and `s` a section of `q`. For `δ > 0` there are a smooth
family `Q` of projections at distance less than `δ` from `q` and a smooth section `S` of `Q` that is
transverse to zero, such that `S - Q s` is bounded. -/
theorem exists_smooth_section {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O : Set W} (hO : IsOpen O) {q : W → E →L[ℝ] E} {s : W → E} (hq : ContinuousOn q O)
    (hs : ContinuousOn s O) (hqi : ∀ p ∈ O, IsIdempotentElem (q p)) {C : ℝ}
    (hC : ∀ p ∈ O, ‖q p‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : W → E →L[ℝ] E) (S : W → E) (R : ℝ),
      (∀ p ∈ O, IsIdempotentElem (Q p) ∧ ContDiffAt ℝ ∞ Q p ∧ ContDiffAt ℝ ∞ S p) ∧
      (∀ p ∈ O, Q p (S p) = S p) ∧ (∀ p ∈ O, dist (Q p) (q p) < δ) ∧
      (∀ p ∈ O, S p = 0 → ∀ z, ∃ ξ, Q p (fderiv ℝ S p ξ) = Q p z) ∧
      ∀ p ∈ O, ‖S p - Q p (s p)‖ ≤ R := by
  have hproper : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  let K : Set (E →L[ℝ] E) := {a | a * a = a} ∩ Metric.closedBall 0 C
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
  have hqK (p) (hp : p ∈ O) : q p ∈ K := ⟨hqi p hp, mem_closedBall_zero_iff.2 (hC p hp)⟩
  obtain ⟨ρ, ε, hε, -, hρK⟩ := exists_uniform_retraction hK (fun a ha ↦ ha.1) hδ
  obtain ⟨A, hA⟩ := exists_smooth_approx hO (τ := fun _ ↦ 1) continuous_const hq
    (fun p _ h ↦ absurd h (by norm_num)) hε
  obtain ⟨s', h'⟩ := exists_smooth_approx hO (τ := fun _ ↦ 1) continuous_const hs
    (fun p _ h ↦ absurd h (by norm_num)) one_pos
  let Q : W → E →L[ℝ] E := fun p ↦ ρ (A p)
  have hQi (p) (hp : p ∈ O) : IsIdempotentElem (Q p) := (hρK _ (hqK p hp) _ (hA p hp).2.1).1
  have hQs (p) (hp : p ∈ O) : ContDiffAt ℝ ∞ Q p :=
    (hρK _ (hqK p hp) _ (hA p hp).2.1).2.1.comp p (hA p hp).1
  have hQq (p) (hp : p ∈ O) : dist (Q p) (q p) < δ := (hρK _ (hqK p hp) _ (hA p hp).2.1).2.2
  obtain ⟨v, hv⟩ := exists_regular_vector hQs hQi (fun p hp ↦ (h' p hp).1)
    (χ := fun _ ↦ 1) (fun p _ ↦ contDiffAt_const)
  have hQQ (p) (hp : p ∈ O) (x : E) : Q p (Q p x) = Q p x :=
    congrArg (fun φ : E →L[ℝ] E ↦ φ x) (hQi p hp)
  refine ⟨Q, fun p ↦ Q p (s' p + (1 : ℝ) • v), (C + δ) * (1 + ‖v‖),
    fun p hp ↦ ⟨hQi p hp, hQs p hp, (hQs p hp).clm_apply ((h' p hp).1.add contDiffAt_const)⟩,
    fun p hp ↦ hQQ p hp _, hQq, fun p hp h₀ z ↦ hv p hp one_ne_zero h₀ z, fun p hp ↦ ?_⟩
  rw [← map_sub]
  refine (Q p).le_of_opNorm_le_of_le ?_ ?_
  · have h₃ := norm_le_norm_add_norm_sub' (Q p) (q p)
    have h₄ := hQq p hp
    rw [dist_eq_norm] at h₄
    linarith [hC p hp]
  · rw [one_smul, add_sub_right_comm]
    exact (norm_add_le _ _).trans (by
      have := (h' p hp).2.1.le
      rw [dist_eq_norm] at this
      linarith)

/-- The sets of the points with bounded values of a map defined on an open set are closed if they
are contained in closed subsets of the open set. -/
theorem isClosed_norm_le_of_subset {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E]
    {D : Set Y} (hD : IsOpen D) {f : D → E} (hf : Continuous f) {R : ℝ} {Z : Set Y}
    (hZ : IsClosed Z) (hZD : Z ⊆ D) (h : ∀ y : D, ‖f y‖ ≤ R → (y : Y) ∈ Z) :
    IsClosed {y | ∃ h : y ∈ D, ‖f ⟨y, h⟩‖ ≤ R} := by
  have h₁ : IsOpen (Subtype.val '' {y : D | R < ‖f y‖}) :=
    hD.isOpenMap_subtype_val _ (isOpen_lt continuous_const hf.norm)
  convert hZ.sdiff h₁ using 1
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    refine ⟨h ⟨y, hy⟩ hy', ?_⟩
    rintro ⟨y', h₂, rfl⟩
    exact absurd hy' (not_le.2 h₂)
  · rintro ⟨hy, hy'⟩
    exact ⟨hZD hy, not_lt.1 fun h₂ ↦ hy' ⟨⟨y, hZD hy⟩, h₂, rfl⟩⟩

/-- An operator near the identity that conjugates the projection `q` to a projection `Q` near `q`.
-/
theorem exists_conjugation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q Q : E →L[ℝ] E}
    (hq : IsIdempotentElem q) (hQ : IsIdempotentElem Q) {C : ℝ} (hC : ‖q‖ ≤ C)
    (h : dist Q q < 1 / (4 * (2 * C + 1))) :
    (Q * q + (1 - Q) * (1 - q) ∈ Metric.ball (1 : E →L[ℝ] E) (1 / 2)) ∧
      (Q * q + (1 - Q) * (1 - q)) * q = Q * q ∧
      Q * (Q * q + (1 - Q) * (1 - q)) = Q * q := by
  have hq' : q * q = q := hq
  have hQ' : Q * Q = Q := hQ
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : Q * q + (1 - Q) * (1 - q) - 1 = (Q - q) * (q + q - 1) := by
      have h₂ : (Q - q) * (q + q - 1) = Q * q + Q * q - Q - (q * q + q * q - q) := by
        noncomm_ring
      rw [h₂, hq']
      noncomm_ring
    rw [Metric.mem_ball, dist_eq_norm, h₁]
    have h₂ : ‖q + q - 1‖ ≤ 2 * C + 1 := by
      have h₃ := norm_sub_le (q + q) 1
      have h₄ := norm_add_le q q
      have h₅ : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith
    have h₆ : ‖Q - q‖ ≤ 1 / (4 * (2 * C + 1)) := dist_eq_norm Q q ▸ h.le
    calc ‖(Q - q) * (q + q - 1)‖ ≤ 1 / (4 * (2 * C + 1)) * (2 * C + 1) :=
          (norm_mul_le _ _).trans (mul_le_mul h₆ h₂ (norm_nonneg _) (by positivity))
      _ = 1 / 4 := by field_simp
      _ < 1 / 2 := by norm_num
  · rw [add_mul, mul_assoc, hq', mul_assoc, sub_mul 1 q q, one_mul, hq', sub_self, mul_zero,
      add_zero]
  · have h₁ : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ', sub_self]
    rw [mul_add, ← mul_assoc, hQ', ← mul_assoc, h₁, zero_mul, add_zero]

section Representatives

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {P : C(K, E →L[ℝ] E)} {L : ℕ}

theorem thickProj_apply_apply (z : K × OpBall E) {v : E} (hv : P z.1 v = v) :
    thickProj P z ((z.2 : E →L[ℝ] E) v) = (z.2 : E →L[ℝ] E) v := by
  rw [thickProj_apply, OpBall.inv_apply, hv]

/-- **A homotopy in the thickening**: a map `c₀` to the Thom space of the thickening, that has the
vector `u s₀` over `(k, u)`, is homotopic to the map with the vector `u₁ S₁` over `(k, u₁)` if
`S₁ - s₀` is bounded. -/
theorem exists_thick_homotopy (c₀ : C(Fin L → ℝ, ThomSpace (thickProj P)))
    (u₁ : C(finiteSet c₀, OpBall E)) (S₁ : C(finiteSet c₀, E))
    (hS₁ : ∀ x, P (baseMap c₀ x).1 (S₁ x) = S₁ x) {R : ℝ}
    (hR : ∀ x, ‖S₁ x - OpBall.inv (baseMap c₀ x).2 (finiteMap c₀ x).vec‖ ≤ R) :
    ∃ H : C(I × (Fin L → ℝ), ThomSpace (thickProj P)), (∀ x, H (0, x) = c₀ x) ∧
      (∀ x : finiteSet c₀, ∃ h, H (1, x) =
        .coe (.of ((baseMap c₀ x).1, u₁ x) ((u₁ x : E →L[ℝ] E) (S₁ x)) h)) ∧
      ∀ t, ∀ x ∉ finiteSet c₀, H (t, x) = .infty := by
  let k : C(finiteSet c₀, K) := ContinuousMap.fst.comp (baseMap c₀)
  let u : C(finiteSet c₀, OpBall E) := ContinuousMap.snd.comp (baseMap c₀)
  let s₀ : C(finiteSet c₀, E) := ⟨fun x ↦ OpBall.inv (u x) (finiteMap c₀ x).vec,
    (OpBall.inv.continuous.comp u.continuous).clm_apply
      (Tot.continuous_vec.comp (finiteMap c₀).continuous)⟩
  have hs₀ (x) : (u x : E →L[ℝ] E) (s₀ x) = (finiteMap c₀ x).vec := OpBall.apply_inv _ _
  have hPs₀ (x) : P (k x) (s₀ x) = s₀ x := by
    have h := (finiteMap c₀ x).apply_vec
    have h₁ : (u x : E →L[ℝ] E) (P (k x) (s₀ x)) = (finiteMap c₀ x).vec := h
    change _ = OpBall.inv (u x) _
    rw [← h₁, OpBall.inv_apply]
  let D : Set (I × (Fin L → ℝ)) := {z | z.2 ∈ finiteSet c₀}
  have hD : IsOpen D := (isOpen_finiteSet c₀).preimage continuous_snd
  let e : C(D, finiteSet c₀) := ⟨fun z ↦ ⟨z.1.2, z.2⟩, by fun_prop⟩
  let g : C(D, OpBall E) := OpBall.path.comp
    ((ContinuousMap.fst.comp (inclMap D)).prodMk ((u.comp e).prodMk (u₁.comp e)))
  let w : C(D, E) := ⟨fun z ↦ (1 - (z.1.1 : ℝ)) • s₀ (e z) + (z.1.1 : ℝ) • S₁ (e z), by fun_prop⟩
  have hw (z) : P (k (e z)) (w z) = w z := by
    change P (k (e z)) (_ + _) = _
    rw [map_add, map_smul, map_smul, hPs₀, show P (k (e z)) (S₁ (e z)) = _ from hS₁ (e z)]
    rfl
  let U : C(D, Tot (thickProj P)) :=
    ⟨fun z ↦ .of (k (e z), g z) ((g z : E →L[ℝ] E) (w z))
      (thickProj_apply_apply (k (e z), g z) (hw z)),
      Tot.continuous_iff.2 ⟨(k.comp e).continuous.prodMk g.continuous,
        (continuous_subtype_val.comp g.continuous).clm_apply w.continuous⟩⟩
  obtain ⟨H, hH, hH'⟩ := ThomSpace.exists_extension hD U fun R' ↦ by
    refine isClosed_norm_le_of_subset hD (f := fun z ↦ (U z).vec)
      (Tot.continuous_vec.comp U.continuous)
      ((isClosed_vec_le c₀ (2 * (2 * R' + R))).preimage continuous_snd) (fun z hz ↦ hz.1)
      fun z hz ↦ ⟨z.2, ?_⟩
    have h₁ : ‖w z‖ ≤ 2 * R' := ((g z).le_norm (w z)).trans (by
      have : ‖(g z : E →L[ℝ] E) (w z)‖ ≤ R' := hz
      linarith)
    have h₂ : s₀ (e z) = w z - (z.1.1 : ℝ) • (S₁ (e z) - s₀ (e z)) := by
      change _ = (1 - (z.1.1 : ℝ)) • s₀ (e z) + (z.1.1 : ℝ) • S₁ (e z) - _
      module
    have h₃ : ‖(z.1.1 : ℝ) • (S₁ (e z) - s₀ (e z))‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg z.1.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) z.1.1.2.2).trans (hR (e z))
    have h₄ : ‖s₀ (e z)‖ ≤ 2 * R' + R := by
      rw [h₂]
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₃)
    have h₅ : (c₀ z.1.2).vec = (finiteMap c₀ (e z)).vec := (ThomSpace.vec_toTot _ (e z).2).symm
    change ‖(c₀ z.1.2).vec‖ ≤ _
    rw [h₅, ← hs₀]
    exact ((u (e z)).norm_le _).trans (by linarith)
  refine ⟨H, fun x ↦ ?_, fun x ↦ ?_, fun t x hx ↦ hH' (t, x) hx⟩
  · by_cases hx : x ∈ finiteSet c₀
    · refine (hH ⟨(0, x), hx⟩).trans ((congrArg ThomSpace.coe ?_).trans (coe_finiteMap c₀ ⟨x, hx⟩))
      have h₁ : g ⟨(0, x), hx⟩ = u ⟨x, hx⟩ := OpBall.path_zero _ _
      have h₂ : w ⟨(0, x), hx⟩ = s₀ ⟨x, hx⟩ := by
        change (1 - (0 : ℝ)) • s₀ ⟨x, hx⟩ + (0 : ℝ) • S₁ ⟨x, hx⟩ = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
      refine Tot.ext (Prod.ext rfl h₁) ?_
      change (g ⟨(0, x), hx⟩ : E →L[ℝ] E) (w ⟨(0, x), hx⟩) = _
      rw [h₁, h₂, hs₀]
    · exact (hH' (0, x) hx).trans (not_not.1 hx).symm
  · have h₁ : g ⟨(1, x), x.2⟩ = u₁ x := OpBall.path_one _ _
    have h₂ : w ⟨(1, x), x.2⟩ = S₁ x := by
      change (1 - (1 : ℝ)) • s₀ x + (1 : ℝ) • S₁ x = _
      rw [sub_self, one_smul, zero_smul, zero_add]
    refine ⟨thickProj_apply_apply (k x, u₁ x) (hS₁ x), (hH ⟨(1, x), x.2⟩).trans
      (congrArg ThomSpace.coe (Tot.ext (Prod.ext rfl h₁) ?_))⟩
    change (g ⟨(1, x), x.2⟩ : E →L[ℝ] E) (w ⟨(1, x), x.2⟩) = _
    rw [h₁, h₂]
    rfl

/-- **Cube cycles represent all homotopy classes**: each element of `π_L(Th(ξ̃), ∞)`, for the
thickening `ξ̃` of a bundle, is the class of a cube cycle. -/
theorem exists_isCubeCycle [FiniteDimensional ℝ E] (hP : ∀ x, IsIdempotentElem (P x))
    (hb : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C)
    (a : HomotopyGroup (Fin L) (ThomSpace (thickProj P)) ThomSpace.infty) :
    ∃ (c : C(Fin L → ℝ, ThomSpace (thickProj P))) (hc : IsCubeCycle c), hc.cls = a := by
  induction a using Quotient.inductionOn with | _ p
  obtain ⟨C, hC⟩ := hb
  let c₀ : C(Fin L → ℝ, ThomSpace (thickProj P)) := loopMap p
  let O : Set (Fin L → ℝ) := finiteSet c₀
  have hO : IsOpen O := isOpen_finiteSet c₀
  have hOc : O ⊆ openCube L := fun x hx ↦ by
    by_contra h
    exact hx (loopMap_eq_infty p x h)
  let k : C(O, K) := ContinuousMap.fst.comp (baseMap c₀)
  let u : C(O, OpBall E) := ContinuousMap.snd.comp (baseMap c₀)
  let s₀ : C(O, E) := ⟨fun x ↦ OpBall.inv (u x) (finiteMap c₀ x).vec,
    (OpBall.inv.continuous.comp u.continuous).clm_apply
      (Tot.continuous_vec.comp (finiteMap c₀).continuous)⟩
  have hPs₀ (x) : P (k x) (s₀ x) = s₀ x := by
    have h₁ : (u x : E →L[ℝ] E) (P (k x) (s₀ x)) = (finiteMap c₀ x).vec :=
      (finiteMap c₀ x).apply_vec
    change _ = OpBall.inv (u x) _
    rw [← h₁, OpBall.inv_apply]
  -- the functions on the vector space
  classical
  let q (x : Fin L → ℝ) : E →L[ℝ] E := if h : x ∈ O then P (k ⟨x, h⟩) else 0
  let s (x : Fin L → ℝ) : E := if h : x ∈ O then s₀ ⟨x, h⟩ else 0
  have hq (x : O) : q x = P (k x) := dite_eq_left x.2
  have hs (x : O) : s x = s₀ x := dite_eq_left x.2
  obtain ⟨Q, S, R, h₁, h₂, h₃, h₄, h₅⟩ := exists_smooth_section (C := |C|) hO (q := q) (s := s)
    (continuousOn_iff_continuous_domRestrict.2
      ((P.continuous.comp k.continuous).congr fun x ↦ (hq x).symm))
    (continuousOn_iff_continuous_domRestrict.2 (s₀.continuous.congr fun x ↦ (hs x).symm))
    (fun x hx ↦ (hq ⟨x, hx⟩).symm ▸ hP _)
    (fun x hx ↦ (hq ⟨x, hx⟩).symm ▸ (hC _).trans (le_abs_self C))
    (show 0 < 1 / (4 * (2 * |C| + 1)) by positivity)
  have hQc : Continuous fun x : O ↦ Q x := continuous_iff_continuousAt.2 fun x ↦
    (h₁ x x.2).2.1.continuousAt.comp continuousAt_subtype_val
  have hSc : Continuous fun x : O ↦ S x := continuous_iff_continuousAt.2 fun x ↦
    (h₁ x x.2).2.2.continuousAt.comp continuousAt_subtype_val
  have hconj (x : O) := exists_conjugation (hP (k x)) (h₁ x x.2).1
    ((hC (k x)).trans (le_abs_self C)) ((hq x) ▸ h₃ x x.2)
  let u₁ : C(O, OpBall E) := ⟨fun x ↦ ⟨_, (hconj x).1⟩, Continuous.subtype_mk (by
    have h : Continuous fun x : O ↦ P (k x) := P.continuous.comp k.continuous
    exact (hQc.mul h).add ((continuous_const.sub hQc).mul (continuous_const.sub h))) _⟩
  have hu₁ (x : O) (v : E) : (u₁ x : E →L[ℝ] E) (P (k x) v) = Q x (P (k x) v) :=
    congrArg (fun φ : E →L[ℝ] E ↦ φ v) (hconj x).2.1
  have hu₂ (x : O) (v : E) : (u₁ x : E →L[ℝ] E) (P (k x) v) = Q x ((u₁ x : E →L[ℝ] E) v) :=
    congrArg (fun φ : E →L[ℝ] E ↦ φ v) ((hconj x).2.1.trans (hconj x).2.2.symm)
  let S₁ : C(O, E) := ⟨fun x ↦ OpBall.inv (u₁ x) (S x),
    (OpBall.inv.continuous.comp u₁.continuous).clm_apply hSc⟩
  have hS₁ (x) : (u₁ x : E →L[ℝ] E) (S₁ x) = S x := OpBall.apply_inv _ _
  have hPS₁ (x) : P (k x) (S₁ x) = S₁ x := by
    rw [← OpBall.inv_apply (u₁ x) (P (k x) (S₁ x)), hu₂, hS₁, h₂ x x.2]
    rfl
  obtain ⟨H, hH₀, hH₁, hH₂⟩ := exists_thick_homotopy (R := 2 * R) c₀ u₁ S₁ hPS₁ fun x ↦ by
    have h₆ : S₁ x - s₀ x = OpBall.inv (u₁ x) (S x - Q x (s x)) := by
      rw [map_sub, hs, ← hPs₀, ← hu₁, OpBall.inv_apply]
      rfl
    change ‖S₁ x - s₀ x‖ ≤ _
    rw [h₆]
    exact ((u₁ x).norm_inv_le _).trans (mul_le_mul_of_nonneg_left (h₅ x x.2) (by norm_num))
  let c : C(Fin L → ℝ, ThomSpace (thickProj P)) := H.comp ((ContinuousMap.const _ 1).prodMk (.id _))
  have hc (x : O) : (c x).proj = Q x ∧ (c x).vec = S x ∧ c x ≠ .infty := by
    obtain ⟨h, h'⟩ := hH₁ x
    change (H (1, x)).proj = _ ∧ (H (1, x)).vec = _ ∧ H (1, x) ≠ _
    rw [h']
    refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, hS₁ x, ThomSpace.coe_ne_infty _⟩
    change (u₁ x : E →L[ℝ] E) (P (k x) (OpBall.inv (u₁ x) v)) = _
    rw [hu₂, OpBall.apply_inv]
  have hcO : finiteSet c = O := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (hc ⟨x, hx⟩).2.2⟩
    by_contra h
    exact hx (hH₂ 1 x h)
  have hev (x) (hx : x ∈ O) : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  have hev' (x) (hx : x ∈ O) : (fun y ↦ (c y).vec) =ᶠ[𝓝 x] S :=
    (hev x hx).mono fun y hy ↦ (hc ⟨y, hy⟩).2.1
  have hct : IsCubeCycle c := by
    refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z ↦ ?_⟩, fun x hx ↦ hH₂ 1 x fun h ↦ hx (hOc h)⟩
    · rw [hcO] at hx
      exact (h₁ x hx).2.1.congr_of_eventuallyEq ((hev x hx).mono fun y hy ↦ (hc ⟨y, hy⟩).1)
    · rw [hcO] at hx
      exact (h₁ x hx).2.2.congr_of_eventuallyEq (hev' x hx)
    · have hxO : x ∈ O := hcO ▸ hx.1
      rw [(hev' x hxO).fderiv_eq, (hc ⟨x, hxO⟩).1]
      exact h₄ x hxO ((hc ⟨x, hxO⟩).2.1.symm.trans hx.2) z
  refine ⟨c, hct, ?_⟩
  let j : C(Fin L → I, Fin L → ℝ) := ⟨fun t i ↦ (t i : ℝ), by fun_prop⟩
  have hj (t) (ht : t ∈ Cube.boundary (Fin L)) : j t ∉ openCube L := by
    obtain ⟨i, hi⟩ := ht
    intro h
    rcases hi with hi | hi
    · exact (h i).1.ne' (congrArg Subtype.val hi)
    · exact (h i).2.ne (congrArg Subtype.val hi)
  have h₀ (t) : c₀ (j t) = p t :=
    congrArg p (funext fun i ↦ projIcc_val zero_le_one (t i))
  symm
  refine Quotient.sound ⟨?_⟩
  exact
    { toFun := fun z ↦ H (z.1, j z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ (hH₀ _).trans (h₀ t)
      map_one_left := fun t ↦ rfl
      prop' := fun r t ht ↦ (hH₂ r _ fun h ↦ hj t ht (hOc h)).trans (GenLoop.boundary p t ht).symm }

end Representatives

end TopComb.IndexClasses
