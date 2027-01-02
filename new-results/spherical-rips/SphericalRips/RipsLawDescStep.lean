import SphericalRips.RipsLawDescField
import SphericalRips.RipsLawBand

/-!
# Descent in the balanced law spaces, II: the discrete descent on a clopen condition

Let `K ⊆ DiamLe n N b` be a set of labeled
`N`-tuples of diameter at most `b` which is open and closed in `DiamLe n N b` and invariant under
relabeling (in the application: full positive span and property `C`), and suppose that no
configuration of `K` is stationary with diameter in `[a, b]`. We deform `K` into
`K ∩ DiamLe n N a` by finitely many discrete steps `x ↦ normalize (x + s·h·ψ(x)·V(x))` of the
ascent field on `K` (`exists_ascentField_on`), exactly as in `RipsMWStep` and `RipsMWDescent`,
where only tuples of `K` are ever moved. Each step keeps `K` in `K`: the step path
`t ↦ step (t s) x` stays in `DiamLe n N b` and `K` is clopen there.

* `AscentFieldOn`: the data of the field;
* `exists_descentOn`: the deformation `H : I × K → K` with `H 0 = id`, `H 1 ∈ DiamLe n N a`,
  all pair bounds preserved (the diameter never increases) and `S_N`-equivariant
  (`IsDescentOn`).
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-- The data produced by `exists_ascentField_on`: an `S_N`-equivariant tangent field `V`,
bounded by `M` and `L`-Lipschitz on unit tuples, pushing apart the `η`-near-tight pairs at rate
`σ` on the tuples of `K` with diameter in `[a, b]`. -/
structure AscentFieldOn (n N : ℕ) (a b : ℝ) (K : Set (Fin N → Eu (n + 1))) where
  /-- The field. -/
  V : (Fin N → Eu (n + 1)) → Fin N → Eu (n + 1)
  /-- The ascent rate. -/
  σ : ℝ
  /-- The near-tightness margin. -/
  η : ℝ
  /-- The bound. -/
  M : ℝ
  /-- The Lipschitz constant. -/
  L : NNReal
  σ_pos : 0 < σ
  η_pos : 0 < η
  M_pos : 0 < M
  tangent : ∀ x, IsUnit x → ∀ i, ⟪V x i, x i⟫ = 0
  bound : ∀ x, IsUnit x → ∀ i, ‖V x i‖ ≤ M
  lipschitz : LipschitzOnWith L V {x | IsUnit x}
  equivariant : ∀ (τ : Equiv.Perm (Fin N)) x, V (fun i => x (τ i)) = fun i => V x (τ i)
  ascent : ∀ x, x ∈ DiamBand n N a b → x ∈ K → ∀ i j, NearTight x η i j →
    σ ≤ pairVar x (V x) i j

theorem nonempty_ascentFieldOn {n N : ℕ} {K : Set (Fin N → Eu (n + 1))} (hKc : IsClosed K)
    (hKp : ∀ x ∈ K, ∀ τ : Equiv.Perm (Fin N), (fun i => x (τ i)) ∈ K)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D) :
    Nonempty (AscentFieldOn n N a b K) := by
  obtain ⟨V, σ, η, M, L, hσ, hη, hM, h1, h2, h3, h4, h5⟩ :=
    exists_ascentField_on hKc hKp ha hab hb hst
  exact ⟨⟨V, σ, η, M, L, hσ, hη, hM, h1, h2, h3, h4, h5⟩⟩

namespace AscentFieldOn

variable {n N : ℕ} {a' b : ℝ} {K : Set (Fin N → Eu (n + 1))} (F : AscentFieldOn n N a' b K)

/-- The step size. -/
def stepSize : ℝ :=
  min (1 / F.M) (min (F.σ / (8 * F.M ^ 2)) (F.η / (6 * F.M + F.σ)))

theorem stepSize_pos : 0 < F.stepSize := by
  have := F.M_pos; have := F.σ_pos; have := F.η_pos
  unfold stepSize
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem stepSize_mul_M : F.stepSize * F.M ≤ 1 := by
  have := F.M_pos
  have h : F.stepSize ≤ 1 / F.M := min_le_left _ _
  calc F.stepSize * F.M ≤ 1 / F.M * F.M := mul_le_mul_of_nonneg_right h this.le
    _ = 1 := by field_simp

theorem stepSize_sigma : 8 * F.stepSize * F.M ^ 2 ≤ F.σ := by
  have := F.M_pos
  have h : F.stepSize ≤ F.σ / (8 * F.M ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  calc 8 * F.stepSize * F.M ^ 2 = F.stepSize * (8 * F.M ^ 2) := by ring
    _ ≤ F.σ / (8 * F.M ^ 2) * (8 * F.M ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = F.σ := by field_simp

theorem stepSize_eta : F.stepSize * (6 * F.M + F.σ) ≤ F.η := by
  have := F.M_pos; have := F.σ_pos
  have h : F.stepSize ≤ F.η / (6 * F.M + F.σ) := (min_le_right _ _).trans (min_le_right _ _)
  calc F.stepSize * (6 * F.M + F.σ) ≤ F.η / (6 * F.M + F.σ) * (6 * F.M + F.σ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = F.η := by field_simp

/-- One discrete descent step with parameter `s`: `x ↦ normalize (x + s·h·ψ(x)·V(x))`. -/
def step (a s : ℝ) (y : Fin N → Eu (n + 1)) : Fin N → Eu (n + 1) :=
  fun i => nrm (y i + (s * F.stepSize * AscentField.cutoff (a' := a') a y) • F.V y i)

theorem step_isUnit (a s : ℝ) {y : Fin N → Eu (n + 1)} (hy : IsUnit y) :
    IsUnit (F.step a s y) := fun i =>
  norm_nrm (add_tangent_ne_zero (hy i) (F.tangent y hy i) _)

theorem step_zero (a : ℝ) {y : Fin N → Eu (n + 1)} (hy : IsUnit y) : F.step a 0 y = y := by
  ext1 i; simp [step, nrm_of_norm_eq_one (hy i)]

theorem step_comp_perm (a s : ℝ) (y : Fin N → Eu (n + 1)) (τ : Equiv.Perm (Fin N)) :
    F.step a s (fun i => y (τ i)) = fun i => F.step a s y (τ i) := by
  ext1 i
  simp only [step, AscentField.cutoff_comp_perm, F.equivariant]

/-- Joint continuity of the step in the parameter and the tuple. -/
theorem continuous_step {X : Type*} [TopologicalSpace X] (a : ℝ) {u : X → ℝ}
    {y : X → Fin N → Eu (n + 1)} (hu : Continuous u) (hy : Continuous y)
    (hyU : ∀ q, IsUnit (y q)) : Continuous fun q => F.step a (u q) (y q) := by
  refine continuous_pi fun i => ?_
  have hV : Continuous fun q => F.V (y q) := F.lipschitz.continuousOn.comp_continuous hy hyU
  have hψ : Continuous fun q => AscentField.cutoff (a' := a') a (y q) :=
    (AscentField.continuous_cutoff a).comp hy
  have hP : Continuous fun q =>
      y q i + (u q * F.stepSize * AscentField.cutoff (a' := a') a (y q)) • F.V (y q) i :=
    ((continuous_apply i).comp hy).add (((hu.mul continuous_const).mul hψ).smul
      ((continuous_apply i).comp hV))
  exact (hP.norm.inv₀ fun q => norm_ne_zero_iff.2
    (add_tangent_ne_zero (hyU q i) (F.tangent _ (hyU q) i) _)).smul hP

/-- **Monotonicity of the diameter along one step** from a tuple of `K`. -/
theorem le_minIn_step {a : ℝ} (ha : cos a < cos a') {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : Fin N → Eu (n + 1)} (hy : IsUnit y) (hyb : cos b ≤ minIn y) (hyK : y ∈ K) :
    min 1 (minIn y + s * F.stepSize * AscentField.cutoff (a' := a') a y * F.σ / 8) ≤
      minIn (F.step a s y) := by
  set t := s * F.stepSize * AscentField.cutoff (a' := a') a y with htdef
  have ht0 : 0 ≤ t :=
    mul_nonneg (mul_nonneg hs0 F.stepSize_pos.le) (AscentField.cutoff_nonneg a y)
  have ht1 : t ≤ F.stepSize := by
    have := mul_le_mul hs1 (AscentField.cutoff_le_one (a' := a') a y)
      (AscentField.cutoff_nonneg a y) zero_le_one
    calc t = F.stepSize * (s * AscentField.cutoff (a' := a') a y) := by ring
      _ ≤ F.stepSize * (1 * 1) := mul_le_mul_of_nonneg_left this F.stepSize_pos.le
      _ = F.stepSize := by ring
  have hM := F.M_pos
  have hσ := F.σ_pos
  have htM : t * F.M ≤ 1 := (mul_le_mul_of_nonneg_right ht1 hM.le).trans F.stepSize_mul_M
  have htσ : 8 * t * F.M ^ 2 ≤ F.σ := by
    have : 8 * t * F.M ^ 2 ≤ 8 * F.stepSize * F.M ^ 2 := by gcongr
    exact this.trans F.stepSize_sigma
  have htη : t * (6 * F.M + F.σ) ≤ F.η :=
    (mul_le_mul_of_nonneg_right ht1 (by positivity)).trans F.stepSize_eta
  refine le_minIn_iff.2 ⟨min_le_left _ _, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, F.step_isUnit a s hy i]
    simp
  have est := step_pair_estimate (hy i) (hy j) (F.tangent y hy i) (F.tangent y hy j) ht0 htM
    (F.bound y hy i) (F.bound y hy j)
  change min 1 (minIn y + t * F.σ / 8) ≤ ⟪nrm (y i + t • F.V y i), nrm (y j + t • F.V y j)⟫
  refine (min_le_right _ _).trans ?_
  by_cases hnt : ⟪y i, y j⟫ ≤ minIn y + F.η
  · rcases ht0.lt_or_eq with htpos | htz
    · have hψ : 0 < AscentField.cutoff (a' := a') a y := by
        by_contra h
        have : AscentField.cutoff (a' := a') a y = 0 :=
          le_antisymm (not_lt.1 h) (AscentField.cutoff_nonneg a y)
        rw [htdef, this, mul_zero] at htpos
        exact lt_irrefl _ htpos
      have hband : y ∈ DiamBand n N a' b :=
        ⟨hy, hyb, (AscentField.minIn_lt_of_cutoff_pos ha hψ).le⟩
      have hasc := F.ascent y hband hyK i j ⟨hij, hnt⟩
      have := est.2 F.σ hasc htσ
      have := minIn_le_inner y i j
      linarith
    · rw [← htz]
      have := est.1
      rw [← htz] at this
      have := minIn_le_inner y i j
      simp only [zero_mul, zero_div, add_zero, mul_zero, sub_zero] at *
      linarith
  · push Not at hnt
    have := est.1
    have h6 : t * F.σ / 8 + 6 * t * F.M ≤ F.η := by nlinarith
    linarith

theorem minIn_le_minIn_step {a : ℝ} (ha : cos a < cos a') {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : Fin N → Eu (n + 1)} (hy : IsUnit y) (hyb : cos b ≤ minIn y) (hyK : y ∈ K) :
    minIn y ≤ minIn (F.step a s y) := by
  refine le_trans ?_ (F.le_minIn_step ha hs0 hs1 hy hyb hyK)
  refine le_min (minIn_le_one y) ?_
  have : 0 ≤ s * F.stepSize * AscentField.cutoff (a' := a') a y * F.σ / 8 := by
    have := F.σ_pos; have := F.stepSize_pos
    have := AscentField.cutoff_nonneg (a' := a') a y
    positivity
  linarith

end AscentFieldOn

/-! ## The step as a self-map of `K` -/

section StepK

variable {n N : ℕ} {a' b : ℝ} {K : Set (Fin N → Eu (n + 1))}

theorem isClosed_diamLe (n N : ℕ) (b : ℝ) : IsClosed (DiamLe n N b) :=
  isClosed_bandTup (m := n + 1) (ι := Fin N) (-cos b)

/-- A set that is clopen in the closed set `DiamLe n N b` and contained in it is closed. -/
theorem isClosed_of_isClopen_diamLe (hKsub : K ⊆ DiamLe n N b)
    (hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K)) :
    IsClosed K := by
  have h := (isClosed_diamLe n N b).isClosedEmbedding_subtypeVal.isClosedMap _ hKcl.isClosed
  rwa [Subtype.image_preimage_coe, Set.inter_eq_right.2 hKsub] at h

variable (F : AscentFieldOn n N a' b K)

theorem AscentFieldOn.step_mem {a : ℝ} (hcos : cos a < cos a') (hKsub : K ⊆ DiamLe n N b)
    (hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K))
    (s : unitInterval) (x : K) : F.step a s x.1 ∈ K := by
  have hx := mem_diamLe_iff.1 (hKsub x.2)
  have hmem : ∀ u : unitInterval, F.step a u x.1 ∈ DiamLe n N b := fun u =>
    mem_diamLe_iff.2 ⟨F.step_isUnit a u hx.1,
      hx.2.trans (F.minIn_le_minIn_step hcos u.2.1 u.2.2 hx.1 hx.2 x.2)⟩
  let φ : unitInterval → DiamLe n N b := fun t => ⟨F.step a (t * s : unitInterval) x.1, hmem _⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact F.continuous_step a (continuous_subtype_val.comp (continuous_id.mul continuous_const))
      continuous_const fun _ => hx.1
  have hcl := hKcl.preimage hφ
  have h0 : (0 : unitInterval) ∈ φ ⁻¹' (Subtype.val ⁻¹' K) := by
    change F.step a ((0 * s : unitInterval) : ℝ) x.1 ∈ K
    rw [zero_mul, Set.Icc.coe_zero, F.step_zero a hx.1]
    exact x.2
  rcases isClopen_iff.1 hcl with h | h
  · rw [h] at h0; exact h0.elim
  · have : (1 : unitInterval) ∈ φ ⁻¹' (Subtype.val ⁻¹' K) := by rw [h]; trivial
    change F.step a ((1 * s : unitInterval) : ℝ) x.1 ∈ K at this
    rwa [one_mul] at this

/-- One descent step as a self-map of `K`. -/
def AscentFieldOn.stepK {a : ℝ} (hcos : cos a < cos a') (hKsub : K ⊆ DiamLe n N b)
    (hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K))
    (s : unitInterval) (x : K) : K :=
  ⟨F.step a s x.1, F.step_mem hcos hKsub hKcl s x⟩

theorem AscentFieldOn.continuous_stepK {a : ℝ} (hcos : cos a < cos a')
    (hKsub : K ⊆ DiamLe n N b)
    (hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K)) :
    Continuous fun q : unitInterval × K => F.stepK hcos hKsub hKcl q.1 q.2 :=
  (F.continuous_step a (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
    fun q => (mem_diamLe_iff.1 (hKsub q.2.2)).1).subtype_mk _

end StepK

/-! ## The descent deformation on `K` -/

section Deformation

variable {n N : ℕ}

/-- `H` is a *descent deformation* of `K ⊆ DiamLe n N b` into `DiamLe n N a`: it starts at the
identity, ends in `DiamLe n N a`, never decreases any pair bound (never increases the diameter)
and commutes with relabelings. -/
structure IsDescentOn (n N : ℕ) (a : ℝ) (K : Set (Fin N → Eu (n + 1)))
    (H : C(unitInterval × K, K)) : Prop where
  zero : ∀ x, H (0, x) = x
  one : ∀ x, (H (1, x)).1 ∈ DiamLe n N a
  pairBound : ∀ s x (c : ℝ), PairBound x.1 c → PairBound (H (s, x)).1 c
  equivariant : ∀ s x (τ : Equiv.Perm (Fin N)) (hx : (fun i => x.1 (τ i)) ∈ K),
    (H (s, ⟨_, hx⟩)).1 = fun i => (H (s, x)).1 (τ i)

/-- **The descent deformation on a clopen condition** (manuscript, proof of
Proposition `prop:descent`, *A descending flow*, discrete form). Let `K` be a subset
of `DiamLe n N b`, clopen there and invariant under relabeling, and suppose `[a, b] ⊂ (0, π)`
contains no stationary value on `K`. Then there is a deformation `H : I × K → K` with
`H 0 = id`, `H 1 ∈ DiamLe n N a`, not increasing the diameter, and `S_N`-equivariant. -/
theorem exists_descentOn {K : Set (Fin N → Eu (n + 1))} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π) (hKsub : K ⊆ DiamLe n N b)
    (hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K))
    (hKp : ∀ x ∈ K, ∀ τ : Equiv.Perm (Fin N), (fun i => x (τ i)) ∈ K)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D) :
    ∃ H : C(unitInterval × K, K), IsDescentOn n N a K H := by
  have hKc := isClosed_of_isClopen_diamLe hKsub hKcl
  obtain ⟨a', ha'0, ha'a, hst'⟩ := exists_room_below_Icc_on hKc ha hab hb hst
  obtain ⟨F⟩ := nonempty_ascentFieldOn hKc hKp ha'0 (ha'a.le.trans hab) hb hst'
  have hcos : cos a < cos a' :=
    cos_lt_cos_of_nonneg_of_le_pi ha'0.le (hab.trans hb.le) ha'a
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = F.stepSize * F.σ / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by have := F.stepSize_pos; have := F.σ_pos; rw [hδ]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈(cos a - cos b) / δ⌉₊ := ⟨_, rfl⟩
  have hkδ : cos a ≤ cos b + k * δ := by
    have := Nat.le_ceil ((cos a - cos b) / δ)
    rw [div_le_iff₀ hδ0, ← hk] at this
    linarith
  set T := F.stepK hcos hKsub hKcl with hT
  refine ⟨⟨fun q => (T q.1)^[k] q.2,
    continuous_iterate_param _ (F.continuous_stepK hcos hKsub hKcl) k⟩, ?_⟩
  have hmem : ∀ x : K, IsUnit x.1 ∧ cos b ≤ minIn x.1 := fun x => mem_diamLe_iff.1 (hKsub x.2)
  have hT0 : ∀ x, T 0 x = x := fun x => Subtype.ext (F.step_zero a (hmem x).1)
  have hTmono : ∀ s x, minIn x.1 ≤ minIn (T s x).1 := fun s x =>
    F.minIn_le_minIn_step hcos s.2.1 s.2.2 (hmem x).1 (hmem x).2 x.2
  have hTone : ∀ x : K, minIn x.1 < cos a →
      min (cos a) (minIn x.1 + δ) ≤ minIn (T 1 x).1 := by
    intro x hlt
    have h1 := F.le_minIn_step hcos zero_le_one le_rfl (hmem x).1 (hmem x).2 x.2
    rw [AscentField.cutoff_eq_one hcos hlt.le, one_mul, mul_one, ← hδ] at h1
    exact (min_le_min (cos_le_one a) le_rfl).trans h1
  have hiter_mono : ∀ (s : unitInterval) (j : ℕ) (x : K),
      minIn x.1 ≤ minIn ((T s)^[j] x).1 := by
    intro s j
    induction j with
    | zero => intro x; exact le_rfl
    | succ j ih => intro x; rw [Function.iterate_succ_apply']; exact (ih x).trans (hTmono s _)
  have hiter_one : ∀ (j : ℕ) (x : K),
      min (cos a) (cos b + j * δ) ≤ minIn ((T 1)^[j] x).1 := by
    intro j
    induction j with
    | zero =>
      intro x
      simpa using (min_le_right _ _).trans (hmem x).2
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply']
      obtain ⟨z, hz⟩ : ∃ z, z = (T 1)^[j] x := ⟨_, rfl⟩
      rw [← hz]
      have h2 := ih x
      rw [← hz] at h2
      by_cases hza : cos a ≤ minIn z.1
      · exact (min_le_left _ _).trans (hza.trans (hTmono 1 z))
      · push Not at hza
        have h1 := hTone z hza
        have h3 : cos b + j * δ ≤ minIn z.1 := by
          rcases min_cases (cos a) (cos b + j * δ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h2
          · linarith
          · exact h2
        refine le_trans ?_ h1
        refine min_le_min le_rfl ?_
        push_cast
        linarith
  have hiter_perm : ∀ (s : unitInterval) (j : ℕ) (x : K) (τ : Equiv.Perm (Fin N))
      (hx : (fun i => x.1 (τ i)) ∈ K),
      ((T s)^[j] ⟨_, hx⟩).1 = fun i => ((T s)^[j] x).1 (τ i) := by
    intro s j
    induction j with
    | zero => intro x τ hx; rfl
    | succ j ih =>
      intro x τ hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change F.step a s ((T s)^[j] ⟨_, hx⟩).1 = fun i => F.step a s ((T s)^[j] x).1 (τ i)
      rw [ih x τ hx, F.step_comp_perm]
  refine ⟨fun x => ?_, fun x => ?_, fun s x c hc => ?_, fun s x τ hx => hiter_perm s k x τ hx⟩
  · change (T 0)^[k] x = x
    have : T 0 = id := funext hT0
    rw [this, Function.iterate_id, id]
  · change ((T 1)^[k] x).1 ∈ DiamLe n N a
    rw [mem_diamLe_iff]
    exact ⟨(hmem ((T 1)^[k] x)).1, (le_min le_rfl hkδ).trans (hiter_one k x)⟩
  · exact pairBound_of_minIn_le (hmem x).1 (hmem ((T s)^[k] x)).1 (hiter_mono s k x) hc

end Deformation

end SphericalRips.Law
