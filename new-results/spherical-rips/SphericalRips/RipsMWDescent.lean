import Mathlib.Topology.Homotopy.Equiv
import SphericalRips.RipsMWStep

/-!
# Descent without flows, IV: descent deformations of the closed diameter sublevels

From the discrete steps of `RipsMWStep` we
build, when `[a, b] ⊂ (0, π)` contains no `N`-label stationary diameter, a descent deformation
of `DiamLe n N b` into `DiamLe n N a` (`exists_descentDeformation`, `IsDescentDeformation`):
identity at time `0`, in `DiamLe n N a` at time `1`, never increasing the diameter, commuting with
relabelings, keeping equal labels equal and distinct labels distinct, and preserving clopen
conditions (`IsDescentDeformation.mem_of_isClopen`). Consequences: the inclusion
`DiamLe n N a ↪ DiamLe n N b` is a homotopy equivalence with equivariant inverse
(`diamLe_homotopyEquiv`), and the form used for `MWCriterion`
(`exists_descentDeformation_of_mw`).
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Descent deformations -/

section Deformation

variable {n N : ℕ}

/-- Membership in the closed sublevel in terms of geodesic distances `arccos ⟪xᵢ, xⱼ⟫`. -/
theorem mem_diamLe_iff_arccos {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ π) {x : Fin N → Eu (n + 1)} :
    x ∈ DiamLe n N b ↔ IsUnit x ∧ ∀ i j, arccos ⟪x i, x j⟫ ≤ b := by
  rw [mem_diamLe_iff]
  refine and_congr_right fun hx => ?_
  have hI : ∀ i j, ⟪x i, x j⟫ ∈ Set.Icc (-1 : ℝ) 1 := fun i j => by
    have := abs_real_inner_le_norm (x i) (x j)
    rw [hx i, hx j, mul_one] at this
    exact abs_le.1 this
  have key : ∀ i j, arccos ⟪x i, x j⟫ ≤ b ↔ cos b ≤ ⟪x i, x j⟫ := fun i j => by
    constructor
    · intro h
      have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hbπ h
      rwa [cos_arccos (hI i j).1 (hI i j).2] at this
    · intro h
      have := arccos_le_arccos h
      rwa [arccos_cos hb0 hbπ] at this
  simp only [key, le_minIn_iff, cos_le_one b, true_and]

/-- `H` is a *descent deformation* of `DiamLe n N b` into `DiamLe n N a`: it starts at the
identity, ends in `DiamLe n N a`, never decreases any pair bound (never increases the diameter),
commutes with relabelings, and keeps equal labels equal and
distinct labels distinct. -/
structure IsDescentDeformation (n N : ℕ) (a b : ℝ)
    (H : C(unitInterval × DiamLe n N b, DiamLe n N b)) : Prop where
  zero : ∀ x, H (0, x) = x
  one : ∀ x, (H (1, x)).1 ∈ DiamLe n N a
  pairBound : ∀ s x (c : ℝ), PairBound x.1 c → PairBound (H (s, x)).1 c
  equivariant : ∀ s x (τ : Equiv.Perm (Fin N)) (hx : (fun i => x.1 (τ i)) ∈ DiamLe n N b),
    (H (s, ⟨_, hx⟩)).1 = fun i => (H (s, x)).1 (τ i)
  labels : ∀ s x (i j : Fin N), (H (s, x)).1 i = (H (s, x)).1 j ↔ x.1 i = x.1 j

namespace IsDescentDeformation

variable {a b : ℝ} {H : C(unitInterval × DiamLe n N b, DiamLe n N b)}

/-- The deformation maps every closed diameter sublevel into itself. -/
theorem mem_diamLe (hH : IsDescentDeformation n N a b H) (s : unitInterval)
    (x : DiamLe n N b) {t : ℝ} (hx : x.1 ∈ DiamLe n N t) : (H (s, x)).1 ∈ DiamLe n N t :=
  ⟨(H (s, x)).2.1, hH.pairBound s x _ hx.2⟩

/-- **Clopen conditions are preserved**: every set clopen in `DiamLe n N b` (e.g. the
relabeling-invariant conditions `C` and "full positive span") is mapped into itself. -/
theorem mem_of_isClopen (hH : IsDescentDeformation n N a b H) {C : Set (DiamLe n N b)}
    (hC : IsClopen C) (s : unitInterval) {x : DiamLe n N b} (hx : x ∈ C) : H (s, x) ∈ C := by
  have hcl : IsClopen ((fun s : unitInterval => H (s, x)) ⁻¹' C) :=
    hC.preimage (H.continuous.comp (Continuous.prodMk continuous_id continuous_const))
  rcases isClopen_iff.1 hcl with h | h
  · have : (0 : unitInterval) ∈ (fun s : unitInterval => H (s, x)) ⁻¹' C := by
      simp only [Set.mem_preimage, hH.zero]; exact hx
    rw [h] at this; exact this.elim
  · have : s ∈ (fun s : unitInterval => H (s, x)) ⁻¹' C := by rw [h]; trivial
    exact this

/-- Clopen conditions given on the ambient tuples. -/
theorem mem_of_isClopen' (hH : IsDescentDeformation n N a b H) {C : Set (Fin N → Eu (n + 1))}
    (hC : IsClopen ((Subtype.val : DiamLe n N b → _) ⁻¹' C)) (s : unitInterval)
    {x : DiamLe n N b} (hx : x.1 ∈ C) : (H (s, x)).1 ∈ C :=
  hH.mem_of_isClopen hC s (x := x) hx

end IsDescentDeformation

/-- The identity deformation, when `DiamLe n N b ⊆ DiamLe n N a`. -/
theorem isDescentDeformation_id {a b : ℝ} (hsub : DiamLe n N b ⊆ DiamLe n N a) :
    IsDescentDeformation n N a b ⟨fun q => q.2, continuous_snd⟩ where
  zero _ := rfl
  one x := hsub x.2
  pairBound _ _ _ h := h
  equivariant _ _ _ _ := rfl
  labels _ _ _ _ := Iff.rfl

/-- **The descent deformation**. If `[a, b] ⊂ (0, π)` contains no
`N`-label stationary diameter, there is a descent deformation of `DiamLe n N b` into
`DiamLe n N a`: a continuous `H : I × DiamLe n N b → DiamLe n N b` with `H 0 = id`,
`H 1 ∈ DiamLe n N a`, not increasing the diameter, `S_N`-equivariant, and keeping equal labels
equal and distinct labels distinct. -/
theorem exists_descentDeformation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) :
    ∃ H : C(unitInterval × DiamLe n N b, DiamLe n N b), IsDescentDeformation n N a b H := by
  obtain ⟨a', ha'0, ha'a, hst'⟩ := exists_room_below_Icc ha hab hb hst
  obtain ⟨F⟩ := nonempty_ascentField ha'0 (ha'a.le.trans hab) hb hst'
  have hcos : cos a < cos a' :=
    cos_lt_cos_of_nonneg_of_le_pi ha'0.le (hab.trans hb.le) ha'a
  -- the number of steps
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = F.stepSize * F.σ / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by have := F.stepSize_pos; have := F.σ_pos; rw [hδ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈(cos a - cos b) / δ⌉₊ := ⟨_, rfl⟩
  have hKδ : cos a ≤ cos b + K * δ := by
    have := Nat.le_ceil ((cos a - cos b) / δ)
    rw [div_le_iff₀ hδ0, ← hK] at this
    linarith
  refine ⟨⟨fun q => (F.stepSub hcos q.1)^[K] q.2,
    continuous_iterate_param _ (F.continuous_stepSub hcos) K⟩, ?_⟩
  -- pointwise properties of one step, then of the iterate
  have hT0 : ∀ x, F.stepSub hcos 0 x = x := fun x =>
    Subtype.ext (F.step_zero a (mem_diamLe_iff.1 x.2).1)
  have hTmono : ∀ s x, minIn x.1 ≤ minIn (F.stepSub hcos s x).1 := fun s x =>
    F.minIn_le_minIn_step hcos s.2.1 s.2.2 (mem_diamLe_iff.1 x.2).1 (mem_diamLe_iff.1 x.2).2
  have hTone : ∀ x : DiamLe n N b, minIn x.1 < cos a →
      min (cos a) (minIn x.1 + δ) ≤ minIn (F.stepSub hcos 1 x).1 := by
    intro x hlt
    have hx := mem_diamLe_iff.1 x.2
    have h1 := F.le_minIn_step hcos zero_le_one le_rfl hx.1 hx.2
    rw [AscentField.cutoff_eq_one hcos hlt.le, one_mul, mul_one, ← hδ] at h1
    exact (min_le_min (cos_le_one a) le_rfl).trans h1
  have hiter_mono : ∀ (s : unitInterval) (k : ℕ) (x : DiamLe n N b),
      minIn x.1 ≤ minIn ((F.stepSub hcos s)^[k] x).1 := by
    intro s k
    induction k with
    | zero => intro x; exact le_rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply']; exact (ih x).trans (hTmono s _)
  have hiter_one : ∀ (k : ℕ) (x : DiamLe n N b),
      min (cos a) (cos b + k * δ) ≤ minIn ((F.stepSub hcos 1)^[k] x).1 := by
    intro k
    induction k with
    | zero =>
      intro x
      simpa using (min_le_right _ _).trans (mem_diamLe_iff.1 x.2).2
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      obtain ⟨z, hz⟩ : ∃ z, z = (F.stepSub hcos 1)^[k] x := ⟨_, rfl⟩
      rw [← hz]
      have h2 := ih x
      rw [← hz] at h2
      by_cases hza : cos a ≤ minIn z.1
      · exact (min_le_left _ _).trans (hza.trans (hTmono 1 z))
      · push Not at hza
        have h1 := hTone z hza
        have h3 : cos b + k * δ ≤ minIn z.1 := by
          rcases min_cases (cos a) (cos b + k * δ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h2
          · linarith
          · exact h2
        refine le_trans ?_ h1
        refine min_le_min le_rfl ?_
        push_cast
        linarith
  have hiter_eq : ∀ (s : unitInterval) (k : ℕ) (x : DiamLe n N b) (i j : Fin N),
      ((F.stepSub hcos s)^[k] x).1 i = ((F.stepSub hcos s)^[k] x).1 j ↔ x.1 i = x.1 j := by
    intro s k
    induction k with
    | zero => intro x i j; exact Iff.rfl
    | succ k ih =>
      intro x i j
      rw [Function.iterate_succ_apply', ← ih x i j]
      exact F.step_eq_iff a s.2.1 s.2.2 (mem_diamLe_iff.1 ((F.stepSub hcos s)^[k] x).2).1 i j
  have hiter_perm : ∀ (s : unitInterval) (k : ℕ) (x : DiamLe n N b) (τ : Equiv.Perm (Fin N))
      (hx : (fun i => x.1 (τ i)) ∈ DiamLe n N b),
      ((F.stepSub hcos s)^[k] ⟨_, hx⟩).1 = fun i => ((F.stepSub hcos s)^[k] x).1 (τ i) := by
    intro s k
    induction k with
    | zero => intro x τ hx; rfl
    | succ k ih =>
      intro x τ hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change F.step a s ((F.stepSub hcos s)^[k] ⟨_, hx⟩).1 =
        fun i => F.step a s ((F.stepSub hcos s)^[k] x).1 (τ i)
      rw [ih x τ hx, F.step_comp_perm]
  refine ⟨fun x => ?_, fun x => ?_, fun s x c hc => ?_, fun s x τ hx => hiter_perm s K x τ hx,
    fun s x i j => hiter_eq s K x i j⟩
  · change (F.stepSub hcos 0)^[K] x = x
    have : F.stepSub hcos 0 = id := funext hT0
    rw [this, Function.iterate_id, id]
  · change ((F.stepSub hcos 1)^[K] x).1 ∈ DiamLe n N a
    rw [mem_diamLe_iff]
    exact ⟨(mem_diamLe_iff.1 ((F.stepSub hcos 1)^[K] x).2).1,
      (le_min le_rfl hKδ).trans (hiter_one K x)⟩
  · exact pairBound_of_minIn_le (mem_diamLe_iff.1 x.2).1
      (mem_diamLe_iff.1 ((F.stepSub hcos s)^[K] x).2).1 (hiter_mono s K x) hc

/-- Two maps agreeing with the ends of a map `I × X → Y` are homotopic. -/
theorem homotopic_of_forall {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) (G : C(unitInterval × X, Y)) (h0 : ∀ x, G (0, x) = f x)
    (h1 : ∀ x, G (1, x) = g x) : f.Homotopic g := ⟨⟨G, h0, h1⟩⟩

/-- A deformation of `B` into `A ⊆ B` that keeps `A` in `A` makes the inclusion a homotopy
equivalence, with homotopy inverse the time-one map. -/
theorem exists_homotopyEquiv_of_deformation {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hsub : A ⊆ B) (H : C(unitInterval × B, B)) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, (H (1, x)).1 ∈ A) (hA : ∀ s (x : B), x.1 ∈ A → (H (s, x)).1 ∈ A) :
    ∃ e : ContinuousMap.HomotopyEquiv A B,
      (∀ x, (e.toFun x).1 = x.1) ∧ ∀ x, (e.invFun x).1 = (H (1, x)).1 := by
  let ι : C(A, B) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let ρ : C(B, A) := ⟨fun x => ⟨(H (1, x)).1, h1 x⟩, (continuous_subtype_val.comp
    (H.continuous.comp (Continuous.prodMk continuous_const continuous_id))).subtype_mk _⟩
  let Ga : C(unitInterval × A, A) :=
    ⟨fun q => ⟨(H (unitInterval.symm q.1, ι q.2)).1, hA _ _ q.2.2⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (ι.continuous.comp continuous_snd)))).subtype_mk _⟩
  let Gb : C(unitInterval × B, B) := ⟨fun q => H (unitInterval.symm q.1, q.2),
    H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)⟩
  refine ⟨⟨ι, ρ, homotopic_of_forall _ _ Ga (fun x => ?_) (fun x => ?_),
    homotopic_of_forall _ _ Gb (fun x => ?_) (fun x => ?_)⟩, fun x => rfl, fun x => rfl⟩
  · apply Subtype.ext
    change (H (unitInterval.symm 0, ι x)).1 = (H (1, ι x)).1
    rw [unitInterval.symm_zero]
  · apply Subtype.ext
    change (H (unitInterval.symm 1, ι x)).1 = x.1
    rw [unitInterval.symm_one, h0]; rfl
  · change H (unitInterval.symm 0, x) = ι (ρ x)
    rw [unitInterval.symm_zero]; rfl
  · change H (unitInterval.symm 1, x) = x
    rw [unitInterval.symm_one, h0]

/-- **Equivariant homotopy equivalence**. Under the
hypotheses of `exists_descentDeformation`, the inclusion `DiamLe n N a ↪ DiamLe n N b` is a
homotopy equivalence whose homotopy inverse commutes with relabelings; the homotopies are the
restrictions of the `S_N`-equivariant descent deformation. -/
theorem diamLe_homotopyEquiv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) :
    ∃ e : ContinuousMap.HomotopyEquiv (DiamLe n N a) (DiamLe n N b),
      (∀ x, (e.toFun x).1 = x.1) ∧
      ∀ (x : DiamLe n N b) (τ : Equiv.Perm (Fin N)) (hx : (fun i => x.1 (τ i)) ∈ DiamLe n N b),
        (e.invFun ⟨_, hx⟩).1 = fun i => (e.invFun x).1 (τ i) := by
  obtain ⟨H, hH⟩ := exists_descentDeformation ha hab hb hst
  obtain ⟨e, he1, he2⟩ := exists_homotopyEquiv_of_deformation (diamLe_subset ha.le hab hb.le)
    H hH.zero hH.one (fun s x hx => hH.mem_diamLe s x hx)
  refine ⟨e, he1, fun x τ hx => ?_⟩
  rw [he2, he2]
  exact hH.equivariant 1 x τ hx

/-- **The form used for `MWCriterion`.** If no `StationaryDiam n D` lies in `[r, s)`
(`0 < r < s ≤ π`), then for every number `N` of labels and every `b ∈ [0, s)` there is `a ∈ (0, r)`
and a descent deformation of `DiamLe n N b` into `DiamLe n N a`. -/
theorem exists_descentDeformation_of_mw (N : ℕ) {r s b : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : s ≤ π) (h : ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) (hb0 : 0 ≤ b)
    (hbs : b < s) :
    ∃ a, 0 < a ∧ a < r ∧
      ∃ H : C(unitInterval × DiamLe n N b, DiamLe n N b), IsDescentDeformation n N a b H := by
  obtain ⟨a₀, ha₀, ha₀r, hroom⟩ := exists_room_below_of_mw (n := n) N hr hrs hs h
  rcases lt_or_ge b r with hbr | hrb
  · refine ⟨max b (r / 2), lt_max_of_lt_right (by linarith), max_lt hbr (by linarith), _,
      isDescentDeformation_id (diamLe_subset hb0 (le_max_left _ _) ?_)⟩
    exact max_le (hbr.le.trans (hrs.le.trans hs)) (by linarith [pi_pos])
  · refine ⟨a₀, ha₀, ha₀r, exists_descentDeformation ha₀ (ha₀r.le.trans hrb)
      (hbs.trans_le hs) fun D hD1 hD2 => hroom D hD1 (hD2.trans_lt hbs)⟩

end Deformation

end SphericalRips
