module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsLagrangian
public import TopComb.TransformationGroups.InvolutionOrder.FillingPush
public import TopComb.TransformationGroups.SmoothKnots.PhaseExtension
public import TopComb.TransformationGroups.SphereInvolutions.Basic

@[expose] public section

/-!
# The ball as a phased space with a collar

A map `G : X → ℂ` gives a phased space: the closed set is the zero set of `G`, and the phase is
`G/|G|` (`TopComb.PhasedSpace.IsGivenBy`, `TopComb.phasedSpaceOf`).

Let `S` be a space with a homeomorphism `h : S → Sⁿ`, `γ : S → ℂ` and `G : ℝⁿ⁺¹ → ℂ` maps with
`G(r h(s)) = γ(s)` for `r ≥ ρ`. Then `(s, r) ↦ (ρ + 1 - r) h(s)` is a collar of the ball of radius
`ρ + 1` for the phased spaces given by `γ` and `G` (`TopComb.coneCollar`).

If `γ` and `G` are coordinates of local charts near their zeros, then every page of the ball has a
push off the zero set of `G` (`TopComb.coneCollar_exists_push`): it is the composition of a push on
the levels of the collar, which is given by a push of `S`, and a push in the interior of the ball.
-/

noncomputable section

open Set Filter Topology Metric Module unitInterval

namespace TopComb

/-! ### Phased spaces given by complex functions -/

section Given

variable {X : Type} [TopologicalSpace X]

/-- **The phased structure given by a complex function** `γ`: the closed set is the zero set of `γ`,
and the phase is `γ/|γ|`. -/
structure PhasedSpace.IsGivenBy (P : PhasedSpace X) (γ : X → ℂ) : Prop where
  mem_binding_iff : ∀ x, x ∈ P.binding ↔ γ x = 0
  phase_mul_norm : ∀ x, γ x ≠ 0 → (P.phase x : ℂ) * ‖γ x‖ = γ x

/-- **The phased space of a complex function.** -/
def phasedSpaceOf (G : C(X, ℂ)) : PhasedSpace X where
  binding := {x | G x = 0}
  phase x := phaseDir (G x)
  isClosed_binding := isClosed_eq G.continuous continuous_const
  continuousOn_phase := continuousOn_phaseDir.comp G.continuous.continuousOn fun _ hx => hx

theorem isGivenBy_phasedSpaceOf (G : C(X, ℂ)) : (phasedSpaceOf G).IsGivenBy G where
  mem_binding_iff _ := Iff.rfl
  phase_mul_norm x _ := (mul_comm _ _).trans (norm_mul_phaseDir (G x))

variable {P : PhasedSpace X} {γ : X → ℂ}

/-- The phase at a point with value `q t`, `q > 0`. -/
theorem PhasedSpace.IsGivenBy.phase_eq (h : P.IsGivenBy γ) {x : X} {q : ℝ} (hq : 0 < q)
    {t : Circle} (hx : γ x = q * t) : P.phase x = t := by
  have h0 : γ x ≠ 0 := hx ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Circle.coe_ne_zero t)
  have h1 : ‖γ x‖ = q := by
    rw [hx, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have h2 := h.phase_mul_norm x h0
  rw [h1, hx, mul_comm] at h2
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq.ne') h2)

/-- **The page over** `t` is the set of the points with `γ(x) ∈ [0, ∞) t`. -/
theorem PhasedSpace.IsGivenBy.mem_page_iff (h : P.IsGivenBy γ) {x : X} {t : Circle} :
    x ∈ P.sector {t} ↔ ∃ q : ℝ, 0 ≤ q ∧ γ x = q * t := by
  rw [PhasedSpace.mem_sector, h.mem_binding_iff]
  constructor
  · intro h1
    by_cases h0 : γ x = 0
    · exact ⟨0, le_rfl, by simp [h0]⟩
    · have h2 : P.phase x = t := h1.resolve_left h0
      exact ⟨‖γ x‖, norm_nonneg _, by rw [← h2, mul_comm, h.phase_mul_norm x h0]⟩
  · rintro ⟨q, hq, hx⟩
    rcases hq.eq_or_lt with rfl | hq
    · exact Or.inl (by simp [hx])
    · exact Or.inr (h.phase_eq hq hx)

/-- Maps that preserve the complex functions are maps of phased spaces. -/
theorem PhasedSpace.IsGivenBy.isPhasedMap {X' : Type} [TopologicalSpace X'] {P' : PhasedSpace X'}
    {G : X' → ℂ} (h : P.IsGivenBy γ) (h' : P'.IsGivenBy G) (f : C(X, X'))
    (hf : ∀ x, G (f x) = γ x) : IsPhasedMap P P' f where
  mem_binding_iff x := by rw [h'.mem_binding_iff, h.mem_binding_iff, hf]
  phase_eq x hx := by
    have h0 : γ x ≠ 0 := fun h1 => hx ((h.mem_binding_iff x).2 h1)
    refine h'.phase_eq (norm_pos_iff.2 h0) ?_
    rw [hf, mul_comm, h.phase_mul_norm x h0]

end Given

/-! ### Maps along a collar -/

/-- **Maps given on a collar**: a map `Φ` of `S × [0, 1]` that is the identity on `S × 1` gives a
map `Y → Y` that is `Φ` on the collar and the identity on the core. -/
theorem PhasedCollar.exists_glue {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {P : PhasedSpace S} {Q : PhasedSpace Y} (c : PhasedCollar P Q) (Φ : C(S × I, S × I))
    (hΦ : ∀ s, Φ (s, 1) = (s, 1)) :
    ∃ g : C(Y, Y), (∀ p, g (c.toMap p) = c.toMap (Φ p)) ∧ ∀ y ∈ c.core, g y = y := by
  classical
  let e := c.isClosedEmbedding.isEmbedding.toHomeomorph
  let g : Y → Y := fun y => if h : y ∈ range c.toMap then c.toMap (Φ (e.symm ⟨y, h⟩)) else y
  have h₁ : ∀ p, g (c.toMap p) = c.toMap (Φ p) := fun p => by
    have he : e.symm ⟨c.toMap p, mem_range_self p⟩ = p := e.symm_apply_apply p
    simp only [g, dite_eq_left (mem_range_self p), he]
  have h₂ : ∀ y ∈ c.core, g y = y := fun y hy => by
    by_cases h : y ∈ range c.toMap
    · obtain ⟨p, rfl⟩ := h
      have hp : p = (p.1, 1) := Prod.ext rfl ((c.toMap_mem_core_iff p).1 hy)
      rw [h₁, hp, hΦ]
    · exact dite_eq_right h
  refine ⟨⟨g, ?_⟩, h₁, h₂⟩
  rw [← continuousOn_univ, ← c.range_union_core]
  refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr h₂)
    c.isClosedEmbedding.isClosed_range c.isClosed_core
  rw [continuousOn_iff_continuous_domRestrict]
  have : (range c.toMap).domRestrict g = (fun p : S × I => c.toMap (Φ p)) ∘ e.symm := by
    funext ⟨y, hy⟩
    exact dite_eq_left hy
  rw [this]
  exact (by fun_prop : Continuous fun p : S × I => c.toMap (Φ p)).comp e.symm.continuous

/-! ### The collar of a ball -/

section Ball

variable {n : ℕ} {S : Type} [TopologicalSpace S] (h : S ≃ₜ USph n) {ρ : ℝ} (hρ : 0 < ρ)

/-- The ball of radius `ρ + 1`. -/
abbrev CollarBall (n : ℕ) (ρ : ℝ) : Type := closedBall (0 : Euc (n + 1)) (ρ + 1)

omit [TopologicalSpace S] in
theorem norm_smul_usph {r : ℝ} (hr : 0 ≤ r) (x : USph n) : ‖r • (x : Euc (n + 1))‖ = r := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_of_nonneg hr]

include hρ in
theorem collar_radius_pos (r : I) : 0 < ρ + 1 - (r : ℝ) := by linarith [r.2.2]

/-- The map `(s, r) ↦ (ρ + 1 - r) h(s)`. -/
def coneCollarMap : C(S × I, CollarBall n ρ) where
  toFun p := ⟨(ρ + 1 - (p.2 : ℝ)) • (h p.1 : Euc (n + 1)), mem_closedBall_zero_iff.2 (by
    rw [norm_smul_usph (collar_radius_pos hρ p.2).le]
    linarith [p.2.2.1])⟩
  continuous_toFun := by fun_prop

theorem coe_coneCollarMap (p : S × I) :
    (coneCollarMap h hρ p : Euc (n + 1)) = (ρ + 1 - (p.2 : ℝ)) • (h p.1 : Euc (n + 1)) := rfl

theorem norm_coneCollarMap (p : S × I) :
    ‖(coneCollarMap h hρ p : Euc (n + 1))‖ = ρ + 1 - (p.2 : ℝ) :=
  norm_smul_usph (collar_radius_pos hρ p.2).le _

theorem injective_coneCollarMap : Function.Injective (coneCollarMap h hρ) := by
  intro p q hpq
  have h1 := congrArg (fun y : CollarBall n ρ => ‖(y : Euc (n + 1))‖) hpq
  simp only [norm_coneCollarMap] at h1
  have h2 : (p.2 : ℝ) = q.2 := by linarith
  have h3 := congrArg Subtype.val hpq
  rw [coe_coneCollarMap, coe_coneCollarMap, h2] at h3
  exact Prod.ext (h.injective (Subtype.ext (smul_right_injective _
    (collar_radius_pos hρ q.2).ne' h3))) (Subtype.ext h2)

/-- Points of the ball outside of the ball of radius `ρ` are in the collar. -/
theorem exists_coneCollarMap_eq {y : CollarBall n ρ} (hy : ρ ≤ ‖(y : Euc (n + 1))‖) :
    ∃ p, coneCollarMap h hρ p = y ∧ (p.2 : ℝ) = ρ + 1 - ‖(y : Euc (n + 1))‖ := by
  have h0 : 0 < ‖(y : Euc (n + 1))‖ := hρ.trans_le hy
  have h1 : ‖(y : Euc (n + 1))‖ ≤ ρ + 1 := mem_closedBall_zero_iff.1 y.2
  let x : USph n := ⟨‖(y : Euc (n + 1))‖⁻¹ • (y : Euc (n + 1)), mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])⟩
  refine ⟨(h.symm x, ⟨ρ + 1 - ‖(y : Euc (n + 1))‖, by linarith, by linarith⟩), Subtype.ext ?_, rfl⟩
  rw [coe_coneCollarMap, h.apply_symm_apply, sub_sub_cancel]
  exact smul_inv_smul₀ h0.ne' _

theorem isOpen_coneCollarMap_image : IsOpen (coneCollarMap h hρ '' {p | p.2 < 1}) := by
  have h1 : coneCollarMap h hρ '' {p | p.2 < 1} =
      {y : CollarBall n ρ | ρ < ‖(y : Euc (n + 1))‖} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : (p.2 : ℝ) < 1 := hp
      have h2 := norm_coneCollarMap h hρ p
      exact lt_of_lt_of_eq (by linarith) h2.symm
    · have hy' : ρ < ‖(y : Euc (n + 1))‖ := hy
      obtain ⟨p, hp, hp'⟩ := exists_coneCollarMap_eq h hρ hy'.le
      exact ⟨p, show (p.2 : ℝ) < 1 by linarith, hp⟩
  rw [h1]
  exact isOpen_lt continuous_const continuous_subtype_val.norm

variable [CompactSpace S] {P : PhasedSpace S} {γ : S → ℂ} (hP : P.IsGivenBy γ)
  {Q : PhasedSpace (CollarBall n ρ)} {G : Euc (n + 1) → ℂ}
  (hQ : Q.IsGivenBy fun y => G y)
  (hG : ∀ s, ∀ r ≥ ρ, G (r • (h s : Euc (n + 1))) = γ s)

/-- **The collar of the ball** of radius `ρ + 1`. -/
def coneCollar : PhasedCollar P Q where
  toMap := coneCollarMap h hρ
  isClosedEmbedding := (coneCollarMap h hρ).continuous.isClosedEmbedding
    (injective_coneCollarMap h hρ)
  isOpen_image := isOpen_coneCollarMap_image h hρ
  isPhasedMap r := hP.isPhasedMap hQ _ fun s => hG s _ (by
    change ρ ≤ ρ + 1 - (r : ℝ)
    linarith [r.2.2])

theorem mem_coneCollar_boundary_iff (y : CollarBall n ρ) :
    y ∈ (coneCollar h hρ hP hQ hG).boundary ↔ ‖(y : Euc (n + 1))‖ = ρ + 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact (norm_coneCollarMap h hρ (s, 0)).trans (by simp)
  · intro hy
    obtain ⟨p, rfl, hp⟩ := exists_coneCollarMap_eq h hρ (y := y) (by linarith)
    rw [hy, sub_self] at hp
    exact (PhasedCollar.toMap_mem_boundary_iff _ p).2 (Subtype.ext hp)

theorem norm_le_of_mem_coneCollar_core {y : CollarBall n ρ}
    (hy : y ∈ (coneCollar h hρ hP hQ hG).core) : ‖(y : Euc (n + 1))‖ ≤ ρ := by
  by_contra h1
  obtain ⟨p, rfl, hp⟩ := exists_coneCollarMap_eq h hρ (not_le.1 h1).le
  have h2 : p.2 = 1 := (PhasedCollar.toMap_mem_core_iff _ p).1 hy
  rw [h2] at hp
  have h3 : (1 : ℝ) = ρ + 1 - ‖(coneCollarMap h hρ p : Euc (n + 1))‖ := hp
  exact h1 (by linarith)

/-- **Pushes of the pages of a ball.** If `γ` and `G` are coordinates of local charts near their
zeros, then every page of the ball has a push off the zero set. -/
theorem coneCollar_exists_push [T2Space S] (hγc : Continuous γ) (hGc : Continuous G)
    (hγ : ∀ s, γ s = 0 → HasFlatChart γ s) (hGf : ∀ z, G z = 0 → HasFlatChart G z) (t : Circle)
    (O : Set Circle) (htO : {t} ⊆ O) :
    Nonempty ((coneCollar h hρ hP hQ hG).Push t O htO) := by
  let c := coneCollar h hρ hP hQ hG
  obtain ⟨Ps, hPs, hPs'⟩ := exists_isPush hγc t isOpen_univ isCompact_univ (subset_univ _)
    fun s _ => hγ s
  obtain ⟨Pe, hPe, hPe'⟩ := exists_isPush hGc t (O := ball (0 : Euc (n + 1)) (ρ + 1))
    (C := closedBall 0 (ρ + 1 / 2)) isOpen_ball (isCompact_closedBall _ _)
    (closedBall_subset_ball (by linarith)) fun z _ => hGf z
  -- the values on the page of `S`
  have hS : ∀ s q, 0 ≤ q → γ s = (q : ℝ) * t → ∀ u, ∃ q' : ℝ, 0 ≤ q' ∧ γ (Ps (s, u)) = q' * t := by
    intro s q hq hs u
    obtain ⟨r, hr, h1, -⟩ := hPs.exists_eq s u
    exact ⟨q + r, by positivity, by rw [h1, hs]; push_cast; ring⟩
  have hS1 : ∀ s q, 0 ≤ q → γ s = (q : ℝ) * t → γ (Ps (s, 1)) ≠ 0 := by
    intro s q hq hs h0
    have ht := Circle.coe_ne_zero t
    rcases hq.eq_or_lt with rfl | hq
    · obtain ⟨r, hr, h1⟩ := hPs' s (mem_univ s) (by simp [hs])
      rw [h1] at h0
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') ht h0
    · obtain ⟨r, hr, h1, -⟩ := hPs.exists_eq s 1
      rw [h1, hs, ← add_mul, ← Complex.ofReal_add] at h0
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) ht h0
  -- the push on the levels of the collar
  let η : C(I, I) := ⟨fun r => projIcc 0 1 zero_le_one (2 - 2 * (r : ℝ)), by fun_prop⟩
  have hη0 : ∀ r : I, (r : ℝ) ≤ 1 / 2 → η r = 1 := fun r hr =>
    projIcc_of_right_le zero_le_one (by linarith)
  have hη1 : η 1 = 0 := projIcc_of_le_left zero_le_one (by simp)
  obtain ⟨g, hg, hgc⟩ := c.exists_glue ⟨fun p => (Ps (p.1, η p.2), p.2), by fun_prop⟩ fun s => by
    change (Ps (s, η 1), (1 : I)) = _
    rw [hη1, hPs.zero]
  have hGc' : ∀ p : S × I, G (c.toMap p : Euc (n + 1)) = γ p.1 := fun p =>
    hG p.1 _ (by linarith [p.2.2.2])
  have hg' : ∀ (y : CollarBall n ρ) (q : ℝ), 0 ≤ q → G (y : Euc (n + 1)) = (q : ℝ) * t →
      ∃ q' : ℝ, 0 ≤ q' ∧ G (g y : Euc (n + 1)) = q' * t ∧
        (q' = 0 → (g y : Euc (n + 1)) ∈ closedBall 0 (ρ + 1 / 2)) := by
    intro y q hq hy
    rcases c.range_union_core.ge (mem_univ y) with ⟨p, rfl⟩ | hyc
    · rw [hGc'] at hy
      obtain ⟨q', hq', h1⟩ := hS p.1 q hq hy (η p.2)
      have h2 : G (g (c.toMap p) : Euc (n + 1)) = q' * t := by
        rw [hg, hGc']
        exact h1
      refine ⟨q', hq', h2, fun h0 => ?_⟩
      have h3 : 1 / 2 < (p.2 : ℝ) := by
        by_contra h4
        rw [hη0 p.2 (not_lt.1 h4), h0] at h1
        exact hS1 p.1 q hq hy (by simp [h1])
      rw [mem_closedBall_zero_iff, hg]
      refine (norm_coneCollarMap h hρ _).le.trans ?_
      change ρ + 1 - (p.2 : ℝ) ≤ _
      linarith
    · rw [hgc y hyc]
      refine ⟨q, hq, hy, fun _ => ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_of_mem_coneCollar_core h hρ hP hQ hG hyc]
  -- the push of the page
  have hmem : ∀ y : CollarBall n ρ, Pe (y, 1) ∈ closedBall (0 : Euc (n + 1)) (ρ + 1) := fun y => by
    by_cases hy : (y : Euc (n + 1)) ∈ ball (0 : Euc (n + 1)) (ρ + 1)
    · exact ball_subset_closedBall (hPe.mem _ 1 hy)
    · rw [hPe.eq_self _ 1 hy]
      exact y.2
  let p : C(Q.sector {t}, CollarBall n ρ) := ⟨fun y => ⟨Pe (g y, 1), hmem (g y)⟩, by fun_prop⟩
  have hp : ∀ y, ∃ q : ℝ, 0 < q ∧ G (p y : Euc (n + 1)) = q * t := fun y => by
    obtain ⟨q, hq, hy⟩ := hQ.mem_page_iff.1 y.2
    obtain ⟨q', hq', h1, h2⟩ := hg' y.1 q hq hy
    rcases hq'.eq_or_lt with rfl | hq''
    · obtain ⟨r, hr, h3⟩ := hPe' _ (h2 rfl) (by simp [h1])
      exact ⟨r, hr, h3⟩
    · obtain ⟨r, hr, h3, -⟩ := hPe.exists_eq (g y) 1
      refine ⟨q' + r, by positivity, ?_⟩
      change G (Pe (g y, 1)) = _
      rw [h3, h1]
      push_cast
      ring
  have hpage : ∀ (x : P.sector {t}) (u : I), Ps (x.1, u) ∈ P.sector {t} := fun x u => by
    obtain ⟨q, hq, hx⟩ := hP.mem_page_iff.1 x.2
    exact hP.mem_page_iff.2 (hS x.1 q hq hx u)
  refine ⟨⟨p, ⟨fun x => ⟨Ps (x.1, 1), hpage x 1⟩, by fun_prop⟩, fun y hy => ?_, fun y => ?_,
    fun x => ?_, ?_⟩⟩
  · obtain ⟨q, hq, h1⟩ := hp y
    have h2 : G (p y : Euc (n + 1)) = 0 := (hQ.mem_binding_iff _).1 hy
    rw [h1] at h2
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Circle.coe_ne_zero t) h2
  · obtain ⟨q, hq, h1⟩ := hp y
    exact hQ.phase_eq hq h1
  · have h1 : g (c.toMap (x.1, 0)) = c.toMap (Ps (x.1, 1), 0) := by
      rw [hg]
      change c.toMap (Ps (x.1, η 0), 0) = _
      rw [hη0 0 (by norm_num)]
    refine Subtype.ext ?_
    change Pe (g (c.toMap (x.1, 0)), 1) = (c.toMap (Ps (x.1, 1), 0) : Euc (n + 1))
    rw [h1]
    refine hPe.eq_self _ 1 fun h2 => ?_
    rw [mem_ball_zero_iff] at h2
    have h3 := norm_coneCollarMap h hρ (Ps (x.1, 1), 0)
    have h4 : ((0 : I) : ℝ) = 0 := rfl
    rw [h4, sub_zero] at h3
    exact h2.ne h3
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ⟨Ps (q.2.1, q.1),
      PhasedSpace.sector_mono htO (hpage q.2 q.1)⟩, by fun_prop⟩, fun x => ?_, fun x => rfl⟩⟩
    exact Subtype.ext (hPs.zero _)

end Ball

end TopComb
