module

public import TopComb.EquivariantHopf.SuspensionMaps.Cones
public import TopComb.EquivariantHopf.SuspensionMaps.WellPointed
public import TopComb.EquivariantHomotopy.FixedHomotopy
public import TopComb.GCW.HopfTheorem.OrbitStep

/-!
# The reduced and the unreduced suspension

Let `A` be a `G`-space whose base point `a₀` has an invariant neighbourhood which contracts to it.
Then the collapsing map `σA → ΣA`, `[t, a] ↦ q(t, a)`, is a `G`-homotopy equivalence. It follows
that the fixed sets of `ΣA` have the suspension isomorphism and the connectivity of the fixed sets
of `σA`. T. tom Dieck, *Transformation Groups*, p. 129.

* `TopComb.GSuspension.collapse`: the collapsing map.
* `TopComb.GSuspension.collapseEquiv`: the homotopy equivalence `(σA)^H ≃ (ΣA)^H`.
* `TopComb.GSuspension.simplyConnected_fixedPoints`: if `A^H` is path connected, `(ΣA)^H` is simply
  connected; `TopComb.GSuspension.pathConnected_fixedPoints`: `(ΣA)^H` is path connected.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb.GSuspension

variable {G : Type} [Group G] {A : Type} [TopologicalSpace A] [MulAction G A] {a₀ : A}

/-- The collapsing map `σA → ΣA`. -/
def collapse (ha : ∀ g : G, g • a₀ = a₀) : GMap G (GUSuspension A) (GSuspension ha) :=
  ⟨GUSuspension.lift ⟨fun p ↦ q ha p.1 p.2, continuous_q ha⟩ (fun _ ↦ pt ha) (q_zero ha)
    (q_one ha), fun g z ↦ by
    rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl⟩

theorem collapse_mk (ha : ∀ g : G, g • a₀ = a₀) (t : I) (a : A) :
    (collapse ha).1 (GUSuspension.mk t a) = q ha t a := rfl

variable (w : GWellPointing G a₀)

/-- The function `min(1, (1 + s) t)`. -/
def firstRamp : C(I × I, I) := ⟨fun p ↦ projIcc 0 1 zero_le_one ((1 + (p.1 : ℝ)) * p.2),
  continuous_projIcc.comp (by fun_prop)⟩

/-- The function `max(0, min(1, 2 - (1 + s) t))`. -/
def secondRamp : C(I × I, I) := ⟨fun p ↦ projIcc 0 1 zero_le_one (2 - (1 + (p.1 : ℝ)) * p.2),
  continuous_projIcc.comp (by fun_prop)⟩

/-- The homotopy from `(t, a) ↦ [t, h₁(a)]` to a map which is constant on `{0, 1} × A ∪ I × a₀`. In
the second part of the interval it runs along the arc `[t, a₀]`. -/
def collapseHomotopyFun (p : I × I × A) : GUSuspension A :=
  if (1 + (p.1 : ℝ)) * p.2.1 ≤ 1 then
    GUSuspension.mk (min (firstRamp (p.1, p.2.1)) (max (w.dist p.2.2) (σ p.1)))
      (w.homotopy (1, p.2.2))
  else GUSuspension.mk (min (secondRamp (p.1, p.2.1)) (max (w.dist p.2.2) (σ p.1))) a₀

theorem continuous_collapseHomotopyFun : Continuous (collapseHomotopyFun w) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun p hp ↦ ?_
  have h1 : firstRamp (p.1, p.2.1) = 1 := projIcc_of_right_le zero_le_one hp.ge
  have h2 : secondRamp (p.1, p.2.1) = 1 :=
    projIcc_of_right_le zero_le_one (by
      change 1 ≤ 2 - (1 + (p.1 : ℝ)) * p.2.1
      linarith)
  rw [h1, h2, min_eq_right le_one']
  by_cases h : w.dist p.2.2 = 1
  · rw [h, max_eq_left le_one', GUSuspension.mk_one, GUSuspension.mk_one]
  · rw [w.homotopy_one _ h]

/-- The homotopy `collapseHomotopyFun` as a continuous map. -/
def collapseHomotopy : C(I × I × A, GUSuspension A) :=
  ⟨collapseHomotopyFun w, continuous_collapseHomotopyFun w⟩

theorem collapseHomotopy_zero (s : I) (a : A) :
    collapseHomotopy w (s, 0, a) = GUSuspension.pole A false := by
  refine (ite_eq_left (show (1 + (s : ℝ)) * ((0 : I) : ℝ) ≤ 1 by simp)).trans ?_
  have h1 : firstRamp (s, 0) = 0 := projIcc_of_le_left zero_le_one (by simp)
  change GUSuspension.mk (min (firstRamp (s, 0)) _) _ = _
  rw [h1, min_eq_left unitInterval.nonneg', GUSuspension.mk_zero]

theorem collapseHomotopy_one (s : I) (a : A) :
    collapseHomotopy w (s, 1, a) = GUSuspension.mk (σ s) a₀ := by
  by_cases h : (1 + (s : ℝ)) * ((1 : I) : ℝ) ≤ 1
  · have hs : s = 0 := Subtype.ext (le_antisymm (by
      rw [Icc.coe_one] at h
      linarith : (s : ℝ) ≤ 0) s.2.1)
    subst hs
    refine (ite_eq_left h).trans ?_
    have h1 : firstRamp (0, 1) = 1 := projIcc_of_right_le zero_le_one (by simp)
    change GUSuspension.mk (min (firstRamp (0, 1)) (max _ (σ 0))) _ = _
    rw [h1, unitInterval.symm_zero, max_eq_right le_one', min_self, GUSuspension.mk_one,
      GUSuspension.mk_one]
  · refine (ite_eq_right h).trans ?_
    have h1 : secondRamp (s, 1) = σ s := by
      have h2 : (2 - (1 + (s : ℝ)) * ((1 : I) : ℝ)) = (σ s : ℝ) := by
        rw [Icc.coe_one, unitInterval.coe_symm_eq]
        ring
      change projIcc 0 1 zero_le_one (2 - (1 + (s : ℝ)) * ((1 : I) : ℝ)) = _
      rw [h2]
      exact projIcc_val _ _
    change GUSuspension.mk (min (secondRamp (s, 1)) (max _ (σ s))) _ = _
    rw [h1, min_eq_left (le_max_right _ _)]

theorem collapseHomotopy_base (s t : I) :
    ∃ t', collapseHomotopy w (s, t, a₀) = GUSuspension.mk t' a₀ := by
  by_cases h : (1 + (s : ℝ)) * (t : ℝ) ≤ 1
  · refine ⟨min (firstRamp (s, t)) (max (w.dist a₀) (σ s)), (ite_eq_left h).trans ?_⟩
    change GUSuspension.mk _ (w.homotopy (1, a₀)) = _
    rw [w.homotopy_base]
  · exact ⟨_, ite_eq_right h⟩

theorem collapseHomotopy_end_base (t : I) :
    collapseHomotopy w (1, t, a₀) = GUSuspension.pole A false := by
  have h1 (r : I) (a : A) : GUSuspension.mk (min r (max (w.dist a₀) (σ 1))) a =
      GUSuspension.pole A false := by
    rw [w.dist_base, unitInterval.symm_one, max_self, min_eq_right unitInterval.nonneg',
      GUSuspension.mk_zero]
  by_cases h : (1 + ((1 : I) : ℝ)) * (t : ℝ) ≤ 1
  · exact (ite_eq_left h).trans (h1 _ _)
  · exact (ite_eq_right h).trans (h1 _ _)

theorem collapseHomotopy_start (t : I) (a : A) :
    collapseHomotopy w (0, t, a) = GUSuspension.mk t (w.homotopy (1, a)) := by
  have ht : (1 + ((0 : I) : ℝ)) * (t : ℝ) = t := by simp
  refine (ite_eq_left (show (1 + ((0 : I) : ℝ)) * (t : ℝ) ≤ 1 from ht.trans_le t.2.2)).trans ?_
  have h1 : firstRamp (0, t) = t := by
    change projIcc 0 1 zero_le_one ((1 + ((0 : I) : ℝ)) * (t : ℝ)) = _
    rw [ht]
    exact projIcc_val _ _
  change GUSuspension.mk (min (firstRamp (0, t)) (max _ (σ 0))) _ = _
  rw [h1, unitInterval.symm_zero, max_eq_right le_one', min_eq_left le_one']

theorem collapseHomotopy_smul (g : G) (s t : I) (a : A) :
    collapseHomotopy w (s, t, g • a) = g • collapseHomotopy w (s, t, a) := by
  by_cases h : (1 + (s : ℝ)) * (t : ℝ) ≤ 1
  · refine (ite_eq_left h).trans (Eq.trans ?_ (congrArg (g • ·) (ite_eq_left h).symm))
    change GUSuspension.mk _ _ = GUSuspension.mk _ (g • w.homotopy (1, a))
    rw [w.dist_smul, w.homotopy_smul]
    rfl
  · refine (ite_eq_right h).trans (Eq.trans ?_ (congrArg (g • ·) (ite_eq_right h).symm))
    change GUSuspension.mk _ _ = GUSuspension.mk _ (g • a₀)
    rw [w.dist_smul, w.smul_base]
    rfl

/-- The homotopy inverse of the collapsing map. -/
def collapseInv : GMap G (GSuspension w.smul_base) (GUSuspension A) :=
  ⟨lift w.smul_base ((collapseHomotopy w).comp ⟨fun p ↦ (1, p), by fun_prop⟩)
    (GUSuspension.pole A false) (by
      rintro t a ((rfl | rfl) | rfl)
      · exact collapseHomotopy_zero w 1 a
      · refine (collapseHomotopy_one w 1 a).trans ?_
        rw [unitInterval.symm_one, GUSuspension.mk_zero]
      · exact collapseHomotopy_end_base w t), fun g z ↦ by
    obtain ⟨t, a, rfl⟩ := exists_q w.smul_base z
    exact collapseHomotopy_smul w g 1 t a⟩

theorem isGHomotopic_collapseInv_collapse :
    IsGHomotopic G (ContinuousMap.id (GUSuspension A))
      ((collapseInv w).comp (collapse w.smul_base)).1 := by
  let m : C(GUSuspension A, GUSuspension A) :=
    GUSuspension.lift ⟨fun p ↦ GUSuspension.mk p.1 (w.homotopy (1, p.2)), by fun_prop⟩
      (GUSuspension.pole A) (fun _ ↦ GUSuspension.mk_zero _) fun _ ↦ GUSuspension.mk_one _
  have h1 : IsGHomotopic G (ContinuousMap.id (GUSuspension A)) m := by
    refine ⟨GUSuspension.lift₂ ⟨fun p ↦ GUSuspension.mk p.2.1 (w.homotopy (p.1, p.2.2)),
      by fun_prop⟩ (fun b ↦ .const _ (GUSuspension.pole A b)) (fun _ _ ↦ GUSuspension.mk_zero _)
        fun _ _ ↦ GUSuspension.mk_one _, fun g s z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
      · exact congrArg (GUSuspension.mk t) (w.homotopy_smul g s x)
      · rfl
    · rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
      · exact congrArg (GUSuspension.mk t) (w.homotopy_zero x)
      · rfl
    · rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl
  refine h1.trans ⟨GUSuspension.lift₂ (collapseHomotopy w) (fun b ↦ bif b then
    ⟨fun s ↦ GUSuspension.mk (σ s) a₀, by fun_prop⟩ else .const _ (GUSuspension.pole A false))
    (collapseHomotopy_zero w) (collapseHomotopy_one w), fun g s z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact collapseHomotopy_smul w g s t x
    · cases b
      · rfl
      · exact congrArg (GUSuspension.mk (σ s)) (w.smul_base g).symm
  · rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact collapseHomotopy_start w t x
    · cases b
      · rfl
      · change GUSuspension.mk (σ 0) a₀ = _
        rw [unitInterval.symm_zero, GUSuspension.mk_one]
        rfl
  · rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · rfl
    · cases b
      · rfl
      · change GUSuspension.mk (σ 1) a₀ = _
        rw [unitInterval.symm_one, GUSuspension.mk_zero]
        rfl

theorem isGHomotopic_collapse_collapseInv :
    IsGHomotopic G (ContinuousMap.id (GSuspension w.smul_base))
      ((collapse w.smul_base).comp (collapseInv w)).1 := by
  let m : C(GSuspension w.smul_base, GSuspension w.smul_base) :=
    lift w.smul_base ⟨fun p ↦ q w.smul_base p.1 (w.homotopy (1, p.2)), by fun_prop⟩ (pt _)
      fun t a h ↦ (q_eq_pt_iff _).2 (h.imp id fun h ↦
        (congrArg (fun a ↦ w.homotopy (1, a)) h).trans (w.homotopy_base 1))
  have h1 : IsPointedGHomotopic G (pt w.smul_base) (pt w.smul_base) (ContinuousMap.id _) m :=
    isPointedGHomotopic_of_lift w.smul_base
      ⟨fun p ↦ q w.smul_base p.2.1 (w.homotopy (p.1, p.2.2)), by fun_prop⟩
      (fun s t a h ↦ (q_eq_pt_iff _).2 (h.imp id fun h ↦
        (congrArg (fun a ↦ w.homotopy (s, a)) h).trans (w.homotopy_base s)))
      (fun g s t a ↦ congrArg (q _ t) (w.homotopy_smul g s a))
      (fun t a ↦ congrArg (q _ t) (w.homotopy_zero a)) fun _ _ ↦ rfl
  have h2 : IsPointedGHomotopic G (pt w.smul_base) (pt w.smul_base) m
      ((collapse w.smul_base).comp (collapseInv w)).1 := by
    refine isPointedGHomotopic_of_lift w.smul_base
      ((collapse w.smul_base).1.comp (collapseHomotopy w)) ?_
      (fun g s t a ↦ (congrArg (collapse w.smul_base).1 (collapseHomotopy_smul w g s t a)).trans
        ((collapse w.smul_base).2 g _))
      (fun t a ↦ congrArg (collapse w.smul_base).1 (collapseHomotopy_start w t a)) fun _ _ ↦ rfl
    rintro s t a ((rfl | rfl) | rfl)
    · exact congrArg (collapse w.smul_base).1 (collapseHomotopy_zero w s a)
    · exact (congrArg (collapse w.smul_base).1 (collapseHomotopy_one w s a)).trans (q_base _ _)
    · obtain ⟨t', h⟩ := collapseHomotopy_base w s t
      exact (congrArg (collapse w.smul_base).1 h).trans (q_base _ _)
  exact h1.isGHomotopic.trans h2.isGHomotopic

/-- **The reduced and the unreduced suspension have homotopy equivalent fixed sets.** -/
def collapseEquiv (H : Subgroup G) : ContinuousMap.HomotopyEquiv
    (MulAction.fixedPoints H (GUSuspension A)) (MulAction.fixedPoints H (GSuspension w.smul_base))
    where
  toFun := (collapse w.smul_base).fixed H
  invFun := (collapseInv w).fixed H
  left_inv := (IsGHomotopic.fixed (f := ⟨ContinuousMap.id _, fun _ _ ↦ rfl⟩)
    (f' := (collapseInv w).comp (collapse w.smul_base))
    (isGHomotopic_collapseInv_collapse w) H).symm
  right_inv := (IsGHomotopic.fixed (f := ⟨ContinuousMap.id _, fun _ _ ↦ rfl⟩)
    (f' := (collapse w.smul_base).comp (collapseInv w))
    (isGHomotopic_collapse_collapseInv w) H).symm

include w in
/-- If `A^H` is path connected, `(ΣA)^H` is simply connected. -/
theorem simplyConnected_fixedPoints (H : Subgroup G)
    [PathConnectedSpace (MulAction.fixedPoints H A)] :
    SimplyConnectedSpace (MulAction.fixedPoints H (GSuspension w.smul_base)) :=
  have := GUSuspension.simplyConnected_fixedPoints A H
  (collapseEquiv w H).symm.simplyConnectedSpace

/-- The fixed sets of `ΣA` are path connected. -/
theorem pathConnected_fixedPoints (ha : ∀ g : G, g • a₀ = a₀) (H : Subgroup G) :
    PathConnectedSpace (MulAction.fixedPoints H (GSuspension ha)) := by
  let p : MulAction.fixedPoints H (GSuspension ha) := ⟨pt ha, fun _ ↦ rfl⟩
  have h (z : MulAction.fixedPoints H (GSuspension ha)) : Joined p z := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    by_cases hp : q ha t a = pt ha
    · rw [show (⟨q ha t a, hz⟩ : MulAction.fixedPoints H (GSuspension ha)) = p from
        Subtype.ext hp]
    have hx : ∀ h : H, h • a = a := fun h ↦
      (congrArg Prod.snd (q_injOn ha (p := (t, a)) (p' := (t, (h : G) • a)) (hz h).symm hp)).symm
    exact ⟨{
      toFun := fun s ↦ ⟨q ha (s * t) a, fun h ↦ congrArg (q ha _) (hx h)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by
        change q ha (0 * t) a = pt ha
        rw [zero_mul, q_zero])
      target' := Subtype.ext (by
        change q ha (1 * t) a = _
        rw [one_mul]) }⟩
  exact ⟨⟨p⟩, fun z z' ↦ (h z).symm.trans (h z')⟩

end TopComb.GSuspension
