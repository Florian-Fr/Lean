module

public import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.BorelCech.CircleGysin
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orbit spaces of linear circle actions

Let the circle act linearly and isometrically on a finite-dimensional real inner product space `V`
and freely on the nonzero vectors of an invariant subspace `W`. The orbit space of an open ball of
`W` is simply connected, and so is the orbit space of the punctured ball
(`simplyConnectedSpace_orbit_ball`, `simplyConnectedSpace_orbit_punctured`). If `dim W ≥ 3`, the
punctured ball is simply connected; if `dim W ≤ 2`, the circle is transitive on the spheres of `W`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module
open scoped InnerProductSpace

namespace TopComb.SemifreeDisks

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction Circle V]
  [ContinuousSMul Circle V]

/-- The open ball of radius `ε` in an invariant subspace, as a circle space. -/
def ballSub (W : Submodule ℝ V) (hW : ∀ (g : Circle), ∀ v ∈ W, g • v ∈ W)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (ε : ℝ) : SubMulAction Circle V where
  carrier := {v | v ∈ W ∧ ‖v‖ < ε}
  smul_mem' g v hv := ⟨hW g v hv.1, (hiso g v).trans_lt hv.2⟩

/-- The punctured open ball of radius `ε` in an invariant subspace. -/
def puncturedSub (W : Submodule ℝ V) (hW : ∀ (g : Circle), ∀ v ∈ W, g • v ∈ W)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (ε : ℝ) :
    SubMulAction Circle (ballSub W hW hiso ε) where
  carrier := {v | (v : V) ≠ 0}
  smul_mem' g v hv h := hv (by
    have : g • (v : V) = 0 := h
    simpa using congrArg (g⁻¹ • ·) this)

variable (W : Submodule ℝ V) (hW : ∀ (g : Circle), ∀ v ∈ W, g • v ∈ W)
  (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) {ε : ℝ}

/-- The orbits of the circle are connected. -/
theorem isConnected_orbit_circle {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (x : X) : IsConnected (orbit Circle x) :=
  isConnected_range (continuous_id.smul continuous_const)

/-- The orbit space of a ball of a representation is simply connected. -/
theorem simplyConnectedSpace_orbit_ball (hε : 0 < ε) :
    SimplyConnectedSpace (orbitRel.Quotient Circle (ballSub W hW hiso ε)) := by
  let c : Set V := {v | v ∈ W ∧ ‖v‖ < ε}
  have hc : Convex ℝ c := by
    have h : c = (W : Set V) ∩ Metric.ball 0 ε := by
      ext v
      simp [c]
    rw [h]
    exact W.convex.inter (convex_ball 0 ε)
  have h0 : (0 : V) ∈ c := ⟨W.zero_mem, by simpa using hε⟩
  have : ContractibleSpace (ballSub W hW hiso ε) := hc.contractibleSpace ⟨0, h0⟩
  have : SimplyConnectedSpace (ballSub W hW hiso ε) := inferInstance
  exact simplyConnectedSpace_orbitRel_quotient BorelCech.isFiniteDimRealLieGroup_circle
    ⟨⟨0, h0⟩, isConnected_orbit_circle _⟩

omit [ContinuousSMul Circle V] in
include hW in
/-- In a free representation the element `-1` acts as `-1`. -/
theorem neg_one_smul_of_free (hfree : ∀ v ∈ W, v ≠ 0 → ∀ g : Circle, g • v = v → g = 1) {v : V}
    (hv : v ∈ W) : (-1 : Circle) • v = -v := by
  have h1 : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  have h2 : (-1 : Circle) • (v + (-1 : Circle) • v) = v + (-1 : Circle) • v := by
    rw [smul_add, smul_smul, neg_mul_neg, one_mul, one_smul, add_comm]
  by_contra hne
  exact h1 (hfree _ (W.add_mem hv (hW _ _ hv))
    (fun h => hne (eq_neg_of_add_eq_zero_right h)) _ h2)

include hW hiso in
/-- A free circle action on a representation of dimension at most `2` is transitive on the
spheres. -/
theorem exists_smul_eq_of_finrank_le_two [FiniteDimensional ℝ W] (h2 : finrank ℝ W ≤ 2)
    (hfree : ∀ v ∈ W, v ≠ 0 → ∀ g : Circle, g • v = v → g = 1) {v w : V} (hv : v ∈ W) (hw : w ∈ W)
    (hw0 : w ≠ 0) (hvw : ‖v‖ = ‖w‖) : ∃ g : Circle, g • v = w := by
  let w' : W := ⟨w, hw⟩
  have hw' : w' ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  -- A vector `u` of `W` such that the orthogonal complement of `u` in `W` is the line of `w`.
  obtain ⟨u, hu⟩ : ∃ u : W, ∀ x : W, ⟪u, x⟫_ℝ = 0 → x ∈ Submodule.span ℝ {w'} := by
    have hrank : finrank ℝ (Submodule.span ℝ {w'})ᗮ ≤ 1 := by
      have h := (Submodule.span ℝ {w'}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hw'] at h
      omega
    obtain ⟨u, hu⟩ := finrank_le_one_iff.1 hrank
    refine ⟨u, fun x hx => ?_⟩
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {w'})]
    intro y hy
    obtain ⟨c, hc⟩ := hu ⟨y, hy⟩
    have hc' : y = c • (u : W) := (congrArg Subtype.val hc).symm
    rw [hc', inner_smul_left, hx, mul_zero]
  -- The scalar product of `u` with `exp(it) v` vanishes for some `t`.
  let φ : ℝ → ℝ := fun t => ⟪(u : V), Circle.exp t • v⟫_ℝ
  have hφ : Continuous φ :=
    continuous_const.inner ((Circle.exp.continuous).smul continuous_const)
  have hφπ : φ Real.pi = -φ 0 := by
    have : Circle.exp Real.pi = -1 := by ext; simp
    simp only [φ, this, neg_one_smul_of_free W hW hfree hv, inner_neg_right, Circle.exp_zero,
      one_smul]
  obtain ⟨t, ht⟩ : ∃ t, φ t = 0 := by
    rcases le_total (φ 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hφ ⟨0, h⟩ ⟨Real.pi, by rw [hφπ]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hφ ⟨Real.pi, by rw [hφπ]; linarith⟩ ⟨0, h⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hu ⟨Circle.exp t • v, hW _ _ hv⟩ ht)
  have hc' : c • w = Circle.exp t • v := congrArg Subtype.val hc
  have hc1 : |c| = 1 := by
    have h := congrArg norm hc'
    rw [hiso, hvw, norm_smul, Real.norm_eq_abs] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hw0) (h.trans (one_mul _).symm)
  rcases eq_or_eq_neg_of_abs_eq hc1 with rfl | rfl
  · exact ⟨Circle.exp t, by rw [← hc', one_smul]⟩
  · refine ⟨-1 * Circle.exp t, ?_⟩
    rw [mul_smul, ← hc', neg_smul, one_smul, neg_one_smul_of_free W hW hfree (W.neg_mem hw),
      neg_neg]

/-- **The orbit space of a punctured ball** of a free representation `W ≠ 0` of the circle is
simply connected. -/
theorem simplyConnectedSpace_orbit_punctured [FiniteDimensional ℝ W] (hW0 : W ≠ ⊥)
    (hfree : ∀ v ∈ W, v ≠ 0 → ∀ g : Circle, g • v = v → g = 1) (hε : 0 < ε) :
    SimplyConnectedSpace (orbitRel.Quotient Circle (puncturedSub W hW hiso ε)) := by
  obtain ⟨e₀, he₀W, he₀⟩ := W.ne_bot_iff.1 hW0
  let e : V := ‖e₀‖⁻¹ • e₀
  have heW : e ∈ W := W.smul_mem _ he₀W
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he₀)]
  rcases le_or_gt (finrank ℝ W) 2 with h2 | h2
  · -- The circle is transitive on the spheres.
    let f : orbitRel.Quotient Circle (puncturedSub W hW hiso ε) → Ioo 0 ε :=
      Quotient.lift (fun x => ⟨‖(x : V)‖, norm_pos_iff.2 x.2, x.1.2.2⟩) fun a b hab => by
        obtain ⟨g, rfl⟩ := hab
        exact Subtype.ext (hiso g _)
    let k : Ioo 0 ε → orbitRel.Quotient Circle (puncturedSub W hW hiso ε) := fun t =>
      Quotient.mk _ ⟨⟨(t : ℝ) • e, W.smul_mem _ heW, by
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg t.2.1.le]; exact t.2.2⟩,
        smul_ne_zero t.2.1.ne' (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero))⟩
    let E : orbitRel.Quotient Circle (puncturedSub W hW hiso ε) ≃ₜ Ioo 0 ε :=
      { toFun := f
        invFun := k
        left_inv := fun q => by
          induction q using Quotient.inductionOn with | _ x
          obtain ⟨g, hg⟩ := exists_smul_eq_of_finrank_le_two W hW hiso h2 hfree x.1.2.1
            (W.smul_mem ‖(x : V)‖ heW)
            (smul_ne_zero (norm_ne_zero_iff.2 x.2)
              (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)))
            (by rw [norm_smul, he, mul_one, norm_norm])
          exact Quotient.sound ⟨g, Subtype.ext (Subtype.ext hg)⟩
        right_inv := fun t => Subtype.ext (by
          change ‖(t : ℝ) • e‖ = t
          rw [norm_smul, he, mul_one, Real.norm_of_nonneg t.2.1.le])
        continuous_toFun := by
          refine Continuous.quotient_lift ?_ _
          fun_prop
        continuous_invFun := by
          refine continuous_quotient_mk'.comp ?_
          fun_prop }
    have : ContractibleSpace (Ioo 0 ε) :=
      (convex_Ioo 0 ε).contractibleSpace ⟨ε / 2, by constructor <;> linarith⟩
    exact E.toHomotopyEquiv.simplyConnectedSpace
  · have h3 : (2 : Cardinal) < Module.rank ℝ W := by
      rw [← finrank_eq_rank]
      exact_mod_cast h2
    have hs : SimplyConnectedSpace ↥(Metric.ball (0 : W) ε \ {0}) :=
      TauCeti.isSimplyConnected_ball_sdiff_singleton h3 0 hε
    let E : ↥(Metric.ball (0 : W) ε \ {0}) ≃ₜ puncturedSub W hW hiso ε :=
      { toFun := fun x => ⟨⟨(x.1 : V), x.1.2, by simpa using x.2.1⟩,
          fun h => x.2.2 (Subtype.ext h)⟩
        invFun := fun y => ⟨⟨(y : V), y.1.2.1⟩, by simpa using y.1.2.2,
          fun h => y.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : SimplyConnectedSpace (puncturedSub W hW hiso ε) :=
      E.symm.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨x⟩ : Nonempty (puncturedSub W hW hiso ε) := inferInstance
    exact simplyConnectedSpace_orbitRel_quotient BorelCech.isFiniteDimRealLieGroup_circle
      ⟨x, isConnected_orbit_circle _⟩

end TopComb.SemifreeDisks
