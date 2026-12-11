module

public import TopComb.Unknot.Model
public import TopComb.PLMfd.NbhdCompare
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# A PL chart between the cross-polytope and the cube

This file builds a PL homeomorphism `T` from the cross-polytope `crossBall q` (the model of the
standard pairs, `TopComb.Unknot.Pair`) onto the cube `[-1,1]^q = closedBall 0 1` (sup norm, the
consumers' model). It carries the boundary onto the boundary and preserves every coordinate
subspace `coordSub q n`. So it identifies the standard pairs of the two models.

## Main results

* `TopComb.l1Norm_eq_sup'`, `TopComb.norm_eq_sup'`: both norms are maxima of finitely many linear
  functionals, hence PL.
* `TopComb.exists_plCubeChart`: the PL chart `T`, with its PL inverse `T'`;
  `TopComb.exists_plEquiv_crossBall_cube`, its form as a pair map.
* `TopComb.isStdBallPair_iff_cube`: standard ball pairs are the pairs PL homeomorphic to
  `([-1,1]^q, [-1,1]^n × 0)`.

## Route

Both norms are PL and vanish exactly at `0`. The relative comparison of small sublevel sets
(`TopComb.eventually_exists_sublevel_equiv_rel`) gives, for small `ε`, a PL homeomorphism
`Φ` of the box `[-2,2]^q` carrying `{‖x‖₁ ≤ ε}` onto `{‖x‖ ≤ ε}` (and `<` onto `<`), and preserving
each `[-2,2]^q ∩ coordSub q n`. Rescaling by `ε` gives `T`. No pseudo-radial projection is built
by hand.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1
  (pseudo-radial projection), Ch. 3 (uniqueness of small neighbourhoods).
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb

variable {q : ℕ}

/-! ### The norms are PL -/

theorem l1Norm_eq_sup' (x : Fin q → ℝ) :
    l1Norm x = (Finset.univ : Finset (Fin q → Bool)).sup' Finset.univ_nonempty
      fun ε => signLinear ε x := by
  apply le_antisymm
  · refine le_of_eq_of_le ?_ (Finset.le_sup' (fun ε => signLinear ε x)
      (Finset.mem_univ fun i => decide (0 ≤ x i)))
    simp only [signLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, l1Norm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ x i
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (not_le.1 hi)]
  · refine Finset.sup'_le _ _ fun ε _ => ?_
    simp only [signLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, l1Norm]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _

/-- The functionals `0` and `±xᵢ`, whose maximum is the sup norm. -/
def supFunctional : Option (Fin q × Bool) → (Fin q → ℝ) →ᴬ[ℝ] ℝ
  | none => 0
  | some (i, b) => ((if b then (1 : ℝ) else -1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).toContinuousAffineMap

theorem supFunctional_some (i : Fin q) (b : Bool) (x : Fin q → ℝ) :
    supFunctional (some (i, b)) x = (if b then (1 : ℝ) else -1) * x i := by
  cases b <;> simp [supFunctional]

theorem norm_eq_sup' (x : Fin q → ℝ) :
    ‖x‖ = (Finset.univ : Finset (Option (Fin q × Bool))).sup' Finset.univ_nonempty
      fun j => supFunctional j x := by
  apply le_antisymm
  · have h0 : 0 ≤ (Finset.univ : Finset (Option (Fin q × Bool))).sup' Finset.univ_nonempty
        fun j => supFunctional j x :=
      le_of_eq_of_le (by simp [supFunctional]) (Finset.le_sup' (fun j => supFunctional j x)
        (Finset.mem_univ none))
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
    rw [Real.norm_eq_abs]
    rcases le_total 0 (x i) with hi | hi
    · refine le_of_eq_of_le ?_ (Finset.le_sup' (fun j => supFunctional j x)
        (Finset.mem_univ (some (i, true))))
      rw [supFunctional_some, abs_of_nonneg hi]
      simp
    · refine le_of_eq_of_le ?_ (Finset.le_sup' (fun j => supFunctional j x)
        (Finset.mem_univ (some (i, false))))
      rw [supFunctional_some, abs_of_nonpos hi]
      simp
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rcases j with _ | ⟨i, b⟩
    · simp [supFunctional]
    · rw [supFunctional_some]
      refine le_trans ?_ ((Real.norm_eq_abs (x i)).symm.trans_le (norm_le_pi_norm x i))
      cases b
      · simpa using neg_le_abs (x i)
      · simpa using le_abs_self (x i)

theorem isPLOn_l1Norm (s : Set (Fin q → ℝ)) : TauCeti.IsPLOn (l1Norm : (Fin q → ℝ) → ℝ) s := by
  have h := isPiecewiseAffineOn_supAffine (E := Fin q → ℝ) Finset.univ Finset.univ_nonempty
    fun ε => (signLinear ε).toContinuousAffineMap
  refine (h.isPLOn.mono (subset_univ s)).congr fun x _ => ?_
  rw [l1Norm_eq_sup']
  rfl

theorem isPLOn_norm (s : Set (Fin q → ℝ)) : TauCeti.IsPLOn (fun x : Fin q → ℝ => ‖x‖) s := by
  have h := isPiecewiseAffineOn_supAffine (E := Fin q → ℝ) Finset.univ Finset.univ_nonempty
    fun j : Option (Fin q × Bool) => supFunctional j
  exact (h.isPLOn.mono (subset_univ s)).congr fun x _ => norm_eq_sup' x

/-! ### Coordinate subspaces are convex polyhedra -/

theorem isConvexPolyhedron_coordSub (q n : ℕ) : IsConvexPolyhedron (coordSub q n) := by
  let g : {i : Fin q // n ≤ (i : ℕ)} × Bool → (Fin q → ℝ) →ᴬ[ℝ] ℝ := fun p =>
    ((if p.2 then (1 : ℝ) else -1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) p.1.1).toContinuousAffineMap
  have : coordSub q n = {x | ∀ p, g p x ≤ 0} := by
    ext x
    simp only [coordSub, mem_ofPred_eq, g]
    constructor
    · rintro h ⟨⟨i, hi⟩, b⟩
      cases b <;> simp [h i hi]
    · intro h i hi
      have h1 := h ⟨⟨i, hi⟩, true⟩
      have h2 := h ⟨⟨i, hi⟩, false⟩
      simp at h1 h2
      linarith
  rw [this]
  exact isConvexPolyhedron_setOf_forall g

/-! ### The chart -/

/-- **The PL chart between the cross-polytope and the cube.** A PL homeomorphism `T` of
`crossBall q` onto `[-1,1]^q`, with PL inverse `T'`, carrying `crossSphere q` onto the unit sphere
and preserving every coordinate subspace `coordSub q n`. -/
theorem exists_plCubeChart (q : ℕ) :
    ∃ T T' : (Fin q → ℝ) → Fin q → ℝ,
      TauCeti.IsPLOn T (crossBall q) ∧ TauCeti.IsPLOn T' (closedBall 0 1) ∧
      MapsTo T (crossBall q) (closedBall 0 1) ∧ MapsTo T' (closedBall 0 1) (crossBall q) ∧
      LeftInvOn T' T (crossBall q) ∧ LeftInvOn T T' (closedBall 0 1) ∧
      (∀ x ∈ crossBall q, T x ∈ sphere (0 : Fin q → ℝ) 1 ↔ x ∈ crossSphere q) ∧
      ∀ n, ∀ x ∈ crossBall q, T x ∈ coordSub q n ↔ x ∈ coordSub q n := by
  set P : Set (Fin q → ℝ) := closedBall 0 2 with hPdef
  have hPcell : IsConvexCell P := by
    refine ⟨?_, isCompact_closedBall 0 2⟩
    have : P = {x | ∀ j : Option (Fin q × Bool), supFunctional j x - 2 ≤ 0} := by
      ext x
      simp only [hPdef, mem_closedBall_zero_iff, mem_ofPred_eq, sub_nonpos]
      rw [norm_eq_sup', Finset.sup'_le_iff]
      simp
    rw [this]
    exact isConvexPolyhedron_setOf_forall fun j =>
      supFunctional j - ContinuousAffineMap.const ℝ (Fin q → ℝ) 2
  have hP := hPcell.isCompactPolyhedron
  have hV : ∀ n : Fin (q + 1), IsCompactPolyhedron (P ∩ coordSub q n) := fun n =>
    (hPcell.inter (isConvexPolyhedron_coordSub q n)).isCompactPolyhedron
  have hev := eventually_exists_sublevel_equiv_rel hP (isPLOn_l1Norm P) (isPLOn_norm P)
    (fun x _ => l1Norm_nonneg x) (fun x _ => norm_nonneg x)
    (fun x _ => by rw [l1Norm_eq_zero_iff, norm_eq_zero]) hV (fun _ => inter_subset_left)
  obtain ⟨ε, ⟨Φ, Ψ, hΦ, hΨ, hΦm, hΨm, hΨΦ, hΦΨ, hlev, hsub⟩, hε0, hε1⟩ :=
    (hev.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))).exists
  have hε0 : 0 < ε := hε0
  have hεne : ε ≠ 0 := hε0.ne'
  -- scaling by `ε` carries both unit balls into `P`
  have hscaleB : ∀ x ∈ crossBall q, ε • x ∈ P := fun x hx => by
    rw [hPdef, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have := (norm_le_l1Norm x).trans hx
    nlinarith [norm_nonneg x]
  have hscaleC : ∀ z ∈ closedBall (0 : Fin q → ℝ) 1, ε • z ∈ P := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [hPdef, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    nlinarith [norm_nonneg z]
  have hl1s : ∀ x : Fin q → ℝ, l1Norm (ε • x) = ε * l1Norm x := fun x => by
    rw [l1Norm_smul, abs_of_pos hε0]
  have hnorms : ∀ x : Fin q → ℝ, ‖ε⁻¹ • x‖ = ε⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε0)]
  set T : (Fin q → ℝ) → Fin q → ℝ := fun x => ε⁻¹ • Φ (ε • x) with hT
  set T' : (Fin q → ℝ) → Fin q → ℝ := fun z => ε⁻¹ • Ψ (ε • z) with hT'
  have hsmulPL : ∀ (c : ℝ) (s : Set (Fin q → ℝ)), TauCeti.IsPLOn (fun x : Fin q → ℝ => c • x) s :=
    fun c s => isPLOn_continuousAffineMap
      (c • ContinuousLinearMap.id ℝ (Fin q → ℝ)).toContinuousAffineMap s
  refine ⟨T, T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsmulPL ε⁻¹ univ).comp (hΦ.comp (hsmulPL ε _) hscaleB) (fun _ _ => mem_univ _)
  · exact (hsmulPL ε⁻¹ univ).comp (hΨ.comp (hsmulPL ε _) hscaleC) (fun _ _ => mem_univ _)
  · intro x hx
    have h1 : l1Norm (ε • x) ≤ ε := by rw [hl1s]; nlinarith [mem_crossBall.1 hx]
    have h2 := ((hlev _ (hscaleB x hx)).1).1 h1
    rw [mem_closedBall_zero_iff, hT]
    simp only
    rw [hnorms]
    rw [inv_mul_le_iff₀ hε0, mul_one]
    exact h2
  · intro z hz
    have hw := hΨm (hscaleC z hz)
    have hΦw : Φ (Ψ (ε • z)) = ε • z := hΦΨ (hscaleC z hz)
    have h2 : ‖Φ (Ψ (ε • z))‖ ≤ ε := by
      rw [hΦw, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]
    have h1 := ((hlev _ hw).1).2 h2
    rw [mem_crossBall, hT']
    simp only
    rw [l1Norm_smul, abs_of_pos (inv_pos.2 hε0), inv_mul_le_iff₀ hε0, mul_one]
    exact h1
  · intro x hx
    simp only [hT, hT']
    rw [smul_smul, mul_inv_cancel₀ hεne, one_smul, hΨΦ (hscaleB x hx), smul_smul,
      inv_mul_cancel₀ hεne, one_smul]
  · intro z hz
    simp only [hT, hT']
    rw [smul_smul, mul_inv_cancel₀ hεne, one_smul, hΦΨ (hscaleC z hz), smul_smul,
      inv_mul_cancel₀ hεne, one_smul]
  · intro x hx
    have hle := (hlev _ (hscaleB x hx)).1
    have hlt := (hlev _ (hscaleB x hx)).2
    rw [mem_sphere_zero_iff_norm, hT]
    simp only
    rw [hnorms, mem_crossSphere]
    constructor
    · intro h
      have hn : ‖Φ (ε • x)‖ = ε := by
        field_simp at h
        linarith
      have h1 : l1Norm (ε • x) ≤ ε := hle.2 hn.le
      have h2 : ¬ l1Norm (ε • x) < ε := fun h' => absurd (hlt.1 h') (by rw [hn]; exact lt_irrefl _)
      rw [hl1s] at h1 h2
      have : ε * l1Norm x = ε := le_antisymm h1 (not_lt.1 h2)
      have := mul_left_cancel₀ hεne (this.trans (mul_one ε).symm)
      exact this
    · intro h
      have h1 : l1Norm (ε • x) = ε := by rw [hl1s, h, mul_one]
      have h2 : ‖Φ (ε • x)‖ ≤ ε := hle.1 h1.le
      have h3 : ¬ ‖Φ (ε • x)‖ < ε := fun h' => absurd (hlt.2 h') (by rw [h1]; exact lt_irrefl _)
      have : ‖Φ (ε • x)‖ = ε := le_antisymm h2 (not_lt.1 h3)
      rw [this, inv_mul_cancel₀ hεne]
  · intro n x hx
    by_cases hnq : n ≤ q
    · have h := hsub ⟨n, Nat.lt_succ_of_le hnq⟩ _ (hscaleB x hx)
      simp only at h
      have hΦP : Φ (ε • x) ∈ P := hΦm (hscaleB x hx)
      rw [hT]
      simp only
      constructor
      · intro hT1
        have h3 : Φ (ε • x) ∈ coordSub q n := by
          have := smul_mem_coordSub ε hT1
          rwa [smul_smul, mul_inv_cancel₀ hεne, one_smul] at this
        have h4 := (h.1 ⟨hΦP, h3⟩).2
        have := smul_mem_coordSub ε⁻¹ h4
        rwa [smul_smul, inv_mul_cancel₀ hεne, one_smul] at this
      · intro hx'
        exact smul_mem_coordSub _ (h.2 ⟨hscaleB x hx, smul_mem_coordSub ε hx'⟩).2
    · rw [coordSub_of_le (by omega)]
      simp

/-- The PL chart as a PL homeomorphism of pairs. -/
theorem exists_plEquiv_crossBall_cube (q : ℕ) :
    ∃ e : PLEquiv (crossBall q) (closedBall (0 : Fin q → ℝ) 1),
      (∀ n, e.MapsPair (coordSub q n) (coordSub q n)) ∧
      e.MapsPair (crossSphere q) (sphere (0 : Fin q → ℝ) 1) := by
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', hTS, hTL⟩ := exists_plCubeChart q
  let e := PLEquiv.ofInverse T T' hT hT' hTm hT'm hT'T hTT'
  exact ⟨e, fun n x => hTL n x x.2, fun x => hTS x x.2⟩

section Std

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Standard ball pairs in the cube model**: `(B, D)` is standard iff it is PL homeomorphic, as
a pair, to `([-1,1]^q, [-1,1]^n × 0)`. -/
theorem isStdBallPair_iff_cube {q n : ℕ} {B D : Set E} :
    IsStdBallPair q n B D ↔
      n ≤ q ∧ D ⊆ B ∧ PairPLHomeomorphic (closedBall (0 : Fin q → ℝ) 1) (coordSub q n) B D := by
  obtain ⟨e, he, -⟩ := exists_plEquiv_crossBall_cube q
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, PairPLHomeomorphic.trans (PairPLHomeomorphic.symm ⟨e, he n⟩) h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, PairPLHomeomorphic.trans ⟨e, he n⟩ h3⟩

end Std

end TopComb
