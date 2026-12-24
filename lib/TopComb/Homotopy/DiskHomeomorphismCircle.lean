module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-!
# Homeomorphisms of the circle

* `TopComb.circleDegree_comp`: the degree of a composite of circle maps is the product of the
  degrees; hence a homeomorphism of the circle has degree `1` or `-1`
  (`TopComb.circleDegree_homeomorph`).
* `TopComb.exists_circle_isotopy`: a homeomorphism of the circle of degree `1` is isotopic to the
  identity. The isotopy is `e^{ix} ↦ e^{i((1 - s) L(x) + s x)}`, where `L : ℝ → ℝ` is the lift of
  the homeomorphism, a strictly increasing map with `L(x + 2π) = L(x) + 2π`
  (`TopComb.exists_circleHomeomorph_lift`).
-/

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

/-! ### The degree of a composite -/

/-- **The degree of a composite of circle maps** is the product of the degrees. -/
theorem circleDegree_comp (f g : C(Circle, Circle)) :
    (f.comp g).circleDegree = f.circleDegree * g.circleDegree := by
  let p : ℤ → C(Circle, Circle) := fun n => ⟨(· ^ n), continuous_zpow n⟩
  have hp : ∀ n, (p n).circleDegree = n := ContinuousMap.circleDegree_zpow
  have hf : Joined f (p f.circleDegree) := Circle.joined_iff_circleDegree_eq.2 (hp _).symm
  have hg : Joined g (p g.circleDegree) := Circle.joined_iff_circleDegree_eq.2 (hp _).symm
  have h1 : Joined (f.comp g) ((p f.circleDegree).comp g) :=
    hf.map (f := fun u : C(Circle, Circle) => u.comp g) (ContinuousMap.continuous_precomp g)
  have h2 : Joined ((p f.circleDegree).comp g) ((p f.circleDegree).comp (p g.circleDegree)) :=
    hg.map (f := fun u : C(Circle, Circle) => (p f.circleDegree).comp u)
      (ContinuousMap.continuous_postcomp _)
  have h3 : (p f.circleDegree).comp (p g.circleDegree) = p (f.circleDegree * g.circleDegree) :=
    ContinuousMap.ext fun w => by
      change (w ^ g.circleDegree) ^ f.circleDegree = w ^ (f.circleDegree * g.circleDegree)
      rw [mul_comm, zpow_mul]
  rw [(h1.trans h2).circleDegree_eq, h3, hp]

/-- **A homeomorphism of the circle has degree `1` or `-1`.** -/
theorem circleDegree_homeomorph (g : Circle ≃ₜ Circle) :
    (g : C(Circle, Circle)).circleDegree = 1 ∨ (g : C(Circle, Circle)).circleDegree = -1 := by
  refine Int.eq_one_or_neg_one_of_mul_eq_one (v := (g.symm : C(Circle, Circle)).circleDegree) ?_
  rw [← circleDegree_comp, ← ContinuousMap.circleDegree_id]
  exact congrArg _ (ContinuousMap.ext g.apply_symm_apply)

/-! ### The lift of a homeomorphism of degree one -/

/-- **The lift of a homeomorphism `g` of the circle of degree one**: a strictly increasing map
`L : ℝ → ℝ` with `L(x + 2π) = L(x) + 2π` over `g`. -/
theorem exists_circleHomeomorph_lift (g : Circle ≃ₜ Circle)
    (hg : (g : C(Circle, Circle)).circleDegree = 1) :
    ∃ L : C(ℝ, ℝ), StrictMono L ∧ (∀ x, L (x + 2 * Real.pi) = L x + 2 * Real.pi) ∧
      ∀ x, Circle.exp (L x) = g (Circle.exp x) := by
  let f : C(ℝ, Circle) := (g : C(Circle, Circle)).comp Circle.exp
  obtain ⟨L, ⟨hL0, hL⟩, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.arg (f 0)) (Circle.exp_arg _)
  have hLx : ∀ x, Circle.exp (L x) = g (Circle.exp x) := fun x => congrFun hL x
  -- The increment over a period is `2π`.
  have h2 : L (2 * Real.pi) = L 0 + 2 * Real.pi := by
    have := (g : C(Circle, Circle)).sub_eq_circleDegree_mul
      (θ := fun t : I => L (2 * Real.pi * t)) (by fun_prop) fun t => by
        rw [hLx]
        exact congrArg g (by rw [unitToCircle_apply])
    rw [hg, Int.cast_one, one_mul] at this
    simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero] at this
    linarith
  have hper : ∀ x, L (x + 2 * Real.pi) = L x + 2 * Real.pi := by
    let L' : C(ℝ, ℝ) := ⟨fun x => L (x + 2 * Real.pi) - 2 * Real.pi, by fun_prop⟩
    have h' : L' = L := huniq L' ⟨by
      change L (0 + 2 * Real.pi) - 2 * Real.pi = _
      rw [zero_add, h2, add_sub_cancel_right, hL0], funext fun x => by
      change Circle.exp (L (x + 2 * Real.pi) - 2 * Real.pi) = g (Circle.exp x)
      rw [Circle.periodic_exp.sub_eq, hLx, Circle.periodic_exp]⟩
    intro x
    have : L (x + 2 * Real.pi) - 2 * Real.pi = L x := congrFun (congrArg DFunLike.coe h') x
    linarith
  refine ⟨L, ?_, hper, hLx⟩
  have hinj : Function.Injective L := fun x y hxy => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (g.injective (by rw [← hLx, ← hLx, hxy]) :
      Circle.exp x = Circle.exp y)
    have hzz : ∀ (k : ℤ) y, L (y + k * (2 * Real.pi)) = L y + k * (2 * Real.pi) := fun k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ i ih =>
        intro y
        have := hper (y + i * (2 * Real.pi))
        push_cast at ih ⊢
        rw [ih, add_assoc, add_assoc] at this
        rw [add_mul, one_mul, this]
      | pred i ih =>
        intro y
        have := hper (y + (-i - 1) * (2 * Real.pi))
        push_cast at ih ⊢
        rw [add_assoc, show (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -i * (2 * Real.pi) by
          ring, ih] at this
        linarith
    rw [hm, hzz] at hxy
    rw [hm]
    linarith
  rcases L.continuous.strictMono_of_inj hinj with h | h
  · exact h
  · have := h (show (0 : ℝ) < 2 * Real.pi by positivity)
    rw [h2] at this
    linarith [Real.pi_pos]

/-- **A homeomorphism of the circle of degree one is isotopic to the identity.** -/
theorem exists_circle_isotopy (g : Circle ≃ₜ Circle)
    (hg : (g : C(Circle, Circle)).circleDegree = 1) :
    ∃ F : C(I × Circle, Circle), (∀ t, Function.Bijective fun w => F (t, w)) ∧
      (∀ w, F (0, w) = g w) ∧ ∀ w, F (1, w) = w := by
  obtain ⟨L, hL, hper, hLx⟩ := exists_circleHomeomorph_lift g hg
  let H : I × ℝ → ℝ := fun p => (1 - (p.1 : ℝ)) * L p.2 + p.1 * p.2
  have cH : Continuous H := by fun_prop
  have hHper : ∀ t x, H (t, x + 2 * Real.pi) = H (t, x) + 2 * Real.pi := fun t x => by
    simp only [H, hper]
    ring
  have hHz : ∀ t (k : ℤ) x, H (t, x + k * (2 * Real.pi)) = H (t, x) + k * (2 * Real.pi) := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro y
      have := hHper t (y + i * (2 * Real.pi))
      push_cast at ih ⊢
      rw [ih, add_assoc, add_assoc] at this
      rw [add_mul, one_mul, this]
    | pred i ih =>
      intro y
      have := hHper t (y + (-i - 1) * (2 * Real.pi))
      push_cast at ih ⊢
      rw [add_assoc, show (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -i * (2 * Real.pi) by
        ring, ih] at this
      linarith
  have hHm : ∀ t, StrictMono fun x => H (t, x) := fun t x y hxy => by
    have h1 := hL hxy
    have h0 := t.2.1
    have h2 := t.2.2
    simp only [H]
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h (sub_pos.2 hxy), mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 h1).le]
  have hexp : ∀ t {x y : ℝ}, Circle.exp x = Circle.exp y →
      Circle.exp (H (t, x)) = Circle.exp (H (t, y)) := fun t x y hxy => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hxy
    rw [hHz]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hF : ∀ t x, Circle.exp (H (t, Complex.arg (Circle.exp x))) = Circle.exp (H (t, x)) :=
    fun t x => hexp t (Circle.exp_arg _)
  have cF : Continuous fun p : I × Circle => Circle.exp (H (p.1, Complex.arg p.2)) := by
    have hq : IsOpenQuotientMap (Prod.map id Circle.exp : I × ℝ → I × Circle) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
    rw [← hq.isQuotientMap.continuous_iff.symm]
    have : (fun p : I × Circle => Circle.exp (H (p.1, Complex.arg p.2))) ∘
        Prod.map id Circle.exp = fun p : I × ℝ => Circle.exp (H p) := funext fun p => hF p.1 p.2
    rw [this]
    exact Circle.exp.continuous.comp cH
  refine ⟨⟨_, cF⟩, fun t => ⟨fun w w' h => ?_, fun w => ?_⟩, fun w => ?_, fun w => ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    rw [← hHz] at hm
    rw [← Circle.exp_arg w, ← Circle.exp_arg w', (hHm t).injective hm]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  · have hsurj : ∃ x, H (t, x) = Complex.arg w := by
      obtain ⟨m, hm⟩ := exists_int_gt ((Complex.arg w - H (t, 0)) / (2 * Real.pi))
      obtain ⟨l, hl⟩ := exists_int_lt ((Complex.arg w - H (t, 0)) / (2 * Real.pi))
      have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [div_lt_iff₀ h2] at hm
      rw [lt_div_iff₀ h2] at hl
      have h3 := hHz t m 0
      have h4 := hHz t l 0
      exact mem_range_of_exists_le_of_exists_ge
        (cH.comp (continuous_const.prodMk continuous_id)) ⟨0 + l * (2 * Real.pi), by
          change H _ ≤ _
          linarith⟩ ⟨0 + m * (2 * Real.pi), by
          change _ ≤ H _
          linarith⟩
    obtain ⟨x, hx⟩ := hsurj
    exact ⟨Circle.exp x, by
      change Circle.exp (H (t, Complex.arg (Circle.exp x))) = w
      rw [hF, hx, Circle.exp_arg]⟩
  · change Circle.exp (H (0, _)) = _
    simp only [H, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hLx, Circle.exp_arg]
  · change Circle.exp (H (1, _)) = _
    simp only [H, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, Circle.exp_arg]

end TopComb
