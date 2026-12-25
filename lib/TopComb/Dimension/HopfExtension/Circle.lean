module

public import TopComb.Dimension.HopfExtension.RelativeCochains
public import TopComb.Cech.Bockstein
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Extension of maps into the circle

`HopfExtension.exists_circle_extension`: let `X` be paracompact Hausdorff and `A ⊆ X` closed. If
`Ȟ²(X, A; ℤ) = 0`, then every map from `A` to the circle extends to `X`. The dimension of `X` is not
restricted. This is Hopf's extension theorem for the sphere `S¹`.

For the proof choose a covering `u` indexed by the points of `X` and points `v x` of the circle such
that `f` is close to `v x` on `A ∩ u x`. The arguments of `v y / v x` form a real cochain on the
nerve; its coboundary is `2π c` for an integral cocycle `c` that vanishes on the simplices that meet
`A`. On a finer covering `c` is the coboundary of an integral cochain `b` of the same kind, so
`γ = arg - 2π b` is a cocycle with `v y = v x exp(γ x y)`. With a partition of unity `ρ` the
functions `v x exp(∑ᵧ ρ y γ x y)` agree on the intersections of the covering, and give a map on `X`
that differs from `f` on `A` by the exponential of a real function.
-/

noncomputable section

open Finset Topology
open TopComb.NerveMaps TopComb.AlexanderSpanier

namespace TopComb.HopfExtension

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The real number `arg (w / z)` for two points of the circle. -/
def argDiff (z w : Circle) : ℝ := Complex.arg (w / z : Circle)

theorem mul_exp_argDiff (z w : Circle) : z * Circle.exp (argDiff z w) = w := by
  rw [argDiff, Circle.exp_arg, mul_div_cancel]

theorem argDiff_eq {p z w : Circle} {s t : ℝ} (hz : p = z * Circle.exp s)
    (hw : p = w * Circle.exp t) (hs : |s| < 1 / 2) (ht : |t| < 1 / 2) : argDiff z w = s - t := by
  have h : w / z = Circle.exp (s - t) := by
    rw [Circle.exp_sub, div_eq_div_iff_mul_eq_mul, ← hw, hz, mul_comm]
  rw [argDiff, h]
  have := Real.two_le_pi
  rw [abs_lt] at hs ht
  exact Circle.arg_exp (by linarith) (by linarith)

omit [TopologicalSpace X] in
/-- The coboundary of a function of two variables. -/
theorem coboundary_two {M : Type*} [AddCommGroup M] (φ : X → X → M) (a : Fin 3 → X) :
    coboundary (fun a : Fin 2 → X => φ (a 0) (a 1)) a =
      φ (a 1) (a 2) - φ (a 0) (a 2) + φ (a 0) (a 1) := by
  rw [coboundary, Fin.sum_univ_three]
  change (-1 : ℤ) ^ 0 • φ (a 1) (a 2) + (-1 : ℤ) ^ 1 • φ (a 0) (a 2) +
    (-1 : ℤ) ^ 2 • φ (a 0) (a 1) = _
  simp [sub_eq_add_neg]

/-- A real cochain on pairs `x < y`, extended to all pairs with a sign. -/
def signedPair [LinearOrder X] (β : X → X → ℝ) (x y : X) : ℝ :=
  if x < y then β x y else if y < x then -β y x else 0

omit [TopologicalSpace X] in
theorem signedPair_add [LinearOrder X] {β : X → X → ℝ} {S : Set X}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → β x y + β y z = β x z) {x y z : X}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    signedPair β x y + signedPair β y z = signedPair β x z := by
  have h1 := h x hx y hy z hz
  have h2 := h x hx z hz y hy
  have h3 := h y hy x hx z hz
  have h4 := h y hy z hz x hx
  have h5 := h z hz x hx y hy
  have h6 := h z hz y hy x hx
  unfold signedPair
  grind

omit [TopologicalSpace X] in
theorem mul_exp_signedPair [LinearOrder X] {β : X → X → ℝ} {v : X → Circle}
    (h : ∀ x y, v x * Circle.exp (β x y) = v y) (x y : X) :
    v x * Circle.exp (signedPair β x y) = v y := by
  unfold signedPair
  split_ifs with h1 h2
  · exact h x y
  · rw [Circle.exp_neg, ← h y x, mul_assoc, mul_inv_cancel, mul_one]
  · rw [Circle.exp_zero, mul_one, le_antisymm (not_lt.1 h2) (not_lt.1 h1)]

/-- **Hopf's extension theorem for the circle.** Let `X` be paracompact Hausdorff and `A ⊆ X`
closed. If `Ȟ²(X, A; ℤ) = 0`, then every map from `A` to the circle extends to `X`. -/
theorem exists_circle_extension [ParacompactSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (h : Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} 2))
    (f : C(A, Circle)) : ∃ F : C(X, Circle), ∀ a : A, F a = f a := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  have hπ := Real.two_le_pi
  -- a covering whose members meet `A` in sets with small images
  let N : Set Circle := Circle.centeredArc (1 / 2)
  have hN : IsOpen N := Circle.isOpen_centeredArc _
  have hN1 : (1 : Circle) ∈ N := ⟨0, by simp, Circle.exp_zero⟩
  have hst (x : A) : ∃ t : Set X, IsOpen t ∧ Subtype.val ⁻¹' t = {a : A | f a / f x ∈ N} :=
    isOpen_induced_iff.1 (hN.preimage (f.continuous.div_const (f x)))
  choose t hto hteq using hst
  let u : PointCovering X := ⟨fun x => if h : x ∈ A then t ⟨x, h⟩ else Aᶜ, fun x => by
    by_cases h : x ∈ A
    · simpa only [h, dite_true] using hto ⟨x, h⟩
    · simpa only [h, dite_false] using hA.isOpen_compl, fun x => by
    by_cases h : x ∈ A
    · simp only [h, dite_true]
      have : (⟨x, h⟩ : A) ∈ Subtype.val ⁻¹' t ⟨x, h⟩ := by
        rw [hteq]
        simpa using hN1
      exact this
    · rw [dite_eq_right h]
      exact h⟩
  let v : X → Circle := fun x => if h : x ∈ A then f ⟨x, h⟩ else 1
  have huv (a : A) (x : X) (h : a.1 ∈ u.sets x) :
      ∃ s : ℝ, f a = v x * Circle.exp s ∧ |s| < 1 / 2 := by
    by_cases hx : x ∈ A
    · have ha : a ∈ Subtype.val ⁻¹' t ⟨x, hx⟩ := by
        rw [show u.sets x = t ⟨x, hx⟩ from dite_eq_left hx] at h
        exact h
      rw [hteq] at ha
      obtain ⟨s, hs, hsa⟩ := ha
      refine ⟨s, ?_, hs⟩
      rw [show v x = f ⟨x, hx⟩ from dite_eq_left hx, hsa, mul_div_cancel]
    · rw [show u.sets x = Aᶜ from dite_eq_right hx] at h
      exact (h a.2).elim
  -- the real cochain and the integral cocycle
  let α (a : Fin 2 → X) : ℝ := argDiff (v (a 0)) (v (a 1))
  have hcob (a : Fin 3 → X) : coboundary α a =
      argDiff (v (a 1)) (v (a 2)) - argDiff (v (a 0)) (v (a 2)) + argDiff (v (a 0)) (v (a 1)) :=
    coboundary_two (fun x y => argDiff (v x) (v y)) a
  have hint (a : Fin 3 → X) : ∃ m : ℤ, coboundary α a = m * (2 * Real.pi) := by
    refine Circle.exp_eq_one.1 ?_
    rw [hcob, Circle.exp_add, Circle.exp_sub]
    simp only [argDiff, Circle.exp_arg]
    rw [div_div_div_cancel_left, div_mul_div_cancel, div_self']
  choose c hc using hint
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨u', hu, b, hb, hbA⟩ := relVanishes_of_subsingleton h u c (fun a _ => by
    have h1 := congrFun (coboundary_coboundary α) a
    have h2 : coboundary α = fun a => (c a : ℝ) * (2 * Real.pi) := funext hc
    rw [h2, coboundary] at h1
    have h3 : ((coboundary c a : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
      rw [← show _ = (0 : ℝ) from h1, coboundary, Int.cast_sum, sum_mul]
      exact sum_congr rfl fun j _ => by simp [mul_assoc]
    exact_mod_cast (mul_eq_zero.1 h3).resolve_right h2π) fun a ha => by
      obtain ⟨-, p, hp, hpA⟩ := ha
      have hp' (j : Fin 3) := huv ⟨p, hpA⟩ (a j)
        (Set.mem_iInter₂.1 hp (a j) (mem_image_of_mem a (mem_univ j)))
      choose s hs hs' using hp'
      have h1 := hc a
      rw [hcob, argDiff_eq (hs 1) (hs 2) (hs' 1) (hs' 2),
        argDiff_eq (hs 0) (hs 2) (hs' 0) (hs' 2), argDiff_eq (hs 0) (hs 1) (hs' 0) (hs' 1)] at h1
      have h3 : (c a : ℝ) * (2 * Real.pi) = 0 := by rw [← h1]; ring
      exact_mod_cast (mul_eq_zero.1 h3).resolve_right h2π
  -- the corrected cochain is a cocycle
  let β (x y : X) : ℝ := argDiff (v x) (v y) - b ![x, y] * (2 * Real.pi)
  have hβv (x y : X) : v x * Circle.exp (β x y) = v y := by
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, mul_exp_argDiff]
  let γ := signedPair β
  have hγv := mul_exp_signedPair hβv
  have hγ (p : X) {x y z : X} (hx : p ∈ u'.sets x) (hy : p ∈ u'.sets y) (hz : p ∈ u'.sets z) :
      γ x y + γ y z = γ x z := by
    refine signedPair_add (S := {x | p ∈ u'.sets x}) (fun x hx y hy z hz hxy hyz => ?_) hx hy hz
    have ha : IsTuple u'.nerve ![x, y, z] := by
      refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, univ_nonempty.image _, p,
        Set.mem_iInter₂.2 fun w hw => ?_⟩
      · fin_cases i
        · exact hxy
        · exact hyz
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hw
        fin_cases j
        · exact hx
        · exact hy
        · exact hz
    have h1 := hb _ ha
    have h2 := hc ![x, y, z]
    have h3 : coboundary b ![x, y, z] = b ![y, z] - b ![x, z] + b ![x, y] := by
      refine Eq.trans ?_ (coboundary_two (fun x y => b ![x, y]) ![x, y, z])
      refine congrArg (fun φ => coboundary φ ![x, y, z]) (funext fun a => congrArg b ?_)
      exact funext fun j => by fin_cases j <;> rfl
    rw [← h1, hcob, h3] at h2
    simp only [Matrix.cons_val, Int.cast_add, Int.cast_sub] at h2
    simp only [β]
    linarith
  have hγA (a : A) {x y : X} (hx : a.1 ∈ u'.sets x) (hy : a.1 ∈ u'.sets y) : |γ x y| < 1 := by
    have hβA {x y : X} (hx : a.1 ∈ u'.sets x) (hy : a.1 ∈ u'.sets y) : |β x y| < 1 := by
      obtain ⟨s, hs, hs'⟩ := huv a x (hu x hx)
      obtain ⟨t, ht, ht'⟩ := huv a y (hu y hy)
      have h1 : b ![x, y] = 0 := hbA _ ⟨univ_nonempty.image _, a.1,
        Set.mem_iInter₂.2 fun w hw => by
          obtain ⟨j, -, rfl⟩ := mem_image.1 hw
          fin_cases j
          · exact hx
          · exact hy, a.2⟩
      simp only [β, h1, Int.cast_zero, zero_mul, sub_zero]
      rw [argDiff_eq hs ht hs' ht']
      rw [abs_lt] at *
      constructor <;> linarith
    simp only [γ, signedPair]
    split_ifs
    · exact hβA hx hy
    · rw [abs_neg]
      exact hβA hy hx
    · simp
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ u'.sets u'.isOpen
    fun x _ => Set.mem_iUnion.2 ⟨x, u'.mem x⟩
  have hρu {p y : X} (h : ρ y p ≠ 0) : p ∈ u'.sets y := hρ y (subset_closure h)
  let h (x p : X) : ℝ := ∑ᶠ y, ρ y p • γ x y
  have hhc (x : X) : Continuous (h x) :=
    ρ.continuous_finsum_smul (g := fun y _ => γ x y) fun _ _ _ => continuousAt_const
  have hh {p x : X} (hx : p ∈ u'.sets x) :
      v p * Circle.exp (h p p) = v x * Circle.exp (h x p) := by
    have hs (z : X) : h z p = ∑ y ∈ ρ.finsupport p, ρ y p • γ z y :=
      (ρ.sum_finsupport_smul_eq_finsum (x₀ := p) fun y _ => γ z y).symm
    have h1 : h p p = γ p x + h x p := by
      rw [hs, hs, ← one_smul ℝ (γ p x), ← ρ.sum_finsupport (Set.mem_univ p), sum_smul,
        ← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [← smul_add, hγ p (u'.mem p) hx (hρu ((ρ.mem_finsupport p).1 hy))]
    rw [h1, Circle.exp_add, ← mul_assoc, hγv]
  let F : C(X, Circle) := ⟨fun p => v p * Circle.exp (h p p), continuous_iff_continuousAt.2
    fun x => by
      have h1 : ContinuousAt (fun p => v x * Circle.exp (h x p)) x :=
        (continuous_const.mul (Circle.exp.continuous.comp (hhc x))).continuousAt
      exact h1.congr (Filter.eventuallyEq_of_mem ((u'.isOpen x).mem_nhds (u'.mem x))
        fun p hp => (hh hp).symm)⟩
  -- the difference on `A`
  have hFA (a : A) : ∃ s : ℝ, f a / F a.1 = Circle.exp s ∧ |s| < 1 := by
    have h1 : v a.1 = f a := dite_eq_left a.2
    refine ⟨-h a.1 a.1, ?_, ?_⟩
    · change f a / (v a.1 * Circle.exp (h a.1 a.1)) = _
      rw [h1, Circle.exp_neg, div_mul_cancel_left]
    · have h2 : h a.1 a.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [show h a.1 a.1 = _ from
          (ρ.sum_finsupport_smul_eq_finsum (x₀ := a.1) fun y _ => γ a.1 y).symm]
        refine (convex_Ioo (-1 : ℝ) 1).sum_mem (fun y _ => ρ.nonneg y a.1)
          (ρ.sum_finsupport (Set.mem_univ _)) fun y hy => abs_lt.1 ?_
        exact hγA a (u'.mem a.1) (hρu ((ρ.mem_finsupport a.1).1 hy))
      rw [abs_neg]
      exact abs_lt.2 h2
  let g : C(A, ℝ) := ⟨fun a => argDiff (F a.1) (f a), by
    have h1 : Continuous fun a : A => ((f a / F a.1 : Circle) : ℂ) :=
      continuous_subtype_val.comp (f.continuous.div' (F.continuous.comp continuous_subtype_val))
    refine continuous_iff_continuousAt.2 fun a => (Complex.continuousAt_arg ?_).comp h1.continuousAt
    obtain ⟨s, hs, hs1⟩ := hFA a
    rw [hs, Circle.coe_exp, Complex.mem_slitPlane_iff, Complex.exp_ofReal_mul_I_re]
    rw [abs_lt] at hs1
    exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩
  obtain ⟨T, hT⟩ := g.exists_restrict_eq hA
  refine ⟨⟨fun p => F p * Circle.exp (T p), by fun_prop⟩, fun a => ?_⟩
  have : T a.1 = g a := DFunLike.congr_fun hT a
  change F a.1 * Circle.exp (T a.1) = f a
  rw [this]
  exact mul_exp_argDiff _ _

end TopComb.HopfExtension
