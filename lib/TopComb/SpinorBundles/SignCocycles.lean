module

public import TopComb.SpinorBundles.CliffordModules
public import TopComb.AlexanderSpanier.Cohomology
public import Mathlib.Order.Filter.SmallSets

/-!
# The sign cocycles of a family of Clifford modules

Let `M` be a graded irreducible Clifford module of `E` in the algebra `A`, and let `c x : V → A`,
`x ∈ X`, be a family of maps that are, for each `x`, the Clifford multiplication `γ` composed with a
coisometry `V → E`. The family need not be continuous in `x`. A *chart* at a point `x₀` consists of
a continuous family `m` and unitary elements `B x` with `B x c x(w) = m x(w) B x`; the elements
`B x` need not depend continuously on `x`.

For points `x`, `y` near each other the unitary elements that almost intertwine `c y` with `c x` are
determined up to a sign and a small distance (`TopComb.CliffordRep.exists_sign`). The signs are the
values of two Alexander–Spanier cocycles with coefficients in `ℤ/2`, one of degree 1 for the
grading, one of degree 2 for the products.

* `TopComb.CliffordRep.exists_connection`: if the restriction from `X` to a subset `P` is injective
  in the second Alexander–Spanier cohomology with coefficients in `ℤ/2`, and the family has a chart
  over all of `P`, then there are unitary elements `a x y` that almost intertwine `c y` with `c x`
  and for which `a x y * a y z` is near `a x z`, for all `x`, `y`, `z` near each other;
* `TopComb.CliffordRep.exists_degree`: the same for the first cohomology and the degrees of the
  elements of the charts.
-/

@[expose] public section

noncomputable section

open Topology Module Filter
open scoped RealInnerProductSpace

namespace TopComb

open ZMod2

/-! ### Cocycles with values in `ℤ/2` -/

namespace AlexanderSpanier

variable {X : Type*} [TopologicalSpace X]

/-- A property of the pairs and triples of small sets gives a property near the diagonal. -/
theorem eventually_of_smallSets {n : ℕ} {x : X} {p : (Fin n → X) → Prop}
    (h : ∀ᶠ U in (𝓝 x).smallSets, ∀ v : Fin n → X, (∀ i, v i ∈ U) → p v) :
    ∀ᶠ v in 𝓝 (fun _ : Fin n ↦ x), p v := by
  obtain ⟨s, hs, h⟩ := eventually_smallSets.1 h
  obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.1 hs
  exact eventually_diagonal_iff.2 ⟨U, hUo, hx, h U hU⟩

theorem smallSets_of_eventually {n : ℕ} {x : X} {p : (Fin n → X) → Prop}
    (h : ∀ᶠ v in 𝓝 (fun _ : Fin n ↦ x), p v) :
    ∀ᶠ U in (𝓝 x).smallSets, ∀ v : Fin n → X, (∀ i, v i ∈ U) → p v := by
  obtain ⟨U, hUo, hx, h⟩ := eventually_diagonal_iff.1 h
  exact eventually_smallSets.2 ⟨U, hUo.mem_nhds hx, fun t ht v hv ↦ h v fun i ↦ ht (hv i)⟩

/-- A function that is a coboundary near each point of the diagonal is a cocycle. -/
theorem isCocycle_of_local {M : Type*} [AddCommGroup M] {n : ℕ} {φ : (Fin (n + 1) → X) → M}
    (h : ∀ x, ∃ ψ : (Fin n → X) → M, φ =ᶠ[𝓝 fun _ ↦ x] coboundary ψ) : IsCocycle φ := fun x ↦ by
  obtain ⟨ψ, hψ⟩ := h x
  filter_upwards [coboundary_eventuallyEq hψ] with v hv
  rw [hv, coboundary_coboundary]
  rfl

/-- The inclusion of a subset. -/
def incl (P : Set X) : C(P, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- If the restriction to `P` is injective in cohomology, a cocycle that is a coboundary on `P` is
a coboundary. -/
theorem isCoboundary_of_injective {n : ℕ} {P : Set X} {φ : (Fin (n + 1) → X) → ZMod 2}
    (hP : Function.Injective (map (M := ZMod 2) (n := n) (ZMod 2) (incl P))) (h : IsCocycle φ)
    (h' : IsCoboundary (pull (incl P) φ)) : IsCoboundary φ :=
  cls_eq_zero_iff (ZMod 2) (hφ := h) |>.1 <| hP <| by
    rw [map_zero]
    exact cls_eq_zero_iff (ZMod 2) (hφ := h.pull (incl P).continuous) |>.2 h'

omit [TopologicalSpace X] in
theorem coboundary_two (φ : (Fin 1 → X) → ZMod 2) (v : Fin 2 → X) :
    coboundary φ v = φ (fun _ ↦ v 0) + φ fun _ ↦ v 1 := by
  have h0 : v ∘ (0 : Fin 2).succAbove = fun _ ↦ v 1 := funext fun i ↦ by
    rw [Subsingleton.elim i 0]; rfl
  have h1 : v ∘ (1 : Fin 2).succAbove = fun _ ↦ v 0 := funext fun i ↦ by
    rw [Subsingleton.elim i 0]; rfl
  rw [coboundary, Fin.sum_univ_two, h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, CharTwo.neg_eq, add_comm]

omit [TopologicalSpace X] in
theorem coboundary_three (φ : (Fin 2 → X) → ZMod 2) (v : Fin 3 → X) :
    coboundary φ v = φ ![v 0, v 1] + φ ![v 1, v 2] + φ ![v 0, v 2] := by
  have h0 : v ∘ (0 : Fin 3).succAbove = ![v 1, v 2] := funext fun i ↦ by fin_cases i <;> rfl
  have h1 : v ∘ (1 : Fin 3).succAbove = ![v 0, v 2] := funext fun i ↦ by fin_cases i <;> rfl
  have h2 : v ∘ (2 : Fin 3).succAbove = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [coboundary, Fin.sum_univ_three, h0, h1, h2, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_smul, neg_one_smul, CharTwo.neg_eq, neg_one_sq, one_smul]
  abel

end AlexanderSpanier

namespace CliffordRep

open AlexanderSpanier

variable {E A V X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedRing A]
  [NormedAlgebra ℝ A] [StarRing A] (M : CliffordRep E A) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Norm estimates -/

omit [StarRing A] in
theorem norm_sgn_smul (t : ZMod 2) (B : A) : ‖sgn t • B‖ = ‖B‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]

omit [StarRing A] in
theorem sgn_smul_sgn_smul (t : ZMod 2) (B : A) : sgn t • sgn t • B = B := by
  rw [smul_smul, sgn_mul_self, one_smul]

omit [StarRing A] in
/-- Moving a sign to the other side of a difference. -/
theorem norm_sub_sgn_smul (t : ZMod 2) (B C : A) : ‖B - sgn t • C‖ = ‖sgn t • B - C‖ := by
  rw [← norm_sgn_smul t (B - sgn t • C), smul_sub, sgn_smul_sgn_smul]

omit [NormedAlgebra ℝ A] [StarRing A] in
theorem norm_mul_sub_mul_le {B B' C C' : A} (hB : ‖B'‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖B * C - B' * C'‖ ≤ ‖B - B'‖ + ‖C - C'‖ := by
  have h : B * C - B' * C' = (B - B') * C + B' * (C - C') := by
    rw [sub_mul, mul_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hC)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hB)

/-- The sign `t` for which `B` is near `(-1)ᵗ C`, if there is one. -/
def signOf (B C : A) : ZMod 2 := if ‖B - C‖ < 1 / 2 then 0 else 1

omit [StarRing A] in
theorem signOf_eq {B C : A} {t : ZMod 2} (hC : ‖C‖ = 1) (h : ‖B - sgn t • C‖ < 1 / 2) :
    signOf B C = t := by
  rcases eq_zero_or_eq_one t with rfl | rfl
  · rw [sgn_zero, one_smul] at h
    exact ite_eq_left h
  · refine ite_eq_right fun h' ↦ ?_
    rw [sgn_one, neg_one_smul, sub_neg_eq_add] at h
    have h1 : (2 : ℝ) • C = (B + C) - (B - C) := by rw [two_smul]; abel
    have h2 := norm_sub_le (B + C) (B - C)
    rw [← h1, norm_smul, hC, Real.norm_two] at h2
    linarith

variable [CStarRing A] [Nontrivial A]

omit [NormedAlgebra ℝ A] in
theorem norm_unitary {B : A} (h : B ∈ unitary A) : ‖B‖ = 1 := CStarRing.norm_of_mem_unitary h

omit [CStarRing A] [Nontrivial A] in
theorem sgn_smul_mem_unitary (t : ZMod 2) {B : A} (h : B ∈ unitary A) :
    sgn t • B ∈ unitary A := by
  rcases eq_zero_or_eq_one t with rfl | rfl
  · rwa [sgn_zero, one_smul]
  · rw [sgn_one, neg_one_smul, Unitary.mem_iff, star_neg, neg_mul_neg, neg_mul_neg]
    exact Unitary.mem_iff.1 h

/-! ### Almost intertwining elements -/

/-- `B` almost intertwines `c'` with `c`, up to `ε`. -/
def Near (ε : ℝ) (c c' : V →L[ℝ] A) (B : A) : Prop :=
  B ∈ unitary A ∧ ∀ w, ‖B * c' w - c w * B‖ ≤ ε * ‖w‖

/-- The map `c : V → A` is the Clifford multiplication, composed with a coisometry `V → E`. -/
def Spans (c : V →L[ℝ] A) : Prop := ∀ v, ∃ w, ‖w‖ = ‖v‖ ∧ c w = M.gam v

section Proper

variable [ProperSpace A] [StarModule ℝ A]

/-- A bound for commutators, for the distance `1/16` from `1` or `-1`. -/
def eps : ℝ := (M.exists_near_one (δ := 1 / 16) (by norm_num)).choose

theorem eps_pos : 0 < M.eps := (M.exists_near_one (δ := 1 / 16) (by norm_num)).choose_spec.1

variable {M}

omit [Nontrivial A] [ProperSpace A] [StarModule ℝ A] in
/-- Products of almost intertwining elements almost commute with the Clifford multiplication. -/
theorem commutator_le {ε ε' : ℝ} {c c' : V →L[ℝ] A} (hc : M.Spans c') {B B' : A}
    (hB : Near ε c c' B) (hB' : Near ε' c c' B') (v : E) :
    ‖star B * B' * M.gam v - M.gam v * (star B * B')‖ ≤ (ε + ε') * ‖v‖ := by
  obtain ⟨w, hw, hcw⟩ := hc v
  have hs := Unitary.star_mem hB.1
  have h : star B * B' * M.gam v - M.gam v * (star B * B') =
      star B * (B' * c' w - c w * B') - star B * (B * c' w - c w * B) * star B * B' := by
    have h1 := Unitary.star_mul_self_of_mem hB.1
    have h2 := Unitary.mul_star_self_of_mem hB.1
    rw [← hcw, mul_sub, mul_sub, sub_mul, sub_mul, ← mul_assoc (star B) B, h1, one_mul,
      mul_assoc (star B) (c w * B), mul_assoc (c w) B, h2, mul_one]
    simp only [mul_assoc]
    abel
  rw [h, ← hw, add_comm, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [CStarRing.norm_mem_unitary_mul _ hs]
    exact hB'.2 w
  · rw [CStarRing.norm_mul_mem_unitary _ hB'.1, CStarRing.norm_mul_mem_unitary _ hs,
      CStarRing.norm_mem_unitary_mul _ hs]
    exact hB.2 w

/-- **Two almost intertwining elements agree up to a sign and a small distance.** -/
theorem exists_sign {ε ε' : ℝ} {c c' : V →L[ℝ] A} (hc : M.Spans c') {B B' : A}
    (hB : Near ε c c' B) (hB' : Near ε' c c' B') (hε : ε + ε' ≤ M.eps) :
    ∃ t, ‖B' - sgn t • B‖ < 1 / 16 := by
  obtain ⟨t, ht⟩ := (M.exists_near_one (δ := 1 / 16) (by norm_num)).choose_spec.2 (star B * B')
    (mul_mem (Unitary.star_mem hB.1) hB'.1) fun v ↦ (commutator_le hc hB hB' v).trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg v))
  refine ⟨t, ?_⟩
  rwa [← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hB.1), mul_sub, mul_smul_comm,
    Unitary.star_mul_self_of_mem hB.1]

/-! ### Charts -/

variable [TopologicalSpace X]

/-- **Charts of a family** `c` at a point `x₀`: a family `m`, continuous at `x₀`, and unitary
elements `B x` with `B x c x(w) = m x(w) B x` near `x₀`. -/
structure IsChart (c m : X → V →L[ℝ] A) (B : X → A) (x₀ : X) : Prop where
  continuousAt : ContinuousAt m x₀
  mem_unitary : ∀ᶠ x in 𝓝 x₀, B x ∈ unitary A
  mul_eq : ∀ᶠ x in 𝓝 x₀, ∀ w, B x * c x w = m x w * B x

variable {c m : X → V →L[ℝ] A} {B : X → A} {x₀ : X}

theorem smallSets_forall {p : X → Prop} (h : ∀ᶠ x in 𝓝 x₀, p x) :
    ∀ᶠ U in (𝓝 x₀).smallSets, ∀ x ∈ U, p x := by
  rwa [eventually_smallSets_forall]

omit [Nontrivial A] [ProperSpace A] [StarModule ℝ A] in
/-- The products `B x^* B y` of a chart almost intertwine `c y` with `c x`. -/
theorem IsChart.near (h : IsChart c m B x₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U in (𝓝 x₀).smallSets, ∀ x ∈ U, ∀ y ∈ U, Near ε (c x) (c y) (star (B x) * B y) := by
  have h1 : ∀ᶠ x in 𝓝 x₀, dist (m x) (m x₀) < ε / 2 :=
    h.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [smallSets_forall h1, smallSets_forall h.mem_unitary,
    smallSets_forall h.mul_eq] with U h1 h2 h3 x hx y hy
  refine ⟨mul_mem (Unitary.star_mem (h2 x hx)) (h2 y hy), fun w ↦ ?_⟩
  have h4 : c x w * star (B x) = star (B x) * m x w := by
    calc c x w * star (B x) = star (B x) * (B x * c x w) * star (B x) := by
          rw [← mul_assoc, Unitary.star_mul_self_of_mem (h2 x hx), one_mul]
      _ = star (B x) * m x w := by
          rw [h3 x hx, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (h2 x hx), mul_one]
  have h5 : star (B x) * B y * c y w - c x w * (star (B x) * B y) =
      star (B x) * ((m y - m x) w) * B y := by
    rw [mul_assoc, h3 y hy, ← mul_assoc (c x w), h4, _root_.sub_apply, mul_sub,
      sub_mul, mul_assoc, mul_assoc]
  rw [h5, CStarRing.norm_mul_mem_unitary _ (h2 y hy),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (h2 x hx))]
  refine ((m y - m x).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  rw [← dist_eq_norm]
  have := dist_triangle_right (m y) (m x) (m x₀)
  linarith [h1 x hx, h1 y hy]

/-! ### The signs of the products -/

variable (M) in
/-- A chosen unitary element that almost intertwines `c'` with `c`, or `1` if there is none. -/
def conn (c c' : V →L[ℝ] A) : A :=
  open Classical in if h : ∃ B, Near (M.eps / 2) c c' B then h.choose else 1

theorem near_conn {c c' : V →L[ℝ] A} (h : ∃ B, Near (M.eps / 2) c c' B) :
    Near (M.eps / 2) c c' (M.conn c c') := by
  rw [conn, dite_eq_left h]
  exact h.choose_spec

theorem conn_mem_unitary (c c' : V →L[ℝ] A) : M.conn c c' ∈ unitary A := by
  by_cases h : ∃ B, Near (M.eps / 2) c c' B
  · exact (near_conn h).1
  · rw [conn, dite_eq_right h]
    exact one_mem _

theorem IsChart.conn (h : IsChart c m B x₀) (hc : ∀ x, M.Spans (c x)) :
    ∀ᶠ U in (𝓝 x₀).smallSets, ∀ x ∈ U, ∀ y ∈ U, Near (M.eps / 2) (c x) (c y) (M.conn (c x) (c y)) ∧
      ∃ t, ‖M.conn (c x) (c y) - sgn t • (star (B x) * B y)‖ < 1 / 16 := by
  filter_upwards [h.near (half_pos M.eps_pos)] with U h1 x hx y hy
  have h2 := near_conn ⟨_, h1 x hx y hy⟩
  exact ⟨h2, exists_sign (hc y) (h1 x hx y hy) h2 (add_halves _).le⟩

variable (M c) in
/-- The sign of the product of two chosen elements. -/
def signCocycle (v : Fin 3 → X) : ZMod 2 :=
  signOf (M.conn (c (v 0)) (c (v 1)) * M.conn (c (v 1)) (c (v 2))) (M.conn (c (v 0)) (c (v 2)))

variable (M c B) in
/-- The sign of the chosen element relative to a chart. -/
def signCochain (v : Fin 2 → X) : ZMod 2 :=
  signOf (M.conn (c (v 0)) (c (v 1))) (star (B (v 0)) * B (v 1))

/-- **Near a chart the signs of the products are a coboundary.** -/
theorem IsChart.signCocycle (h : IsChart c m B x₀) (hc : ∀ x, M.Spans (c x)) :
    ∀ᶠ U in (𝓝 x₀).smallSets, ∀ v : Fin 3 → X, (∀ i, v i ∈ U) →
      M.signCocycle c v = coboundary (M.signCochain c B) v ∧
      ‖M.conn (c (v 0)) (c (v 1)) * M.conn (c (v 1)) (c (v 2)) -
        sgn (M.signCocycle c v) • M.conn (c (v 0)) (c (v 2))‖ < 3 / 16 := by
  filter_upwards [h.conn hc, smallSets_forall h.mem_unitary] with U h1 h2 v hv
  have key (i j) : ‖M.conn (c (v i)) (c (v j)) -
      sgn (M.signCochain c B ![v i, v j]) • (star (B (v i)) * B (v j))‖ < 1 / 16 := by
    obtain ⟨t, ht⟩ := (h1 _ (hv i) _ (hv j)).2
    have hu : ‖star (B (v i)) * B (v j)‖ = 1 :=
      norm_unitary (mul_mem (Unitary.star_mem (h2 _ (hv i))) (h2 _ (hv j)))
    have h3 : M.signCochain c B ![v i, v j] = t := signOf_eq hu (ht.trans (by norm_num))
    rwa [h3]
  have h01 := key 0 1
  have h12 := key 1 2
  have h02 := key 0 2
  rw [coboundary_three]
  set a := M.signCochain c B ![v 0, v 1]
  set b := M.signCochain c B ![v 1, v 2]
  set d := M.signCochain c B ![v 0, v 2]
  have hu01 : ‖sgn a • (star (B (v 0)) * B (v 1))‖ ≤ 1 := by
    rw [norm_sgn_smul]
    exact (norm_unitary (mul_mem (Unitary.star_mem (h2 _ (hv 0))) (h2 _ (hv 1)))).le
  have h3 := norm_mul_sub_mul_le (C' := sgn b • (star (B (v 1)) * B (v 2)))
    (B := M.conn (c (v 0)) (c (v 1))) hu01
    (norm_unitary (M.conn_mem_unitary (c (v 1)) (c (v 2)))).le
  have h4 : sgn a • (star (B (v 0)) * B (v 1)) * sgn b • (star (B (v 1)) * B (v 2)) =
      sgn (a + b) • (star (B (v 0)) * B (v 2)) := by
    rw [smul_mul_smul_comm, ← sgn_add, mul_assoc, ← mul_assoc (B (v 1)),
      Unitary.mul_star_self_of_mem (h2 _ (hv 1)), one_mul]
  rw [h4] at h3
  have h5 : ‖M.conn (c (v 0)) (c (v 1)) * M.conn (c (v 1)) (c (v 2)) -
      sgn (a + b + d) • M.conn (c (v 0)) (c (v 2))‖ < 3 / 16 := by
    have h6 : ‖sgn (a + b) • (star (B (v 0)) * B (v 2)) -
        sgn (a + b + d) • M.conn (c (v 0)) (c (v 2))‖ < 1 / 16 := by
      rw [sgn_add (a + b), mul_smul, ← smul_sub, norm_sgn_smul, ← norm_neg, neg_sub,
        ← norm_sub_sgn_smul]
      exact h02
    have h7 := norm_sub_le_norm_sub_add_norm_sub
      (M.conn (c (v 0)) (c (v 1)) * M.conn (c (v 1)) (c (v 2)))
      (sgn (a + b) • (star (B (v 0)) * B (v 2))) (sgn (a + b + d) • M.conn (c (v 0)) (c (v 2)))
    linarith
  have h6 : M.signCocycle c v = a + b + d :=
    signOf_eq (norm_unitary (M.conn_mem_unitary _ _)) (h5.trans (by norm_num))
  rw [h6]
  exact ⟨rfl, h5⟩

/-- **The elements of a connection.** If the restriction to `P` is injective in the second
cohomology with coefficients in `ℤ/2` and the family has a chart over `P`, the signs of the almost
intertwining elements can be chosen so that they are almost multiplicative near the diagonal. -/
theorem exists_connection {P : Set X} (hc : ∀ x, M.Spans (c x))
    (hP : Function.Injective (map (M := ZMod 2) (n := 2) (ZMod 2) (incl P)))
    (hchart : ∀ x, ∃ m B, IsChart c m B x) {m' : P → V →L[ℝ] A} {B' : P → A}
    (hPchart : ∀ x, IsChart (fun x : P ↦ c x) m' B' x) :
    ∃ a : X → X → A, (∀ x y, a x y ∈ unitary A) ∧
      (∀ x₀, ∀ᶠ U in (𝓝 x₀).smallSets, ∀ x ∈ U, ∀ y ∈ U, Near (M.eps / 2) (c x) (c y) (a x y)) ∧
      ∀ x₀, ∀ᶠ U in (𝓝 x₀).smallSets, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
        ‖a x y * a y z - a x z‖ < 3 / 16 := by
  choose m B hB using hchart
  have hcoc : IsCocycle (M.signCocycle c) := isCocycle_of_local fun x ↦
    ⟨M.signCochain c (B x), eventually_of_smallSets
      (((hB x).signCocycle hc).mono fun U hU v hv ↦ (hU v hv).1)⟩
  have hcob : IsCoboundary (pull (incl P) (M.signCocycle c)) := isCoboundary_succ_iff.2
    ⟨M.signCochain (fun x : P ↦ c x) B', fun x ↦ eventually_of_smallSets
      (((hPchart x).signCocycle fun y ↦ hc y).mono fun U hU v hv ↦ (hU v hv).1)⟩
  obtain ⟨t, ht⟩ := isCoboundary_succ_iff.1 (isCoboundary_of_injective hP hcoc hcob)
  refine ⟨fun x y ↦ sgn (t ![x, y]) • M.conn (c x) (c y),
    fun x y ↦ sgn_smul_mem_unitary _ (M.conn_mem_unitary _ _), fun x₀ ↦ ?_, fun x₀ ↦ ?_⟩
  · filter_upwards [(hB x₀).conn hc] with U hU x hx y hy
    refine ⟨sgn_smul_mem_unitary _ (M.conn_mem_unitary _ _), fun w ↦ ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_sgn_smul]
    exact (hU x hx y hy).1.2 w
  · filter_upwards [(hB x₀).signCocycle hc, smallSets_of_eventually (ht x₀)]
      with U h1 h2 x hx y hy z hz
    have hv : ∀ i, (![x, y, z] : Fin 3 → X) i ∈ U := by
      intro i
      fin_cases i
      exacts [hx, hy, hz]
    have h3 := (h1 _ hv).2
    have h4 := h2 _ hv
    rw [coboundary_three] at h4
    change ‖M.conn (c x) (c y) * M.conn (c y) (c z) - _ • M.conn (c x) (c z)‖ < _ at h3
    change _ = t ![x, y] + t ![y, z] + t ![x, z] at h4
    rw [h4] at h3
    rw [smul_mul_smul_comm, ← sgn_add, ← norm_sub_sgn_smul, smul_smul, ← sgn_add]
    exact h3

/-! ### The degrees -/

variable (M c) in
/-- The degree of the elements that almost intertwine two members of the family. -/
def degCocycle (v : Fin 2 → X) : ZMod 2 :=
  open Classical in
    if ∃ B, Near (M.eps / 2) (c (v 0)) (c (v 1)) B ∧ M.IsDeg 0 B then 0 else 1

/-- **Near a chart the degrees are a coboundary.** -/
theorem IsChart.degCocycle (h : IsChart c m B x₀) (hc : ∀ x, M.Spans (c x)) {d : X → ZMod 2}
    (hd : ∀ᶠ x in 𝓝 x₀, M.IsDeg (d x) (B x)) : ∀ᶠ U in (𝓝 x₀).smallSets, ∀ v : Fin 2 → X,
      (∀ i, v i ∈ U) → M.degCocycle c v = coboundary (fun u : Fin 1 → X ↦ d (u 0)) v := by
  filter_upwards [h.near (half_pos M.eps_pos), smallSets_forall hd] with U h1 h2 v hv
  have h3 := h1 _ (hv 0) _ (hv 1)
  have h4 : M.IsDeg (d (v 0) + d (v 1)) (star (B (v 0)) * B (v 1)) :=
    (h2 _ (hv 0)).star.mul (h2 _ (hv 1))
  rw [coboundary_two]
  rcases eq_zero_or_eq_one (d (v 0) + d (v 1)) with h5 | h5
  · rw [h5] at h4 ⊢
    exact ite_eq_left ⟨_, h3, h4⟩
  · rw [h5] at h4 ⊢
    refine ite_eq_right ?_
    rintro ⟨B', hB', hB'0⟩
    obtain ⟨t, ht⟩ := exists_sign (hc _) h3 hB' (add_halves _).le
    have h6 := (h4.star.mul hB'0).le_norm_sub t
    rw [← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h3.1), mul_sub, mul_smul_comm,
      Unitary.star_mul_self_of_mem h3.1] at ht
    linarith

/-- **The degrees of the charts.** If the restriction to `P` is injective in the first cohomology
with coefficients in `ℤ/2` and the family has a chart over `P`, there is a function `b` such that
near each point the degrees of a chart differ from `b` by a constant. -/
theorem exists_degree {P : Set X} (hc : ∀ x, M.Spans (c x))
    (hP : Function.Injective (map (M := ZMod 2) (n := 1) (ZMod 2) (incl P)))
    (hchart : ∀ x, ∃ m B, IsChart c m B x ∧ ∃ d : X → ZMod 2, ∀ᶠ y in 𝓝 x, M.IsDeg (d y) (B y))
    {m' : P → V →L[ℝ] A} {B' : P → A} (hPchart : ∀ x, IsChart (fun x : P ↦ c x) m' B' x)
    {d' : P → ZMod 2} (hd' : ∀ x, M.IsDeg (d' x) (B' x)) :
    ∃ b : X → ZMod 2, ∀ (x₀ : X) (m : X → V →L[ℝ] A) (B : X → A) (d : X → ZMod 2),
      IsChart c m B x₀ → (∀ᶠ y in 𝓝 x₀, M.IsDeg (d y) (B y)) →
        ∀ᶠ U in (𝓝 x₀).smallSets, ∀ x ∈ U, ∀ y ∈ U, b x + d x = b y + d y := by
  choose m B hB d hd using hchart
  have hcoc : IsCocycle (M.degCocycle c) := isCocycle_of_local fun x ↦
    ⟨_, eventually_of_smallSets ((hB x).degCocycle hc (hd x))⟩
  have hcob : IsCoboundary (pull (incl P) (M.degCocycle c)) := isCoboundary_succ_iff.2
    ⟨_, fun x ↦ eventually_of_smallSets ((hPchart x).degCocycle (fun y ↦ hc y)
      (Eventually.of_forall hd'))⟩
  obtain ⟨t, ht⟩ := isCoboundary_succ_iff.1 (isCoboundary_of_injective hP hcoc hcob)
  refine ⟨fun x ↦ t fun _ ↦ x, fun x₀ m B d hB hd ↦ ?_⟩
  filter_upwards [hB.degCocycle hc hd, smallSets_of_eventually (ht x₀)] with U h1 h2 x hx y hy
  have hv : ∀ i, (![x, y] : Fin 2 → X) i ∈ U := by
    intro i
    fin_cases i
    exacts [hx, hy]
  have h3 := (h2 _ hv).symm.trans (h1 _ hv)
  rw [coboundary_two, coboundary_two] at h3
  change (t fun _ ↦ x) + (t fun _ ↦ y) = d x + d y at h3
  generalize (t fun _ ↦ x) = a at *
  generalize (t fun _ ↦ y) = a' at *
  generalize d x = e at *
  generalize d y = e' at *
  revert a a' e e'
  decide

end Proper

end CliffordRep

end TopComb
