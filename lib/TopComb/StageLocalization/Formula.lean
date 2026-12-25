module

public import TopComb.StageLocalization.Injectivity
public import TopComb.StageLocalization.SphereProducts

/-!
# The localization formula for circle actions

Let the circle act continuously on a compact Hausdorff space `Y` with `H^n(Y; K) = 0` for `n > d`,
for example on a closed manifold of dimension `d`, and let `τ_j` be finitely many equivariant tubes
of circle spaces `F_j` with disjoint images that cover the fixed points. For `S = S(ℂ^{N+1})` write
`X_N = S ×_{S¹} X`. For classes `t_j ∈ H^{r_j}` of the tubes of `(F_j)_N` in `Y_N`, for example the
Thom classes of the normal bundles, let `e_j` be the Euler class of `t_j`, and let `ε` be a linear
form on `H^d(Y; K)`, for example the evaluation on a fundamental class. The integral over `F_j`
is `∫_{F_j} b = ε((b_!)|_Y)`.

* `TopComb.StageLocalization.EquivariantTube.integral`: the integral;
* `TopComb.StageLocalization.exists_eq_sum_push`: for large `N` every `α ∈ H^d(Y_N)` is the sum of
  the push-forwards of classes `b_j` with `b_j ⌣ e_j = α|_{(F_j)_N}`;
* `TopComb.StageLocalization.exists_sum_integral_eq`: the **localization formula**
  `∑_j ∫_{F_j} b_j = ε(α|_Y)`;
* `TopComb.StageLocalization.exists_sum_integral_eq_zero`: `∑_j ∫_{F_j} b_j = 0` if
  `b_j ⌣ e_j = (α ⌣ w)|_{(F_j)_N}` for a class `w` of positive degree of `BS¹`.

The bound for `N` depends only on `d`, `Y` and the tubes.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.StageLocalization

/-- A class of positive degree of `BS¹` restricts to zero on the fibres of `S ×_{S¹} Y`. -/
theorem pull_fiberIncl_pull_stageProj {K : Type} [CommRing K] {S Y : Type} [TopologicalSpace S]
    [MulAction Circle S] [TopologicalSpace Y] [MulAction Circle Y]
    (l : C(S, MilnorJoin Circle)) (hl : ∀ (g : Circle) s, l (g • s) = g • l s) (z : S) {q : ℕ}
    (hq : q ≠ 0) (w : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) q) :
    pull (fiberIncl Y z) q (pull (stageProj l hl Y) q w) = 0 := by
  let c : C(Y, PUnit.{1}) := ContinuousMap.const Y PUnit.unit
  let b : C(PUnit.{1}, MilnorJoin.Base Circle) :=
    ContinuousMap.const PUnit.{1} (Quotient.mk _ (l z))
  have e : (stageProj l hl Y).comp (fiberIncl Y z) = b.comp c := rfl
  have := subsingleton_cohomologyGroup_of_contractible (K := K) (X := TopCat.of PUnit.{1}) hq
  rw [← pull_comp, e, pull_comp, Subsingleton.elim (pull b q w) 0, map_zero]

section Integral

variable {Y F : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousConstSMul Circle Y]
  [TopologicalSpace F] [MulAction Circle F] {S : Type} [TopologicalSpace S] [MulAction Circle S]
  [ContinuousConstSMul Circle S] {K : Type} [CommRing K]

/-- **The integral over** `F` of a class `b ∈ H^p(S ×_{S¹} F)`, `p + r = d`: the value of the linear
form `ε` on the restriction to the fibre `Y` of the push-forward of `b`, that is, on the
push-forward of `b|_F ∈ H^p(F)`. -/
def EquivariantTube.integral (τ : EquivariantTube Y F) {p r d : ℕ}
    (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K) (z : S) (t : (τ.stage S).ThomGroup K r)
    (h : p + r = d) : CohomologyGroup K (TopCat.of (Stage S F)) p →ₗ[K] K :=
  ε ∘ₗ Tube.push (τ := τ.toTube) (τ.fiberThom z r t) h ∘ₗ pull (fiberIncl F z) p

/-- The integral is the value of `ε` on the restriction of the push-forward to a fibre. -/
theorem EquivariantTube.integral_eq (τ : EquivariantTube Y F) {p r d : ℕ}
    (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K) (z : S) (t : (τ.stage S).ThomGroup K r)
    (h : p + r = d) (b : CohomologyGroup K (TopCat.of (Stage S F)) p) :
    τ.integral ε z t h b = ε (pull (fiberIncl Y z) d (Tube.push t h b)) :=
  congrArg ε (EquivariantTube.pull_fiberIncl_push z t h b).symm

end Integral

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
  [CompactSpace Y] [T2Space Y] {J : Type} [Fintype J] {F : J → Type} [∀ j, TopologicalSpace (F j)]
  [∀ j, MulAction Circle (F j)] (τ : ∀ j, EquivariantTube Y (F j))
  (hd : Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed))
  (hfix : fixedPoints Circle Y ⊆ ⋃ j, range (τ j).embed)

include hd hfix

/-- **Classes of degree** `d` **are sums of push-forwards.** Let the circle act continuously on the
compact Hausdorff space `Y`, let `τ_j` be finitely many equivariant tubes in `Y` with disjoint
images that cover the fixed points, and let `d` be a natural number. There is an `N₀` such that for
every field `K` of characteristic zero with `H^n(Y; K) = 0` for `n > d`, every `N ≥ N₀` and all
classes `t_j` of the tubes the following holds: if `α ∈ H^d(Y_N)` and `b_j ⌣ e_j = α|_{(F_j)_N}` for
all `j`, then `α = ∑_j (b_j)_!`. -/
theorem exists_eq_sum_push (d : ℕ) :
    ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
      (∀ n, d < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ N, N₀ ≤ N →
      ∀ {r p : J → ℕ} (t : ∀ j, ((τ j).stage (ScalarSphere N)).ThomGroup K (r j))
        (h : ∀ j, p j + r j = d) (α : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) Y)) d)
        (b : ∀ j, CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) (F j))) (p j)),
        (∀ j, cohomologyCup (h j) (b j) (Tube.euler (t j)) =
          pull ((τ j).stage (ScalarSphere N)).core d α) →
        α = ∑ j, Tube.push (t j) (h j) (b j) := by
  obtain ⟨M, hM⟩ := exists_eq_zero_of_pull_core τ hd hfix
  refine ⟨d + M, fun K _ _ hY N hN r p t h α b hb ↦ eq_sum_push ?_ ?_ t h hb⟩
  · intro i j hij w
    induction w using Quotient.inductionOn with | _ z
    intro hz
    have h₁ : (τ j).core z.2 ∈ range (τ i).core := (τ i).stageMk_mem_range_core.1 hz
    obtain ⟨x, hx⟩ := h₁
    exact disjoint_left.1 (hd hij) ⟨(τ i).zero x, hx⟩ ⟨(τ j).zero z.2, rfl⟩
  · exact hM K (ScalarSphere N) (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) d
      fun q hq hq' ↦ eq_zero_of_sphere_prod K (by omega) (hY q hq)

/-- **The localization formula for circle actions.** Let the circle act continuously on the
compact Hausdorff space `Y`, let `τ_j` be finitely many equivariant tubes in `Y` with disjoint
images that cover the fixed points, and let `d` be a natural number. There is an `N₀` such that for
every field `K` of characteristic zero with `H^n(Y; K) = 0` for `n > d`, every `N ≥ N₀`, every
linear form `ε` on `H^d(Y; K)` and all classes `t_j` of the tubes: if `α ∈ H^d(Y_N)` and
`b_j ⌣ e_j = α|_{(F_j)_N}` for all `j`, then `∑_j ∫_{F_j} b_j = ε(α|_Y)`. -/
theorem exists_sum_integral_eq (d : ℕ) :
    ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
      (∀ n, d < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ N, N₀ ≤ N →
      ∀ {r p : J → ℕ} (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K) (z : ScalarSphere N)
        (t : ∀ j, ((τ j).stage (ScalarSphere N)).ThomGroup K (r j))
        (h : ∀ j, p j + r j = d) (α : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) Y)) d)
        (b : ∀ j, CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) (F j))) (p j)),
        (∀ j, cohomologyCup (h j) (b j) (Tube.euler (t j)) =
          pull ((τ j).stage (ScalarSphere N)).core d α) →
        ∑ j, (τ j).integral ε z (t j) (h j) (b j) = ε (pull (fiberIncl Y z) d α) := by
  obtain ⟨N₀, hN₀⟩ := exists_eq_sum_push τ hd hfix d
  refine ⟨N₀, fun K _ _ hY N hN r p ε z t h α b hb ↦ ?_⟩
  conv_rhs => rw [hN₀ K hY N hN t h α b hb, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (τ j).integral_eq ε z (t j) (h j) (b j)

/-- **The localization formula in degrees less than** `d`. In the situation of
`exists_sum_integral_eq` let `α ∈ H^i(Y_N)` and let `w ∈ H^q(BS¹)`, `q > 0`, `i + q = d`, for
example the power `u^{q/2}` of a generator. If `b_j ⌣ e_j = (α ⌣ w)|_{(F_j)_N}` for all `j`, then
`∑_j ∫_{F_j} b_j = 0`. -/
theorem exists_sum_integral_eq_zero (d : ℕ) :
    ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
      (∀ n, d < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ N, N₀ ≤ N →
      ∀ {r p : J → ℕ} (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K) (z : ScalarSphere N)
        (t : ∀ j, ((τ j).stage (ScalarSphere N)).ThomGroup K (r j))
        (h : ∀ j, p j + r j = d) {i q : ℕ} (_ : q ≠ 0) (hiq : i + q = d)
        (α : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) Y)) i)
        (w : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) q)
        (b : ∀ j, CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) (F j))) (p j)),
        (∀ j, cohomologyCup (h j) (b j) (Tube.euler (t j)) =
          pull ((τ j).stage (ScalarSphere N)).core d (cohomologyCup hiq α
            (pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) Y) q w))) →
        ∑ j, (τ j).integral ε z (t j) (h j) (b j) = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_sum_integral_eq τ hd hfix d
  refine ⟨N₀, fun K _ _ hY N hN r p ε z t h i q hq hiq α w b hb ↦ ?_⟩
  rw [hN₀ K hY N hN ε z t h _ b hb, pull_cup, pull_fiberIncl_pull_stageProj _ _ z hq, map_zero,
    map_zero]

end TopComb.StageLocalization
