import SphericalRips.RipsStationary
import SphericalRips.RipsStack
import SphericalRips.RipsVR
import SphericalRips.RipsPentagon
import SphericalRips.RipsArea
import SphericalRips.RipsCircuits

/-!
# Audit of the spherical Rips modules

Statement pins (each `example` restates a headline theorem verbatim, so any change of statement
breaks the build) and `#print axioms` guards (only `propext`, `Classical.choice`, `Quot.sound`).
-/

open Real SphericalRips
open scoped RealInnerProductSpace

/-! ## Statement pins -/

-- manuscript, Section `subsec:lifts`: `ζ_n < r*_n < ζ_{n-1}`
example (n : ℕ) (hn : 2 ≤ n) : zeta n < rStar n ∧ rStar n < zeta (n - 1) :=
  zeta_lt_rStar_lt_zeta_pred hn

example : rStar 2 = arccos (-1 / ((2 : ℕ) - 2 + √5)) := rfl
example (n : ℕ) : zeta n = arccos (-1 / ((n : ℝ) + 1)) := rfl
example (p : ℕ) : rP p = arccos (-(cos (π / p) / (1 + cos (π / p)))) := rfl

-- Section `subsec:lifts`, `sec:s2stat`: `r_3 = ζ_2`, `r_5 = r*_2`, `r_3 < r_5 < r_7 < r_9 < 2π/3`
example : rP 3 = zeta 2 := rP_three
example : rP 5 = rStar 2 := rP_five
example : rP 3 < rP 5 ∧ rP 5 < rP 7 ∧ rP 7 < rP 9 := r3_lt_r5_lt_r7_lt_r9
example (p : ℕ) (hp : 2 < p) : rP p < 2 * π / 3 := rP_lt_two_pi_div_three hp

-- Lemma `lem:norm`: no small circuits (strict form)
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) {α : ℝ} (hα : 0 ≤ α)
    (hk : α * ((Fintype.card ι : ℝ) - 1) ≤ 1)
    (hpair : ∀ i j, i ≠ j → -α < ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, p i • x i ≠ 0 :=
  wsum_ne_zero_of_strict x hx hα hk hpair p hp hsum

-- Lemma `lem:cone`: tight-basis exchange rigidity
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (s : Finset ι) (Y : ι → E) (x x' : E) (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (α : ℝ) (htight : ∀ i ∈ s, ⟪Y i, x⟫ = -α)
    (hcompat : ∀ i ∈ s, -α ≤ ⟪Y i, x'⟫)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (c' : ℝ) (hc' : 0 < c')
    (hdep : ∑ i ∈ s, c i • Y i + c' • x' = 0) : x' = x :=
  eq_of_positive_basis_exchange s Y x x' hx hx' α htight hcompat c hc c' hc' hdep

-- Section `subsec:lifts`, Lemma `lem:rigid`: the critical configuration `X_*` on `S^n`, `n = k + 1`
example (k : ℕ) :
    Fintype.card (Idx k) = (k + 1) + 4 ∧ IsUnit (crit k) ∧ Function.Injective (crit k) :=
  crit_card_unit_injective k
example (k : ℕ) :
    PairBound (crit k) (alphaStar (k + 1)) ∧ AllTight (crit k) (alphaStar (k + 1)) :=
  crit_pairBound k
example (k : ℕ) (r : ℝ) :
    (∀ i j, arccos ⟪crit k i, crit k j⟫ < r) ↔ rStar (k + 1) < r :=
  crit_strict_clique_iff k r
example (k : ℕ) : ∀ y : Eu (k + 2), ‖y‖ = 1 →
    (∀ i, -alphaStar (k + 1) ≤ ⟪y, crit k i⟫) → ∃ i, y = crit k i :=
  crit_rigid k
example (k : ℕ) : ∃ w, IsStress (crit k) (alphaStar (k + 1)) w ∧ ∀ i, 0 < ∑ j, w i j :=
  crit_posStressed k
example (k : ℕ) (q : Idx k → ℝ) :
    Balanced (crit k) q ↔ ∃ z ∈ PentRegion, q = critWeights k (pentWeights z) :=
  balanced_crit_pentagon_iff k q
example : PentRegion = {z : Eu 2 | ∀ j : Fin 5, -(1 / 5) ≤ ⟪z, poly 5 j⟫} := rfl
example (k : ℕ) : StationaryDiam (k + 1) (rStar (k + 1)) := stationary_rStar k

-- odd pyramids on `S²`
example (p : ℕ) (hp : Odd p) (hp3 : 2 < p) : ∀ y : Eu 3, ‖y‖ = 1 →
    (∀ i, -aP p ≤ ⟪y, pyramid p i⟫) → ∃ i, y = pyramid p i :=
  pyramid_rigid hp hp3
example (p : ℕ) (hp : Odd p) (hp3 : 2 < p) (r : ℝ) :
    (∀ i j, arccos ⟪pyramid p i, pyramid p j⟫ < r) ↔ rP p < r :=
  pyramid_strict_clique_iff hp hp3 r
example (p : ℕ) (hp : Odd p) (hp3 : 2 < p) : StationaryDiam 2 (rP p) := stationary_rP hp hp3
example : crit 1 = pyramid 5 := crit_one_eq_pyramid

-- Theorem `thm:cardinal`, `eq:angle`: area bound; arithmetic partition lemma
example (p : ℕ) (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (h1 : 2 * π / p ≤ Δ) (h2 : Δ ≤ π - π / p) : π / p ≤ triArea a Δ :=
  triArea_ge hp3 ha0 ha h1 h2
example (p : ℕ) (hp3 : 2 < p) {a : ℝ} {q : ℕ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (hq : 1 ≤ q) (P : PolarAreaPartition a q) :
    q ≤ p + 1 ∧ (a < aP p → 2 ≤ q → q ≤ p) :=
  card_le_of_partition hp3 ha0 ha hq P

-- `eq:cubic` (Proposition `prop:seven`, Lemma `lem:stack`): the cubic root is `a_9`
example {a : ℝ} (h1 : 1 / 3 < a) (h2 : a < 1 / 2)
    (h : 3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1 = 0) : a = aP 9 :=
  eq_aP_nine_of_cubic h1 h2 h

-- Lemma `lem:stack`: the seven-site two-layer stack is stationary at `r_9`
example : Fintype.card StackIdx = 7 ∧ Function.Injective stack ∧ IsUnit stack ∧
    PairBound stack (aP 9) ∧ PosStressed stack (aP 9) :=
  ⟨card_stackIdx, stack_injective, stack_unit, stack_pairBound, stack_posStressed⟩
example : StationaryDiam 2 (rP 9) := stationary_rP_nine_stack

-- bridge to `TopComb`: strict Rips complexes of the geodesic sphere
example (k : ℕ) {r : ℝ} (hr : 0 < r) :
    critSet k ∈ AbstractSimplicialComplex.vietorisRipsComplex (TopComb.Rips.GeoSphere (k + 1)) r
      hr ↔ rStar (k + 1) < r :=
  critSet_mem_vietorisRips_iff k hr
example (k : ℕ) : (critSet k).card = (k + 1) + 4 := card_critSet k
example (k : ℕ) (y : TopComb.Rips.GeoSphere (k + 1))
    (hy : ∀ u ∈ critSet k, dist y u ≤ rStar (k + 1)) : y ∈ critSet k :=
  critSet_maximal k y hy
example (p : ℕ) (hp : Odd p) (hp3 : 2 < p) {r : ℝ} (hr : 0 < r) :
    pyramidSet p hp3 ∈ AbstractSimplicialComplex.vietorisRipsComplex (TopComb.Rips.GeoSphere 2)
      r hr ↔ rP p < r :=
  pyramidSet_mem_vietorisRips_iff hp hp3 hr
example (p : ℕ) (hp : Odd p) (hp3 : 2 < p) (y : TopComb.Rips.GeoSphere 2)
    (hy : ∀ u ∈ pyramidSet p hp3, dist y u ≤ rP p) : y ∈ pyramidSet p hp3 :=
  pyramidSet_maximal hp hp3 y hy

/-! ## Axiom guards -/

/-- info: 'SphericalRips.zeta_lt_rStar_lt_zeta_pred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.zeta_lt_rStar_lt_zeta_pred

/-- info: 'SphericalRips.cos_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cos_rStar

/-- info: 'SphericalRips.rP_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_three

/-- info: 'SphericalRips.rP_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_five

/-- info: 'SphericalRips.rP_lt_rP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_lt_rP

/-- info: 'SphericalRips.rP_lt_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_lt_two_pi_div_three

/-- info: 'SphericalRips.r3_lt_r5_lt_r7_lt_r9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.r3_lt_r5_lt_r7_lt_r9

/-- info: 'SphericalRips.norm_sq_wsum_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.norm_sq_wsum_ge

/-- info: 'SphericalRips.wsum_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.wsum_ne_zero

/-- info: 'SphericalRips.wsum_ne_zero_of_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.wsum_ne_zero_of_strict

/-- info: 'SphericalRips.eq_neg_of_mem_cone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_neg_of_mem_cone

/-- info: 'SphericalRips.eq_of_positive_basis_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_of_positive_basis_exchange

/-- info: 'SphericalRips.interp_pair_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.interp_pair_bound

/-- info: 'SphericalRips.lift_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_unit

/-- info: 'SphericalRips.lift_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_injective

/-- info: 'SphericalRips.lift_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_pairBound

/-- info: 'SphericalRips.lift_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_rigid

/-- info: 'SphericalRips.lift_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_posStressed

/-- info: 'SphericalRips.balanced_lift_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_lift_iff

/-- info: 'SphericalRips.poly_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_injective

/-- info: 'SphericalRips.poly_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_pairBound

/-- info: 'SphericalRips.poly_allTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_allTight

/-- info: 'SphericalRips.poly_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_rigid

/-- info: 'SphericalRips.poly_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_posStressed

/-- info: 'SphericalRips.strict_clique_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.strict_clique_iff

/-- info: 'SphericalRips.crit_props' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_props

/-- info: 'SphericalRips.crit_card_unit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_card_unit_injective

/-- info: 'SphericalRips.crit_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_pairBound

/-- info: 'SphericalRips.crit_closed_diameter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_closed_diameter

/-- info: 'SphericalRips.crit_strict_clique_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_strict_clique_iff

/-- info: 'SphericalRips.crit_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_rigid

/-- info: 'SphericalRips.crit_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_posStressed

/-- info: 'SphericalRips.crit_one_eq_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_one_eq_pyramid

/-- info: 'SphericalRips.balanced_crit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_crit_iff

/-- info: 'SphericalRips.critWeights_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critWeights_injective

/-- info: 'SphericalRips.pyramid_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_unit

/-- info: 'SphericalRips.pyramid_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_injective

/-- info: 'SphericalRips.pyramid_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_pairBound

/-- info: 'SphericalRips.pyramid_allTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_allTight

/-- info: 'SphericalRips.pyramid_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_rigid

/-- info: 'SphericalRips.pyramid_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_posStressed

/-- info: 'SphericalRips.pyramid_strict_clique_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_strict_clique_iff

/-- info: 'SphericalRips.balanced_pentagon_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_pentagon_iff

/-- info: 'SphericalRips.pentWeights_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentWeights_injective

/-- info: 'SphericalRips.balanced_crit_pentagon_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_crit_pentagon_iff

/-- info: 'SphericalRips.critPentagon_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critPentagon_injective

/-- info: 'SphericalRips.triArea_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_ge

/-- info: 'SphericalRips.triArea_gt_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_gt_of_lt

/-- info: 'SphericalRips.triArea_gt_of_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_gt_of_mem_Ioo

/-- info: 'SphericalRips.triArea_endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_endpoints

/-- info: 'SphericalRips.angle_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.angle_bounds

/-- info: 'SphericalRips.card_le_of_partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_le_of_partition

/-- info: 'SphericalRips.stationary_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rStar

/-- info: 'SphericalRips.stationary_rP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rP

/-- info: 'SphericalRips.aP_nine_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.aP_nine_cubic

/-- info: 'SphericalRips.eq_aP_nine_of_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_aP_nine_of_cubic

/-- info: 'SphericalRips.twelve_div_lt_aP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.twelve_div_lt_aP_nine

/-- info: 'SphericalRips.stackH_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stackH_sq

/-- info: 'SphericalRips.stackRu_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stackRu_sq

/-- info: 'SphericalRips.stack_upper_horizontal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_upper_horizontal

/-- info: 'SphericalRips.stack_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_pairBound

/-- info: 'SphericalRips.stack_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_posStressed

/-- info: 'SphericalRips.stack_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_injective

/-- info: 'SphericalRips.stationary_rP_nine_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rP_nine_stack

/-- info: 'SphericalRips.critSet_mem_vietorisRips_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSet_mem_vietorisRips_iff

/-- info: 'SphericalRips.card_critSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_critSet

/-- info: 'SphericalRips.critSet_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSet_maximal

/-- info: 'SphericalRips.pyramidSet_mem_vietorisRips_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramidSet_mem_vietorisRips_iff

/-- info: 'SphericalRips.card_pyramidSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_pyramidSet

/-- info: 'SphericalRips.pyramidSet_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramidSet_maximal
