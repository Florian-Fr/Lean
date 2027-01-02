import SphericalRips.RipsThresholdBridge

/-!
# Audit of the pentagon-threshold modules (`RipsThreshold*`)

Statement pins (each `example` restates a headline theorem, so any change of statement breaks
the build) and `#print axioms` guards (only `propext`, `Classical.choice`, `Quot.sound`).
All statements refer to the manuscript `SphericalRips.tex`.
-/

open Real SphericalRips Matrix
open scoped RealInnerProductSpace

/-! ## Definitions -/

example {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu d) (p : ι → ℝ) :
    IsVertex x p = (Balanced x p ∧ ∃ a b, a ≠ b ∧ p a = 0 ∧ p b = 0) := rfl
example {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu d) :
    FiveVertices x = ∃ p : Fin 5 → ι → ℝ, Function.Injective p ∧ ∀ k, IsVertex x (p k) := rfl
example {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu d) (a b : ι) :
    ZP x a b = ∃ p, Balanced x p ∧ p a = 0 ∧ p b = 0 := rfl
example {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu d) (v : ι → ℝ) :
    v ∈ V0 x ↔ ∑ i, v i • x i = 0 ∧ ∑ i, v i = 0 := mem_V0
example {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu d) (α : ℝ) :
    BandConfig x α ↔ (IsUnit x ∧ Fintype.card ι = d + 3 ∧ 0 < α ∧ α * ((d : ℝ) - 1) < 1 ∧
      PairBound x α) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Eu d) (α : ℝ)
    (w : ι → ι → ℝ) :
    PosStressSupport x α w ↔ (BandConfig x α ∧ IsStress x α w ∧ ∀ i, 0 < ∑ j, w i j) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ## Statement pins -/

-- Theorem `thm:pent`, hard direction (extreme-point form)
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4) (y : ι → Eu (n + 1)) (hy : IsUnit y)
    (hband : ∀ i j, i ≠ j → -1 / (n : ℝ) < ⟪y i, y j⟫)
    (h5 : 5 ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard = 5 ∧
      ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ ≤ -alphaStar n :=
  pent_threshold hn hcard y hy hband h5

-- Theorem `thm:pent`, geodesic form
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4) (y : ι → Eu (n + 1)) (hy : IsUnit y)
    (hband : ∀ i j, i ≠ j → arccos ⟪y i, y j⟫ < zeta (n - 1))
    (h5 : 5 ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard = 5 ∧
      ∃ i j, i ≠ j ∧ rStar n ≤ arccos ⟪y i, y j⟫ :=
  pent_threshold_arccos hn hcard y hy hband h5

-- Theorem `thm:pent`: no pentagonal two-cell at scales `r ≤ r*_n`
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4) (y : ι → Eu (n + 1)) (hy : IsUnit y) {r : ℝ}
    (hr : r ≤ rStar n) (hclique : ∀ i j, i ≠ j → arccos ⟪y i, y j⟫ < r) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard ≤ 4 :=
  no_pentagon_of_le_rStar hn hcard y hy hr hclique

-- the propositions `PentagonBound`, `PentagonEquality` of `RipsGap` hold
example {n : ℕ} (hn : 2 ≤ n) : PentagonBound n := pentagonBound hn
example {k : ℕ} (hk : 1 ≤ k) : PentagonEquality k := pentagonEquality hk

-- Theorem `thm:pent`, equality case: at the closed bound the configuration is stressed
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4) (y : ι → Eu (n + 1)) (hy : IsUnit y)
    (hpb : ∀ i j, i ≠ j → -alphaStar n ≤ ⟪y i, y j⟫) (hV : FiveVertices y) :
    ∃ w, PosStressSupport y (alphaStar n) w :=
  posStress_of_le_rStar hn hcard y hy hpb hV

-- Proposition `prop:pentstress`, inequality form
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu d} {α : ℝ}
    {w : ι → ι → ℝ} (hS : PosStressSupport x α w) (hV : FiveVertices x) :
    1 ≤ ((d : ℝ) - 3 + √5) * α ∧
      ∃ u : ℕ → ι, (∀ a b, u a = u b ↔ a % 5 = b % 5) ∧ (∀ t, NT x α (u t) (u (t + 1))) ∧
        (∀ v ∈ V0 x, ∀ i, (∀ t, u t ≠ i) → v i = 0) ∧
        (∀ p, IsVertex x p → ∀ a, p a = 0 → ∃ t, u t = a) :=
  hS.pentstress hV

-- the minimax step: a local maximum of the smallest inner product carries a stress
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Eu d) (hx : IsUnit x) {c : ℝ}
    (hc : c < 0) (hmin : ∀ i j, i ≠ j → c ≤ ⟪x i, x j⟫)
    (hloc : ∀ᶠ y in nhds x, IsUnit y → ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ ≤ c) :
    ∃ w, IsStress x (-c) w ∧ w ≠ 0 :=
  exists_stress_of_localMax x hx hc hmin hloc

-- the stress form on the odd cycle is positive semidefinite (`det K > 0`, signature)
example {m : ℕ} [NeZero m] {K : Matrix (Fin 3) (Fin 3) ℝ} (hm : Odd m) (hm5 : 5 ≤ m)
    (hK : Kᵀ = K) (ℓ : ZMod m → V3) (hadj : ∀ t, ℓ (t + 1) ⬝ᵥ (K *ᵥ ℓ t) = 0)
    (hpos : ∀ s t, s ≠ t + 1 → t ≠ s + 1 → 0 < ℓ s ⬝ᵥ (K *ᵥ ℓ t)) :
    0 < K.det ∧ ∀ z : V3, 0 ≤ z ⬝ᵥ (K *ᵥ z) :=
  ⟨det_pos_of_oddCycle hm hm5 hK ℓ hadj hpos, nonneg_of_oddCycle hm hm5 hK ℓ hadj hpos⟩

-- inequality `(eq:theta)` for `m = 5` and the three-pair bound
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h : ι → F) (c : Fin 5 → ι) (hc : Function.Injective c)
    (hz : ∀ k : Fin 5, ⟪h (c k), h (c (k + 1))⟫ = 0) :
    ‖∑ i, h i‖ ^ 2 ≤ ((Fintype.card ι : ℝ) - 5 + √5) * ∑ i, ‖h i‖ ^ 2 :=
  norm_sum_sq_le_of_C5 h c hc hz

/-! ## Axiom guards -/

/-- info: 'SphericalRips.pent_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pent_threshold

/-- info: 'SphericalRips.pent_threshold_arccos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pent_threshold_arccos

/-- info: 'SphericalRips.no_pentagon_of_le_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_pentagon_of_le_rStar

/-- info: 'SphericalRips.pent_threshold_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pent_threshold_five

/-- info: 'SphericalRips.pentagonBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagonBound

/-- info: 'SphericalRips.exists_stressed_of_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_stressed_of_five

/-- info: 'SphericalRips.exists_stress_of_localMax' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_stress_of_localMax

/-- info: 'SphericalRips.PosStressSupport.pentstress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.pentstress

/-- info: 'SphericalRips.PosStressSupport.not_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.not_six

/-- info: 'SphericalRips.PosStressSupport.stress_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.stress_factor

/-- info: 'SphericalRips.exists_gram_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_gram_of_nonneg

/-- info: 'SphericalRips.PosStressSupport.exists_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.exists_cycle

/-- info: 'SphericalRips.PosStressSupport.false_of_noBranch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.false_of_noBranch

/-- info: 'SphericalRips.PosStressSupport.false_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.false_of_even

/-- info: 'SphericalRips.PosStressSupport.false_of_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.false_of_three

/-- info: 'SphericalRips.PosStressSupport.exists_period' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.exists_period

/-- info: 'SphericalRips.PosStressSupport.walk_good' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.walk_good

/-- info: 'SphericalRips.BandConfig.posStress_of_stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.posStress_of_stress

/-- info: 'SphericalRips.BandConfig.injective_of_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.injective_of_five

/-- info: 'SphericalRips.BandConfig.coord2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.coord2

/-- info: 'SphericalRips.BandConfig.mem_extremePoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.mem_extremePoints_iff

/-- info: 'SphericalRips.BandConfig.exists_V0_zero_at'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.exists_V0_zero_at'

/-- info: 'SphericalRips.vertices_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.vertices_transfer

/-- info: 'SphericalRips.exists_neg_inner_of_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_neg_inner_of_balanced

/-- info: 'SphericalRips.isClosed_ZP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isClosed_ZP

/-- info: 'SphericalRips.BandConfig.eventually_ZP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.eventually_ZP

/-- info: 'SphericalRips.restrict_mem_V0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.restrict_mem_V0

/-- info: 'SphericalRips.PosStressSupport.ZS_no_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.ZS_no_three

/-- info: 'SphericalRips.coef_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coef_kernel

/-- info: 'SphericalRips.BandConfig.eq_zero_of_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.eq_zero_of_vertex

/-- info: 'SphericalRips.BandConfig.vertex_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.vertex_unique

/-- info: 'SphericalRips.BandConfig.exists_of_inj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.exists_of_inj

/-- info: 'SphericalRips.BandConfig.support_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.support_card

/-- info: 'SphericalRips.BandConfig.no_three_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.no_three_zeros

/-- info: 'SphericalRips.BandConfig.two_le_finrank_V0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.two_le_finrank_V0

/-- info: 'SphericalRips.BandConfig.three_le_finrank_dep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.three_le_finrank_dep

/-- info: 'SphericalRips.nonneg_of_oddCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.nonneg_of_oddCycle

/-- info: 'SphericalRips.det_pos_of_oddCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.det_pos_of_oddCycle

/-- info: 'SphericalRips.nonneg_of_det_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.nonneg_of_det_pos

/-- info: 'SphericalRips.trip_cross_chain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.trip_cross_chain

/-- info: 'SphericalRips.trip_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.trip_mulVec

/-- info: 'SphericalRips.norm_sum_sq_le_of_C5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.norm_sum_sq_le_of_C5

/-- info: 'SphericalRips.norm_sum_sq_le_C5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.norm_sum_sq_le_C5

/-- info: 'SphericalRips.norm_sum_sq_le_of_matching' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.norm_sum_sq_le_of_matching

/-- info: 'SphericalRips.norm_add_sq_le_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.norm_add_sq_le_of

/-- info: 'SphericalRips.pentagonEquality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagonEquality

/-- info: 'SphericalRips.posStress_of_le_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.posStress_of_le_rStar

/-- info: 'SphericalRips.stressed_of_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressed_of_max

/-- info: 'SphericalRips.fiveVertices_of_posBases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.fiveVertices_of_posBases
