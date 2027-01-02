import SphericalRips.RipsUniqueBridge
import SphericalRips.RipsGapPlateau
import SphericalRips.RipsGapSpectrum
import SphericalRips.RipsCardinalEqStack

/-!
# Audit of the uniqueness, gap and cardinal-equality modules

Statement pins (each `example` restates a headline theorem, so any change of statement breaks
the build) and `#print axioms` guards for every theorem of the modules `RipsUniqueCycle`,
`RipsUnique`, `RipsUniqueStress`, `RipsUniqueBridge`, `RipsGapBand`, `RipsGapSimple`, `RipsGap`,
`RipsGapPlateau`, `RipsGapSpectrum`, `RipsCardinalEqStack`, `RipsCardinalEq` (only `propext`,
`Classical.choice`, `Quot.sound`). The propositions `PentagonBound`, `PentagonEquality`,
`HasPolarPartition` and `MWCriterion` are definitions, used only as explicit hypotheses. The
first two are theorems (`pentagonBound`, `pentagonEquality`, module `RipsThresholdBridge`);
the headline theorems with them discharged are pinned in `RipsFinalAudit`.
-/

open Real Finset SphericalRips TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace

/-! ## Named propositions (definitions, pinned) -/

example (n : ℕ) : PentagonBound n = ∀ T : Finset (Eu (n + 1)), T.card = n + 4 →
    (∀ v ∈ T, ‖v‖ = 1) → (∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar n < ⟪v, w⟫) →
      (posBases T).card ≤ 4 := rfl

example (k : ℕ) : PentagonEquality k = ∀ T : Finset (Eu (k + 2)), T.card = k + 5 →
    (∀ v ∈ T, ‖v‖ = 1) → (∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar (k + 1) ≤ ⟪v, w⟫) →
      5 ≤ (posBases T).card →
        ∃ e : Idx k ≃ T, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i := rfl

example : HasPolarPartition = ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a → Nonempty (PolarAreaPartition a S.card) := rfl

example {m : ℕ} (B : Finset (Eu m)) : IsPosBasisPts B = (B.card = m + 1 ∧
    ∃ p : Eu m → ℝ, (∀ v ∈ B, 0 < p v) ∧ ∑ v ∈ B, p v = 1 ∧ ∑ v ∈ B, p v • v = 0) := rfl

/-! ## Task 1: uniqueness of the critical configuration -/

-- Proposition `prop:pentstress`, cycle block: all cycle entries equal `g (1 + α) - α`
example {k : ℕ} {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = k + 5) (x : ι → Eu (k + 2))
    (hx : IsUnit x) {α : ℝ} (hα : 0 < α) {c : Fin 5 → ι} (hc : Function.Injective c)
    (h : FiveCycleTight x α c) :
    ∀ t, ⟪x (c t), x (c (t + 1))⟫ = goldG * (1 + α) - α :=
  cycle_entries_golden hcard x hx hα hc h

-- uniqueness of `X^*` from the five-cycle structure
example {k : ℕ} {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = k + 5)
    (x : ι → Eu (k + 2)) (hx : IsUnit x) {α : ℝ} (hα : 0 < α) {c : Fin 5 → ι}
    (hc : Function.Injective c) (h : FiveCycleTight x α c)
    (hdep : ∃ p : ι → ℝ, ∑ i, p i = 1 ∧ ∑ i, p i • x i = 0) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) :=
  eq_crit_of_fiveCycleTight hcard x hx hα hc h hdep

-- non-vacuity: `X^*` satisfies the hypotheses
example (k : ℕ) :
    Fintype.card (Idx k) = k + 5 ∧ IsUnit (crit k) ∧ 0 < critA k ∧
      Function.Injective (ringIdx k) ∧ FiveCycleTight (crit k) (critA k) (ringIdx k) ∧
      ∃ p : Idx k → ℝ, ∑ i, p i = 1 ∧ ∑ i, p i • crit k i = 0 :=
  crit_satisfies_fiveCycle k

-- Proposition `prop:pentstress` (full, with the pentagon-threshold modules)
example {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu (k + 2)} {α : ℝ}
    {w : ι → ι → ℝ} (hS : PosStressSupport x α w) (hV : FiveVertices x) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) :=
  pentstress_uniqueness hS hV

-- Proposition `prop:nopentstat`, second part
example {k : ℕ} {S : Finset (Eu (k + 2))} {α : ℝ} (hS : IsStressedSet S α) (hα : 0 < α)
    (hk : α * ((k : ℝ) + 1) < 1) (hne : α * ((k : ℝ) + 2) ≠ 1) (hcard : S.card ≤ k + 5) :
    S.card = k + 5 ∧ α = alphaStar (k + 1) ∧
      ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i :=
  stressedSet_eq_crit hS hα hk hne hcard

example {k : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu (k + 2)) (hx : IsUnit x) {D : ℝ}
    (h1 : zeta (k + 1) < D) (h2 : D < zeta k) (hb : PairBound x (-cos D)) {w : ι → ι → ℝ}
    (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hcard : (stressedSupport x w).card ≤ k + 5) :
    D = rStar (k + 1) ∧ ∃ e : Idx k ≃ stressedSupport x w,
      ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i :=
  stressedSupport_eq_crit x hx h1 h2 hb hw hw0 hcard

/-! ## Task 2: the stationary gap -/

-- Lemma `lem:simple` (form used in Proposition `prop:nopentstat`)
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}
    (hN : NoSmall x S) (hF : FewVerts x S) {i : ι} (hq : ∃ q, IsBal x S q ∧ q i = 0) :
    ∀ u, IsVert x S u → 0 < u i →
      ∃ z, IsVert x S z ∧ z i = 0 ∧ ∃ l, spt S z ⊆ insert l (spt S u) :=
  exists_adj_zero hN hF hq

-- vertices are extreme points
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}
    (hN : NoSmall x S) (p : ι → ℝ) :
    IsVert x S p ↔ p ∈ Set.extremePoints ℝ {q | IsBal x S q} :=
  isVert_iff_mem_extremePoints hN p

example {m : ℕ} {T : Finset (Eu m)} (hN : NoSmall id T) (B : Finset (Eu m)) :
    B ∈ posBases T ↔ ∃ p ∈ Set.extremePoints ℝ {q | IsBal id T q}, spt T p = B :=
  mem_posBases_iff_extreme hN B

-- Corollary `cor:nopentstat`
example {ι : Type*} [Fintype ι] {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (h1 : zeta n < D)
    (h2 : D < zeta (n - 1)) (x : ι → Eu (n + 1)) (hx : IsUnit x) (hb : PairBound x (-cos D))
    {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hpf : PentFreePts (Finset.univ.image x)) : False :=
  not_stationary_of_pentFree hn h1 h2 x hx hb hw hw0 hpf

-- Theorem `thm:gap`, first part
example {n : ℕ} (hn : 2 ≤ n) (hP : PentagonBound n) {D : ℝ} (h1 : zeta n < D)
    (h2 : D < rStar n) : ¬ StationaryDiam n D :=
  not_stationaryDiam_of_lt_rStar hn hP h1 h2

-- Theorem `thm:gap`, second part
example {ι : Type*} [Fintype ι] {k : ℕ} (hE : PentagonEquality k) (x : ι → Eu (k + 2))
    (hx : IsUnit x) (hb : PairBound x (alphaStar (k + 1))) {w : ι → ι → ℝ}
    (hw : IsStress x (alphaStar (k + 1)) w) (hw0 : w ≠ 0) :
    ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
      ∀ i, L (crit k i) = e i :=
  stressedSupport_congr_crit hE x hx hb hw hw0

-- Theorem `thm:firstplateau`, inclusion part
example {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) (hP : PentagonBound n) {r s : ℝ}
    (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  firstPlateau_inclusion hn hMW hP hr hrs hs

-- Theorem `thm:s2spectrum` on `[ζ₂, r₅]`
example (hP : PentagonBound 2) (hE : PentagonEquality 1) :
    (StationaryDiam 2 (rP 3) ∧ StationaryDiam 2 (rP 5)) ∧
      (∀ D, rP 3 < D → D < rP 5 → ¬ StationaryDiam 2 D) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 5) →
        ∀ w, IsStress x (aP 5) w → w ≠ 0 →
          ∃ e : Option (Fin 5) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 5 i) = e i :=
  s2_stationary_upto_r5 hP hE

/-! ## Task 3: cardinal equality and the stack -/

-- Lemma `lem:stack`: rigidity
example : Rigid stack (aP 9) := stack_rigid

example (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) :
    S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_of_stressedSet hP hp3 h13 ha hS

example (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ P : PolarAreaPartition a (p + 1),
      ∀ k, P.Δ k = 2 * π / p ∨ P.Δ k = π - π / p :=
  cardinal_eq_partition hP hp3 h13 ha hS hcard

example {S : Finset (Eu 3)} {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) (hS : IsStressedSet S a)
    (hcard : S.card = 4) :
    a = aP 3 ∧ ∃ e : Option (Fin 3) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ i, L (pyramid 3 i) = e i :=
  cardinal_eq_three ha0 ha hS hcard

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (h13 : 1 / 3 < a)
    (h12 : a < 1 / 2) (hcard : S.card ≤ 6) :
    S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i :=
  stressedSet_six_s2 hS h13 h12 hcard

example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) :
    IsStressedSet (pyramidPts p) (aP p) ∧ (pyramidPts p).card = p + 1 :=
  pyramid_isStressedSet hp hp3

/-! ## The stationary spectrum up to `r*_n` -/

-- (MW3), second sentence: nothing below `ζ_n`
example {n : ℕ} {D : ℝ} (h0 : 0 < D) (h1 : D < zeta n) : ¬ StationaryDiam n D :=
  not_stationaryDiam_of_lt_zeta h0 h1

example (k : ℕ) : StationaryDiam (k + 1) (zeta (k + 1)) := stationary_zeta k

-- a compatible point of a regular simplex is a vertex
example {m : ℕ} {T : Finset (Eu m)} (hm : 1 ≤ m) (hcard : T.card = m + 1)
    (hunit : ∀ t ∈ T, ‖t‖ = 1) (hreg : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ⟪t, s⟫ = -1 / m)
    {y : Eu m} (hy : ‖y‖ = 1) (hc : ∀ t ∈ T, -1 / m ≤ ⟪y, t⟫) : y ∈ T :=
  mem_of_compatible_regular hm hcard hunit hreg hy hc

example {n : ℕ} (hn : 2 ≤ n) (hP : PentagonBound n) {D : ℝ} (h0 : 0 < D)
    (h1 : D ≤ rStar n) : StationaryDiam n D ↔ D = zeta n ∨ D = rStar n :=
  stationary_spectrum_upto_rStar hn hP h0 h1

example {k : ℕ} (hk : 1 ≤ k) (hP : PentagonBound (k + 1)) (hE : PentagonEquality k) :
    (∀ D, 0 < D → D ≤ rStar (k + 1) →
      (StationaryDiam (k + 1) D ↔ D = zeta (k + 1) ∨ D = rStar (k + 1))) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (-cos (zeta (k + 1))) → ∀ w, IsStress x (-cos (zeta (k + 1))) w → w ≠ 0 →
        (stressedSupport x w).card = k + 3 ∧ ∀ v ∈ stressedSupport x w,
          ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -1 / ((k : ℝ) + 2)) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) :=
  stationary_spectrum_with_supports hk hP hE

/-! ## Axiom guards -/

/-- info: 'SphericalRips.goldG_sq_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.goldG_sq_add

/-- info: 'SphericalRips.goldG_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.goldG_pos

/-- info: 'SphericalRips.one_add_two_goldG' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.one_add_two_goldG

/-- info: 'SphericalRips.CycleBlock.rotate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CycleBlock.rotate

/-- info: 'SphericalRips.inner_swap_sym' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_swap_sym

/-- info: 'SphericalRips.CycleBlock.orth3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CycleBlock.orth3

/-- info: 'SphericalRips.CycleBlock.lt_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CycleBlock.lt_norm

/-- info: 'SphericalRips.CycleBlock.linearIndependent_triple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CycleBlock.linearIndependent_triple

/-- info: 'SphericalRips.CycleBlock.mem_span_triple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CycleBlock.mem_span_triple

/-- info: 'SphericalRips.CycleBlock.triple_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CycleBlock.triple_rel

/-- info: 'SphericalRips.cycle_block_golden' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cycle_block_golden

/-- info: 'SphericalRips.exists_linearIsometryEquiv_of_inner_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_linearIsometryEquiv_of_inner_eq

/-- info: 'SphericalRips.isCycEdge_symm' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isCycEdge_symm

/-- info: 'SphericalRips.isCycEdge_mem_range' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isCycEdge_mem_range

/-- info: 'SphericalRips.isCycEdge_apply_iff' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isCycEdge_apply_iff

/-- info: 'SphericalRips.inner_aug' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_aug

/-- info: 'SphericalRips.FiveCycleTight.two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.FiveCycleTight.two

/-- info: 'SphericalRips.cycle_entries_golden' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cycle_entries_golden

/-- info: 'SphericalRips.inner_eq_of_fiveCycleTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_eq_of_fiveCycleTight

/-- info: 'SphericalRips.alpha_eq_critA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alpha_eq_critA

/-- info: 'SphericalRips.ringIdx_injective' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ringIdx_injective

/-- info: 'SphericalRips.inner_poly5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_poly5

/-- info: 'SphericalRips.c2_eq_neg_cos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.c2_eq_neg_cos

/-- info: 'SphericalRips.pentagon_fiveCycleTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagon_fiveCycleTight

/-- info: 'SphericalRips.lift_fiveCycleTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_fiveCycleTight

/-- info: 'SphericalRips.crit_fiveCycleTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_fiveCycleTight

/-- info: 'SphericalRips.exists_dep_of_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_dep_of_posStressed

/-- info: 'SphericalRips.crit_dep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_dep

/-- info: 'SphericalRips.exists_equiv_extend_fin5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_equiv_extend_fin5

/-- info: 'SphericalRips.isCycEdge_equiv' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isCycEdge_equiv

/-- info: 'SphericalRips.eq_crit_of_fiveCycleTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_crit_of_fiveCycleTight

/-- info: 'SphericalRips.crit_satisfies_fiveCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_satisfies_fiveCycle

/-- info: 'SphericalRips.crit_cycle_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_cycle_entries

/-- info: 'SphericalRips.stressRow_bal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressRow_bal

/-- info: 'SphericalRips.stressRow_apply_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressRow_apply_ne

/-- info: 'SphericalRips.stressRow_self_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressRow_self_pos

/-- info: 'SphericalRips.stress_tight_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stress_tight_degree

/-- info: 'SphericalRips.tight_of_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.tight_of_const

/-- info: 'SphericalRips.fiveCycleTight_of_stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.fiveCycleTight_of_stress

/-- info: 'SphericalRips.pentstress_final' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentstress_final

/-- info: 'SphericalRips.mem_spt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_spt

/-- info: 'SphericalRips.spt_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.spt_subset

/-- info: 'SphericalRips.IsBal.eq_zero_of_not_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsBal.eq_zero_of_not_mem

/-- info: 'SphericalRips.IsBal.pos_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsBal.pos_of_mem

/-- info: 'SphericalRips.IsBal.mem_spt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsBal.mem_spt_iff

/-- info: 'SphericalRips.IsBal.sub_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsBal.sub_mem

/-- info: 'SphericalRips.IsBal.add_dep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsBal.add_dep

/-- info: 'SphericalRips.exists_neg_of_dep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_neg_of_dep

/-- info: 'SphericalRips.ratio_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ratio_test

/-- info: 'SphericalRips.exists_dep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_dep

/-- info: 'SphericalRips.exists_insert_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_insert_symm

/-- info: 'SphericalRips.IsVert.dep_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsVert.dep_eq_zero

/-- info: 'SphericalRips.IsVert.eq_of_spt_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsVert.eq_of_spt_subset

/-- info: 'SphericalRips.IsVert.eq_of_spt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsVert.eq_of_spt_eq

/-- info: 'SphericalRips.exists_vert_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_vert_pos

/-- info: 'SphericalRips.exists_vert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_vert

/-- info: 'SphericalRips.IsVert.exists_erase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsVert.exists_erase

/-- info: 'SphericalRips.exists_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_exchange

/-- info: 'SphericalRips.not_three_verts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_three_verts

/-- info: 'SphericalRips.exists_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_descent

/-- info: 'SphericalRips.isVert_iff_mem_extremePoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isVert_iff_mem_extremePoints

/-- info: 'SphericalRips.mem_vertSupps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_vertSupps

/-- info: 'SphericalRips.exists_adj_of_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_adj_of_center

/-- info: 'SphericalRips.exists_adj_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_adj_zero

/-- info: 'SphericalRips.noSmall_of_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.noSmall_of_pairBound

/-- info: 'SphericalRips.stressed_small_of_fewVerts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressed_small_of_fewVerts

/-- info: 'SphericalRips.mem_posBases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_posBases

/-- info: 'SphericalRips.vertSupps_eq_posBases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.vertSupps_eq_posBases

/-- info: 'SphericalRips.mem_posBases_iff_extreme' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_posBases_iff_extreme

/-- info: 'SphericalRips.extreme_eq_of_spt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.extreme_eq_of_spt_eq

/-- info: 'SphericalRips.fewVerts_of_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.fewVerts_of_pentFree

/-- info: 'SphericalRips.PentFreePts.mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PentFreePts.mono

/-- info: 'SphericalRips.sum_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_fiber

/-- info: 'SphericalRips.stressedSupport_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_spec

/-- info: 'SphericalRips.isStressedSet_stressedSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isStressedSet_stressedSupport

/-- info: 'SphericalRips.IsStressedSet.small_of_fewVerts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.small_of_fewVerts

/-- info: 'SphericalRips.compatible_stressedSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.compatible_stressedSupport

/-- info: 'SphericalRips.stressedSupport_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_small

/-- info: 'SphericalRips.alpha_eq_of_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alpha_eq_of_pentFree

/-- info: 'SphericalRips.band_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.band_of_mem

/-- info: 'SphericalRips.not_stationary_of_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_stationary_of_pentFree

/-- info: 'SphericalRips.alphaStar_mul_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alphaStar_mul_lt

/-- info: 'SphericalRips.rStar_le_zeta_pred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_le_zeta_pred

/-- info: 'SphericalRips.pentFree_of_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentFree_of_bound

/-- info: 'SphericalRips.not_stationaryDiam_of_lt_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_stationaryDiam_of_lt_rStar

/-- info: 'SphericalRips.IsStressedSet.congr_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.congr_crit

/-- info: 'SphericalRips.stressedSupport_congr_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_congr_crit

/-- info: 'SphericalRips.firstPlateau_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.firstPlateau_inclusion

/-- info: 'SphericalRips.IsStressedSet.exists_bal_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.exists_bal_pos

/-- info: 'SphericalRips.not_stationaryDiam_of_lt_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_stationaryDiam_of_lt_zeta

/-- info: 'SphericalRips.simpA_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.simpA_zero

/-- info: 'SphericalRips.simpA_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.simpA_pos

/-- info: 'SphericalRips.simpA_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.simpA_rel

/-- info: 'SphericalRips.simplex_props' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.simplex_props

/-- info: 'SphericalRips.stationary_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_zeta

/-- info: 'SphericalRips.stationary_spectrum_upto_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_spectrum_upto_rStar

/-- info: 'SphericalRips.sum_eq_zero_of_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_eq_zero_of_regular

/-- info: 'SphericalRips.eq_sum_of_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_sum_of_regular

/-- info: 'SphericalRips.mem_of_compatible_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_of_compatible_regular

/-- info: 'SphericalRips.IsStressedSet.regular_of_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.regular_of_zeta

/-- info: 'SphericalRips.stressedSupport_regular_of_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_regular_of_zeta

/-- info: 'SphericalRips.stationary_spectrum_with_supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_spectrum_with_supports

/-- info: 'SphericalRips.stackH_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stackH_rel

/-- info: 'SphericalRips.stackRu_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stackRu_pos

/-- info: 'SphericalRips.stack_g_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_g_factor

/-- info: 'SphericalRips.stack_h_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_h_identity

/-- info: 'SphericalRips.inner_triDir_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_triDir_sum

/-- info: 'SphericalRips.inner_eu3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_eu3

/-- info: 'SphericalRips.norm_sq_eu3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.norm_sq_eu3

/-- info: 'SphericalRips.inner_triDir_sq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_triDir_sq_sum

/-- info: 'SphericalRips.inner_stackPt_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_stackPt_right

/-- info: 'SphericalRips.inner_stackPt_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_stackPt_self

/-- info: 'SphericalRips.eq_stackPt_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_stackPt_of

/-- info: 'SphericalRips.exists_triDir_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_triDir_le

/-- info: 'SphericalRips.sum_three_rot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_three_rot

/-- info: 'SphericalRips.stack_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_rigid

/-- info: 'SphericalRips.IsStressedSet.tight_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.tight_degree

/-- info: 'SphericalRips.IsStressedSet.all_tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.all_tight

/-- info: 'SphericalRips.alpha_mul_of_all_tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alpha_mul_of_all_tight

/-- info: 'SphericalRips.IsStressedSet.exists_bal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.exists_bal

/-- info: 'SphericalRips.stressedSupport_eq_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_eq_image

/-- info: 'SphericalRips.card_pyramidPts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_pyramidPts

/-- info: 'SphericalRips.pyramid_isStressedSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_isStressedSet

/-- info: 'SphericalRips.IsStressedSet.two_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.two_le_card

/-- info: 'SphericalRips.card_le_of_stressedSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_le_of_stressedSet

/-- info: 'SphericalRips.partition_eq_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.partition_eq_of_card

/-- info: 'SphericalRips.cardinal_eq_partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_partition

/-- info: 'SphericalRips.congr_of_equal_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.congr_of_equal_inner

/-- info: 'SphericalRips.cardinal_eq_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_three

/-- info: 'SphericalRips.alphaStar_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alphaStar_two

/-- info: 'SphericalRips.cardinal_eq_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_five

/-- info: 'SphericalRips.s2_stationary_upto_r5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_stationary_upto_r5

/-- info: 'SphericalRips.pentstress_uniqueness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentstress_uniqueness

/-- info: 'SphericalRips.stressedSet_eq_crit_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_eq_crit_of_card

/-- info: 'SphericalRips.stressedSet_eq_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_eq_crit

/-- info: 'SphericalRips.stressedSet_six_s2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_six_s2

/-- info: 'SphericalRips.stressedSupport_eq_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_eq_crit
