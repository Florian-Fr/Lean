import SphericalRips

/-! # Audit: Vietoris–Rips complexes of spheres beyond the simplex scale

For each result listed in `README.md`: a guard on the axioms and, for most of them, the
statement, restated below and checked against the declaration by `example`, or the output of
`#check`. The named
propositions `MWCriterion n`, `HasPolarPartition`, `HasPolarTiling`, `HasKatzAreaTiling`,
`KatzTiling`, `SevenPattern` and `TightGraphCover`, and the other definitions in the statements,
are pinned by `rfl`. All seven are proved: `MWCriterion n` for every
`n` (`mwCriterion`), `KatzTiling` (`katzTiling`; Katz, *Diameter-extremal subsets of spheres*,
Discrete Comput. Geom. 4 (1989), Lemma 3.2), `SevenPattern` (`sevenPattern`), `TightGraphCover`
(`tightGraphCover_uncond`), and `HasPolarTiling`, `HasKatzAreaTiling` and `HasPolarPartition`
(`hasPolarTiling_uncond`, `hasKatzAreaTiling_uncond`, `hasPolarPartition_uncond`). The theorems
first stated with a named proposition as a hypothesis are kept and pinned, and their
hypothesis-free forms are restated and checked as well (suffix `_uncond`, for instance
`first_plateau_homotopyEquiv_uncond`, `thm_cardinal_uncond`, `s2_spectrum_r5_r9_uncond` and
`thm_main_s2_changes_uncond`). The
space `Y_d = Q_d ∪_f D_*` is constructed concretely (`SphericalRips.Attach.Yd`); it has the
homotopy type of a CW complex (the instance `cwType_Yd`), and its frame data, which supply the
hypotheses `PentagonLoop` and `ApexTorus` of the results on an abstract attachment, are
constructed (`SphericalRips.Yd.pentagonFrameData`), so its low-degree homology (Proposition 34) is
proved. Fully formalized, with no cited input and no hypothesis (section `MainTheorems`): Theorem 2
(both lines, homotopy equivalences, with the inclusions; `theorem1`), Corollary 4, the
connectivity theorem (Theorem 3) for every `n ≥ 2` (`main_conn_uncond`), Corollary 35 for `n = 3`
and `n ≥ 6` (`cor_ABV_uncond`), and the refutation of the conjecture of Adams, Bush and Virk
(Conjecture 7.1 of arXiv:2407.15818; `not_abvConjecture_uncond`). Also with no hypothesis and no
cited input: `VR(Sⁿ; r) ≃ Sⁿ` for `0 < r ≤ ζ_n` (Lim, Mémoli and Okutan), with an explicit map
(`Small.vr_homotopyEquiv_sphere`, section `RipsSmallAudit`).

On `S²` the stationary spectrum through `r₉` is unconditional, and Theorem 5 (`thm:main-s2`) is
formalized in full with no hypothesis and no cited input (section `MainS2`, `theorem5`,
`S2Hom.thm_main_s2_full`): `VR(S²; r) ≃ S²` on `(0, r₃]`; the homotopy types on the four intervals
after `r₃, r₅, r₇, r₉` (Theorem 50, `Marked.thm_s2types_models`, section `MarkedCW`), for the
attachment models `Y^{(7)} = Y_3 ∪_{f₇} D₇` and `Y^{(9)} = Y^{(7)} ∪_{f_s} D_s ∪_{f₉} D₉`, which
have the homotopy type of CW complexes (their attaching maps use a chosen equivalence); the
assertion that the homotopy type changes exactly at `r₃ < r₅ < r₇ < r₉`, with the inclusions
between these scales (`S2Hom.thm_main_s2_changes_uncond`); and all four rows of the homology table
(Table 2) in all degrees, with the connectivities (`S2Hom.thm_main_s2_table_full`). Hence every
headline result of the manuscript (Theorems 2, 3 and 5, Corollaries 4 and 35) is formalized with
no hypothesis and no cited input. The inputs are: Theorem 51 in homology,
`Hₖ(Y) ≅ Hₖ(W_p)` for `k ≥ 3` and `(Y, p) = (Y^{(5)}, 5), (Y^{(7)}, 7), (Y^{(9)}_0, 9)`, with the
circle law spaces `T_p` as fibres (`MarkLadder.s2WIdent`, with the degree of the triangle map for
`p = 5`, `MarkLadder.s2WIdentFive`; section `RipsMarkLadderAudit`); the homology of the models
`W_p` in degrees `≥ 3` (section `RipsModelHomAudit`); Proposition 52
(`S2Hom.Y5_homology_uncond`, `S2Hom.Y5_homology_three_uncond`, `S2Hom.Y7_homology_uncond`,
`S2Hom.Y9zero_homology_uncond`); the relative groups of the stack bundle (`eq:stackrel`;
`StackRel.stackRelFour`, `StackRel.stackRelHigh`, section `StackRel`); Proposition 53
(`StackTrans.stackSphereBoundary`, section `StackSphereTransport`; `S2Hom.prop_stacksphere`);
and Proposition 54 in the form used for Proposition 55 (`SweepLaw.rotationSweepOrderTwo`, sections
`RipsSweepAudit` and `RipsSweepLawAudit`; `S2Hom.prop_sweep`), proved by an elementary sweep
argument, not by the manuscript's Borel construction and Serre spectral sequence. With these,
Proposition 55 holds with no hypothesis (`S2Hom.Y9_homology_uncond`). The statements first made
from `StackSphereBoundary` and `RotationSweepOrderTwo` (`S2Hom.Y9_homology_of_sweep`,
`S2Hom.thm_main_s2`, `S2Hom.thm_main_s2_table_uncond`, section `S2Final`) are kept. The homotopy
equivalences `Y^{(p)} ≃ W_p` of Theorem 51 are formalized only in the homology form.
The module `SphericalRips.RipsFinalAudit`
pins the statements of all theorems named in the formal-verification section of the manuscript. -/

open Real Finset SphericalRips TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace Matrix Topology

-- Definitions in the statements

#check @SphericalRips.Eu
#check @SphericalRips.IsUnit
#check @SphericalRips.PairBound
#check @SphericalRips.IsStress
#check @SphericalRips.StationaryDiam
#check @SphericalRips.Balanced
#check @SphericalRips.IsVertex
#check @SphericalRips.FiveVertices
#check @SphericalRips.Rigid
#check @SphericalRips.PosStressed
#check @SphericalRips.PosStressSupport
#check @SphericalRips.stressedSupport
#check @SphericalRips.IsStressedSet
#check @SphericalRips.posBases
#check @SphericalRips.PentFreePts
#check @SphericalRips.PentagonBound
#check @SphericalRips.PentagonEquality
#check @SphericalRips.MWCriterion
#check @SphericalRips.HasPolarPartition
#check @SphericalRips.PolarAreaPartition
#check @SphericalRips.triArea
#check @SphericalRips.zeta
#check @SphericalRips.alphaStar
#check @SphericalRips.rStar
#check @SphericalRips.aP
#check @SphericalRips.rP
#check @SphericalRips.lift
#check @SphericalRips.poly
#check @SphericalRips.pyramid
#check @SphericalRips.pyramidPts
#check @SphericalRips.Idx
#check @SphericalRips.crit
#check @SphericalRips.critWeights
#check @SphericalRips.pentWeights
#check @SphericalRips.PentRegion
#check @SphericalRips.stack
#check @SphericalRips.critSet
#check @SphericalRips.pyramidSet
#check @TopComb.Rips.GeoSphere
#check @AbstractSimplicialComplex.vietorisRipsComplex
#check @AbstractSimplicialComplex.Realization
#check @AbstractSimplicialComplex.realizationMap

/-! ## Definitions and named propositions -/

example (n : ℕ) (D : ℝ) : StationaryDiam n D = (0 < D ∧ D < π ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Eu (n + 1)), IsUnit x ∧ PairBound x (-cos D) ∧
      ∃ w, IsStress x (-cos D) w ∧ w ≠ 0) := rfl

example (n : ℕ) : MWCriterion n = ∀ (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s), s ≤ π →
    (∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) →
    ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r hr).Realization
        (vietorisRipsComplex (GeoSphere n) s (hr.trans_le hrs)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ hr (hr.trans_le hrs) hrs) := rfl

example : HasPolarPartition = ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a → Nonempty (PolarAreaPartition a S.card) := rfl

example (n : ℕ) : PentagonBound n = ∀ T : Finset (Eu (n + 1)), T.card = n + 4 →
    (∀ v ∈ T, ‖v‖ = 1) → (∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar n < ⟪v, w⟫) →
      (posBases T).card ≤ 4 := rfl

example (k : ℕ) : PentagonEquality k = ∀ T : Finset (Eu (k + 2)), T.card = k + 5 →
    (∀ v ∈ T, ‖v‖ = 1) → (∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar (k + 1) ≤ ⟪v, w⟫) →
      5 ≤ (posBases T).card →
        ∃ e : Idx k ≃ T, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i := rfl

example {m : ℕ} (S : Finset (Eu m)) (α : ℝ) : IsStressedSet S α = (S.Nonempty ∧
    (∀ v ∈ S, ‖v‖ = 1) ∧ (∀ v ∈ S, ∀ u ∈ S, v ≠ u → -α ≤ ⟪v, u⟫) ∧
    ∃ W : Eu m → Eu m → ℝ, (∀ v u, 0 ≤ W v u) ∧
      (∀ v u, W v u ≠ 0 → u ∈ S ∧ v ≠ u ∧ ⟪v, u⟫ = -α) ∧
      (∀ v ∈ S, ∑ u ∈ S, W v u • u = (-α * ∑ u ∈ S, W v u) • v) ∧
      (∀ v ∈ S, 0 < ∑ u ∈ S, W v u) ∧ (∀ v u, W v u = W u v)) := rfl

example {ι : Type} [Fintype ι] {d : ℕ} (x : ι → Eu d) : FiveVertices x =
    ∃ p : Fin 5 → ι → ℝ, Function.Injective p ∧ ∀ k, IsVertex x (p k) := rfl

example {ι : Type} [Fintype ι] {d : ℕ} (x : ι → Eu d) (p : ι → ℝ) : IsVertex x p =
    (Balanced x p ∧ ∃ a b, a ≠ b ∧ p a = 0 ∧ p b = 0) := rfl

example {ι : Type} [Fintype ι] {m : ℕ} (x : ι → Eu m) (p : ι → ℝ) : Balanced x p =
    ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • x i = 0) := rfl

example (n : ℕ) : rStar n = arccos (-1 / ((n : ℝ) - 2 + √5)) := rfl
example (n : ℕ) : zeta n = arccos (-1 / ((n : ℝ) + 1)) := rfl
example (p : ℕ) : rP p = arccos (-(cos (π / p) / (1 + cos (π / p)))) := rfl

-- The statements, restated

/-! ## Scales (Section `subsec:lifts`, Section `sec:s2stat`, (eq:cubic)) -/

-- `zeta_lt_rStar_lt_zeta_pred` (RipsScales)
example {n : ℕ} (hn : 2 ≤ n) :
    zeta n < rStar n ∧ rStar n < zeta (n - 1) :=
  zeta_lt_rStar_lt_zeta_pred (n := n) (hn := hn)

-- `rP_three` (RipsScales)
example : rP 3 = zeta 2 :=
  rP_three

-- `rP_five` (RipsScales)
example : rP 5 = rStar 2 :=
  rP_five

-- `r3_lt_r5_lt_r7_lt_r9` (RipsScales)
example : rP 3 < rP 5 ∧ rP 5 < rP 7 ∧ rP 7 < rP 9 :=
  r3_lt_r5_lt_r7_lt_r9

-- `rP_lt_two_pi_div_three` (RipsScales)
example {p : ℕ} (hp : 2 < p) : rP p < 2 * π / 3 :=
  rP_lt_two_pi_div_three (p := p) (hp := hp)

-- `aP_nine_cubic` (RipsScales)
example : 3 * aP 9 ^ 3 + 9 * aP 9 ^ 2 - 3 * aP 9 - 1 = 0 :=
  aP_nine_cubic

-- `eq_aP_nine_of_cubic` (RipsScales)
example {a : ℝ} (h1 : 1 / 3 < a) (h2 : a < 1 / 2)
    (h : 3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1 = 0) : a = aP 9 :=
  eq_aP_nine_of_cubic (a := a) (h1 := h1) (h2 := h2) (h := h)

-- `twelve_div_lt_aP_nine` (RipsScales)
example : 12 / 25 < aP 9 ∧ aP 9 < 49 / 100 :=
  twelve_div_lt_aP_nine

/-! ## The critical configuration `X^*_d` (Section `subsec:lifts`) -/

-- `crit_card_unit_injective` (RipsCritical)
example (k : ℕ) :
    Fintype.card (Idx k) = (k + 1) + 4 ∧ IsUnit (crit k) ∧ Function.Injective (crit k) :=
  crit_card_unit_injective (k := k)

-- `crit_closed_diameter` (RipsCritical)
example (k : ℕ) :
    (∀ i j, arccos ⟪crit k i, crit k j⟫ ≤ rStar (k + 1)) ∧
      ∃ i j, i ≠ j ∧ arccos ⟪crit k i, crit k j⟫ = rStar (k + 1) :=
  crit_closed_diameter (k := k)

-- `stationary_rStar` (RipsStationary)
example (k : ℕ) : StationaryDiam (k + 1) (rStar (k + 1)) :=
  stationary_rStar (k := k)

-- `balanced_crit_pentagon_iff` (RipsPentagon)
example (k : ℕ) (q : Idx k → ℝ) :
    Balanced (crit k) q ↔ ∃ z ∈ PentRegion, q = critWeights k (pentWeights z) :=
  balanced_crit_pentagon_iff (k := k) (q := q)

-- `fiveVertices_crit` (RipsFinal)
example (k : ℕ) : FiveVertices (crit k) :=
  fiveVertices_crit (k := k)

-- `crit_balancing_ncard` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) :
    (Set.extremePoints ℝ {p | Balanced (crit k) p}).ncard = 5 :=
  crit_balancing_ncard (k := k) (hk := hk)

-- `critSet_mem_vietorisRips_iff` (RipsVR)
example (k : ℕ) {r : ℝ} (hr : 0 < r) :
    critSet k ∈ vietorisRipsComplex (GeoSphere (k + 1)) r hr ↔ rStar (k + 1) < r :=
  critSet_mem_vietorisRips_iff (k := k) (r := r) (hr := hr)

-- `critSet_maximal` (RipsVR)
example (k : ℕ) (y : GeoSphere (k + 1))
    (hy : ∀ u ∈ critSet k, dist y u ≤ rStar (k + 1)) : y ∈ critSet k :=
  critSet_maximal (k := k) (y := y) (hy := hy)

/-! ## The pentagon threshold (Theorem `thm:pent`) -/

-- `pent_threshold` (RipsThresholdMain)
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4) (y : ι → Eu (n + 1))
    (hy : IsUnit y) (hband : ∀ i j, i ≠ j → -1 / (n : ℝ) < ⟪y i, y j⟫)
    (h5 : 5 ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard = 5 ∧
      ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ ≤ -alphaStar n :=
  pent_threshold (ι := ι) (n := n) (hn := hn) (hcard := hcard) (y := y) (hy := hy) (hband := hband)
    (h5 := h5)

-- `pent_threshold_arccos` (RipsThresholdMain)
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y)
    (hband : ∀ i j, i ≠ j → arccos ⟪y i, y j⟫ < zeta (n - 1))
    (h5 : 5 ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard = 5 ∧
      ∃ i j, i ≠ j ∧ rStar n ≤ arccos ⟪y i, y j⟫ :=
  pent_threshold_arccos (ι := ι) (n := n) (hn := hn) (hcard := hcard) (y := y) (hy := hy)
    (hband := hband) (h5 := h5)

-- `no_pentagon_of_le_rStar` (RipsThresholdMain)
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y) {r : ℝ} (hr : r ≤ rStar n)
    (hclique : ∀ i j, i ≠ j → arccos ⟪y i, y j⟫ < r) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard ≤ 4 :=
  no_pentagon_of_le_rStar (ι := ι) (n := n) (hn := hn) (hcard := hcard) (y := y) (hy := hy) (r := r)
    (hr := hr) (hclique := hclique)

-- `pentagonBound` (RipsThresholdBridge)
example {n : ℕ} (hn : 2 ≤ n) : PentagonBound n :=
  pentagonBound (n := n) (hn := hn)

-- `pentagonEquality` (RipsThresholdBridge)
example {k : ℕ} (hk : 1 ≤ k) : PentagonEquality k :=
  pentagonEquality (k := k) (hk := hk)

/-! ## Rigidity (Lemma `lem:rigid`, lifts, Lemmas `lem:circle`, `lem:pyramid`, `lem:stack`) -/

-- `crit_rigid` (RipsCritical)
example (k : ℕ) : Rigid (crit k) (alphaStar (k + 1)) :=
  crit_rigid (k := k)

-- `lift_rigid` (RipsLift)
example {m : ℕ} {ι : Type*} {h : ℝ} (x : ι → Eu m) {a : ℝ} (ha : 0 < a) (hrel : h * (1 + a) = a)
    (hrig : Rigid x a) (htight : AllTight x a) : Rigid (lift h x) h :=
  lift_rigid (m := m) (ι := ι) (h := h) (x := x) (a := a) (ha := ha) (hrel := hrel) (hrig := hrig)
    (htight := htight)

-- `poly_rigid` (RipsPolygon)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : Rigid (poly p) (cos (π / p)) :=
  poly_rigid (p := p) (hp := hp) (hp3 := hp3)

-- `pyramid_rigid` (RipsCritical)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : Rigid (pyramid p) (aP p) :=
  pyramid_rigid (p := p) (hp := hp) (hp3 := hp3)

-- `stack_rigid` (RipsCardinalEqStack)
example : Rigid stack (aP 9) :=
  stack_rigid

/-! ## Uniqueness of the critical configuration (Propositions `prop:pentstress`, `prop:nopentstat`) -/

-- `pentstress_uniqueness` (RipsUniqueBridge)
example {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Eu (k + 2)} {α : ℝ} {w : ι → ι → ℝ} (hS : PosStressSupport x α w)
    (hV : FiveVertices x) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) :=
  pentstress_uniqueness (k := k) (ι := ι) (x := x) (α := α) (w := w) (hS := hS) (hV := hV)

-- `crit_posStressSupport` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) :
    ∃ w, PosStressSupport (crit k) (alphaStar (k + 1)) w :=
  crit_posStressSupport (k := k) (hk := hk)

-- `stressedSet_eq_crit` (RipsUniqueBridge)
example {k : ℕ} {S : Finset (Eu (k + 2))} {α : ℝ} (hS : IsStressedSet S α)
    (hα : 0 < α) (hk : α * ((k : ℝ) + 1) < 1) (hne : α * ((k : ℝ) + 2) ≠ 1)
    (hcard : S.card ≤ k + 5) :
    S.card = k + 5 ∧ α = alphaStar (k + 1) ∧
      ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i :=
  stressedSet_eq_crit (k := k) (S := S) (α := α) (hS := hS) (hα := hα) (hk := hk) (hne := hne)
    (hcard := hcard)

-- `stressedSupport_eq_crit` (RipsUniqueBridge)
example {k : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu (k + 2))
    (hx : IsUnit x) {D : ℝ} (h1 : zeta (k + 1) < D) (h2 : D < zeta k)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hcard : (stressedSupport x w).card ≤ k + 5) :
    D = rStar (k + 1) ∧ ∃ e : Idx k ≃ stressedSupport x w,
      ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i :=
  stressedSupport_eq_crit (k := k) (ι := ι) (x := x) (hx := hx) (D := D) (h1 := h1) (h2 := h2)
    (hb := hb) (w := w) (hw := hw) (hw0 := hw0) (hcard := hcard)

/-! ## The stationary gap and the spectrum on `(0, r*_n]` (Theorem `thm:gap`, (MW3), Corollary `cor:nopentstat`) -/

-- `gap_theorem` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) :
    (∀ D, zeta (k + 1) < D → D < rStar (k + 1) → ¬ StationaryDiam (k + 1) D) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) ∧
    StationaryDiam (k + 1) (rStar (k + 1)) :=
  gap_theorem (k := k) (hk := hk)

-- `stationary_gap` (RipsFinal)
example {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (h1 : zeta n < D) (h2 : D < rStar n) :
    ¬ StationaryDiam n D :=
  stationary_gap (n := n) (hn := hn) (D := D) (h1 := h1) (h2 := h2)

-- `IsStressedSet.congr_crit_of_rStar` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) {S : Finset (Eu (k + 2))}
    (hS : IsStressedSet S (alphaStar (k + 1))) :
    ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i :=
  IsStressedSet.congr_crit_of_rStar (k := k) (hk := hk) (S := S) (hS := hS)

-- `stressedSupport_congr_crit_of_rStar` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (x : ι → Eu (k + 2)) (hx : IsUnit x) (hb : PairBound x (alphaStar (k + 1)))
    {w : ι → ι → ℝ} (hw : IsStress x (alphaStar (k + 1)) w) (hw0 : w ≠ 0) :
    ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
      ∀ i, L (crit k i) = e i :=
  stressedSupport_congr_crit_of_rStar (k := k) (hk := hk) (ι := ι) (x := x) (hx := hx) (hb := hb)
    (w := w) (hw := hw) (hw0 := hw0)

-- `not_stationaryDiam_of_lt_zeta` (RipsGapSpectrum)
example {n : ℕ} {D : ℝ} (h0 : 0 < D) (h1 : D < zeta n) :
    ¬ StationaryDiam n D :=
  not_stationaryDiam_of_lt_zeta (n := n) (D := D) (h0 := h0) (h1 := h1)

-- `stationary_spectrum` (RipsFinal)
example {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (h1 : D ≤ rStar n) :
    StationaryDiam n D ↔ D = zeta n ∨ D = rStar n :=
  stationary_spectrum (n := n) (hn := hn) (D := D) (h1 := h1)

-- `stationary_spectrum_supports` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) :
    (∀ D, D ≤ rStar (k + 1) →
      (StationaryDiam (k + 1) D ↔ D = zeta (k + 1) ∨ D = rStar (k + 1))) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (-cos (zeta (k + 1))) → ∀ w, IsStress x (-cos (zeta (k + 1))) w → w ≠ 0 →
        (stressedSupport x w).card = k + 3 ∧ ∀ v ∈ stressedSupport x w,
          ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -1 / ((k : ℝ) + 2)) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) :=
  stationary_spectrum_supports (k := k) (hk := hk)

-- `alpha_eq_of_pentFree` (RipsGap)
example {ι : Type*} [Fintype ι] {n : ℕ} (x : ι → Eu (n + 1)) (hx : IsUnit x) {α : ℝ}
    (hα : 0 < α) (hk : α * n < 1) (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w)
    (hw0 : w ≠ 0) (hpf : PentFreePts (Finset.univ.image x)) :
    α * (n + 1) = 1 ∧ (stressedSupport x w).card = n + 2 ∧
      ∀ v ∈ stressedSupport x w, ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -α :=
  alpha_eq_of_pentFree (ι := ι) (n := n) (x := x) (hx := hx) (α := α) (hα := hα) (hk := hk)
    (hb := hb) (w := w) (hw := hw) (hw0 := hw0) (hpf := hpf)

/-! ## The first plateau, inclusion part (Theorem `thm:firstplateau`, given `MWCriterion n`) -/

-- `first_plateau_inclusion` (RipsFinal)
example {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {r s : ℝ}
    (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  first_plateau_inclusion (n := n) (hn := hn) (hMW := hMW) (r := r) (s := s) (hr := hr) (hrs := hrs)
    (hs := hs)

/-! ## The two-sphere (Section `sec:s2stat`) -/

-- `pyramid_posStressed` (RipsCritical)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : PosStressed (pyramid p) (aP p) :=
  pyramid_posStressed (p := p) (hp := hp) (hp3 := hp3)

-- `stationary_rP` (RipsStationary)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : StationaryDiam 2 (rP p) :=
  stationary_rP (p := p) (hp := hp) (hp3 := hp3)

-- `stack_pairBound` (RipsStack)
example : PairBound stack (aP 9) :=
  stack_pairBound

-- `stack_tight_uu` (RipsStack)
example {i j : Fin 3} (h : i ≠ j) : ⟪stack (.inl i), stack (.inl j)⟫ = -aP 9 :=
  stack_tight_uu (i := i) (j := j) (h := h)

-- `stack_tight_uv` (RipsStack)
example {i j : Fin 3} (h : i ≠ j) :
    ⟪stack (.inl i), stack (.inr (.inl j))⟫ = -aP 9 :=
  stack_tight_uv (i := i) (j := j) (h := h)

-- `stationary_rP_nine_stack` (RipsStack)
example : StationaryDiam 2 (rP 9) :=
  stationary_rP_nine_stack

-- `card_le_of_stressedSet` (RipsCardinalEq)
example (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) :
    S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_of_stressedSet (hP := hP) (p := p) (hp3 := hp3) (S := S) (a := a) (h13 := h13) (ha := ha)
    (hS := hS)

-- `cardinal_eq_partition` (RipsCardinalEq)
example (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a)
    (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ P : PolarAreaPartition a (p + 1), ∀ k, P.Δ k = 2 * π / p ∨ P.Δ k = π - π / p :=
  cardinal_eq_partition (hP := hP) (p := p) (hp3 := hp3) (S := S) (a := a) (h13 := h13) (ha := ha)
    (hS := hS) (hcard := hcard)

-- `cardinal_eq_three` (RipsCardinalEq)
example {S : Finset (Eu 3)} {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2)
    (hS : IsStressedSet S a) (hcard : S.card = 4) :
    a = aP 3 ∧ ∃ e : Option (Fin 3) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 3 i) = e i :=
  cardinal_eq_three (S := S) (a := a) (ha0 := ha0) (ha := ha) (hS := hS) (hcard := hcard)

-- `cardinal_eq_five_s2` (RipsFinal)
example {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP 5)
    (hS : IsStressedSet S a) (hcard : S.card = 6) :
    a = aP 5 ∧ ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i :=
  cardinal_eq_five_s2 (S := S) (a := a) (h13 := h13) (ha := ha) (hS := hS) (hcard := hcard)

-- `pyramid_isStressedSet` (RipsCardinalEq)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) :
    IsStressedSet (pyramidPts p) (aP p) ∧ (pyramidPts p).card = p + 1 :=
  pyramid_isStressedSet (p := p) (hp := hp) (hp3 := hp3)

-- `stressedSet_six_s2` (RipsUniqueBridge)
example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (h13 : 1 / 3 < a) (h12 : a < 1 / 2) (hcard : S.card ≤ 6) :
    S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i :=
  stressedSet_six_s2 (S := S) (a := a) (hS := hS) (h13 := h13) (h12 := h12) (hcard := hcard)

-- `s2_spectrum_upto_r5` (RipsFinal)
example :
    (StationaryDiam 2 (rP 3) ∧ StationaryDiam 2 (rP 5)) ∧
      (∀ D, rP 3 < D → D < rP 5 → ¬ StationaryDiam 2 D) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 5) →
        ∀ w, IsStress x (aP 5) w → w ≠ 0 →
          ∃ e : Option (Fin 5) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 5 i) = e i :=
  s2_spectrum_upto_r5

-- Declarations and transitive axioms

#check @SphericalRips.zeta_lt_rStar_lt_zeta_pred
/-- info: 'SphericalRips.zeta_lt_rStar_lt_zeta_pred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.zeta_lt_rStar_lt_zeta_pred

#check @SphericalRips.rP_three
/-- info: 'SphericalRips.rP_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_three

#check @SphericalRips.rP_five
/-- info: 'SphericalRips.rP_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_five

#check @SphericalRips.r3_lt_r5_lt_r7_lt_r9
/-- info: 'SphericalRips.r3_lt_r5_lt_r7_lt_r9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.r3_lt_r5_lt_r7_lt_r9

#check @SphericalRips.rP_lt_two_pi_div_three
/-- info: 'SphericalRips.rP_lt_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_lt_two_pi_div_three

#check @SphericalRips.aP_nine_cubic
/-- info: 'SphericalRips.aP_nine_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.aP_nine_cubic

#check @SphericalRips.eq_aP_nine_of_cubic
/-- info: 'SphericalRips.eq_aP_nine_of_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_aP_nine_of_cubic

#check @SphericalRips.twelve_div_lt_aP_nine
/-- info: 'SphericalRips.twelve_div_lt_aP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.twelve_div_lt_aP_nine

#check @SphericalRips.crit_card_unit_injective
/-- info: 'SphericalRips.crit_card_unit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_card_unit_injective

#check @SphericalRips.crit_closed_diameter
/-- info: 'SphericalRips.crit_closed_diameter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_closed_diameter

#check @SphericalRips.stationary_rStar
/-- info: 'SphericalRips.stationary_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rStar

#check @SphericalRips.balanced_crit_pentagon_iff
/-- info: 'SphericalRips.balanced_crit_pentagon_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_crit_pentagon_iff

#check @SphericalRips.fiveVertices_crit
/-- info: 'SphericalRips.fiveVertices_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.fiveVertices_crit

#check @SphericalRips.crit_balancing_ncard
/-- info: 'SphericalRips.crit_balancing_ncard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_balancing_ncard

#check @SphericalRips.critSet_mem_vietorisRips_iff
/-- info: 'SphericalRips.critSet_mem_vietorisRips_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSet_mem_vietorisRips_iff

#check @SphericalRips.critSet_maximal
/-- info: 'SphericalRips.critSet_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSet_maximal

#check @SphericalRips.pent_threshold
/-- info: 'SphericalRips.pent_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pent_threshold

#check @SphericalRips.pent_threshold_arccos
/-- info: 'SphericalRips.pent_threshold_arccos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pent_threshold_arccos

#check @SphericalRips.no_pentagon_of_le_rStar
/-- info: 'SphericalRips.no_pentagon_of_le_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_pentagon_of_le_rStar

#check @SphericalRips.pentagonBound
/-- info: 'SphericalRips.pentagonBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagonBound

#check @SphericalRips.pentagonEquality
/-- info: 'SphericalRips.pentagonEquality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagonEquality

#check @SphericalRips.crit_rigid
/-- info: 'SphericalRips.crit_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_rigid

#check @SphericalRips.lift_rigid
/-- info: 'SphericalRips.lift_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_rigid

#check @SphericalRips.poly_rigid
/-- info: 'SphericalRips.poly_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_rigid

#check @SphericalRips.pyramid_rigid
/-- info: 'SphericalRips.pyramid_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_rigid

#check @SphericalRips.stack_rigid
/-- info: 'SphericalRips.stack_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_rigid

#check @SphericalRips.pentstress_uniqueness
/-- info: 'SphericalRips.pentstress_uniqueness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentstress_uniqueness

#check @SphericalRips.crit_posStressSupport
/-- info: 'SphericalRips.crit_posStressSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_posStressSupport

#check @SphericalRips.stressedSet_eq_crit
/-- info: 'SphericalRips.stressedSet_eq_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_eq_crit

#check @SphericalRips.stressedSupport_eq_crit
/-- info: 'SphericalRips.stressedSupport_eq_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_eq_crit

#check @SphericalRips.gap_theorem
/-- info: 'SphericalRips.gap_theorem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.gap_theorem

#check @SphericalRips.stationary_gap
/-- info: 'SphericalRips.stationary_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_gap

#check @SphericalRips.IsStressedSet.congr_crit_of_rStar
/-- info: 'SphericalRips.IsStressedSet.congr_crit_of_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.congr_crit_of_rStar

#check @SphericalRips.stressedSupport_congr_crit_of_rStar
/-- info: 'SphericalRips.stressedSupport_congr_crit_of_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_congr_crit_of_rStar

#check @SphericalRips.not_stationaryDiam_of_lt_zeta
/-- info: 'SphericalRips.not_stationaryDiam_of_lt_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_stationaryDiam_of_lt_zeta

#check @SphericalRips.stationary_spectrum
/-- info: 'SphericalRips.stationary_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_spectrum

#check @SphericalRips.stationary_spectrum_supports
/-- info: 'SphericalRips.stationary_spectrum_supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_spectrum_supports

#check @SphericalRips.alpha_eq_of_pentFree
/-- info: 'SphericalRips.alpha_eq_of_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alpha_eq_of_pentFree

#check @SphericalRips.first_plateau_inclusion
/-- info: 'SphericalRips.first_plateau_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_inclusion

#check @SphericalRips.pyramid_posStressed
/-- info: 'SphericalRips.pyramid_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_posStressed

#check @SphericalRips.stationary_rP
/-- info: 'SphericalRips.stationary_rP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rP

#check @SphericalRips.stack_pairBound
/-- info: 'SphericalRips.stack_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_pairBound

#check @SphericalRips.stack_tight_uu
/-- info: 'SphericalRips.stack_tight_uu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_tight_uu

#check @SphericalRips.stack_tight_uv
/-- info: 'SphericalRips.stack_tight_uv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_tight_uv

#check @SphericalRips.stationary_rP_nine_stack
/-- info: 'SphericalRips.stationary_rP_nine_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rP_nine_stack

#check @SphericalRips.card_le_of_stressedSet
/-- info: 'SphericalRips.card_le_of_stressedSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_le_of_stressedSet

#check @SphericalRips.cardinal_eq_partition
/-- info: 'SphericalRips.cardinal_eq_partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_partition

#check @SphericalRips.cardinal_eq_three
/-- info: 'SphericalRips.cardinal_eq_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_three

#check @SphericalRips.cardinal_eq_five_s2
/-- info: 'SphericalRips.cardinal_eq_five_s2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_five_s2

#check @SphericalRips.pyramid_isStressedSet
/-- info: 'SphericalRips.pyramid_isStressedSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_isStressedSet

#check @SphericalRips.stressedSet_six_s2
/-- info: 'SphericalRips.stressedSet_six_s2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_six_s2

#check @SphericalRips.s2_spectrum_upto_r5
/-- info: 'SphericalRips.s2_spectrum_upto_r5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_spectrum_upto_r5

/-! ## The first plateau: homotopy type and pentagonal cells (modules `RipsJoin*`) -/

-- `first_plateau_homotopyEquiv` (RipsJoinPlateau): Theorem `thm:firstplateau`, homotopy type
example {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {r : ℝ} (hr : zeta n < r)
    (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty (ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
      (TopComb.QuotientJoin (TopComb.Examples.Sphere n)
        (TopComb.CriticalSphere.RegularFrame.SimplexRotationQuotient n))) :=
  first_plateau_homotopyEquiv hn hMW hr hrs h0

-- `first_plateau_homotopyEquiv_simplexJoin` (RipsJoinPlateau)
example {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {r : ℝ} (hr : zeta n < r)
    (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty (ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
      (TopComb.Rips.Plateau.SimplexJoin n)) :=
  first_plateau_homotopyEquiv_simplexJoin hn hMW hr hrs h0

-- `exists_plateau_sandwich` (RipsJoinPlateau): no cited input
example {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (hζc : simplexAngle m < c) :
    ∃ (b : ℝ) (hb : 0 < b) (hbc : b ≤ c), simplexAngle m < b ∧ b < c ∧
      ∃ (f : C(TopComb.Rips.Plateau.SimplexJoin m, JoinPlateau.AThick m hb))
        (g : C(JoinPlateau.AThick m hb, TopComb.Rips.Plateau.SimplexJoin m)),
        (g.comp f).Homotopic (ContinuousMap.id _) ∧
        ((JoinPlateau.athickIncl hb hc hbc).comp (f.comp g)).Homotopic
          (JoinPlateau.athickIncl hb hc hbc) :=
  JoinPlateau.exists_plateau_sandwich hm hc hζc

-- `vrRealization_homotopyEquiv` (RipsJoinPlateau)
example (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ E : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r hr).Realization
        (JoinPlateau.AThick n hr),
      ∀ x, (E.toFun x).1 = TopComb.FiniteProbability.map
        (TopComb.Discontinuity.AngSphere.geoSphereIsometry n)
        (TopComb.ComplexThickening.toThickening (TopComb.vietorisRipsLtComplex (GeoSphere n) hr)
          x).1 :=
  vrRealization_homotopyEquiv n hr

-- `face_balancing_ncard_le_five`, `face_balancing_ncard_le_four`, `exists_pentagonal_face_iff`,
-- `zeroCellEquiv` (RipsJoinPent): Theorem `thm:pent`, `Z_r` form
example {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta (n - 1))
    {σ : Finset (GeoSphere n)} (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr)
    (hcard : σ.card = n + 4) :
    (Set.extremePoints ℝ {p | Balanced (facePts σ) p}).ncard ≤ 5 :=
  face_balancing_ncard_le_five hn hr hrz hσ hcard
example {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hrs : r ≤ rStar n)
    {σ : Finset (GeoSphere n)} (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr)
    (hcard : σ.card = n + 4) :
    (Set.extremePoints ℝ {p | Balanced (facePts σ) p}).ncard ≤ 4 :=
  face_balancing_ncard_le_four hn hr hrs hσ hcard
example {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    (∃ σ ∈ vietorisRipsComplex (GeoSphere n) r hr, σ.card = n + 4 ∧
      (Set.extremePoints ℝ {p | Balanced (facePts σ) p}).ncard = 5) ↔ rStar n < r :=
  exists_pentagonal_face_iff hn hr
noncomputable example {n : ℕ} {r : ℝ} {hr : 0 < r} {σ : Finset (GeoSphere n)}
    (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr) :
    zeroCell (hr := hr) σ ≃ {p : σ → ℝ // Balanced (facePts σ) p} :=
  zeroCellEquiv hσ
example (n : ℕ) (r : ℝ) (hr : 0 < r) (w : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    w ∈ zeroSlice n r hr ↔
      (w : GeoSphere n →₀ ℝ).sum (fun y t => t • (y.toSphere : Eu (n + 1))) = 0 := Iff.rfl
example {n : ℕ} (σ : Finset (GeoSphere n)) (x : σ) :
    facePts σ x = (((x : GeoSphere n).toSphere : Eu (n + 1))) := rfl

#check @SphericalRips.first_plateau_homotopyEquiv
/-- info: 'SphericalRips.first_plateau_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_homotopyEquiv

#check @SphericalRips.first_plateau_homotopyEquiv_simplexJoin
/-- info: 'SphericalRips.first_plateau_homotopyEquiv_simplexJoin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_homotopyEquiv_simplexJoin

#check @SphericalRips.JoinPlateau.exists_plateau_sandwich
/-- info: 'SphericalRips.JoinPlateau.exists_plateau_sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinPlateau.exists_plateau_sandwich

#check @SphericalRips.vrRealization_homotopyEquiv
/-- info: 'SphericalRips.vrRealization_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.vrRealization_homotopyEquiv

#check @SphericalRips.face_balancing_ncard_le_five
/-- info: 'SphericalRips.face_balancing_ncard_le_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.face_balancing_ncard_le_five

#check @SphericalRips.face_balancing_ncard_le_four
/-- info: 'SphericalRips.face_balancing_ncard_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.face_balancing_ncard_le_four

#check @SphericalRips.exists_pentagonal_face_iff
/-- info: 'SphericalRips.exists_pentagonal_face_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_pentagonal_face_iff

#check @SphericalRips.zeroCellEquiv
/-- info: 'SphericalRips.zeroCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.zeroCellEquiv

/-! ## Corollary `cor:coindex`: the coindex plateau (modules `RipsCoindexAction`, `RipsCoindex`)

`V_r = VR_<(S^m; r)` with the antipodal action of `ℤˣ`; `q_m = TopComb.Rips.Plateau.cutoff m` and
`c_{m,k} = TopComb.Rips.cnk m k` are the definitions of the library's formalization of
Lim–Mémoli–Wang (arXiv:2612.10355). The only cited hypothesis is `MWCriterion m`. -/

section CoindexPlateau

open TopComb TopComb.Rips.Plateau GromovHausdorff

#check @SphericalRips.instMulActionUnitsGeoSphere
#check @SphericalRips.instMulActionUnitsVR
#check @SphericalRips.inclusionEquivariant
#check @SphericalRips.PlateauInstance
#check @TopComb.Rips.cnk
#check @TopComb.Rips.Plateau.threshold
#check @TopComb.Rips.Plateau.cutoff
#check @TopComb.Z2.coind
#check @TopComb.Z2.CoindexGE
#check @EquivariantHomotopyEquiv
#check @IsFreeAction
#check @GromovHausdorff.ghDist

example (n : ℕ) : instMulActionUnitsGeoSphere n = Z2.ofInvolution (fun x => -x) neg_involutive :=
  rfl
example (n : ℕ) (r : ℝ) (hr : 0 < r) :
    instMulActionUnitsVR n r hr = realizationMulAction _ ℤˣ := rfl
example (n : ℕ) (x : GeoSphere n) : (-1 : ℤˣ) • x = -x := neg_one_smul_geoSphere x
example (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ⇑(inclusionEquivariant n ha hab) =
      realizationMap (vietorisRipsComplex_mono _ ha (ha.trans_le hab) hab) := rfl
example (n k : ℕ) : cnk n k = criticalScale (Rips.whole n) k := rfl
example (n k : ℕ) : criticalScale (Rips.whole n) k =
    sInf ({r | ∃ (h0 : 0 ≤ r) (hr : r < π), CoindexGE (Rips.action (Rips.whole n) hr h0) k} ∪
      {π}) := rfl
example (m : ℕ) : cutoff m = sSup {n | m + 1 ≤ n ∧ threshold m n = simplexAngle m} := rfl
example (m : ℕ) : zeta m = simplexAngle m := rfl
example (m q : ℕ) : PlateauInstance m q =
    ((∀ (r : ℝ) (h0 : 0 < r), zeta m < r → r ≤ rStar m →
      Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (q : WithBot ℕ∞)) ∧
    ∀ k, q < k → rStar m ≤ cnk m k ∧ rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k)) := rfl

-- `isFreeAction_vietorisRips` (RipsCoindexAction): part (a)
example {n : ℕ} {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    IsFreeAction ℤˣ (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  isFreeAction_vietorisRips hr hrπ

-- `neg_not_mem_of_mem_vietorisRips` (RipsCoindexAction)
example {n : ℕ} {r : ℝ} {hr : 0 < r} (hrπ : r ≤ π) {σ : Finset (GeoSphere n)}
    (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr) {x : GeoSphere n} (hx : x ∈ σ) : -x ∉ σ :=
  neg_not_mem_of_mem_vietorisRips hrπ hσ hx

-- `exists_equivariantHomotopyEquiv_inclusion` (RipsCoindexAction): part (b)
example {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {a b : ℝ} (ha : zeta n < a) (hab : a ≤ b)
    (hb : b ≤ rStar n) :
    ∃ (h0 : 0 < a),
      ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere n) a h0).Realization
          (vietorisRipsComplex (GeoSphere n) b (h0.trans_le hab)).Realization,
        e.toFun = inclusionEquivariant n h0 hab :=
  exists_equivariantHomotopyEquiv_inclusion hn hMW ha hab hb

-- `coindexGE_of_cnk_lt`, `cnk_le_of_coindexGE` (RipsCoindexAction)
example {n k : ℕ} {r : ℝ} (hk : cnk n k < r) (hr : r ≤ π) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r ((cnk_nonneg n k).trans_lt hk)).Realization
      k :=
  coindexGE_of_cnk_lt hk hr
example {n k : ℕ} {r : ℝ} (h0 : 0 < r) (hr : r < π)
    (hc : Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r h0).Realization k) : cnk n k ≤ r :=
  cnk_le_of_coindexGE h0 hr hc

-- `coindexGE_cutoff` (RipsCoindex): the lower bound, unconditional
example {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (h0 : 0 < r) (hr : zeta m < r) (hrπ : r ≤ π) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization (cutoff m) :=
  coindexGE_cutoff hm h0 hr hrπ

-- `coindexGE_vietorisRips_iff` (RipsCoindex)
example {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {r : ℝ} (h0 : 0 < r) (hr : zeta m < r)
    (hrs : r ≤ rStar m) (k : ℕ) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization k ↔ k ≤ cutoff m :=
  coindexGE_vietorisRips_iff hm hMW h0 hr hrs k

-- `coind_vietorisRips_eq_cutoff` (RipsCoindex): part (c), coindex
example {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {r : ℝ} (h0 : 0 < r) (hr : zeta m < r)
    (hrs : r ≤ rStar m) :
    Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞) :=
  coind_vietorisRips_eq_cutoff hm hMW h0 hr hrs

-- `rStar_le_cnk`, `rStar_le_threshold`, `rStar_div_two_le_ghDist` (RipsCoindex)
example {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {k : ℕ} (hk : cutoff m < k) :
    rStar m ≤ cnk m k := rStar_le_cnk hm hMW hk
example {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {k : ℕ} (hk : cutoff m < k) :
    rStar m ≤ threshold m k := rStar_le_threshold hm hMW hk
example {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {k : ℕ} (hk : cutoff m < k) :
    rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) := rStar_div_two_le_ghDist hm hMW hk

-- `coindex_corollary` (RipsCoindex): Corollary `cor:coindex`, all parts
example {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) :
    (∀ (r : ℝ) (h0 : 0 < r), r ≤ π →
      IsFreeAction ℤˣ (vietorisRipsComplex (GeoSphere m) r h0).Realization) ∧
    (∀ a b : ℝ, zeta m < a → ∀ (hab : a ≤ b), b ≤ rStar m → ∃ (h0 : 0 < a),
      ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere m) a h0).Realization
          (vietorisRipsComplex (GeoSphere m) b (h0.trans_le hab)).Realization,
        e.toFun = inclusionEquivariant m h0 hab) ∧
    (∀ (r : ℝ) (h0 : 0 < r), zeta m < r → r ≤ rStar m →
      Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞)) ∧
    ∀ k, cutoff m < k → rStar m ≤ cnk m k ∧ rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) :=
  coindex_corollary hm hMW

-- the instances `m = 2, 3, 4, 7` (RipsCoindex)
example : rStar 3 = 3 * π / 5 := rStar_three
example (hMW : MWCriterion 2) : PlateauInstance 2 6 := plateauInstance_two hMW
example (hMW : MWCriterion 3) : PlateauInstance 3 7 := plateauInstance_three hMW
example (hMW : MWCriterion 4) : PlateauInstance 4 8 := plateauInstance_four hMW
example (hMW : MWCriterion 7) : PlateauInstance 7 15 := plateauInstance_seven hMW
example (hMW : MWCriterion 3) :
    (∀ (r : ℝ) (h0 : 0 < r), arccos (-1 / 4) < r → r ≤ 3 * π / 5 →
      Z2.coind (vietorisRipsComplex (GeoSphere 3) r h0).Realization = ((7 : ℕ) : WithBot ℕ∞)) ∧
    ∀ k, 8 ≤ k → 3 * π / 5 ≤ cnk 3 k ∧ 3 * π / 10 ≤ ghDist (GeoSphere 3) (GeoSphere k) :=
  coindex_three hMW

end CoindexPlateau

-- Axiom guards for Corollary `cor:coindex`

#check @SphericalRips.isFreeAction_vietorisRips
/-- info: 'SphericalRips.isFreeAction_vietorisRips' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isFreeAction_vietorisRips

#check @SphericalRips.neg_not_mem_of_mem_vietorisRips
/-- info: 'SphericalRips.neg_not_mem_of_mem_vietorisRips' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.neg_not_mem_of_mem_vietorisRips

#check @SphericalRips.exists_equivariantHomotopyEquiv_inclusion
/-- info: 'SphericalRips.exists_equivariantHomotopyEquiv_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_equivariantHomotopyEquiv_inclusion

#check @SphericalRips.exists_equivariantHomotopyEquiv_of_homotopyEquiv
/-- info: 'SphericalRips.exists_equivariantHomotopyEquiv_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_equivariantHomotopyEquiv_of_homotopyEquiv

#check @SphericalRips.coindexGE_of_cnk_lt
/-- info: 'SphericalRips.coindexGE_of_cnk_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindexGE_of_cnk_lt

#check @SphericalRips.cnk_le_of_coindexGE
/-- info: 'SphericalRips.cnk_le_of_coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cnk_le_of_coindexGE

#check @SphericalRips.coindexGE_cutoff
/-- info: 'SphericalRips.coindexGE_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindexGE_cutoff

#check @SphericalRips.not_coindexGE_succ_cutoff
/-- info: 'SphericalRips.not_coindexGE_succ_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_coindexGE_succ_cutoff

#check @SphericalRips.coindexGE_vietorisRips_iff
/-- info: 'SphericalRips.coindexGE_vietorisRips_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindexGE_vietorisRips_iff

#check @SphericalRips.coind_vietorisRips_eq_cutoff
/-- info: 'SphericalRips.coind_vietorisRips_eq_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coind_vietorisRips_eq_cutoff

#check @SphericalRips.rStar_le_cnk
/-- info: 'SphericalRips.rStar_le_cnk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_le_cnk

#check @SphericalRips.rStar_le_threshold
/-- info: 'SphericalRips.rStar_le_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_le_threshold

#check @SphericalRips.rStar_div_two_le_ghDist
/-- info: 'SphericalRips.rStar_div_two_le_ghDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_div_two_le_ghDist

#check @SphericalRips.coindex_corollary
/-- info: 'SphericalRips.coindex_corollary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindex_corollary

#check @SphericalRips.rStar_three
/-- info: 'SphericalRips.rStar_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_three

#check @SphericalRips.plateauInstance_two
/-- info: 'SphericalRips.plateauInstance_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_two

#check @SphericalRips.plateauInstance_three
/-- info: 'SphericalRips.plateauInstance_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_three

#check @SphericalRips.plateauInstance_four
/-- info: 'SphericalRips.plateauInstance_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_four

#check @SphericalRips.plateauInstance_seven
/-- info: 'SphericalRips.plateauInstance_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_seven

#check @SphericalRips.coindex_three
/-- info: 'SphericalRips.coindex_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindex_three

/-! ## The stationary spectrum of `S²` on `(r₅, r₉]` (modules `RipsSpec*`) -/

section Spec

open SphericalRips.Ival

-- Definitions and named propositions
#check @SphericalRips.PolarRep
#check @SphericalRips.PolarRep.gap

example (a θ : ℝ) : ringPt a θ = !₂[√(1 - a ^ 2) * cos θ, √(1 - a ^ 2) * sin θ, -a] := rfl

example (S : Finset (Eu 3)) (a : ℝ) (x : Eu 3) :
    tightNbrs S a x = S.filter (fun y => y ≠ x ∧ ⟪x, y⟫ = -a) := rfl

example : HasPolarTiling = ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a →
    (∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) ∧
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1) ∧
    ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π := rfl

example (y : StackIdx → Eu 3) (a : ℝ) : StackPattern y a =
    ((∀ i, ⟪y (.inr (.inr ())), y (.inr (.inl i))⟫ = -a) ∧
      (∀ i j, i ≠ j → ⟪y (.inl i), y (.inl j)⟫ = -a) ∧
      (∀ i j, i ≠ j → ⟪y (.inr (.inl i)), y (.inl j)⟫ = -a)) := rfl

example : SevenPattern = ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 < a → a < 1 / 2 →
    IsStressedSet S a → S.card = 7 →
    ∃ e : StackIdx ≃ S, StackPattern (fun I => (e I : Eu 3)) a := rfl

example : TightGraphCover = ∀ (S : Finset (Eu 3)) (a : ℝ), aP 7 ≤ a → a ≤ aP 9 →
    IsStressedSet S a → (S.card = 8 ∨ S.card = 9) → ∃ G ∈ sevenGraphs, G.1 = S.card ∧
    ∃ x : ℕ → Eu 3, (∀ n < G.1, x n ∈ S) ∧ (∀ n < G.1, ∀ m < G.1, n ≠ m → x n ≠ x m) ∧
      ∀ e ∈ G.2, ⟪x e.1, x e.2⟫ = -a := rfl

example : sevenGraphs = [(8, edgesA), (8, prog0.edges), (8, edgesK), (9, prog1.edges),
    (9, prog2.edges), (9, prog3.edges), (9, prog4.edges)] := rfl

example : edgesA = [(0, 3), (0, 4), (0, 7), (1, 4), (1, 5), (1, 7), (2, 5), (2, 6), (2, 7),
    (3, 6), (3, 7), (4, 7), (5, 7), (6, 7)] := rfl
example : edgesK = [(0, 3), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5),
    (2, 6), (3, 5), (3, 7), (4, 7), (5, 7)] := rfl
example : prog0.edges = [(0, 3), (0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 6), (2, 5),
    (2, 6), (2, 7), (3, 6), (3, 7), (4, 7), (6, 7)] := rfl
example : prog1.edges = [(0, 4), (0, 6), (0, 8), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6),
    (2, 8), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (6, 8), (7, 8)] := rfl
example : prog2.edges = [(0, 4), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6),
    (2, 7), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8)] := rfl
example : prog3.edges = [(0, 3), (0, 4), (0, 7), (0, 8), (1, 4), (1, 5), (1, 7), (2, 5),
    (2, 6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8)] := rfl
example : prog4.edges = [(0, 3), (0, 4), (0, 5), (0, 8), (1, 4), (1, 5), (1, 6), (2, 5),
    (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (4, 7), (4, 8), (6, 8)] := rfl

-- The statements, restated

-- `hasPolarPartition_of_tiling` (RipsSpecPolar)
example (hT : HasPolarTiling) : HasPolarPartition := hasPolarPartition_of_tiling hT

-- `exists_polarRep`, `PolarRep.gap_sum`, `PolarRep.gap_le_pi` (RipsSpecPolar)
example {S : Finset (Eu 3)} (hS : ∀ y ∈ S, ‖y‖ = 1) {a : ℝ} (ha : a ^ 2 < 1) {x : Eu 3}
    (hx : ‖x‖ = 1) : Nonempty (PolarRep S a x) := exists_polarRep hS ha hx
example {S : Finset (Eu 3)} {a : ℝ} {x : Eu 3} (R : PolarRep S a x) (h : 0 < R.k) :
    ∑ i, R.gap i = 2 * π := R.gap_sum h
example {S : Finset (Eu 3)} {a : ℝ} {x : Eu 3} (R : PolarRep S a x) (hS : IsStressedSet S a)
    (hx : x ∈ S) (ha0 : 0 < a) (ha1 : a < 1) (i : Fin R.k) : R.gap i ≤ π :=
  R.gap_le_pi hS hx ha0 ha1 i

-- `cardinal_eq_of_tiling`, `cardinal_eq_pyramid` (RipsSpecCardinal)
example (hT : HasPolarTiling) {p : ℕ} (hp : Odd p) (hp7 : 7 ≤ p) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i :=
  cardinal_eq_of_tiling hT hp hp7 h13 ha hS hcard
example (hT : HasPolarTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i :=
  cardinal_eq_pyramid hT hp hp3 h13 ha hS hcard

-- `stressedSupport_congr_pyramid` (RipsSpecCardinal)
example (hT : HasPolarTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {ι : Type} [Fintype ι]
    (x : ι → Eu 3) (hx : IsUnit x) {D : ℝ} (h1 : zeta 2 ≤ D) (h2 : D ≤ rP p)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hcard : (stressedSupport x w).card = p + 1) :
    D = rP p ∧ ∃ e : Option (Fin p) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ i, L (pyramid p i) = e i :=
  stressedSupport_congr_pyramid hT hp hp3 x hx h1 h2 hb hw hw0 hcard

-- `apex_lemma` (RipsSpecApex)
example {m : ℕ} {S : Finset (Eu m)} {α : ℝ} (hS : IsStressedSet S α) (hα0 : 0 < α)
    (hα1 : α < 1) {x : Eu m} (hx : x ∈ S) (htight : ∀ y ∈ S, y ≠ x → ⟪x, y⟫ = -α) :
    IsStressedSet ((S.erase x).image (apexProj α x)) (α / (1 - α)) ∧
      (∀ y ∈ S.erase x, ⟪apexProj α x y, x⟫ = 0) ∧
      Set.InjOn (apexProj α x) (S.erase x) ∧
      ∀ y ∈ S.erase x, apexLift α x (apexProj α x y) = y :=
  apex_lemma hS hα0 hα1 hx htight
example {m : ℕ} (α : ℝ) (x y : Eu m) :
    apexProj α x y = (1 / √(1 - α ^ 2)) • (y + α • x) := rfl

-- `stack_of_pattern`, `prop_seven` (RipsSpecSeven)
example {a : ℝ} (h13 : 1 / 3 < a) (h12 : a < 1 / 2) (y : StackIdx → Eu 3) (hy : IsUnit y)
    (hinj : Function.Injective y) (hb : PairBound y a) (hP : StackPattern y a) :
    a = aP 9 ∧ ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = y I :=
  stack_of_pattern h13 h12 y hy hinj hb hP
example (hP : SevenPattern) {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 < a) (h12 : a < 1 / 2)
    (hS : IsStressedSet S a) :
    (S.card ≤ 6 → S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i) ∧
    (S.card = 7 → a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ I, L (stack I) = e I) :=
  prop_seven hP h13 h12 hS

-- the certified exclusions and the two hand cases (RipsSpecSpectrum)
example {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000) {x : ℕ → Eu 3}
    (hG : GraphConfig prog4 a x) : False := no_config_prog4 h1 h2 hG
example : 4734 / 10000 ≤ aP 7 := aP_seven_ge
example : aP 9 ≤ 4845 / 10000 := aP_nine_le
example {a : ℝ} (h13 : 1 / 3 < a) (h12 : a < 1 / 2) {x : ℕ → Eu 3}
    (hG : GraphConfig progA a x) : a = aP 7 := heptagon_of_graphA h13 h12 hG

-- `prop_cert`, `s2_spectrum_r5_r9` (RipsSpecSpectrum)
example (hT : HasPolarTiling) (hG : TightGraphCover) {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert hT hG h7 h9 hS hq
example (hT : HasPolarTiling) (hP : SevenPattern) (hG : TightGraphCover) :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9 hT hP hG

end Spec

-- Axiom guards (RipsSpec*)

#check @SphericalRips.hasPolarPartition_of_tiling
/-- info: 'SphericalRips.hasPolarPartition_of_tiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarPartition_of_tiling

#check @SphericalRips.exists_polarRep
/-- info: 'SphericalRips.exists_polarRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_polarRep

#check @SphericalRips.PolarRep.gap_sum
/-- info: 'SphericalRips.PolarRep.gap_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.gap_sum

#check @SphericalRips.PolarRep.gap_le_pi
/-- info: 'SphericalRips.PolarRep.gap_le_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.gap_le_pi

#check @SphericalRips.PolarRep.gap_bounds
/-- info: 'SphericalRips.PolarRep.gap_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.gap_bounds

#check @SphericalRips.cardinal_eq_of_tiling
/-- info: 'SphericalRips.cardinal_eq_of_tiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_of_tiling

#check @SphericalRips.cardinal_eq_pyramid
/-- info: 'SphericalRips.cardinal_eq_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_pyramid

#check @SphericalRips.stressedSupport_congr_pyramid
/-- info: 'SphericalRips.stressedSupport_congr_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_congr_pyramid

#check @SphericalRips.sinusoid_tight
/-- info: 'SphericalRips.sinusoid_tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sinusoid_tight

#check @SphericalRips.apex_lemma
/-- info: 'SphericalRips.apex_lemma' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.apex_lemma

#check @SphericalRips.stack_of_pattern
/-- info: 'SphericalRips.stack_of_pattern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_of_pattern

#check @SphericalRips.prop_seven
/-- info: 'SphericalRips.prop_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.prop_seven

#check @SphericalRips.Ival.safe_of_checkC
/-- info: 'SphericalRips.Ival.safe_of_checkC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Ival.safe_of_checkC

#check @SphericalRips.Ival.exists_normConfig
/-- info: 'SphericalRips.Ival.exists_normConfig' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Ival.exists_normConfig

#check @SphericalRips.Ival.no_config
/-- info: 'SphericalRips.Ival.no_config' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Ival.no_config

#check @SphericalRips.no_config_prog0
/-- info: 'SphericalRips.no_config_prog0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_config_prog0

#check @SphericalRips.no_config_prog1
/-- info: 'SphericalRips.no_config_prog1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_config_prog1

#check @SphericalRips.no_config_prog2
/-- info: 'SphericalRips.no_config_prog2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_config_prog2

#check @SphericalRips.no_config_prog3
/-- info: 'SphericalRips.no_config_prog3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_config_prog3

#check @SphericalRips.no_config_prog4
/-- info: 'SphericalRips.no_config_prog4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_config_prog4

#check @SphericalRips.k4_impossible
/-- info: 'SphericalRips.k4_impossible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.k4_impossible

#check @SphericalRips.heptagon_of_graphA
/-- info: 'SphericalRips.heptagon_of_graphA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.heptagon_of_graphA

#check @SphericalRips.aP_seven_ge
/-- info: 'SphericalRips.aP_seven_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.aP_seven_ge

#check @SphericalRips.aP_nine_le
/-- info: 'SphericalRips.aP_nine_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.aP_nine_le

#check @SphericalRips.prop_cert
/-- info: 'SphericalRips.prop_cert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.prop_cert

#check @SphericalRips.s2_classify
/-- info: 'SphericalRips.s2_classify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_classify

#check @SphericalRips.s2_spectrum_r5_r9
/-- info: 'SphericalRips.s2_spectrum_r5_r9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_spectrum_r5_r9

/-! ## Separation and isolation (modules `RipsSep*`): Mémoli–Wang Lemma 5.2 in every dimension, (MW4), compactness of
stressed sets, and no stationary diameter just above `r*_n` without (MW3) -/

example : HasKatzAreaTiling = ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a → (∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) ∧
      ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π := rfl

example (m : ℕ) (t : ℝ) : RigidLevel m t = ∀ S : Finset (Eu (m + 1)),
    IsStressedSet S (-cos t) → ∀ y : Eu (m + 1), ‖y‖ = 1 → (∀ s ∈ S, cos t ≤ ⟪y, s⟫) →
      y ∈ S := rfl

example (m : ℕ) (S S₀ : Finset (Eu (m + 1))) (η : ℝ) :
    NearSet S S₀ η = ∃ e : S ≃ S₀, ∀ y, dist (e y : Eu (m + 1)) y < η := rfl

example (m : ℕ) (b : ℝ) :
    sepAngle m b = arccos (2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1) := rfl

example {m : ℕ} (hm : 1 ≤ m) {S : Finset (Eu (m + 1))} {α β : ℝ} (hS : IsStressedSet S α)
    (hαβ : α ≤ β) (hβ : β * m < 1) : 0 < α ∧ ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' →
      ⟪y, y'⟫ ≤ 2 * m * β ^ 2 / (1 - ((m : ℝ) - 1) * β) - 1 :=
  hS.separation hm hαβ hβ

example {m : ℕ} (hm : 1 ≤ m) {S : Finset (Eu (m + 1))} {α b : ℝ} (hS : IsStressedSet S α)
    (hb : arccos (-α) ≤ b) (hbz : b < zeta (m - 1)) :
    π / 2 < arccos (-α) ∧ 0 < sepAngle m b ∧ ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' →
      ⟪y, y'⟫ ≤ 2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1 ∧
        sepAngle m b ≤ arccos ⟪y, y'⟫ :=
  hS.separation_angle hm hb hbz

example {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hbz : b < zeta (m - 1)) :
    ∃ N₀ : ℕ, ∀ (S : Finset (Eu (m + 1))) (α : ℝ), arccos (-α) ≤ b → IsStressedSet S α →
      S.card ≤ N₀ :=
  exists_card_le_angle hm hbz

example {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) (x : ι → Eu (m + 1)) (hx : IsUnit x)
    {D b : ℝ} (hD0 : 0 < D) (hDb : D ≤ b) (hbz : b < zeta (m - 1))
    (hpb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    π / 2 < D ∧ IsStressedSet (stressedSupport x w) (-cos D) ∧
      ∀ y ∈ stressedSupport x w, ∀ y' ∈ stressedSupport x w, y ≠ y' →
        ⟪y, y'⟫ ≤ 2 * m * cos b ^ 2 / (1 + ((m : ℝ) - 1) * cos b) - 1 :=
  stressedSupport_separation hm x hx hD0 hDb hbz hpb hw hw0

example {ι : Type*} [Fintype ι] (x : ι → Eu 3) (hx : IsUnit x) {a : ℝ} (ha1 : -1 < a)
    (ha : a < 1 / 2) (hb : PairBound x a) {w : ι → ι → ℝ} (hw : IsStress x a w) (hw0 : w ≠ 0)
    {y z : Eu 3} (hy : y ∈ stressedSupport x w) (hz : z ∈ stressedSupport x w) (hne : y ≠ z) :
    -a ≤ ⟪y, z⟫ ∧ ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1 :=
  stressedSupport_mw4 x hx ha1 ha hb hw hw0 hy hz hne

example : HasPolarTiling ↔ HasKatzAreaTiling := hasPolarTiling_iff_katzArea

example {m : ℕ} (hm : 1 ≤ m) {b t : ℝ} (hbz : b < zeta (m - 1))
    (S : ℕ → Finset (Eu (m + 1))) (D : ℕ → ℝ) (hD : Filter.Tendsto D Filter.atTop (𝓝 t))
    (ht : 0 < t) (hD0 : ∀ k, 0 < D k) (hDb : ∀ k, D k ≤ b)
    (hS : ∀ k, IsStressedSet (S k) (-cos (D k))) :
    ∃ (q : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (e : ∀ k, Fin q ≃ S (φ k))
      (x₀ : Fin q → Eu (m + 1)) (w₀ : Fin q → Fin q → ℝ), Function.Injective x₀ ∧
      (∀ i, Filter.Tendsto (fun k => (e k i : Eu (m + 1))) Filter.atTop (𝓝 (x₀ i))) ∧
      IsUnit x₀ ∧ PairBound x₀ (-cos t) ∧ IsStress x₀ (-cos t) w₀ ∧ w₀ ≠ 0 ∧
      IsStressedSet (stressedSupport x₀ w₀) (-cos t) :=
  exists_stressedSet_limit hm hbz S D hD ht hD0 hDb hS

example {m : ℕ} (hm : 1 ≤ m) {t b : ℝ} (ht : 0 < t) (htb : t < b)
    (hbz : b < zeta (m - 1)) (hrig : RigidLevel m t) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, t + ε < b ∧ ∀ (S : Finset (Eu (m + 1))) (D : ℝ), t < D → D < t + ε →
      IsStressedSet S (-cos D) → ∃ S₀ : Finset (Eu (m + 1)), IsStressedSet S₀ (-cos t) ∧
        NearSet S S₀ η :=
  isolation_right hm ht htb hbz hrig hη

example {m : ℕ} (hm : 1 ≤ m) {t b : ℝ} (ht : 0 < t) (htb : t < b)
    (hbz : b < zeta (m - 1)) (hrig : RigidLevel m t)
    (hno : ∃ η > 0, ∀ (S₀ S : Finset (Eu (m + 1))) (D : ℝ), IsStressedSet S₀ (-cos t) →
      IsStressedSet S (-cos D) → t < D → D < b → ¬ NearSet S S₀ η) :
    ∃ ε > 0, t + ε < b ∧ ∀ D, t < D → D < t + ε → ¬ StationaryDiam m D :=
  no_stationary_right_of_rigid hm ht htb hbz hrig hno

example {k : ℕ} (hk : 1 ≤ k) : RigidLevel (k + 1) (rStar (k + 1)) := rigidLevel_rStar hk

example {n : ℕ} (hn : 2 ≤ n) : ∃ ε > 0, rStar n + ε < zeta (n - 1) ∧
    ∀ D, rStar n < D → D < rStar n + ε → ¬ StationaryDiam n D :=
  no_stationary_right_rStar hn

/-- info: 'SphericalRips.exists_supportReduce' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_supportReduce

/-- info: 'SphericalRips.exists_inner_le_neg_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_inner_le_neg_sqrt

/-- info: 'SphericalRips.IsStressedSet.alpha_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.alpha_pos

/-- info: 'SphericalRips.IsStressedSet.inner_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.inner_le

/-- info: 'SphericalRips.IsStressedSet.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.separation

/-- info: 'SphericalRips.IsStressedSet.separation_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.separation_angle

/-- info: 'SphericalRips.exists_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_card_le

/-- info: 'SphericalRips.exists_card_le_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_card_le_angle

/-- info: 'SphericalRips.stressedSupport_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_separation

/-- info: 'SphericalRips.exists_stressedSupport_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_stressedSupport_card_le

/-- info: 'SphericalRips.IsStressedSet.mw4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.mw4

/-- info: 'SphericalRips.stressedSupport_mw4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_mw4

/-- info: 'SphericalRips.hasPolarTiling_clause_mw4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarTiling_clause_mw4

/-- info: 'SphericalRips.hasPolarTiling_iff_katzArea' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarTiling_iff_katzArea

/-- info: 'SphericalRips.hasPolarPartition_of_katzArea' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarPartition_of_katzArea

/-- info: 'SphericalRips.exists_stress_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_stress_limit

/-- info: 'SphericalRips.exists_stressedSet_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_stressedSet_limit

/-- info: 'SphericalRips.isolation_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isolation_right

/-- info: 'SphericalRips.isolation_right_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isolation_right_stationary

/-- info: 'SphericalRips.no_stationary_right_of_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_stationary_right_of_rigid

/-- info: 'SphericalRips.rigidLevel_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rigidLevel_rStar

/-- info: 'SphericalRips.no_stationary_right_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.no_stationary_right_rStar

/-! ## Law spaces and the balancing tilt (modules `RipsLaw*`): Lemma `lem:band` in full, the balancing tilt, the labeled
balanced spaces `E_N` with the radial collar, and the non-merging law spaces `B'^C_N` with their
support-filtration pushout -/

section LawSpaces

open SphericalRips.Law

-- definitions
example {m : ℕ} {ι : Type*} (x : ι → Eu m) (B : Finset ι) :
    IsPosBasis x B = (B.card = m + 1 ∧ depSub x B = ⊥ ∧ ∃ p, IsBal x B p ∧ ∀ i ∈ B, 0 < p i) :=
  rfl
example {m : ℕ} {ι : Type*} (x : ι → Eu m) :
    FullPosSpan x = ((0 : Eu m) ∈ interior (convexHull ℝ (Set.range x))) := rfl
example {m : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu m) (q : ι → ℝ) (w : Eu m) :
    tiltVec x q w = fun i => q i * exp ⟪w, x i⟫ / ∑ j, q j * exp ⟪w, x j⟫ := rfl
example {m : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu m) (q : ι → ℝ) :
    IsTiltable x q = ((∀ i, 0 ≤ q i) ∧ ∃ B, IsPosBasis x B ∧ ∀ i ∈ B, 0 < q i) := rfl
example (m : ℕ) (α : ℝ) : BandParam m α = (0 ≤ α ∧ α * ((m : ℝ) - 1) < 1) := rfl
example (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : balLab m N α C =
    {z | z.1 ∈ bandTup m (Fin N) α ∧ C (Finset.univ.image z.1) ∧ IsBal z.1 Finset.univ z.2} :=
  rfl
example (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) :
    zeroStr m N α C =
      {z : BalLab m N α C | ∃ i, (z : (Fin N → Eu m) × (Fin N → ℝ)).2 i = 0} := rfl
example {m N : ℕ} (z : (Fin N → Eu m) × (Fin N → ℝ)) :
    lawKey z = (Finset.univ.val.map fun i => (z.1 i, z.2 i)).filter fun a => a.2 ≠ 0 := rfl

-- Lemma `lem:band`(1)
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu m}
    (hN : NoSmall x Finset.univ) : FullPosSpan x ↔ ∃ p, IsBal x Finset.univ p :=
  fullPosSpan_iff_exists_isBal hN
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι} (hN : NoSmall x S)
    {q : ι → ℝ} (hq : IsBal x S q) : ∃ p, IsBal x S p ∧ ∀ j ∈ S, 0 < p j :=
  exists_isBal_pos hN hq
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}
    (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q) :
    Module.finrank ℝ (depSub x S) = S.card - (m + 1) := finrank_depSub hN hq
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι} (hN : NoSmall x S)
    {B : Finset ι} (hBS : B ⊆ S) : IsPosBasis x B ↔ ∃ p, IsVert x S p ∧ spt S p = B :=
  isPosBasis_iff_exists_isVert hN hBS
example {m : ℕ} {ι : Type*} {x : ι → Eu m} {S : Finset ι} {p : ι → ℝ} (hp : IsVert x S p) :
    (S.filter fun i => p i = 0).card = S.card - (m + 1) := isVert_card_zeros hp
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S U : Finset ι} (hN : NoSmall x S)
    (hUS : U ⊆ S) (hU : U.card = m + 2) {q : ι → ℝ} (hq : IsBal x S q) (hqU : spt S q ⊆ U) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ vertSupps x S U = {U.erase a, U.erase b} :=
  vertSupps_eq_pair hN hUS hU hq hqU
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι} (hN : NoSmall x S)
    {q : ι → ℝ} (hq : IsBal x S q) {i : ι} (hqi : q i = 0) :
    ∃ p, IsBal x S p ∧ p i = 0 ∧ ∀ j ∈ S, j ≠ i → 0 < p j := exists_facet hN hq hqi
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}
    (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q) {i : ι} (hi : i ∈ S) (hqi : q i = 0) :
    Module.finrank ℝ (depSub x (S.erase i)) = S.card - (m + 2) :=
  finrank_depSub_erase hN hq hi hqi

-- Lemma `lem:band`(2)
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x₀ : ι → Eu m} {B : Finset ι}
    (h : IsPosBasis x₀ B) : ∀ᶠ x in 𝓝 x₀, IsPosBasis x B := h.eventually
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x₀ : ι → Eu m}
    (hN : NoSmall x₀ Finset.univ) :
    ∀ᶠ x in 𝓝 x₀, SphericalRips.Law.posBasesOf x = SphericalRips.Law.posBasesOf x₀ :=
  eventually_posBases_eq hN
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    (hαm : α * ((m : ℝ) - 1) < 1) :
    IsClopen {x : bandTup m ι α | FullPosSpan (x : ι → Eu m)} := isClopen_fullPosSpan hα hαm
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    (hαm : α * ((m : ℝ) - 1) < 1) :
    IsLocallyConstant fun x : bandTup m ι α => SphericalRips.Law.posBasesOf (x : ι → Eu m) :=
  isLocallyConstant_posBases hα hαm

-- the balancing tilt
example {m : ℕ} {ι : Type*} [Fintype ι] {x : ι → Eu m} {q : ι → ℝ} (h : IsTiltable x q) :
    ∃ w, (∑ i, tiltVec x q w i • x i = 0) ∧ ∀ w', tiltZ x q w ≤ tiltZ x q w' :=
  exists_balancing h
example {m : ℕ} {ι : Type*} [Fintype ι] {x : ι → Eu m} {q : ι → ℝ} (h : IsTiltable x q) :
    IsBal x Finset.univ (balTilt x q) := balTilt_isBal h
example {m : ℕ} {ι : Type*} [Fintype ι] {x : ι → Eu m} {q : ι → ℝ} (h : IsTiltable x q)
    (i : ι) : balTilt x q i = 0 ↔ q i = 0 := balTilt_eq_zero_iff h i
example {m : ℕ} {ι : Type*} [Fintype ι] {x : ι → Eu m} {q : ι → ℝ} (h : IsTiltable x q)
    (hq : IsBal x Finset.univ q) : balTilt x q = q := balTilt_eq_self h hq
example {m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → Eu m} {q : ι → ℝ}
    (σ : κ ≃ ι) : balTilt (x ∘ σ) (q ∘ σ) = balTilt x q ∘ σ := balTilt_comp_equiv σ
example {m : ℕ} {ι : Type*} [Fintype ι] :
    ContinuousOn (fun z : (ι → Eu m) × (ι → ℝ) => balTilt z.1 z.2) (tiltableSet m ι) :=
  continuousOn_balTilt
example {m : ℕ} {ι : Type*} [Fintype ι] :
    ContinuousOn (fun z : (ι → Eu m) × (ι → ℝ) => balW z.1 z.2) (tiltableSet m ι) :=
  continuousOn_balW
example {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu m}
    (hN : NoSmall x Finset.univ) {p : ι → ℝ} (hp : IsBal x Finset.univ p) : IsTiltable x p :=
  isTiltable_of_isBal hN hp

-- the radial collar and the cofibrations
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α) :
    TauCeti.HasHomotopyExtensionProperty (zeroStr m N α C) :=
  hasHomotopyExtensionProperty_zeroStr hα
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α) :
    TauCeti.HasHomotopyExtensionProperty (zeroStrQ m N α C) :=
  hasHomotopyExtensionProperty_zeroStrQ hα

-- the non-merging law spaces
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} : T2Space (BLaw m N α C) := inferInstance
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α)
    (hC : CClosed m N α C) : CompactSpace (BLaw m N α C) := compactSpace_bLaw hα hC
example {m N : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α)
    (hC : CClosed m N α C) (h : α ≤ α') :
    Topology.IsClosedEmbedding (BLaw.mono h : BLaw m N α C → BLaw m N α' C) :=
  isClosedEmbedding_bLawMono hα hC h
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α)
    (hC : CClosed m N α C) :
    Topology.IsClosedEmbedding (BLaw.pad hα : BLaw m N α C → BLaw m (N + 1) α C) :=
  isClosedEmbedding_bLawPad hα hC
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} {z z' : BalLab m N α C}
    (hz : z ∉ zeroStr m N α C) (h : BLaw.mk z = BLaw.mk z') :
    ∃ ρ : Equiv.Perm (Fin N), z' = ρ • z := exists_smul_eq_of_mk_eq hz h
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α)
    (hC : CClosed m N α C) (hCh : Hereditary C) :
    CategoryTheory.IsPushout (TopCat.ofHom (zeroStrQIncl (m := m) (N := N) (α := α) (C := C)))
      (TopCat.ofHom (zeroDel hα hC hCh)) (TopCat.ofHom BLaw.ofQ)
      (TopCat.ofHom (BLaw.pad hα)) := isPushout_bLaw hα hC hCh

end LawSpaces

-- Axiom guards (RipsLaw*)

/-- info: 'SphericalRips.Law.isClopen_fullPosSpan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isClopen_fullPosSpan

/-- info: 'SphericalRips.Law.isLocallyConstant_posBases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isLocallyConstant_posBases

/-- info: 'SphericalRips.Law.finrank_depSub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.finrank_depSub

/-- info: 'SphericalRips.Law.exists_facet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_facet

/-- info: 'SphericalRips.Law.vertSupps_eq_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.vertSupps_eq_pair

/-- info: 'SphericalRips.Law.continuousOn_balTilt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.continuousOn_balTilt

/-- info: 'SphericalRips.Law.balTilt_comp_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.balTilt_comp_equiv

/-- info: 'SphericalRips.Law.exists_balancing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_balancing

/-- info: 'SphericalRips.Law.hasHomotopyExtensionProperty_zeroStrQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.hasHomotopyExtensionProperty_zeroStrQ

/-- info: 'SphericalRips.Law.t2Space_bLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.t2Space_bLaw

/-- info: 'SphericalRips.Law.isPushout_bLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isPushout_bLaw

/-- info: 'SphericalRips.Law.transport_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.transport_smul

/-! ## Descent without flows (modules RipsMWGordan, RipsMWField, RipsMWStep, RipsMWDescent)

Fixed-label discrete descent: the Gordan alternative in stress form,
closedness of the `N`-label stationary diameters, an `S_N`-equivariant Lipschitz ascent field, and
the descent deformation of closed diameter sublevels. Definitions pinned by `rfl`. -/

example (n N : ℕ) (D : ℝ) : StationaryN n N D = (0 < D ∧ D < π ∧
    ∃ x : Fin N → Eu (n + 1), IsUnit x ∧ PairBound x (-cos D) ∧
      ∃ w, IsStress x (-cos D) w ∧ w ≠ 0) := rfl

example (n N : ℕ) : StressedCos n N =
    {c | ∃ x : Fin N → Eu (n + 1), IsUnit x ∧ PairBound x (-c) ∧
      ∃ w, IsStress x (-c) w ∧ w ≠ 0} := rfl

example (n N : ℕ) (b : ℝ) : DiamLe n N b = {x | IsUnit x ∧ PairBound x (-cos b)} := rfl

example (n N : ℕ) (a b : ℝ) : DiamBand n N a b =
    {x | IsUnit x ∧ cos b ≤ minIn x ∧ minIn x ≤ cos a} := rfl

example {ι : Type} [Fintype ι] {m : ℕ} (x : ι → Eu m) :
    minIn x = (Finset.univ : Finset (ι × ι)).fold min 1 fun p => ⟪x p.1, x p.2⟫ := rfl

example {ι : Type} [Fintype ι] {m : ℕ} (x : ι → Eu m) (η : ℝ) (i j : ι) :
    NearTight x η i j = (i ≠ j ∧ ⟪x i, x j⟫ ≤ minIn x + η) := rfl

example {ι : Type} {m : ℕ} (x v : ι → Eu m) (i j : ι) :
    pairVar x v i j = ⟪v i, x j⟫ + ⟪x i, v j⟫ := rfl

example {ι : Type} {m : ℕ} (x v : ι → Eu m) : tproj x v = fun i => v i - ⟪v i, x i⟫ • x i := rfl

example (n N : ℕ) (a b : ℝ) (H : C(unitInterval × DiamLe n N b, DiamLe n N b)) :
    IsDescentDeformation n N a b H ↔
      ((∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x)).1 ∈ DiamLe n N a) ∧
        (∀ s x (c : ℝ), PairBound x.1 c → PairBound (H (s, x)).1 c) ∧
        (∀ s x (τ : Equiv.Perm (Fin N)) (hx : (fun i => x.1 (τ i)) ∈ DiamLe n N b),
          (H (s, ⟨_, hx⟩)).1 = fun i => (H (s, x)).1 (τ i)) ∧
        ∀ s x (i j : Fin N), (H (s, x)).1 i = (H (s, x)).1 j ↔ x.1 i = x.1 j) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

example {n N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) :
    ∃ H : C(unitInterval × DiamLe n N b, DiamLe n N b), IsDescentDeformation n N a b H :=
  exists_descentDeformation ha hab hb hst

example {n : ℕ} (N : ℕ) {r s b : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s ≤ π)
    (h : ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) (hb0 : 0 ≤ b) (hbs : b < s) :
    ∃ a, 0 < a ∧ a < r ∧
      ∃ H : C(unitInterval × DiamLe n N b, DiamLe n N b), IsDescentDeformation n N a b H :=
  exists_descentDeformation_of_mw N hr hrs hs h hb0 hbs

#check @SphericalRips.gordan_alternative
/-- info: 'SphericalRips.gordan_alternative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.gordan_alternative

#check @SphericalRips.exists_ascent_of_not_stressed
/-- info: 'SphericalRips.exists_ascent_of_not_stressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_ascent_of_not_stressed

#check @SphericalRips.isClosed_stressedCos
/-- info: 'SphericalRips.isClosed_stressedCos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isClosed_stressedCos

#check @SphericalRips.isClosed_stationaryN_Icc
/-- info: 'SphericalRips.isClosed_stationaryN_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isClosed_stationaryN_Icc

#check @SphericalRips.stationaryDiam_iff_exists_stationaryN
/-- info: 'SphericalRips.stationaryDiam_iff_exists_stationaryN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationaryDiam_iff_exists_stationaryN

#check @SphericalRips.exists_room_below
/-- info: 'SphericalRips.exists_room_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_room_below

#check @SphericalRips.exists_room_below_Icc
/-- info: 'SphericalRips.exists_room_below_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_room_below_Icc

#check @SphericalRips.exists_room_below_of_mw
/-- info: 'SphericalRips.exists_room_below_of_mw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_room_below_of_mw

#check @SphericalRips.exists_ascentField
/-- info: 'SphericalRips.exists_ascentField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_ascentField

#check @SphericalRips.nonempty_ascentField
/-- info: 'SphericalRips.nonempty_ascentField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.nonempty_ascentField

#check @SphericalRips.step_pair_estimate
/-- info: 'SphericalRips.step_pair_estimate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.step_pair_estimate

#check @SphericalRips.nrm_ne_of_ne
/-- info: 'SphericalRips.nrm_ne_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.nrm_ne_of_ne

#check @SphericalRips.exists_descentDeformation
/-- info: 'SphericalRips.exists_descentDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_descentDeformation

#check @SphericalRips.IsDescentDeformation.mem_diamLe
/-- info: 'SphericalRips.IsDescentDeformation.mem_diamLe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsDescentDeformation.mem_diamLe

#check @SphericalRips.IsDescentDeformation.mem_of_isClopen
/-- info: 'SphericalRips.IsDescentDeformation.mem_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsDescentDeformation.mem_of_isClopen

#check @SphericalRips.IsDescentDeformation.mem_of_isClopen'
/-- info: 'SphericalRips.IsDescentDeformation.mem_of_isClopen'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsDescentDeformation.mem_of_isClopen'

#check @SphericalRips.exists_homotopyEquiv_of_deformation
/-- info: 'SphericalRips.exists_homotopyEquiv_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_homotopyEquiv_of_deformation

#check @SphericalRips.diamLe_homotopyEquiv
/-- info: 'SphericalRips.diamLe_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.diamLe_homotopyEquiv

#check @SphericalRips.exists_descentDeformation_of_mw
/-- info: 'SphericalRips.exists_descentDeformation_of_mw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_descentDeformation_of_mw

#check @SphericalRips.mem_diamLe_iff
/-- info: 'SphericalRips.mem_diamLe_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_diamLe_iff

#check @SphericalRips.mem_diamLe_iff_arccos
/-- info: 'SphericalRips.mem_diamLe_iff_arccos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mem_diamLe_iff_arccos

/-! ## Symmetry groups and the circle lemma (modules `RipsSym*`): Lemma `lem:circle` (classification), the symmetry groups of the
critical configurations (`X^*_d`: `D₅ × S_{d-2}` and `G⁺`; odd pyramids and polygons: `D_p`,
`C_p`; the stack `Σ`: `D₃`, `C₃`), determinant `-1` symmetries, and Lemma `lem:stack` -/

example (m : ℕ) {ι : Type*} (x : ι → Eu m) (g : Eu m ≃ₗᵢ[ℝ] Eu m) :
    g ∈ symmGroup x ↔ ∀ v, g v ∈ Set.range x ↔ v ∈ Set.range x := Iff.rfl

example (m : ℕ) {ι : Type*} (x : ι → Eu m) (g : Eu m ≃ₗᵢ[ℝ] Eu m) :
    g ∈ symmGroupPlus x ↔
      g ∈ symmGroup x ∧ LinearMap.det (g.toLinearEquiv : Eu m →ₗ[ℝ] Eu m) = 1 := Iff.rfl

example (p : ℕ) (a : ZMod p) : polyM p a = polyZ p (a.val : ℤ) := rfl

example (p : ℕ) (a x : ZMod p) : dihedralFun (DihedralGroup.r a) x = x + a := rfl

example (p : ℕ) (a x : ZMod p) : dihedralFun (DihedralGroup.sr a) x = -a - x := rfl

example (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) (a : ZMod 5) (j : Fin k) :
    critPerm k g (.inl a) = .inl (dihedralFun g.1 a) ∧ critPerm k g (.inr j) = .inr (g.2 j) :=
  ⟨rfl, rfl⟩

-- Lemma `lem:circle`
example {S : Finset (Eu 2)} {α : ℝ} (hS : IsStressedSet S α) (hα1 : -1 < α) (hα2 : α < 1) :
    ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ α = cos (π / p) ∧
      ∃ g : Eu 2 ≃ₗᵢ[ℝ] Eu 2, isoDet 2 g = 1 ∧
        (S : Set (Eu 2)) = Set.range (fun i => g (poly p i)) :=
  hS.circle hα1 hα2

example {ι : Type*} [Fintype ι] (x : ι → Eu 2) (hx : IsUnit x) {D : ℝ} (hD0 : 0 < D)
    (hDπ : D < π) (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w)
    (hw0 : w ≠ 0) :
    ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ D = π * (1 - 1 / p) ∧
      ∃ g : Eu 2 ≃ₗᵢ[ℝ] Eu 2, isoDet 2 g = 1 ∧
        (stressedSupport x w : Set (Eu 2)) = Set.range (fun i => g (poly p i)) :=
  stressedSupport_circle x hx hD0 hDπ hb hw hw0

example {D : ℝ} : StationaryDiam 1 D ↔ ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ D = π * (1 - 1 / p) :=
  stationaryDiam_one_iff

-- Regular odd polygon: `D_p`, reflections of determinant `-1`, `C_p`
noncomputable example (p : ℕ) [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    DihedralGroup p ≃* symmGroup (polyM p) := polySymmEquiv hp hp3

example (p : ℕ) [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) (g : DihedralGroup p) (a : ZMod p) :
    (polySymmEquiv hp hp3 g : Eu 2 ≃ₗᵢ[ℝ] Eu 2) (polyM p a) = polyM p (dihedralFun g a) ∧
      isoDet 2 (polySymmEquiv hp hp3 g) = ((dihedralSign p g : ℤ) : ℝ) :=
  ⟨polySymmEquiv_apply hp hp3 g a, isoDet_polySymmEquiv hp hp3 g⟩

example (p : ℕ) [NeZero p] : symmGroup (poly p) = symmGroup (polyM p) := symmGroup_poly_eq

noncomputable example (p : ℕ) [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    Multiplicative (ZMod p) ≃* symmGroupPlus (polyM p) := polySymmPlusEquiv hp hp3

example (p : ℕ) [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    ∃ g ∈ symmGroup (poly p), isoDet 2 g = -1 := exists_polySymm_det_neg hp hp3

-- Regular odd pyramids (`p ≥ 5`): `D_p` fixing the apex, `C_p`
example (p : ℕ) [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) (g : DihedralGroup p)
    (o : Option (ZMod p)) :
    (pyramidSymmEquiv hp hp5 g : Eu 3 ≃ₗᵢ[ℝ] Eu 3) (pyramidM p o) =
        pyramidM p (Option.map (dihedralFun g) o) ∧
      isoDet 3 (pyramidSymmEquiv hp hp5 g) = ((dihedralSign p g : ℤ) : ℝ) :=
  ⟨pyramidSymmEquiv_apply hp hp5 g o, isoDet_pyramidSymmEquiv hp hp5 g⟩

example (p : ℕ) [NeZero p] : symmGroup (pyramid p) = symmGroup (pyramidM p) :=
  symmGroup_pyramid_eq

noncomputable example (p : ℕ) [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) :
    Multiplicative (ZMod p) ≃* symmGroupPlus (pyramidM p) := pyramidSymmPlusEquiv hp hp5

example (p : ℕ) [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) :
    ∃ g ∈ symmGroup (pyramid p), isoDet 3 g = -1 := exists_pyramidSymm_det_neg hp hp5

-- `X^*_d`: `D₅ × S_{d-2}`, determinants, `G⁺`
noncomputable example (k : ℕ) : DihedralGroup 5 × Equiv.Perm (Fin k) ≃* symmGroup (critM k) :=
  critSymmEquiv k

example (k : ℕ) : symmGroup (crit k) = symmGroup (critM k) := symmGroup_crit_eq k

example (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) (I : ZMod 5 ⊕ Fin k) :
    (critSymmEquiv k g : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2)) (critM k I) = critM k (critPerm k g I) ∧
      isoDet (k + 2) (critSymmEquiv k g) =
        ((dihedralSign 5 g.1 : ℤ) : ℝ) * ((Equiv.Perm.sign g.2 : ℤ) : ℝ) :=
  ⟨critSymmEquiv_apply k g I, isoDet_critSymmEquiv k g⟩

example (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    (critSymmEquiv k g : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2)) ∈ symmGroupPlus (critM k) ↔
      dihedralSign 5 g.1 = Equiv.Perm.sign g.2 := critSymmEquiv_mem_plus_iff k g

example (k : ℕ) : ∃ g ∈ symmGroup (crit k), isoDet (k + 2) g = -1 := exists_critSymm_det_neg k

example (g : DihedralGroup 5 × Equiv.Perm (Fin 1)) :
    (critSymmEquiv 1 g : Eu 3 ≃ₗᵢ[ℝ] Eu 3) ∈ symmGroupPlus (critM 1) ↔
      ∃ a, g.1 = DihedralGroup.r a := critSymmPlus_one g

noncomputable example : Multiplicative (ZMod 5) ≃* symmGroupPlus (critM 1) := critSymmPlusEquivOne

example (k : ℕ) {a b : Fin k} (hab : a ≠ b) (c : ZMod 5) :
    (critSymmEquiv k (DihedralGroup.sr c, Equiv.swap a b) : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2)) ∈
      symmGroupPlus (critM k) := critSymm_refl_swap_mem_plus k hab c

example (k : ℕ) {pe : Equiv.Perm (Fin k)} (hpe : pe.IsThreeCycle) :
    (critSymmEquiv k (1, pe) : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2)) ∈ symmGroupPlus (critM k) ∧
      ∀ a, (critSymmEquiv k (1, pe) : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2)) (critM k (.inl a)) =
        critM k (.inl a) := critSymm_threeCycle_mem_plus k hpe

-- Lemma `lem:stack`
example :
    (∀ I J, ⟪stack I, stack J⟫ = -aP 9 ↔ StackTight I J) ∧
    (∀ I J, I ≠ J → ¬ StackTight I J → -aP 9 < ⟪stack I, stack J⟫) ∧
    PosStressed stack (aP 9) ∧ Rigid stack (aP 9) ∧
    Nonempty (DihedralGroup 3 ≃* symmGroup stack) ∧
    (∀ g ∈ symmGroup stack, g (stack (.inr (.inr ()))) = stack (.inr (.inr ()))) ∧
    (∃ g ∈ symmGroup stack, isoDet 3 g = -1) ∧
    Nonempty (Multiplicative (ZMod 3) ≃* symmGroupPlus stack) := lem_stack

example (g : DihedralGroup 3) :
    isoDet 3 (stackSymmEquiv g) = ((dihedralSign 3 g : ℤ) : ℝ) := isoDet_stackSymmEquiv g

-- Copies and the action on `P(X)`
example (m : ℕ) {ι : Type*} {x : ι → Eu m} {g : Eu m ≃ₗᵢ[ℝ] Eu m} (hg : g ∈ symmGroup x)
    (hdet : isoDet m g = -1) (L : Eu m ≃ₗᵢ[ℝ] Eu m) :
    ∃ L' : Eu m ≃ₗᵢ[ℝ] Eu m, isoDet m L' = 1 ∧
      Set.range (fun i => L' (x i)) = Set.range (fun i => L (x i)) :=
  exists_rotation_copy hg hdet L

example (m : ℕ) {ι : Type*} [Fintype ι] {x : ι → Eu m} (hx : Function.Injective x)
    (g : symmGroup x) {p : ι → ℝ} (hp : Balanced x p) :
    Balanced x (fun i => p ((symmPerm hx g)⁻¹ i)) := balanced_comp_symmPerm hx g hp

example (m : ℕ) {ι : Type*} {x : ι → Eu m} (hx : Function.Injective x) :
    (symmPerm hx).range = gramPerms x := range_symmPerm hx

#check @SphericalRips.lem_circle
/-- info: 'SphericalRips.lem_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lem_circle

#check @SphericalRips.IsStressedSet.circle
/-- info: 'SphericalRips.IsStressedSet.circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.circle

#check @SphericalRips.stressedSupport_circle
/-- info: 'SphericalRips.stressedSupport_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_circle

#check @SphericalRips.stationaryDiam_one_iff
/-- info: 'SphericalRips.stationaryDiam_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationaryDiam_one_iff

#check @SphericalRips.polySymmEquiv
/-- info: 'SphericalRips.polySymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.polySymmEquiv

#check @SphericalRips.isoDet_polySymmEquiv
/-- info: 'SphericalRips.isoDet_polySymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isoDet_polySymmEquiv

#check @SphericalRips.polySymmPlusEquiv
/-- info: 'SphericalRips.polySymmPlusEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.polySymmPlusEquiv

#check @SphericalRips.exists_polySymm_det_neg
/-- info: 'SphericalRips.exists_polySymm_det_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_polySymm_det_neg

#check @SphericalRips.pyramidSymmEquiv
/-- info: 'SphericalRips.pyramidSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramidSymmEquiv

#check @SphericalRips.isoDet_pyramidSymmEquiv
/-- info: 'SphericalRips.isoDet_pyramidSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isoDet_pyramidSymmEquiv

#check @SphericalRips.pyramidSymmPlusEquiv
/-- info: 'SphericalRips.pyramidSymmPlusEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramidSymmPlusEquiv

#check @SphericalRips.exists_pyramidSymm_det_neg
/-- info: 'SphericalRips.exists_pyramidSymm_det_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_pyramidSymm_det_neg

#check @SphericalRips.critSymmEquiv
/-- info: 'SphericalRips.critSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSymmEquiv

#check @SphericalRips.isoDet_critSymmEquiv
/-- info: 'SphericalRips.isoDet_critSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isoDet_critSymmEquiv

#check @SphericalRips.critSymmEquiv_mem_plus_iff
/-- info: 'SphericalRips.critSymmEquiv_mem_plus_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSymmEquiv_mem_plus_iff

#check @SphericalRips.exists_critSymm_det_neg
/-- info: 'SphericalRips.exists_critSymm_det_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_critSymm_det_neg

#check @SphericalRips.critSymmPlus_one
/-- info: 'SphericalRips.critSymmPlus_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSymmPlus_one

#check @SphericalRips.critSymmPlusEquivOne
/-- info: 'SphericalRips.critSymmPlusEquivOne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSymmPlusEquivOne

#check @SphericalRips.critSymm_refl_swap_mem_plus
/-- info: 'SphericalRips.critSymm_refl_swap_mem_plus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSymm_refl_swap_mem_plus

#check @SphericalRips.critSymm_threeCycle_mem_plus
/-- info: 'SphericalRips.critSymm_threeCycle_mem_plus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSymm_threeCycle_mem_plus

#check @SphericalRips.lem_stack
/-- info: 'SphericalRips.lem_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lem_stack

#check @SphericalRips.stack_tight_iff
/-- info: 'SphericalRips.stack_tight_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_tight_iff

#check @SphericalRips.stack_lt_of_not_tight
/-- info: 'SphericalRips.stack_lt_of_not_tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_lt_of_not_tight

#check @SphericalRips.stackSymmEquiv
/-- info: 'SphericalRips.stackSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stackSymmEquiv

#check @SphericalRips.isoDet_stackSymmEquiv
/-- info: 'SphericalRips.isoDet_stackSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isoDet_stackSymmEquiv

#check @SphericalRips.stackSymmPlusEquiv
/-- info: 'SphericalRips.stackSymmPlusEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stackSymmPlusEquiv

#check @SphericalRips.exists_rotation_copy
/-- info: 'SphericalRips.exists_rotation_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_rotation_copy

#check @SphericalRips.balanced_comp_symmPerm
/-- info: 'SphericalRips.balanced_comp_symmPerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_comp_symmPerm

#check @SphericalRips.range_symmPerm
/-- info: 'SphericalRips.range_symmPerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.range_symmPerm

#check @SphericalRips.symmGroup_crit_eq
/-- info: 'SphericalRips.symmGroup_crit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.symmGroup_crit_eq

#check @SphericalRips.symmGroup_pyramid_eq
/-- info: 'SphericalRips.symmGroup_pyramid_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.symmGroup_pyramid_eq

#check @SphericalRips.symmGroup_poly_eq
/-- info: 'SphericalRips.symmGroup_poly_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.symmGroup_poly_eq

/-! ## Law-space descent (modules `RipsLawDesc*`): Proposition `prop:descent` in the non-merging balanced law
spaces `B'^C_N` (descent on a clopen condition, tilt transport, pushout induction) -/

section LawDescent

open SphericalRips.Law

-- definitions
example (n N : ℕ) (K : Set (Fin N → Eu (n + 1))) (D : ℝ) : StationaryOn n N K D =
    (0 < D ∧ D < π ∧ ∃ x ∈ K, SphericalRips.IsUnit x ∧ PairBound x (-cos D) ∧
      ∃ w, IsStress x (-cos D) w ∧ w ≠ 0) := rfl
example (m N : ℕ) (C : Finset (Eu m) → Prop) :
    condTup m N C = {x | FullPosSpan x ∧ C (Finset.univ.image x)} := rfl
example (n N : ℕ) (C : Finset (Eu (n + 1)) → Prop) (D : ℝ) :
    StationaryC n N C D = StationaryOn n N (condTup (n + 1) N C) D := rfl
example (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) :
    CAdm m N α C = IsClopen {x : bandTup m (Fin N) α |
      FullPosSpan (x : Fin N → Eu m) ∧ C (Finset.univ.image (x : Fin N → Eu m))} := rfl
example (m : ℕ) (C : Finset (Eu m) → Prop) :
    Hereditary C = ∀ S T : Finset (Eu m), S ⊆ T → C T → C S := rfl

-- the descent deformation on a clopen condition (no stationary value on `K`)
example {n N : ℕ} {K : Set (Fin N → Eu (n + 1))} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π) (hKsub : K ⊆ DiamLe n N b)
    (hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K))
    (hKp : ∀ x ∈ K, ∀ τ : Equiv.Perm (Fin N), (fun i => x (τ i)) ∈ K)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D) :
    ∃ H : C(unitInterval × K, K), IsDescentOn n N a K H :=
  exists_descentOn ha hab hb hKsub hKcl hKp hst

-- admissible conditions
example {m N : ℕ} {α : ℝ} (hα : BandParam m α) : CAdm m N α fun _ => True := cAdm_true hα
example {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α)
    (hloc : ∀ x ∈ bandTup m (Fin N) α, FullPosSpan x →
      ∀ᶠ y in 𝓝 x, y ∈ bandTup m (Fin N) α → (C (Finset.univ.image y) ↔ C (Finset.univ.image x))) :
    CAdm m N α C := cAdm_of_eventually hα hloc

-- Proposition `prop:descent`
example {n : ℕ} {C : Finset (Eu (n + 1)) → Prop} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π) (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b))
    (hCh : Hereditary C) (N : ℕ) (hadm : ∀ N' ≤ N, CAdm (n + 1) N' (-cos b) C)
    (hst : ∀ N' ≤ N, ∀ D, a ≤ D → D ≤ b → ¬ StationaryC n N' C D) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) C) (BLaw (n + 1) N (-cos b) C),
      e.toFun = BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) :=
  bLaw_descent ha hab hb hα hα' hCh N hadm hst
example {n : ℕ} {C : Finset (Eu (n + 1)) → Prop} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π) (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b))
    (hCh : Hereditary C) (hadm : ∀ N, CAdm (n + 1) N (-cos b) C)
    (hst : ∀ N D, a ≤ D → D ≤ b → ¬ StationaryC n N C D) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) C) (BLaw (n + 1) N (-cos b) C),
      e.toFun = BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) :=
  bLaw_descent_all ha hab hb hα hα' hCh hadm hst N
example {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b))
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryDiam n D) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True),
      e.toFun = BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) :=
  bLaw_descent_true ha hab hb hα hα' hst N

end LawDescent

-- Axiom guards (RipsLawDesc*)

#check @SphericalRips.Law.isClosed_stressedCosOn
/-- info: 'SphericalRips.Law.isClosed_stressedCosOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isClosed_stressedCosOn

#check @SphericalRips.Law.exists_ascentField_on
/-- info: 'SphericalRips.Law.exists_ascentField_on' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_ascentField_on

#check @SphericalRips.Law.exists_descentOn
/-- info: 'SphericalRips.Law.exists_descentOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_descentOn

#check @SphericalRips.Law.LabDescent.homotopyEquivQ
/-- info: 'SphericalRips.Law.LabDescent.homotopyEquivQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.LabDescent.homotopyEquivQ

#check @SphericalRips.Law.LabDescent.homotopyEquivZeroQ
/-- info: 'SphericalRips.Law.LabDescent.homotopyEquivZeroQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.LabDescent.homotopyEquivZeroQ

#check @SphericalRips.Law.cAdm_of_eventually
/-- info: 'SphericalRips.Law.cAdm_of_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.cAdm_of_eventually

#check @SphericalRips.Law.nonempty_labDescent
/-- info: 'SphericalRips.Law.nonempty_labDescent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.nonempty_labDescent

#check @SphericalRips.Law.exists_bLaw_homotopyEquiv
/-- info: 'SphericalRips.Law.exists_bLaw_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_bLaw_homotopyEquiv

#check @SphericalRips.Law.bLaw_descent
/-- info: 'SphericalRips.Law.bLaw_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_descent

#check @SphericalRips.Law.bLaw_descent_all
/-- info: 'SphericalRips.Law.bLaw_descent_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_descent_all

#check @SphericalRips.Law.bLaw_descent_true
/-- info: 'SphericalRips.Law.bLaw_descent_true' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_descent_true

/-! ## Attachment homology (modules `RipsAttHom*`): relative homology of the attached disk bundles (`eq:relH2`, `lem:attach`)

Pins of the low-degree relative homology of `(D, S) = G ×_H (P, ∂P)` and of an attachment
`Y = Q ∪_f D`, proved with no Thom isomorphism (Cartan–Leray corner of the covering
`G × (P, ∂P) → (D, S)`), and guards on their axioms. -/

section AttachmentHomology

open CategoryTheory CategoryTheory.Limits Module SphericalRips.AttHom

-- The Cartan–Leray corner for a free action on a chain complex (general homological lemma).
example {H : Type} [Group H] {K K' : ChainComplex (ModuleCat.{0} ℤ) ℕ} {A : ChainAction H K}
    {q : K ⟶ K'} (hq : IsCoinvariants A q) (hfree : ∀ j, A.FreeAt j) {n : ℕ}
    (hK : ∀ j < n, IsZero (K.homology j)) {j : ℕ} (hj : j < n) : IsZero (K'.homology j) :=
  isZero_homology_of_corner hq hfree hK hj

-- The corner for a quotient covering of pairs `(E, p⁻¹ S) → (B, S)`.
example {H : Type} [Group H] {E : TopCat.{0}} [MulAction H E] [ContinuousConstSMul H E]
    {B : TopCat.{0}} (p : E ⟶ B) (hp : IsQuotientCoveringMap p H) (S : Set B) {n : ℕ}
    (hE : ∀ j < n, IsZero ((TopPair.ofSubset (p ⁻¹' S)).singularHomology Rz j)) :
    Function.Surjective (TopPair.singularHomologyMap (coverPairMap p S) Rz n) :=
  singularHomologyMap_cover_surjective p hp S hE

section Bundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [PathConnectedSpace G] (H : Subgroup G) [Finite H]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {μ : F → ℝ}
  (hμ : IsDiskGauge μ) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)

-- `Hⱼ(D, S) = 0` below the rank `r` of the fibre.
example {j : ℕ} (hj : j < finrank ℝ F) : IsZero ((attPair H ρ hρ).singularHomology Rz j) :=
  isZero_attPair H ρ hρ hμ hj

-- `Hᵣ(D, S)` is generated by the class of the fibre over the base point.
example (x : Hr (attPair H ρ hρ) (finrank ℝ F)) : ∃ k : ℤ, x = k • attFibreClass H ρ hρ hμ :=
  attTop_eq_zsmul H ρ hρ hμ x

-- Orientable fibres: `Hᵣ(D, S) ≅ ℤ`, fibre class ↦ 1.
example (hor : ∀ h : H, 0 < ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det) :
    attTopEquivInt H ρ hρ hμ hor (attFibreClass H ρ hρ hμ) = 1 :=
  attTopEquivInt_fibreClass H ρ hρ hμ hor

-- Non-orientable fibres: `Hᵣ(D, S) ≅ ℤ/2`, fibre class ↦ 1.
example (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) :
    attTopEquivZModTwo H ρ hρ hμ hnor (attFibreClass H ρ hρ hμ) = 1 :=
  attTopEquivZModTwo_fibreClass H ρ hρ hμ hnor

-- Excision for the attachment `Y = Q ∪_f D`.
example {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ) (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap Φ hA.mapsTo) R n) :=
  isIso_attach_attPair H ρ hρ hμ hA R n

-- The relative groups of `(Y, Q)`: vanishing below `r`, and order of the fibre class.
example {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ) {j : ℕ} (hj : j < finrank ℝ F) :
    IsZero ((TopPair.ofSubset Q).singularHomology Rz j) :=
  isZero_attach H ρ hρ hμ hA hj

example {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ)
    (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) (k : ℤ) :
    k • attachFibreClass H ρ hρ hμ hA = 0 ↔ 2 ∣ k :=
  zsmul_attachFibreClass_eq_zero_iff_of_not_orientable H ρ hρ hμ hA hnor k

end Bundle

end AttachmentHomology

/-- info: 'SphericalRips.AttHom.isZero_homology_of_corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isZero_homology_of_corner

/-- info: 'SphericalRips.AttHom.homologyMap_surjective_of_corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.homologyMap_surjective_of_corner

/-- info: 'SphericalRips.AttHom.mem_span_of_homologyMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.mem_span_of_homologyMap_eq_zero

/-- info: 'SphericalRips.AttHom.isZero_singularHomology_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isZero_singularHomology_of_cover

/-- info: 'SphericalRips.AttHom.singularHomologyMap_cover_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.singularHomologyMap_cover_surjective

/-- info: 'SphericalRips.AttHom.mem_span_of_singularHomologyMap_cover_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.mem_span_of_singularHomologyMap_cover_eq_zero

/-- info: 'SphericalRips.AttHom.isIso_toThom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isIso_toThom

/-- info: 'SphericalRips.AttHom.isZero_diskPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isZero_diskPair

/-- info: 'SphericalRips.AttHom.isIso_fibreIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isIso_fibreIncl

/-- info: 'SphericalRips.AttHom.singularHomologyMap_linPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.singularHomologyMap_linPair

/-- info: 'SphericalRips.AttHom.isDiskGauge_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isDiskGauge_gauge

/-- info: 'SphericalRips.AttHom.diskSet_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.diskSet_gauge

/-- info: 'SphericalRips.AttHom.gauge_apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.gauge_apply_eq

/-- info: 'SphericalRips.AttHom.isQuotientCoveringMap_attMk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isQuotientCoveringMap_attMk

/-- info: 'SphericalRips.AttHom.singularHomologyMap_translPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.singularHomologyMap_translPair

/-- info: 'SphericalRips.AttHom.isZero_attPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isZero_attPair

/-- info: 'SphericalRips.AttHom.attFibreIncl_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attFibreIncl_surjective

/-- info: 'SphericalRips.AttHom.attTop_eq_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attTop_eq_zsmul

/-- info: 'SphericalRips.AttHom.zsmul_attFibreClass_eq_zero_of_orientable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.zsmul_attFibreClass_eq_zero_of_orientable

/-- info: 'SphericalRips.AttHom.zsmul_attFibreClass_eq_zero_iff_of_not_orientable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.zsmul_attFibreClass_eq_zero_iff_of_not_orientable

/-- info: 'SphericalRips.AttHom.attTopEquivInt_fibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attTopEquivInt_fibreClass

/-- info: 'SphericalRips.AttHom.attTopEquivZModTwo_fibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attTopEquivZModTwo_fibreClass

/-- info: 'SphericalRips.AttHom.singularHomologyMap_attFibreInclAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.singularHomologyMap_attFibreInclAt

/-- info: 'SphericalRips.AttHom.isIso_singularHomologyMap_attach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isIso_singularHomologyMap_attach

/-- info: 'SphericalRips.AttHom.isIso_attach_attPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isIso_attach_attPair

/-- info: 'SphericalRips.AttHom.isZero_attach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.isZero_attach

/-- info: 'SphericalRips.AttHom.attach_eq_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attach_eq_zsmul

/-- info: 'SphericalRips.AttHom.attachTopEquivInt_fibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attachTopEquivInt_fibreClass

/-- info: 'SphericalRips.AttHom.attachTopEquivZModTwo_fibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attachTopEquivZModTwo_fibreClass

/-- info: 'SphericalRips.AttHom.zsmul_attachFibreClass_eq_zero_iff_of_orientable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.zsmul_attachFibreClass_eq_zero_iff_of_orientable

/-- info: 'SphericalRips.AttHom.zsmul_attachFibreClass_eq_zero_iff_of_not_orientable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.zsmul_attachFibreClass_eq_zero_iff_of_not_orientable

/-- info: 'SphericalRips.AttHom.singularHomologyδ_attachFibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.singularHomologyδ_attachFibreClass

/-- info: 'SphericalRips.AttHom.attach_subspace_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attach_subspace_surjective

/-- info: 'SphericalRips.AttHom.attach_subspace_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attach_subspace_injective

/-- info: 'SphericalRips.AttHom.attach_subspace_ker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attach_subspace_ker

/-- info: 'SphericalRips.AttHom.attach_range_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.attach_range_iff

-- Group homology: integral group homology of `A₄`, `C₃ ⊂ A₄`, and Borel constructions (`RipsGrpHom*`),
-- inputs of `prop:sweep` (§`sec:s2hom`).

example : Nonempty (groupHomology (Rep.trivial ℤ SphericalRips.GrpHom.A4M ℤ) 3 ≃ₗ[ℤ] ZMod 6) :=
  ⟨SphericalRips.GrpHom.groupHomologyThreeA4⟩

example : Nonempty (SphericalRips.GrpHom.A4M ≃* alternatingGroup (Fin 4)) :=
  ⟨SphericalRips.GrpHom.a4MulEquiv⟩

example {H : Type} [Group H] (eH : H ≃* SphericalRips.GrpHom.A4M) (C : Subgroup H)
    (hC : Nat.card C = 3) :
    Nat.card (groupHomology (Rep.trivial ℤ H ℤ) 3 ⧸
      LinearMap.range (SphericalRips.GrpHom.subgroupMap C 3).hom) = 2 :=
  SphericalRips.GrpHom.nat_card_groupHomologyThree_quotient_range eH C hC

#check @SphericalRips.GrpHom.groupHomologyOneA4
/-- info: 'SphericalRips.GrpHom.groupHomologyOneA4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.groupHomologyOneA4

#check @SphericalRips.GrpHom.groupHomologyTwoA4
/-- info: 'SphericalRips.GrpHom.groupHomologyTwoA4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.groupHomologyTwoA4

#check @SphericalRips.GrpHom.groupHomologyThreeA4
/-- info: 'SphericalRips.GrpHom.groupHomologyThreeA4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.groupHomologyThreeA4

#check @SphericalRips.GrpHom.subsingleton_groupHomologyFourA4
/-- info: 'SphericalRips.GrpHom.subsingleton_groupHomologyFourA4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.subsingleton_groupHomologyFourA4

#check @SphericalRips.GrpHom.a4MulEquiv
/-- info: 'SphericalRips.GrpHom.a4MulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.a4MulEquiv

#check @SphericalRips.GrpHom.groupHomologyThreeOfMulEquiv
/-- info: 'SphericalRips.GrpHom.groupHomologyThreeOfMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.groupHomologyThreeOfMulEquiv

#check @SphericalRips.GrpHom.injective_groupHomology_map_subtype
/-- info: 'SphericalRips.GrpHom.injective_groupHomology_map_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.injective_groupHomology_map_subtype

#check @SphericalRips.GrpHom.subsingleton_groupHomologyTwo_subgroup
/-- info: 'SphericalRips.GrpHom.subsingleton_groupHomologyTwo_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.subsingleton_groupHomologyTwo_subgroup

#check @SphericalRips.GrpHom.nat_card_groupHomologyThree_subgroup
/-- info: 'SphericalRips.GrpHom.nat_card_groupHomologyThree_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.nat_card_groupHomologyThree_subgroup

#check @SphericalRips.GrpHom.nat_card_groupHomologyThree_quotient_range
/-- info: 'SphericalRips.GrpHom.nat_card_groupHomologyThree_quotient_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.nat_card_groupHomologyThree_quotient_range

#check @SphericalRips.GrpHom.borelInducedHomotopyEquiv
/-- info: 'SphericalRips.GrpHom.borelInducedHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.borelInducedHomotopyEquiv

#check @SphericalRips.GrpHom.borelInducedHomologyEquiv
/-- info: 'SphericalRips.GrpHom.borelInducedHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.borelInducedHomologyEquiv

#check @SphericalRips.GrpHom.milnorBaseHomologyIsoGroupHomology_naturality
/-- info: 'SphericalRips.GrpHom.milnorBaseHomologyIsoGroupHomology_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.milnorBaseHomologyIsoGroupHomology_naturality

#check @SphericalRips.GrpHom.borelPointHomologyEquivGroupHomology
/-- info: 'SphericalRips.GrpHom.borelPointHomologyEquivGroupHomology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.borelPointHomologyEquivGroupHomology

#check @SphericalRips.GrpHom.borelHomologyThreeA4
/-- info: 'SphericalRips.GrpHom.borelHomologyThreeA4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.borelHomologyThreeA4

#check @SphericalRips.GrpHom.injective_baseSubgroupMap
/-- info: 'SphericalRips.GrpHom.injective_baseSubgroupMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.injective_baseSubgroupMap

#check @SphericalRips.GrpHom.subsingleton_baseHomologyTwo_subgroup
/-- info: 'SphericalRips.GrpHom.subsingleton_baseHomologyTwo_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.subsingleton_baseHomologyTwo_subgroup

#check @SphericalRips.GrpHom.nat_card_baseHomologyThree_quotient_range
/-- info: 'SphericalRips.GrpHom.nat_card_baseHomologyThree_quotient_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.nat_card_baseHomologyThree_quotient_range

#check @SphericalRips.GrpHom.borelOrbitHomologyEquiv
/-- info: 'SphericalRips.GrpHom.borelOrbitHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.GrpHom.borelOrbitHomologyEquiv

/-- info: 'SphericalRips.AttHom.fibre_δ_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.fibre_δ_bijective

/-- info: 'SphericalRips.AttHom.contractibleSpace_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.AttHom.contractibleSpace_disk

/-! ## Katz's count (modules `RipsKatz*`): Katz's count of tight pairs on `S²` from Katz's tiling lemma
(named proposition `KatzTiling`); unconditional easy half, faces `F_x`, common neighbours, degree
bound, planar double cover; `P_x ⊆ FV(x)` -/

example : KatzTiling = ∀ (S : Finset (Eu 3)) (a : ℝ), a < 1 / 2 → IsStressedSet S a →
    ∀ c : Eu 3, ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ ∃ f ∈ tightFace S a x, c = t • f := rfl

example (S : Finset (Eu 3)) (a : ℝ) (x : Eu 3) :
    tightFace S a x = convexHull ℝ (tightNbrs S a x : Set (Eu 3)) := rfl

example (S : Finset (Eu 3)) (a : ℝ) : polarBody S a = {w | ∀ x ∈ S, -a ≤ ⟪x, w⟫} := rfl

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ∑ x ∈ S, (tightNbrs S a x).card + 4 ≤ 4 * S.card :=
  hS.sum_card_tightNbrs_add_four_le ha

example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (ha : a < 1 / 2) : ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4 :=
  hS.sum_card_tightNbrs_eq hK ha

example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (ha : a < 1 / 2) : polarBody S a = convexHull ℝ (S : Set (Eu 3)) :=
  polarBody_eq_convexHull hK hS ha

example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (ha : a < 1 / 2) {G : Set (Eu 3)} (hG : Convex.IsFacet (convexHull ℝ (S : Set (Eu 3))) G) :
    ∃ x ∈ S, G = tightFace S a x :=
  exists_eq_tightFace_of_isFacet hK hS ha hG

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) {x : Eu 3}
    (hx : x ∈ S) : Convex.IsFacet (convexHull ℝ (S : Set (Eu 3))) (tightFace S a x) :=
  hS.isFacet_tightFace ha hx

example (hK : KatzTiling) :
    HasKatzAreaTiling ↔ ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
      IsStressedSet S a →
        ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  hasKatzAreaTiling_iff hK

example {S : Finset (Eu 3)} {a : ℝ} (hunit : ∀ v ∈ S, ‖v‖ = 1) (ha : a ≠ 0) {y z : Eu 3}
    (hyz : y ≠ z) : (tightNbrs S a y ∩ tightNbrs S a z).card ≤ 2 :=
  card_inter_tightNbrs_le_two hunit ha hyz

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) {x : Eu 3}
    (hx : x ∈ S) : 3 ≤ (tightNbrs S a x).card :=
  hS.three_le_card_tightNbrs ha hx

example {S : Finset (Eu 3)} {a : ℝ} (hunit : ∀ v ∈ S, ‖v‖ = 1)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -a ≤ ⟪v, u⟫) (ha : -1 ≤ a) {x c : Eu 3}
    (hc : c ∈ tightFace S a x) {v : Eu 3} (hv : v ∈ S) : ⟪c, x⟫ ≤ ⟪c, v⟫ :=
  inner_le_of_mem_tightFace hunit hpair ha hc hv

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    TopComb.IsPlanarGraph (tightCover S a) :=
  hS.isPlanarGraph_tightCover ha

example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 ∧
      (∀ x ∈ S, 3 ≤ (tightNbrs S a x).card) ∧
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (tightNbrs S a y ∩ tightNbrs S a z).card ≤ 2) ∧
      TopComb.IsPlanarGraph (tightCover S a) ∧ (tightCover S a).Connected ∧
      (tightGraph S a).Connected :=
  hS.tightGraph_reduction hK ha

/-- info: 'SphericalRips.IsStressedSet.sum_card_tightNbrs_add_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.sum_card_tightNbrs_add_four_le

/-- info: 'SphericalRips.IsStressedSet.sum_card_tightNbrs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.sum_card_tightNbrs_eq

/-- info: 'SphericalRips.polarBody_eq_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.polarBody_eq_convexHull

/-- info: 'SphericalRips.exists_eq_tightFace_of_isFacet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_eq_tightFace_of_isFacet

/-- info: 'SphericalRips.IsStressedSet.isFacet_tightFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.isFacet_tightFace

/-- info: 'SphericalRips.IsStressedSet.affineDim_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.affineDim_convexHull

/-- info: 'SphericalRips.hasKatzAreaTiling_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasKatzAreaTiling_iff

/-- info: 'SphericalRips.IsStressedSet.card_tightPairs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.card_tightPairs_eq

/-- info: 'SphericalRips.card_inter_tightNbrs_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_inter_tightNbrs_le_two

/-- info: 'SphericalRips.IsStressedSet.three_le_card_tightNbrs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.three_le_card_tightNbrs

/-- info: 'SphericalRips.inner_le_of_mem_tightFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.inner_le_of_mem_tightFace

/-- info: 'SphericalRips.extremePoints_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.extremePoints_convexHull

/-- info: 'SphericalRips.IsStressedSet.neg_smul_mem_tightFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.neg_smul_mem_tightFace

/-- info: 'SphericalRips.sum_facet_vertices_sub_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_facet_vertices_sub_two

/-- info: 'SphericalRips.sum_card_rank_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_card_rank_one_eq

/-- info: 'SphericalRips.IsStressedSet.isPlanarGraph_tightCover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.isPlanarGraph_tightCover

/-- info: 'SphericalRips.IsStressedSet.connected_tightCover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.connected_tightCover

/-- info: 'SphericalRips.IsStressedSet.connected_tightGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.connected_tightGraph

/-- info: 'SphericalRips.IsStressedSet.tightGraph_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.tightGraph_reduction


/-! ## Gap criterion (modules `RipsMWGap*`): the gap criterion `MWCriterion n` proved, and Theorem
`thm:firstplateau` and Corollary `cor:coindex` without cited inputs

Labeled non-merging law spaces `Lab n N t` (union of the support pieces `Piece n N t S`), the
`Δ`-collar of the zero-weight stratum, the descent of `RipsMWDescent` on each piece, the gluing induction along the
support filtration, the compact-lift criterion for weak homotopy equivalences, the comparison with
`|VR|` through the metric thickenings, and Whitehead's theorem. Definitions pinned by `rfl`. -/

section GapCriterion

open SphericalRips.MWGap TopComb TopComb.Rips.Plateau TopComb.CriticalSphere GromovHausdorff
open scoped ContinuousMap

example (n N : ℕ) (x : Fin N → Eu (n + 1)) (c : ℝ) (S : Finset (Fin N)) :
    BoundOn x c S = ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c ≤ ⟪x i, x j⟫ := rfl

example (n N : ℕ) (t : ℝ) (S : Finset (Fin N)) : Piece n N t S =
    {q : (Fin N → Eu (n + 1)) × (Fin N → ℝ) | IsUnit q.1 ∧
      ((∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i = 1) ∧ (∀ i, i ∉ S → q.2 i = 0) ∧
        BoundOn q.1 (cos t) S} := rfl

example (n N : ℕ) (S : Finset (Fin N)) :
    (ZeroOn S : Set (Amb n N)) = {q | ∃ i ∈ S, q.2 i = 0} := rfl

example (n N : ℕ) (t : ℝ) (S : Finset (Fin N)) : Bdry n N t S = Piece n N t S ∩ ZeroOn S := rfl

example (n N : ℕ) (t : ℝ) (F : Finset (Finset (Fin N))) :
    UPiece n N t F = ⋃ S ∈ F, Piece n N t S := rfl

example (n N : ℕ) (t : ℝ) : Lab n N t = UPiece n N t Finset.univ := rfl

example (n : ℕ) : MWCriterion n := SphericalRips.mwCriterion n

example (n : ℕ) : MWCriterion n = ∀ (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s), s ≤ π →
    (∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) →
    ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r hr).Realization
        (vietorisRipsComplex (GeoSphere n) s (hr.trans_le hrs)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ hr (hr.trans_le hrs) hrs) := rfl

example {n N : ℕ} {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t < π)
    (hst : ∀ k ≤ N, ∀ D, a ≤ D → D ≤ t → ¬ StationaryN n k D) :
    ∃ e : ContinuousMap.HomotopyEquiv (Lab n N a) (Lab n N t), ∀ q, (e q : Amb n N) = q :=
  exists_homotopyEquiv_lab ha hat ht hst

example {n : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ π)
    (h : ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) :
    (vrIncl (n := n) hr (hr.trans_le hrs) hrs).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_vrIncl hr hrs hs h

example {n : ℕ} (hn : 2 ≤ n) {r s : ℝ} (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  first_plateau_inclusion_uncond hn hr hrs hs

example {n : ℕ} (hn : 2 ≤ n) (hP : PentagonBound n) {r s : ℝ} (hr : zeta n < r) (hrs : r ≤ s)
    (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  firstPlateau_inclusion_uncond hn hP hr hrs hs

example {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : zeta n < r) (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r h0).Realization ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere n) (RegularFrame.SimplexRotationQuotient n)) :=
  first_plateau_homotopyEquiv_uncond hn hr hrs h0

example {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) :
    Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞) :=
  coind_vietorisRips_eq_cutoff_uncond hm h0 hr hrs

example {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : cutoff m < k) : rStar m ≤ cnk m k :=
  rStar_le_cnk_uncond hm hk

example {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : cutoff m < k) : rStar m ≤ threshold m k :=
  rStar_le_threshold_uncond hm hk

example {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : cutoff m < k) :
    rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) :=
  rStar_div_two_le_ghDist_uncond hm hk

example : PlateauInstance 2 6 ∧ PlateauInstance 3 7 ∧ PlateauInstance 4 8 ∧
    PlateauInstance 7 15 :=
  ⟨plateauInstance_two_uncond, plateauInstance_three_uncond, plateauInstance_four_uncond,
    plateauInstance_seven_uncond⟩

example :
    (∀ (r : ℝ) (h0 : 0 < r), arccos (-1 / 4) < r → r ≤ 3 * π / 5 →
      Z2.coind (vietorisRipsComplex (GeoSphere 3) r h0).Realization = ((7 : ℕ) : WithBot ℕ∞)) ∧
    ∀ k, 8 ≤ k → 3 * π / 5 ≤ cnk 3 k ∧ 3 * π / 10 ≤ ghDist (GeoSphere 3) (GeoSphere k) :=
  coindex_three_uncond

end GapCriterion

#check @SphericalRips.mwCriterion
/-- info: 'SphericalRips.mwCriterion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.mwCriterion

#check @SphericalRips.MWGap.mwCriterion
/-- info: 'SphericalRips.MWGap.mwCriterion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.mwCriterion

#check @SphericalRips.MWGap.isWeakHomotopyEquivalence_vrIncl
/-- info: 'SphericalRips.MWGap.isWeakHomotopyEquivalence_vrIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.isWeakHomotopyEquivalence_vrIncl

#check @SphericalRips.MWGap.isWeakHomotopyEquivalence_of_compactLifts
/-- info: 'SphericalRips.MWGap.isWeakHomotopyEquivalence_of_compactLifts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.isWeakHomotopyEquivalence_of_compactLifts

#check @SphericalRips.MWGap.exists_mk_of_isCompact
/-- info: 'SphericalRips.MWGap.exists_mk_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.exists_mk_of_isCompact

#check @SphericalRips.MWGap.exists_isCompact_map_eq
/-- info: 'SphericalRips.MWGap.exists_isCompact_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.exists_isCompact_map_eq

#check @SphericalRips.MWGap.ndrBdry
/-- info: 'SphericalRips.MWGap.ndrBdry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.ndrBdry

#check @SphericalRips.MWGap.isHomotopyEquivOn_piece
/-- info: 'SphericalRips.MWGap.isHomotopyEquivOn_piece' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.isHomotopyEquivOn_piece

#check @SphericalRips.MWGap.isHomotopyEquivOn_uPiece
/-- info: 'SphericalRips.MWGap.isHomotopyEquivOn_uPiece' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.isHomotopyEquivOn_uPiece

#check @SphericalRips.MWGap.exists_homotopyEquiv_lab
/-- info: 'SphericalRips.MWGap.exists_homotopyEquiv_lab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.exists_homotopyEquiv_lab

#check @SphericalRips.MWGap.labMerge
/-- info: 'SphericalRips.MWGap.labMerge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.labMerge

#check @SphericalRips.MWGap.liftC
/-- info: 'SphericalRips.MWGap.liftC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.liftC

#check @SphericalRips.MWGap.exists_room_below_uniform
/-- info: 'SphericalRips.MWGap.exists_room_below_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.exists_room_below_uniform

#check @SphericalRips.MWGap.cwType_realization'
/-- info: 'SphericalRips.MWGap.cwType_realization'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MWGap.cwType_realization'

#check @SphericalRips.first_plateau_inclusion_uncond
/-- info: 'SphericalRips.first_plateau_inclusion_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_inclusion_uncond

#check @SphericalRips.firstPlateau_inclusion_uncond
/-- info: 'SphericalRips.firstPlateau_inclusion_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.firstPlateau_inclusion_uncond

#check @SphericalRips.first_plateau_homotopyEquiv_simplexJoin_uncond
/-- info: 'SphericalRips.first_plateau_homotopyEquiv_simplexJoin_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_homotopyEquiv_simplexJoin_uncond

#check @SphericalRips.first_plateau_homotopyEquiv_uncond
/-- info: 'SphericalRips.first_plateau_homotopyEquiv_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_homotopyEquiv_uncond

#check @SphericalRips.exists_equivariantHomotopyEquiv_inclusion_uncond
/-- info: 'SphericalRips.exists_equivariantHomotopyEquiv_inclusion_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_equivariantHomotopyEquiv_inclusion_uncond

#check @SphericalRips.not_coindexGE_succ_cutoff_uncond
/-- info: 'SphericalRips.not_coindexGE_succ_cutoff_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_coindexGE_succ_cutoff_uncond

#check @SphericalRips.coindexGE_vietorisRips_iff_uncond
/-- info: 'SphericalRips.coindexGE_vietorisRips_iff_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindexGE_vietorisRips_iff_uncond

#check @SphericalRips.coind_vietorisRips_eq_cutoff_uncond
/-- info: 'SphericalRips.coind_vietorisRips_eq_cutoff_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coind_vietorisRips_eq_cutoff_uncond

#check @SphericalRips.rStar_le_cnk_uncond
/-- info: 'SphericalRips.rStar_le_cnk_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_le_cnk_uncond

#check @SphericalRips.rStar_le_threshold_uncond
/-- info: 'SphericalRips.rStar_le_threshold_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_le_threshold_uncond

#check @SphericalRips.rStar_div_two_le_ghDist_uncond
/-- info: 'SphericalRips.rStar_div_two_le_ghDist_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rStar_div_two_le_ghDist_uncond

#check @SphericalRips.coindex_corollary_uncond
/-- info: 'SphericalRips.coindex_corollary_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindex_corollary_uncond

#check @SphericalRips.plateauInstance_uncond
/-- info: 'SphericalRips.plateauInstance_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_uncond

#check @SphericalRips.plateauInstance_two_uncond
/-- info: 'SphericalRips.plateauInstance_two_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_two_uncond

#check @SphericalRips.plateauInstance_three_uncond
/-- info: 'SphericalRips.plateauInstance_three_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_three_uncond

#check @SphericalRips.plateauInstance_four_uncond
/-- info: 'SphericalRips.plateauInstance_four_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_four_uncond

#check @SphericalRips.plateauInstance_seven_uncond
/-- info: 'SphericalRips.plateauInstance_seven_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.plateauInstance_seven_uncond

#check @SphericalRips.coindex_three_uncond
/-- info: 'SphericalRips.coindex_three_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.coindex_three_uncond

/-! ## The continuous Adamaszek–Adams theorem (modules `RipsCircle*`): `prop:circle`(3) without
the cited input [AA, Theorem 7.4]. `vrc r hr` is the strict complex `VR(S¹; r)` of the geodesic
circle of circumference `2π` (weak topology), `Hz k X = Hₖ(X; ℤ)`. -/

section RipsCircleAudit

open SphericalRips.RipsCircle TopComb.Examples

example (r : ℝ) (hr : 0 < r) :
    vrc r hr = vietorisRipsComplex (TopComb.Rips.GeoSphere 1) r hr := rfl

example (k : ℕ) (X : Type) [TopologicalSpace X] :
    Hz k X = ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology k := rfl

-- Theorem 7.4 of arXiv:1503.03669 in homology: `VR(S¹; r)` has the homology of `S^{2l+1}` for
-- `2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)`.
example (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) (k : ℕ) :
    Nonempty (Hz k (vrc r hr).Realization ≃ₗ[ℤ] Hz k (Sphere (2 * l + 1))) :=
  vrCircle_homology l hr h₁ hrl k

-- the same with the manuscript's scales `u_p = π(1 - 1/p)`, `p` odd, `u_p < r ≤ u_{p+2}`
example {p : ℕ} (hp : Odd p) {r : ℝ} (hr : 0 < r) (h₁ : π * (1 - 1 / p) < r)
    (h₂ : r ≤ π * (1 - 1 / (p + 2))) (k : ℕ) :
    Nonempty (Hz k (vrc r hr).Realization ≃ₗ[ℤ] Hz k (Sphere p)) :=
  vrCircle_homology_odd hp hr h₁ h₂ k

-- the groups explicitly
example (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    Nonempty (Hz 0 (vrc r hr).Realization ≃ₗ[ℤ] ℤ) ∧
      Nonempty (Hz (2 * l + 1) (vrc r hr).Realization ≃ₗ[ℤ] ℤ) ∧
      ∀ k, k ≠ 0 → k ≠ 2 * l + 1 → Subsingleton (Hz k (vrc r hr).Realization) :=
  ⟨nonempty_Hz_vrCircle_zero l hr h₁ hrl, nonempty_Hz_vrCircle_top l hr h₁ hrl,
    fun _ hk0 hk => subsingleton_Hz_vrCircle l hr h₁ hrl hk0 hk⟩

-- `prop:circle`(3), last step: if `VR(S¹; r) ≃ S¹ ∗ T` (`cor:rightplateau`, `T = T_p`), then `T`
-- has the homology of `S^{p-2}`, `p = 2m + 3` (degree `0` from path-connectedness of `T`).
example (m : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [PathConnectedSpace T]
    (e : ContinuousMap.HomotopyEquiv (vrc r hr).Realization
      (TopComb.QuotientJoin (Sphere 1) T)) (k : ℕ) :
    Nonempty (Hz k T ≃ₗ[ℤ] Hz k (Sphere (2 * m + 1))) :=
  fibre_homology_of_join m hr h₁ hrl e k

example (m : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [Nonempty T]
    (e : ContinuousMap.HomotopyEquiv (vrc r hr).Realization
      (TopComb.QuotientJoin (Sphere 1) T)) (j : ℕ) :
    Nonempty (Hz (j + 1) T ≃ₗ[ℤ] Hz (j + 1) (Sphere (2 * m + 1))) :=
  fibre_homology_succ_of_join m hr h₁ hrl e j

-- the same for the strict metric thickening `VR^m_<(S¹; r)` and joins with the angular circle
example (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) (k : ℕ) :
    Nonempty (Hz k (SphericalRips.JoinPlateau.AThick 1 hr) ≃ₗ[ℤ] Hz k (Sphere (2 * l + 1))) :=
  vrCircleThick_homology l hr h₁ hrl k

example (m : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [PathConnectedSpace T]
    (e : ContinuousMap.HomotopyEquiv (SphericalRips.JoinPlateau.AThick 1 hr)
      (TopComb.QuotientJoin (SphericalRips.JoinPlateau.Sph 1) T)) (k : ℕ) :
    Nonempty (Hz k T ≃ₗ[ℤ] Hz k (Sphere (2 * m + 1))) :=
  fibre_homology_of_thick_join m hr h₁ hrl e k

end RipsCircleAudit

-- Axiom guards (RipsCircle*)

/-- info: 'SphericalRips.RipsCircle.vrCircle_homology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.vrCircle_homology

/-- info: 'SphericalRips.RipsCircle.vrCircle_homology_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.vrCircle_homology_odd

/-- info: 'SphericalRips.RipsCircle.nonempty_Hz_vrCircle_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.nonempty_Hz_vrCircle_zero

/-- info: 'SphericalRips.RipsCircle.nonempty_Hz_vrCircle_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.nonempty_Hz_vrCircle_top

/-- info: 'SphericalRips.RipsCircle.subsingleton_Hz_vrCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.subsingleton_Hz_vrCircle

/-- info: 'SphericalRips.RipsCircle.fibre_homology_of_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.fibre_homology_of_join

/-- info: 'SphericalRips.RipsCircle.fibre_homology_succ_of_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.fibre_homology_succ_of_join

/-- info: 'SphericalRips.RipsCircle.vrCircleThick_homology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.vrCircleThick_homology

/-- info: 'SphericalRips.RipsCircle.fibre_homology_of_thick_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.fibre_homology_of_thick_join

/-- info: 'SphericalRips.RipsCircle.exists_sample_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.exists_sample_preimage

/-- info: 'SphericalRips.RipsCircle.sampleMoment_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.RipsCircle.sampleMoment_injective

-- ## Seven points: `SevenPattern` is a theorem; Proposition `prop:seven` unconditional (RipsSeven*)

section SevenPoints

-- the triangles of the dual sphere of `P(S)` (complements of vertex supports)
example (x : Fin 7 → Eu 3) (T : Finset (Fin 7)) :
    sevenTri x T = ∃ p, IsVert x univ p ∧ spt univ p = univ \ T := rfl

-- the forbidden property fails at `x` along `T`, and the labelling of Table `tab:stackedoct`
example (τ : Finset (Fin 7) → Prop) (x : Fin 7) (T : Finset (Fin 7)) :
    SevenComb.InA τ x T = (τ T ∧ x ∉ T ∧ ∀ j ∈ T, ¬ τ (insert x (T.erase j))) := rfl

example (τ : Finset (Fin 7) → Prop) : SevenComb.Concl τ =
    ∃ L : Fin 3 ⊕ (Fin 3 ⊕ Unit) → Fin 7, Function.Injective L ∧ ∀ x T, SevenComb.InA τ x T →
      (∀ i k, i ≠ k → x = L (.inl i) → L (.inl k) ∉ T) ∧
      (∀ i k, i ≠ k → x = L (.inr (.inl i)) → L (.inl k) ∉ T ∧ L (.inr (.inr ())) ∉ T) := rfl

-- the combinatorial half of `prop:seven` (kernel-checked search over triangle sets on `Fin 7`)
example {τ : Finset (Fin 7) → Prop} (hH : SevenComb.Hyp τ) : SevenComb.Concl τ :=
  SevenComb.concl_of_hyp hH

-- the named proposition `SevenPattern` is proved
example : SevenPattern := sevenPattern

-- Proposition `prop:seven`, unconditional
example {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 < a) (h12 : a < 1 / 2)
    (hS : IsStressedSet S a) :
    (S.card ≤ 6 → S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i) ∧
    (S.card = 7 → a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ I, L (stack I) = e I) :=
  prop_seven_uncond h13 h12 hS

end SevenPoints

-- Axiom guards (RipsSeven*)

/-- info: 'SphericalRips.sevenPattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sevenPattern

/-- info: 'SphericalRips.prop_seven_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.prop_seven_uncond

/-- info: 'SphericalRips.SevenComb.concl_of_hyp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SevenComb.concl_of_hyp

/-- info: 'SphericalRips.SevenComb.safe_search' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SevenComb.safe_search

/-- info: 'SphericalRips.SevenComb.safe_of_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SevenComb.safe_of_perm

/-- info: 'SphericalRips.SevenComb.search_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SevenComb.search_five

/-- info: 'SphericalRips.sevenTri_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sevenTri_deg

/-! ## Polar area tiling (modules `RipsArea{Trig,Rhombus,Tiling,Cardinal}`): the area clause of
`HasKatzAreaTiling` by discrete Gauss–Bonnet, hence `HasKatzAreaTiling`, `HasPolarTiling`,
`HasPolarPartition` and Theorem `thm:cardinal` for every odd `p`, all from `KatzTiling` alone -/

example (a t : ℝ) : gapOf a t = arccos ((t - a ^ 2) / (1 - a ^ 2)) := rfl

example (a t : ℝ) : rhombInner a t = 4 * a ^ 2 / (1 + t) - 1 := rfl

example {a Δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ Δ) (hπ : Δ ≤ π) :
    triArea a Δ = Δ - π + gapOf a (rhombInner a (a ^ 2 + (1 - a ^ 2) * cos Δ)) :=
  triArea_eq_excess ha0 ha1 h0 hπ

example {a : ℝ} {p p' y y' : Eu 3} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hy : ‖y‖ = 1)
    (hy' : ‖y'‖ = 1) (ha : a ≠ 0) (hyy : y ≠ y') (hpp : p ≠ p') (h1 : ⟪y, p⟫ = -a)
    (h2 : ⟪y', p⟫ = -a) (h3 : ⟪y, p'⟫ = -a) (h4 : ⟪y', p'⟫ = -a) :
    ⟪p, p'⟫ = rhombInner a ⟪y, y'⟫ :=
  rhomb_inner hp hp' hy hy' ha hyy hpp h1 h2 h3 h4

example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2)
    (R : (x : S) → PolarRep S a x) : ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  hS.sum_triArea hK ha R

example (hK : KatzTiling) : ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a →
      ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  katzArea_clause hK

example (hK : KatzTiling) : HasKatzAreaTiling := hasKatzAreaTiling_of_katzTiling hK

example (hK : KatzTiling) : HasPolarTiling := hasPolarTiling_of_katzTiling hK

example (hK : KatzTiling) : HasPolarPartition := hasPolarPartition_of_katzTiling hK

example (hK : KatzTiling) {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a)
    (ha : a ≤ aP p) (hS : IsStressedSet S a) : S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_of_katzTiling hK hp3 h13 ha hS

example (hK : KatzTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i :=
  cardinal_eq_pyramid_of_katzTiling hK hp hp3 h13 ha hS hcard

example (hK : KatzTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {ι : Type} [Fintype ι]
    (x : ι → Eu 3) (hx : IsUnit x) {D : ℝ} (hD0 : 0 < D) (hDp : D ≤ rP p)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    (stressedSupport x w).card ≤ p + 1 ∧ (D < rP p → (stressedSupport x w).card ≤ p) ∧
      ((stressedSupport x w).card = p + 1 ↔ D = rP p ∧
        ∃ e : Option (Fin p) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
          ∀ i, L (pyramid p i) = e i) :=
  thm_cardinal hK hp hp3 x hx hD0 hDp hb hw hw0

/-- info: 'SphericalRips.gapOf_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.gapOf_inner

/-- info: 'SphericalRips.triArea_eq_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_eq_excess

/-- info: 'SphericalRips.rhomb_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rhomb_inner

/-- info: 'SphericalRips.sinusoid_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sinusoid_zero

/-- info: 'SphericalRips.PolarRep.consMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.consMap_injective

/-- info: 'SphericalRips.PolarRep.sum_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.sum_cons

/-- info: 'SphericalRips.PolarRep.not_common_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.not_common_of_gap

/-- info: 'SphericalRips.PolarRep.exists_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.exists_common

/-- info: 'SphericalRips.PolarRep.mem_cons_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PolarRep.mem_cons_iff

/-- info: 'SphericalRips.sum_rhombTriples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_rhombTriples

/-- info: 'SphericalRips.sum_rhombTriples_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_rhombTriples_swap

/-- info: 'SphericalRips.IsStressedSet.sum_triArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.sum_triArea

/-- info: 'SphericalRips.katzArea_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.katzArea_clause

/-- info: 'SphericalRips.hasKatzAreaTiling_of_katzTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasKatzAreaTiling_of_katzTiling

/-- info: 'SphericalRips.hasPolarTiling_of_katzTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarTiling_of_katzTiling

/-- info: 'SphericalRips.hasPolarPartition_of_katzTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarPartition_of_katzTiling

/-- info: 'SphericalRips.card_le_of_katzTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_le_of_katzTiling

/-- info: 'SphericalRips.cardinal_eq_pyramid_of_katzTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_pyramid_of_katzTiling

/-- info: 'SphericalRips.thm_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.thm_cardinal

/-! ## Proposition `prop:initial` in the non-merging balanced law spaces (modules
`RipsLawInit*`): near `ζ_n` the inclusion of the uniform laws on inscribed regular simplices
`Q_d ↪ B'_N(b)` is a homotopy equivalence, compatibly with the level and padding maps -/

section LawInit

open SphericalRips.Law TopComb.Rips.Plateau

-- definitions
example (n N : ℕ) (b : TopComb.Rips.Plateau.LabelledSimplex n (Fin (n + 2))) :
    simplexTup (N := N) b = (fun j => if h : j.1 < n + 2 then
      ((b.vertex ⟨j.1, h⟩ : TopComb.Discontinuity.AngSphere _) : Eu (n + 1)) else
      ((b.vertex 0 : TopComb.Discontinuity.AngSphere _) : Eu (n + 1)),
      fun j => if j.1 < n + 2 then 1 / ((n : ℝ) + 2) else 0) := rfl
example (n N : ℕ) (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (b : TopComb.Rips.Plateau.LabelledSimplex n (Fin (n + 2))) :
    simplexIncl hN hα (LabelledSimplex.law (card_fin_vert n) b) =
      BLaw.mk ⟨simplexTup b, simplexTup_mem hN hα b⟩ := simplexIncl_law hN hα b

-- Proposition `prop:initial`
example {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε > 0, zeta n + ε < π ∧ ∀ b (hb : zeta n ≤ b), b ≤ zeta n + ε → ∀ (hbπ : b ≤ π) (N : ℕ)
      (hN : n + 2 ≤ N),
      ∃ e : ContinuousMap.HomotopyEquiv (SimplexSpace n) (BLaw (n + 1) N (-cos b) fun _ => True),
        e.toFun = simplexIncl hN (one_div_le_neg_cos hb hbπ) := bLaw_initial hn
-- at `b = ζ_n`, with inverse the merged law
example {n N : ℕ} (hN : n + 2 ≤ N) :
    (simplexHEquivCrit hN).toFun = simplexIncl hN (le_neg_cos_zeta n) ∧
      (simplexHEquivCrit hN).invFun = critRec n N := ⟨rfl, rfl⟩
-- compatibility with the level inclusions and the padding maps
example {n N : ℕ} (hN : n + 2 ≤ N) {α α' : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α) (h : α ≤ α') :
    (BLaw.mono h).comp (simplexIncl hN hα) = simplexIncl hN (hα.trans h) :=
  mono_comp_simplexIncl hN hα h
example {n N : ℕ} (hN : n + 2 ≤ N) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (hαb : BandParam (n + 1) α) :
    (BLaw.pad hαb).comp (simplexIncl hN hα) = simplexIncl (hN.trans (Nat.le_succ N)) hα :=
  pad_comp_simplexIncl hN hα hαb
-- retractions of the inclusion are homotopy equivalences
example {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε > 0, zeta n + ε < π ∧ ∀ b (hb : zeta n ≤ b), b ≤ zeta n + ε → ∀ (hbπ : b ≤ π) (N : ℕ)
      (hN : n + 2 ≤ N) (r : C(BLaw (n + 1) N (-cos b) (fun _ => True), SimplexSpace n)),
      (∀ P, r (simplexIncl hN (one_div_le_neg_cos hb hbπ) P) = P) →
      ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) fun _ => True) (SimplexSpace n),
        e.toFun = r := bLaw_initial_retract hn
-- no stationary diameter just above `ζ_n`
example {n : ℕ} (hn : 1 ≤ n) :
    ∃ g > 0, zeta n + g < π ∧ -cos (zeta n + g) * (n : ℝ) < 1 ∧
      ∀ D, zeta n < D → D < zeta n + g → ¬ StationaryDiam n D := exists_gap_right_zeta hn

#check @SphericalRips.Law.bLaw_initial
#check @SphericalRips.Law.simplexHEquivCrit

/-- info: 'SphericalRips.Law.bLaw_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_initial

/-- info: 'SphericalRips.Law.bLaw_initial_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_initial_retract

/-- info: 'SphericalRips.Law.simplexHEquivCrit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.simplexHEquivCrit

/-- info: 'SphericalRips.Law.mono_comp_simplexIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.mono_comp_simplexIncl

/-- info: 'SphericalRips.Law.pad_comp_simplexIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pad_comp_simplexIncl

/-- info: 'SphericalRips.Law.critRec_simplexIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.critRec_simplexIncl

/-- info: 'SphericalRips.Law.exists_gap_right_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_gap_right_zeta

/-- info: 'SphericalRips.Law.exists_vertex_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_vertex_near

/-- info: 'SphericalRips.Law.hequivCritOfMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.hequivCritOfMove

/-- info: 'SphericalRips.Law.exists_hequiv_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_hequiv_of_leftInverse

end LawInit

/-! ## The graph enumeration of Appendix A (modules `RipsTight*`): `TightGraphCover` proved
from Katz's count, by a kernel-checked orderly search (`decide +kernel`) with `K_{3,3}`-minor
certificates for the non-planar double covers. `prop:cert` and `thm:s2spectrum` on `(r₅, r₉]`
without `TightGraphCover` (and without `SevenPattern`, proved in `RipsSevenPattern`). -/

section TightGraphs

open SphericalRips.TightEnum

-- the seven graphs of the search are those of `TightGraphCover`
example : sevenGraphs = sevenL := sevenGraphs_eq

-- soundness of the certificate checker, and the two complete searches
example {q : ℕ} (hq : PairOK q) {cuts : List (ℕ × ℕ)} (hc : ∀ c ∈ cuts, NodeSound q c.1 c.2)
    (t : Tr) (m p e : ℕ) (h : chk q cuts t m p e = true) (hm : m ≤ nP q) (hp : p < 2 ^ m)
    (he : e = ((range m).filter fun k => p.testBit k = true).card) : NodeSound q m p :=
  chk_sound hq hc t m p e h hm hp he
example : NodeSound 8 0 0 := nodeSound8
example : NodeSound 9 0 0 := nodeSound9

-- a leaf certificate of type `k33` gives a `K_{3,3}` minor
example {q : ℕ} {b : ℕ → Bool} {bs : List (List ℕ)} (h : k33B q b bs = true) {V : Type}
    {H : SimpleGraph V} (φ : ℕ → V) (hφ : ∀ u < 2 * q, ∀ v < 2 * q, φ u = φ v → u = v)
    (hadj : ∀ u v, covAdj q b u v = true → H.Adj (φ u) (φ v)) :
    TopComb.IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) H :=
  isMinorOf_k33 h φ hφ hadj

-- the named proposition `TightGraphCover` from Katz's count, from `KatzTiling`, from
-- `HasPolarTiling`
example (hc : ∀ (S : Finset (Eu 3)) (a : ℝ), aP 7 ≤ a → a ≤ aP 9 → IsStressedSet S a →
    (S.card = 8 ∨ S.card = 9) → ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) :
    TightGraphCover := tightGraphCover_of_count hc
example (hK : KatzTiling) : TightGraphCover := tightGraphCover_of_katzTiling hK
example (hT : HasPolarTiling) : TightGraphCover := tightGraphCover_of_polarTiling hT

-- Proposition `prop:cert` without `TightGraphCover`
example (hT : HasPolarTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert_of_polarTiling hT h7 h9 hS hq

-- Theorem `thm:s2spectrum` on `(r₅, r₉]`, given only `HasPolarTiling`
example (hT : HasPolarTiling) :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9_of_polarTiling hT

-- the classification of positively stressed sets with diameter in `(r₅, r₉]`, given only
-- `HasPolarTiling`
example (hT : HasPolarTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) :=
  s2_classify_of_polarTiling hT h5 h9 hS

-- the same three results given only Katz's tiling lemma `KatzTiling`
example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert_of_katzTiling hK h7 h9 hS hq
example (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) :=
  s2_classify_of_katzTiling hK h5 h9 hS
example (hK : KatzTiling) :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9_of_katzTiling hK

end TightGraphs

-- Axiom guards (RipsTight*)

#check @SphericalRips.tightGraphCover_of_count
/-- info: 'SphericalRips.tightGraphCover_of_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.tightGraphCover_of_count

#check @SphericalRips.tightGraphCover_of_katzTiling
/-- info: 'SphericalRips.tightGraphCover_of_katzTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.tightGraphCover_of_katzTiling

#check @SphericalRips.tightGraphCover_of_polarTiling
/-- info: 'SphericalRips.tightGraphCover_of_polarTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.tightGraphCover_of_polarTiling

#check @SphericalRips.prop_cert_of_polarTiling
/-- info: 'SphericalRips.prop_cert_of_polarTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.prop_cert_of_polarTiling

#check @SphericalRips.s2_spectrum_r5_r9_of_polarTiling
/-- info: 'SphericalRips.s2_spectrum_r5_r9_of_polarTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_spectrum_r5_r9_of_polarTiling

#check @SphericalRips.s2_classify_of_polarTiling
/-- info: 'SphericalRips.s2_classify_of_polarTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_classify_of_polarTiling

#check @SphericalRips.prop_cert_of_katzTiling
/-- info: 'SphericalRips.prop_cert_of_katzTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.prop_cert_of_katzTiling

#check @SphericalRips.s2_classify_of_katzTiling
/-- info: 'SphericalRips.s2_classify_of_katzTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_classify_of_katzTiling

#check @SphericalRips.s2_spectrum_r5_r9_of_katzTiling
/-- info: 'SphericalRips.s2_spectrum_r5_r9_of_katzTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_spectrum_r5_r9_of_katzTiling

#check @SphericalRips.exists_seven_of_search
/-- info: 'SphericalRips.exists_seven_of_search' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_seven_of_search

#check @SphericalRips.TightEnum.chk_sound
/-- info: 'SphericalRips.TightEnum.chk_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.TightEnum.chk_sound

#check @SphericalRips.TightEnum.nodeSound8
/-- info: 'SphericalRips.TightEnum.nodeSound8' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.TightEnum.nodeSound8

#check @SphericalRips.TightEnum.nodeSound9
/-- info: 'SphericalRips.TightEnum.nodeSound9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.TightEnum.nodeSound9

#check @SphericalRips.TightEnum.isMinorOf_k33
/-- info: 'SphericalRips.TightEnum.isMinorOf_k33' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.TightEnum.isMinorOf_k33

#check @SphericalRips.TightEnum.exists_lexMax
/-- info: 'SphericalRips.TightEnum.exists_lexMax' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.TightEnum.exists_lexMax

/-! ## Theorem `thm:join`, Lemmas `lem:approx` and `lem:compare` (modules `RipsJoinDec*`) -/

#check @SphericalRips.JoinDec.thm_join
/-- info: 'SphericalRips.JoinDec.thm_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.thm_join

#check @SphericalRips.JoinDec.joinEquiv_natural
/-- info: 'SphericalRips.JoinDec.joinEquiv_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.joinEquiv_natural

#check @SphericalRips.JoinDec.joinEquiv_comp_vrIncl
/-- info: 'SphericalRips.JoinDec.joinEquiv_comp_vrIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.joinEquiv_comp_vrIncl

#check @SphericalRips.JoinDec.exists_isGenPos
/-- info: 'SphericalRips.JoinDec.exists_isGenPos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.exists_isGenPos

#check @SphericalRips.JoinDec.nonempty_zSlice
/-- info: 'SphericalRips.JoinDec.nonempty_zSlice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.nonempty_zSlice

#check @SphericalRips.JoinDec.cwType_zSlice
/-- info: 'SphericalRips.JoinDec.cwType_zSlice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.cwType_zSlice

#check @SphericalRips.JoinDec.exists_vrDenseEquiv
/-- info: 'SphericalRips.JoinDec.exists_vrDenseEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.exists_vrDenseEquiv

#check @SphericalRips.JoinDec.isWeakHomotopyEquivalence_vrIncl
/-- info: 'SphericalRips.JoinDec.isWeakHomotopyEquivalence_vrIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.isWeakHomotopyEquivalence_vrIncl

#check @SphericalRips.JoinDec.exists_homotopyEquiv_joinMap
/-- info: 'SphericalRips.JoinDec.exists_homotopyEquiv_joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.exists_homotopyEquiv_joinMap

#check @SphericalRips.JoinDec.exists_homotopyEquiv_hSMap
/-- info: 'SphericalRips.JoinDec.exists_homotopyEquiv_hSMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.exists_homotopyEquiv_hSMap

#check @SphericalRips.JoinDec.joinFun_natural
/-- info: 'SphericalRips.JoinDec.joinFun_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.joinFun_natural

#check @SphericalRips.JoinDec.genFaces_vrD
/-- info: 'SphericalRips.JoinDec.genFaces_vrD' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.genFaces_vrD

#check @SphericalRips.JoinDec.mem_tiltSet_iff
/-- info: 'SphericalRips.JoinDec.mem_tiltSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.mem_tiltSet_iff

#check @SphericalRips.JoinDec.exists_cone
/-- info: 'SphericalRips.JoinDec.exists_cone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.exists_cone

#check @SphericalRips.JoinDec.lem_approx
/-- info: 'SphericalRips.JoinDec.lem_approx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.lem_approx

#check @SphericalRips.JoinDec.isCompact_lawSpace
/-- info: 'SphericalRips.JoinDec.isCompact_lawSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.isCompact_lawSpace

#check @SphericalRips.JoinDec.isWeakHomotopyEquivalence_of_approx
/-- info: 'SphericalRips.JoinDec.isWeakHomotopyEquivalence_of_approx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.isWeakHomotopyEquivalence_of_approx

#check @SphericalRips.JoinDec.lem_compare
/-- info: 'SphericalRips.JoinDec.lem_compare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.lem_compare

#check @SphericalRips.JoinDec.lem_compare_natural
/-- info: 'SphericalRips.JoinDec.lem_compare_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.JoinDec.lem_compare_natural

/-! ## Frame monodromy and the homology of an attachment to `Q_d` (modules `RipsMono*`)

The combinatorial core of `lem:monodromy`, the orientation character behind `eq:relH2`, and
`prop:Yhom` for an abstract attachment under hypotheses (`d = 3` under `PentagonLoop` and `hor`,
`d = 4` and `d ≥ 7` under `hnor`; `d = 5, 6` under `ApexTorus` and `hnor`, in the section
`TorusHom` below, modules `RipsTorus*`).

Pins of the frame-monodromy description of `H₁(Q₃) ≅ ℤ/3`, of the orientation character of `G⁺`
on the balancing pentagon `P_*`, and of the low-degree homology of an attachment of a rank-two
disk bundle `G ×_H P` to `Q ≅ Q_d` (with, for `d = 3`, the pentagon loop hypothesis
`PentagonLoop`, the geometric content of `lem:monodromy`, pinned field by field below), and
guards on their axioms. For the concrete space `Y_d = Q_d ∪_f D_*` of the manuscript
(`SphericalRips.Attach.Yd`) the hypotheses are discharged: its frame data are
`SphericalRips.Yd.pentagonFrameData` (section `YdHom`). -/

section MonoHom

open CategoryTheory CategoryTheory.Limits Module TauCeti TauCeti.HurewiczOne
open TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
open SphericalRips SphericalRips.AttHom SphericalRips.Mono

-- `Q_d`, the covering `SO(d) → Q_d`, and frame lifts: `IsFrameLift γ Γ σ` says that `Γ` lies over
-- `γ` and ends at the starting frame relabelled by `σ`.
example (n : ℕ) : Qd n = SimplexRotationQuotient n := rfl
example (n : ℕ) (g : Rotation n) : qmk n g = (QuotientGroup.mk g : SimplexRotationQuotient n) :=
  rfl
example {n : ℕ} {x : Qd n} (γ : Path x x) (Γ : C(unitInterval, Rotation n))
    (σ : alternatingGroup (Vertices n)) :
    IsFrameLift γ Γ σ ↔ (∀ t, qmk n (Γ t) = γ t) ∧ Γ 1 = Γ 0 * alternatingRotation n σ :=
  ⟨fun h => ⟨h.lifts, h.endpoint⟩, fun h => ⟨h.1, h.2⟩⟩

-- The frame monodromy of a loop computes its class in `H₁(Q_d) → (A_{d+1})_ab`.
example {n : ℕ} {x : Qd n} {γ : Path x x} {Γ : C(unitInterval, Rotation n)}
    {σ : alternatingGroup (Vertices n)} (h : IsFrameLift γ Γ σ) :
    frameHom ⟨Γ 0, h.mem_fibre⟩ (H₁AddEquivHomology (TopCat.of (Qd n)) (loopClass γ)) =
      Additive.ofMul (Group.Abelianization.of σ) :=
  frameHom_loopClass h

-- `lem:Qhom`, `d = 3`: the frame monodromy induces `H₁(Q₃) ≅ (A₄)_ab`.
example {x : Qd 2} (e : qmk 2 ⁻¹' {x}) : Function.Bijective (frameHom e) :=
  frameHom_bijective_two e

-- A loop in `Q₃` with three-cycle frame monodromy generates `H₁(Q₃) ≅ ℤ/3`.
example {x : Qd 2} {γ : Path x x} {Γ : C(unitInterval, Rotation 2)}
    {σ : alternatingGroup (Vertices 2)} (h : IsFrameLift γ Γ σ)
    (hσ : (σ : Equiv.Perm (Vertices 2)).IsThreeCycle)
    (y : ((singularChains ℤ).obj (TopCat.of (Qd 2))).homology 1) :
    ∃ k : ℤ, y = k • H₁AddEquivHomology (TopCat.of (Qd 2)) (loopClass γ) :=
  exists_zsmul_eq_of_isThreeCycle h hσ y

-- The label transport around `P_*` is the three-cycle `(0 2 3)`.
example : (exch 1 2 ∘ exch 4 0 ∘ exch 2 3 ∘ exch 0 1 ∘ exch 3 4) 0 = 2 ∧
    (exch 1 2 ∘ exch 4 0 ∘ exch 2 3 ∘ exch 0 1 ∘ exch 3 4) 2 = 3 ∧
    (exch 1 2 ∘ exch 4 0 ∘ exch 2 3 ∘ exch 0 1 ∘ exch 3 4) 3 = 0 :=
  pentagon_transport

-- `P_*` is two-dimensional; `(g, π)` acts on it with determinant `sign g`.
example (k : ℕ) : finrank ℝ (pentDir k) = 2 := finrank_pentDir k
example (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    ((pentPerm k (critSymmEquiv k g) : pentDir k ≃L[ℝ] pentDir k) :
        pentDir k →L[ℝ] pentDir k).det = ((dihedralSign 5 g.1 : ℤ) : ℝ) :=
  det_pentPerm_critSymmEquiv k g

-- `eq:relH2`: `G⁺` preserves the orientation of `P_*` for `d = 3` and not for `d ≥ 4`.
example (h : symmGroupPlus (critM 1)) :
    0 < ((pentPlus 1 h : pentDir 1 ≃L[ℝ] pentDir 1) : pentDir 1 →L[ℝ] pentDir 1).det :=
  det_pentPlus_pos h
example (k : ℕ) (hk : 2 ≤ k) : ∃ h : symmGroupPlus (critM k),
    ((pentPlus k h : pentDir k ≃L[ℝ] pentDir k) : pentDir k →L[ℝ] pentDir k).det < 0 :=
  exists_pentPlus_det_neg k hk

-- The centred pentagon gives an invariant disk gauge.
example (k : ℕ) : IsDiskGauge (gauge (pentDisk k)) := isDiskGauge_pentGauge k
example {k : ℕ} (g : symmGroup (critM k)) (v : pentDir k) :
    gauge (pentDisk k) (pentPerm k g v) = gauge (pentDisk k) v := pentGauge_pentPerm g v

-- The boundary loop of `P_*` in the boundary circle of the fibre, running along the five edges.
noncomputable example (k : ℕ) : Path (pentLoopBase k) (pentLoopBase k) := pentLoop k
example (k : ℕ) (a b : Fin 5) {z : ZMod 5} (ha : pv a z = 0) (hb : pv b z = 0)
    (s : unitInterval) :
    pentBary k + (((edgePath k a b ha hb s : Disk (pentGauge k)) : pentDir k) : CIdx k → ℝ) =
      (1 - (s : ℝ)) • liftVec k (pv a) + (s : ℝ) • liftVec k (pv b) :=
  edgePath_coe k a b ha hb s

section Attach

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [PathConnectedSpace G] (H : Subgroup G) [Finite H]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {μ : F → ℝ}
  (hμ : IsDiskGauge μ) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
  {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
  (hA : IsAttachment (attSphere H ρ hρ) Q Φ) (hF : 1 + 1 = finrank ℝ F)

-- The pentagon loop hypothesis `PentagonLoop` (the geometric content of `lem:monodromy`, a
-- hypothesis): the attaching map on the boundary circle of the fibre over `1` is `v ↦ Φ [1, v]`,
-- and a term of `PentagonLoop` is exactly a loop in that circle, a frame lift of its image in
-- `Q_d`, and a three-cycle frame monodromy.
example (v : sphereIn μ) :
    ((attachBoundary H ρ hρ hA v : Q) : Y) = Φ (attMk H ρ hρ ((1, (v : Disk μ)) : G × Disk μ)) :=
  rfl
example {n : ℕ} {eQ : Q ≃ₜ Qd n} (base : sphereIn μ) (loop : Path base base)
    (frame : C(unitInterval, Rotation n)) (mono : alternatingGroup (Vertices n))
    (h3 : (mono : Equiv.Perm (Vertices n)).IsThreeCycle)
    (hl : ∀ t, qmk n (frame t) = eQ (attachBoundary H ρ hρ hA (loop t)))
    (he : frame 1 = frame 0 * alternatingRotation n mono) : PentagonLoop H ρ hρ hA eQ :=
  ⟨base, loop, frame, mono, h3, hl, he⟩
example {n : ℕ} {eQ : Q ≃ₜ Qd n} (L : PentagonLoop H ρ hρ hA eQ) :
    (L.mono : Equiv.Perm (Vertices n)).IsThreeCycle := L.isThreeCycle
example {n : ℕ} {eQ : Q ≃ₜ Qd n} (L : PentagonLoop H ρ hρ hA eQ) (t : unitInterval) :
    qmk n (L.frame t) = eQ (attachBoundary H ρ hρ hA (L.loop t)) := L.lifts t
example {n : ℕ} {eQ : Q ≃ₜ Qd n} (L : PentagonLoop H ρ hρ hA eQ) :
    L.frame 1 = L.frame 0 * alternatingRotation n L.mono := L.endpoint
example {n : ℕ} {eQ : Q ≃ₜ Qd n} (L : PentagonLoop H ρ hρ hA eQ) :
    IsFrameLift L.imageLoop L.frame L.mono := L.isFrameLift

-- `Y` is path-connected.
example [Nontrivial F] [PathConnectedSpace Q] : PathConnectedSpace Y :=
  pathConnectedSpace_attach H ρ hρ hμ hA

-- `d ≥ 4`: `H₁(Y_d) = 0` and `H₂(Y_d) → H₂(Y_d, Q_d) ≅ ℤ/2` is onto.
example {n : ℕ} (eQ : Q ≃ₜ Qd n) (hn : 3 ≤ n) : IsZero (Hs Y 1) :=
  isZero_attach_one_of_four_le H ρ hρ hμ hA hF eQ hn
example {n : ℕ} (eQ : Q ≃ₜ Qd n) (hn : 3 ≤ n) :
    Function.Surjective (attachRelMap (F := F) (Q := Q)) :=
  attach_π_surjective_of_four_le H ρ hρ hμ hA hF eQ hn

-- `d = 4`, `d ≥ 7`: `H₂(Y_d) ≅ ℤ/2`.
noncomputable example {n : ℕ} (eQ : Q ≃ₜ Qd n) (hn : n = 3 ∨ 6 ≤ n)
    (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) : Hs Y 2 ≃+ ZMod 2 :=
  attachHTwoEquivZModTwo H ρ hρ hμ hA hF eQ hn hnor

-- `d = 3`: the boundary of the fibre class generates `H₁(Q₃) ≅ ℤ/3` and has order three.
example {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ) (x : Hs (TopCat.of Q) 1) :
    ∃ k : ℤ, x = k • fibreBdry H ρ hρ hμ hA hF :=
  exists_zsmul_fibreBdry hμ hF L x
example {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ) (k : ℤ) :
    k • fibreBdry H ρ hρ hμ hA hF = 0 ↔ (3 : ℤ) ∣ k :=
  zsmul_fibreBdry_eq_zero_iff hμ hF L k

-- `d = 3`: `H₁(Y₃) = 0`, and `H₂(Y₃) ≅ ℤ` with image `3ℤ` in `H₂(Y₃, Q₃) ≅ ℤ`.
example {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ) : IsZero (Hs Y 1) :=
  isZero_attach_one_of_pentagonLoop hμ hF L
example {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ)
    (hor : ∀ h : H, 0 < ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det) (k : ℤ) :
    (∃ y, attachTopEquivInt H ρ hρ hμ hA hor (attachRelMap y) = k) ↔ (3 : ℤ) ∣ k :=
  attach_range_three hμ hF L hor k
example {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ)
    (hor : ∀ h : H, 0 < ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det) :
    ∃ e : Hs Y 2 ≃+ ℤ, ∀ y, attachTopEquivInt H ρ hρ hμ hA hor (attachRelMap (degreeEquiv hF Y y)) =
      3 * e y :=
  exists_attachHTwoEquivInt hμ hF L hor

end Attach

end MonoHom

/-- info: 'SphericalRips.Mono.frameMonodromy_mk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.frameMonodromy_mk

/-- info: 'SphericalRips.Mono.frameHom_loopClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.frameHom_loopClass

/-- info: 'SphericalRips.Mono.loopClass_ne_zero_of_isThreeCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.loopClass_ne_zero_of_isThreeCycle

/-- info: 'SphericalRips.Mono.frameHom_bijective_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.frameHom_bijective_two

/-- info: 'SphericalRips.Mono.exists_zsmul_eq_of_isThreeCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.exists_zsmul_eq_of_isThreeCycle

/-- info: 'SphericalRips.Mono.IsPathLift.trans' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.IsPathLift.trans

/-- info: 'SphericalRips.Mono.pentagon_transport' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pentagon_transport

/-- info: 'SphericalRips.Mono.pentagon_bases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pentagon_bases

/-- info: 'SphericalRips.Mono.finrank_pentDir' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.finrank_pentDir

/-- info: 'SphericalRips.Mono.pentPerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pentPerm

/-- info: 'SphericalRips.Mono.det_pentPerm_critSymmEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.det_pentPerm_critSymmEquiv

/-- info: 'SphericalRips.Mono.det_pentPlus_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.det_pentPlus_pos

/-- info: 'SphericalRips.Mono.exists_pentPlus_det_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.exists_pentPlus_det_neg

/-- info: 'SphericalRips.Mono.isDiskGauge_pentGauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.isDiskGauge_pentGauge

/-- info: 'SphericalRips.Mono.diskSet_pentGauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.diskSet_pentGauge

/-- info: 'SphericalRips.Mono.pentGauge_pentPerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pentGauge_pentPerm

/-- info: 'SphericalRips.Mono.pathConnectedSpace_attach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pathConnectedSpace_attach

/-- info: 'SphericalRips.Mono.isZero_attach_one_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.isZero_attach_one_of_forall

/-- info: 'SphericalRips.Mono.attach_π_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.attach_π_injective

/-- info: 'SphericalRips.Mono.attach_π_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.attach_π_surjective

/-- info: 'SphericalRips.Mono.isZero_attach_one_of_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.isZero_attach_one_of_four_le

/-- info: 'SphericalRips.Mono.attach_π_surjective_of_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.attach_π_surjective_of_four_le

/-- info: 'SphericalRips.Mono.attachHTwoEquivZModTwo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.attachHTwoEquivZModTwo

/-- info: 'SphericalRips.Mono.fibreBdry_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.fibreBdry_ne_zero

/-- info: 'SphericalRips.Mono.exists_zsmul_fibreBdry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.exists_zsmul_fibreBdry

/-- info: 'SphericalRips.Mono.zsmul_fibreBdry_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.zsmul_fibreBdry_eq_zero_iff

/-- info: 'SphericalRips.Mono.isZero_attach_one_of_pentagonLoop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.isZero_attach_one_of_pentagonLoop

/-- info: 'SphericalRips.Mono.attach_range_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.attach_range_three

/-- info: 'SphericalRips.Mono.exists_attachHTwoEquivInt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.exists_attachHTwoEquivInt

/-- info: 'SphericalRips.Mono.balanced_liftVec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.balanced_liftVec

/-- info: 'SphericalRips.Mono.liftVec_inl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.liftVec_inl

/-- info: 'SphericalRips.Mono.liftVec_inr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.liftVec_inr

/-- info: 'SphericalRips.Mono.liftVec_lineMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.liftVec_lineMap

/-- info: 'SphericalRips.Mono.pentGauge_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pentGauge_eq_one

/-- info: 'SphericalRips.Mono.edgePath_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.edgePath_coe

/-- info: 'SphericalRips.Mono.pentLoop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Mono.pentLoop

/-! ## Pentagon-free laws and R⁰ (modules `RipsPent*`): the open-and-closed clause of the
admissibility of pentagon-freeness, Lemma `lem:colors`, the recovery `R⁰` (definition, continuity,
`SO(d)`-equivariance on `Q_d`) and Proposition `prop:nopent` for the non-merging balanced law
spaces `BLaw` -/

section PentFree

open SphericalRips.Law TopComb.Rips.Plateau TopComb.CriticalSphere.RegularFrame
open scoped MatrixOrder

-- definitions
example (m : ℕ) (ι : Type) (c : ι → Fin (m + 1)) (B : Finset ι) :
    IsTrans c B = (B.card = m + 1 ∧ Set.InjOn c B) := rfl
example (m : ℕ) (ι : Type) [DecidableEq ι] (x : ι → Eu m) (S : Finset ι) (c : ι → Fin (m + 1)) :
    IsColoring x S c = ((∀ B ⊆ S, IsPosBasis x B ↔ IsTrans c B) ∧ ∀ k, ∃ i ∈ S, c i = k) := rfl
example (n N : ℕ) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ) (c : Fin N → Fin (n + 2)) :
    SptCol x p c = IsColoring x (spt Finset.univ p) c := rfl

-- Lemma `lem:colors`
example {m : ℕ} {ι : Type} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι} (hN : NoSmall x S)
    (hF : FewVerts x S) (hq : ∃ q, IsBal x S q) : ∃ c, IsColoring x S c :=
  exists_isColoring hN hF hq
example {m : ℕ} {ι : Type} {x : ι → Eu m} {S : Finset ι} {c : ι → Fin (m + 1)}
    (hc : IsColoring x S c) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    c i = c j ↔ ∀ B ⊆ S, IsPosBasis x B → i ∈ B → j ∈ B → i = j := hc.eq_iff hi hj
example {m : ℕ} {ι : Type} {x : ι → Eu m} {S : Finset ι} {c c' : ι → Fin (m + 1)}
    (hc : IsColoring x S c) (hc' : IsColoring x S c') :
    ∃ σ : Equiv.Perm (Fin (m + 1)), ∀ i ∈ S, c' i = σ (c i) := hc.exists_perm hc'
example {m : ℕ} {ι : Type} {x : ι → Eu m} {S S' : Finset ι} {c : ι → Fin (m + 1)}
    (hc : IsColoring x S c) (hN : NoSmall x S) (hS' : S' ⊆ S) (hq : ∃ q, IsBal x S' q) :
    IsColoring x S' c := hc.restrict hN hS' hq

-- pentagon-freeness is admissible: the open-and-closed clause `CAdm` (the semialgebraic clause of
-- admissibility is not formalized)
example {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Eu m} {α : ℝ}
    (hα : BandParam m α) (hx : x ∈ bandTup m ι α) :
    PentFreePts (Finset.univ.image x) ↔ FewVerts x Finset.univ :=
  pentFree_iff_fewVerts_of_mem hα hx
example {m N : ℕ} {α : ℝ} (hα : BandParam m α) : CAdm m N α PentFreePts := cAdm_pentFree hα
example {m : ℕ} : Hereditary (PentFreePts (m := m)) := hereditary_pentFree

-- `R⁰`
noncomputable example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) :
    C(BLaw (n + 1) N α PentFreePts, SimplexSpace n) := recZero hα
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    recZero hα (BLaw.mk z) = recF hα z := rfl
example {n N : ℕ} {α α' : ℝ} (hα : BandParam (n + 1) α) (hα' : BandParam (n + 1) α')
    (h : α ≤ α') : (recZero (N := N) hα').comp (BLaw.mono h) = recZero hα :=
  recZero_mono hα hα' h
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) :
    (recZero (N := N + 1) hα).comp (BLaw.pad hα) = recZero (N := N) hα := recZero_pad hα
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) (g : Rotation n)
    (q : BLaw (n + 1) N α PentFreePts) :
    recZero hα (BLaw.iso (rotationIsometry g) hα q) = rotateLaw g (recZero hα q) :=
  recZero_rotate hα g q
example {n N : ℕ} {α : ℝ} (L : Eu (n + 1) →ₗᵢ[ℝ] Eu (n + 1)) (hα : BandParam (n + 1) α)
    (z : BalLab (n + 1) N α PentFreePts) :
    recF hα (balLabIso L hα z) =
      LabelledSimplex.law (card_fin_vert n) (isoLab L (recLab hα z)) :=
  recF_iso L hα z
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) (hN : n + 2 ≤ N)
    (b : LabelledSimplex n (Fin (n + 2))) (z : BalLab (n + 1) N α PentFreePts)
    (hz : z.1 = simplexTup b) :
    recF hα z = LabelledSimplex.law (card_fin_vert n) b := recF_simplexTup hα hN b z hz

-- The definition of `R⁰`: masses, first moments, conditional means and centered conditional
-- means of the color classes, and the polar factor `√((m+1)/m) S^{-1/2} zₖ` of the centered means
-- (`S = ∑ₖ zₖ zₖᵀ`).
example {n N : ℕ} (c : Fin N → Fin (n + 2)) (p : Fin N → ℝ) (k : Fin (n + 2)) :
    colMass c p k = ∑ i, if c i = k then p i else 0 := rfl
example {n N : ℕ} (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) : colMom c x p k = ∑ i, if c i = k then p i • x i else 0 := rfl
example {n N : ℕ} (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) : colMean c x p k = (colMass c p k)⁻¹ • colMom c x p k := rfl
example {n N : ℕ} (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) :
    colCen c x p k = colMean c x p k - (1 / ((n : ℝ) + 2)) • ∑ j, colMean c x p j := rfl
example {n N : ℕ} (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ) :
    recVec c x p = frameRegU (colCen c x p) := rfl
example {m : ℕ} {κ : Type} [Fintype κ] (z : κ → Eu m) : rowMat z = Matrix.of fun k i => z k i :=
  rfl
example {m : ℕ} {κ : Type} [Fintype κ] (z : κ → Eu m) : frameMat z = (rowMat z)ᵀ * rowMat z := rfl
example {m : ℕ} {κ : Type} [Fintype κ] (z : κ → Eu m) : frameT z = (CFC.sqrt (frameMat z))⁻¹ :=
  rfl
example {m : ℕ} {κ : Type} [Fintype κ] (z : κ → Eu m) (k : κ) :
    frameReg z k = WithLp.toLp 2 (frameT z *ᵥ (z k).ofLp) := rfl
example {m : ℕ} {κ : Type} [Fintype κ] (z : κ → Eu m) (k : κ) :
    frameRegU z k = Real.sqrt (((m : ℝ) + 1) / m) • frameReg z k := rfl
-- The coloring used by `R⁰` is a coloring of the support points as in Lemma `lem:colors`, and
-- `R⁰` is the law of the recovered labelled simplex; by `recF_eq` it may be computed with any
-- coloring of the support.
example {n N : ℕ} (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) :
    suppPts z = (spt Finset.univ z.2).image z.1 := rfl
example {n N : ℕ} (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) :
    recCol z = ptCol (suppPts z) ∘ z.1 := rfl
example {n : ℕ} {P : Finset (Eu (n + 1))}
    (h : ∃ γ, IsColoring (id : Eu (n + 1) → Eu (n + 1)) P γ) :
    IsColoring (id : Eu (n + 1) → Eu (n + 1)) P (ptCol P) := ptCol_spec h
example {n : ℕ} (a : Fin (n + 2) → Eu (n + 1)) :
    IsRegU a = ∀ k l, ⟪a k, a l⟫ = if k = l then 1 else -1 / ((n : ℝ) + 1) := rfl
example {n : ℕ} (a : Fin (n + 2) → Eu (n + 1)) (h : IsRegU a) (k : Fin (n + 2)) :
    ((mkLab a h).vertex k : Eu (n + 1)) = a k := rfl
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    recLab hα z = mkLab (recVec (recCol z.1) z.1.1 z.1.2) (isRegU_recCol hα z) := rfl
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    recF hα z = LabelledSimplex.law (card_fin_vert n) (recLab hα z) := rfl
example {n N : ℕ} {α : ℝ} (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts)
    {c : Fin N → Fin (n + 2)} (hc : SptCol z.1.1 z.1.2 c) :
    recF hα z = LabelledSimplex.law (card_fin_vert n) (mkLab _ (isRegU_recVec z.2.2.2 hc)) :=
  recF_eq hα z hc

-- Proposition `prop:nopent`, for the non-merging balanced law spaces `BLaw … PentFreePts`
example {n N : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : zeta n < a) (hab : a ≤ b)
    (hb : b < zeta (n - 1)) (hN : n + 2 ≤ N) :
    (∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) PentFreePts)
        (BLaw (n + 1) N (-cos b) PentFreePts),
      e.toFun = BLaw.mono (neg_cos_le_of_le (pos_of_zeta_lt ha).le hab
        (lt_pi_of_lt_zeta hb).le)) ∧
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) PentFreePts) (SimplexSpace n),
      e.toFun = recZero (bandParam_of_mem (by omega) (lt_of_lt_of_le ha hab) hb) :=
  nopent hn ha hab hb hN

/-- info: 'SphericalRips.Law.exists_isColoring' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_isColoring

/-- info: 'SphericalRips.Law.IsColoring.eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.IsColoring.eq_iff

/-- info: 'SphericalRips.Law.IsColoring.exists_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.IsColoring.exists_perm

/-- info: 'SphericalRips.Law.IsColoring.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.IsColoring.restrict

/-- info: 'SphericalRips.Law.exch_color_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exch_color_eq

/-- info: 'SphericalRips.Law.isColoring_insert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isColoring_insert

/-- info: 'SphericalRips.Law.pentFree_iff_fewVerts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pentFree_iff_fewVerts

/-- info: 'SphericalRips.Law.cAdm_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.cAdm_pentFree

/-- info: 'SphericalRips.Law.hereditary_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.hereditary_pentFree

/-- info: 'SphericalRips.Law.not_stationaryC_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_stationaryC_pentFree

/-- info: 'SphericalRips.Law.pentFree_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pentFree_descent

/-- info: 'SphericalRips.Law.continuousOn_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.continuousOn_sqrt

/-- info: 'SphericalRips.Law.inner_frameRegU' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.inner_frameRegU

/-- info: 'SphericalRips.Law.frameRegU_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.frameRegU_iso

/-- info: 'SphericalRips.Law.spans_colCen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.spans_colCen

/-- info: 'SphericalRips.Law.recF_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recF_eq

/-- info: 'SphericalRips.Law.continuous_recF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.continuous_recF

/-- info: 'SphericalRips.Law.recF_eq_of_lawKey_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recF_eq_of_lawKey_eq

/-- info: 'SphericalRips.Law.recZero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recZero

/-- info: 'SphericalRips.Law.recZero_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recZero_mono

/-- info: 'SphericalRips.Law.recZero_pad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recZero_pad

/-- info: 'SphericalRips.Law.recF_simplexTup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recF_simplexTup

/-- info: 'SphericalRips.Law.recZero_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recZero_homotopyEquiv

/-- info: 'SphericalRips.Law.nopent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.nopent

/-- info: 'SphericalRips.Law.recVec_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recVec_iso

/-- info: 'SphericalRips.Law.recZero_rotate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recZero_rotate

/-- info: 'SphericalRips.Law.recF_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.recF_iso

/-- info: 'SphericalRips.Law.pentFree_iff_fewVerts_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pentFree_iff_fewVerts_of_mem

end PentFree

/-! ## Tori in `Q_d` and the homology of an attachment for `d = 5, 6` (modules `RipsTorus*`)

The cases `d = 5, 6` of `prop:Yhom`. Pins of the group step (lifts of disjoint three-cycles to
the binary simplex group give a nonzero commutator class in `H₂(Γ; ℤ)`), of the naturality of the
comparison `H_j(B) ≅ H_j(G)` for quotient coverings, of a torus in `Q_d` with disjoint three-cycle
frame monodromies that is nonzero in, hence generates, `H₂(Q_d; ℤ) ≅ ℤ/3`, and, for an abstract
attachment `Y` of a rank-two disk bundle `G ×_H P` to `Q ≅ Q_d`, of `H₂(Q) → H₂(Y)` being zero,
`H₃(Y, Q) → H₂(Q)` being onto and `H₂(Y) ≅ ℤ/2`; and guards on their axioms. The apex torus data
`ApexTorus` (pinned field by field below; built from `PentagonLoop` and the apex data by
`ApexTorus.ofPentagonLoop`) and the orientation hypothesis `hnor` are hypotheses. For the
concrete space `Y_d = Q_d ∪_f D_*` of the manuscript (`SphericalRips.Attach.Yd`) they are
discharged: its frame data are `SphericalRips.Yd.pentagonFrameData` (section `YdHom`), and `hnor`
is `SphericalRips.Attach.exists_det_pRep_neg`. -/

section TorusHom

open CategoryTheory Module TauCeti TopologicalSpace CliffordAlgebra
open TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
open SphericalRips SphericalRips.AttHom SphericalRips.Mono SphericalRips.Torus

-- `prop:Yhom` (`d = 5, 6`), group step: lifts of disjoint three-cycles to the binary simplex
-- group give a nonzero class `[u|v] - [v|u]` in `H₂(Γ; ℤ)`.
example {n : ℕ} [NeZero (n + 1)] (hn : n = 4 ∨ n = 5) {u v : SpinSimplexGroup n}
    (hu : (spinSimplexPerm n u).IsThreeCycle) (hv : (spinSimplexPerm n v).IsThreeCycle)
    (huv : (spinSimplexPerm n u).Disjoint (spinSimplexPerm n v))
    (hc : (⟨MulOpposite.op (u : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 u.2⟩ :
        (SpinSimplexGroup n).op) * ⟨MulOpposite.op (v : realCliffordSpinGroupZero (n + 1)),
          Subgroup.mem_op.2 v.2⟩ =
      ⟨MulOpposite.op (v : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 v.2⟩ *
        ⟨MulOpposite.op (u : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 u.2⟩) :
    commClass hc ≠ 0 :=
  commClass_spinSimplex_ne_zero hn hu hv huv hc

-- Naturality of the comparison `H_j(B) ≅ H_j(G)` for quotient coverings.
example {G E B G' E' B' : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B]
    [MulAction G E] {q : E → B} [Group G'] [TopologicalSpace E'] [TopologicalSpace B']
    [MulAction G' E'] {q' : E' → B'} (c : IsQuotientCoveringMap q G)
    (c' : IsQuotientCoveringMap q' G') (φ : G →* G') (F : C(E, E'))
    (hF : ∀ (g : G) x, F (g • x) = φ g • F x) (f : C(B, B')) (hf : ∀ x, f (q x) = q' (F x))
    (R : Type) [CommRing R] {i i' j : ℕ} (hE : IsNConnected i E) (hj : j ≤ i)
    (hE' : IsNConnected i' E') (hj' : j ≤ i') :
    hmap R j (TopCat.ofHom f) ≫ (coverHomologyIso c' R hE' hj').hom =
      (coverHomologyIso c R hE hj).hom ≫
        groupHomology.map φ (A := Rep.trivial R G R) (B := Rep.trivial R G' R)
          (𝟙 (Rep.trivial R G R)) j :=
  coverHomologyIso_naturality c c' φ F hF f hf R hE hj hE' hj'

-- `prop:Yhom` (`d = 5, 6`): a torus in `Q_d` with disjoint three-cycle frame monodromies
-- is nonzero in `H₂(Q_d; ℤ)`.
example {n : ℕ} [NeZero (n + 1)] (hn : n = 4 ∨ n = 5) (G₀ : C(ℝ × ℝ, Rotation n))
    {σ σ' : alternatingGroup (Vertices n)} (hσ : (σ : Equiv.Perm (Vertices n)).IsThreeCycle)
    (hσ' : (σ' : Equiv.Perm (Vertices n)).IsThreeCycle)
    (hd : (σ : Equiv.Perm (Vertices n)).Disjoint σ')
    (h₁ : ∀ w, G₀ (w + (1, 0)) = G₀ w * alternatingRotation n σ)
    (h₂ : ∀ w, G₀ (w + (0, 1)) = G₀ w * alternatingRotation n σ')
    (τ : C(StdTorus, SimplexRotationQuotient n))
    (hτ : ∀ w, τ (torusMk w) = (QuotientGroup.mk (G₀ w) : SimplexRotationQuotient n)) :
    hmap ℤ 2 (TopCat.ofHom τ) torusClass ≠ 0 :=
  hmap_torusClass_ne_zero_of_frame hn G₀ hσ hσ' hd h₁ h₂ τ hτ

-- `prop:Yhom` (`d = 5, 6`) for an abstract attachment `Y = Q ∪_f D`, `Q ≅ Q_d`.
example {n : ℕ} {H : Subgroup (Rotation n)} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : F → ℝ} {ρ : H →* (F ≃L[ℝ] F)} {hρ : ∀ h v, μ (ρ h v) = μ v}
    (hμ : IsDiskGauge μ) {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    {hA : IsAttachment (attSphere H ρ hρ) Q Φ} {eQ : Q ≃ₜ Qd n} (hn : n = 4 ∨ n = 5)
    (T : ApexTorus H ρ hρ hA eQ) (x : Hs (TopCat.of Q) 2) :
    subMap (Y := Y) (Q := Q) 2 x = 0 :=
  subMap_eq_zero_of_apexTorus hμ hn T x
example {n : ℕ} {H : Subgroup (Rotation n)} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : F → ℝ} {ρ : H →* (F ≃L[ℝ] F)} {hρ : ∀ h v, μ (ρ h v) = μ v}
    (hμ : IsDiskGauge μ) {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    {hA : IsAttachment (attSphere H ρ hρ) Q Φ} {eQ : Q ≃ₜ Qd n} (hn : n = 4 ∨ n = 5)
    (T : ApexTorus H ρ hρ hA eQ) (x : Hs (TopCat.of Q) 2) :
    ∃ z : Hr (TopPair.ofSubset Q) 3, (TopPair.ofSubset Q).singularHomologyδ Rz 3 2 rfl z = x :=
  exists_δ_eq_of_apexTorus hμ hn T x
example {n : ℕ} {H : Subgroup (Rotation n)} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : F → ℝ} {ρ : H →* (F ≃L[ℝ] F)} {hρ : ∀ h v, μ (ρ h v) = μ v}
    (hμ : IsDiskGauge μ) {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    {hA : IsAttachment (attSphere H ρ hρ) Q Φ} {eQ : Q ≃ₜ Qd n} (hn : n = 4 ∨ n = 5)
    (T : ApexTorus H ρ hρ hA eQ) (hF : 1 + 1 = finrank ℝ F) :
    Function.Injective (attachRelMap (F := F) (Q := Q)) :=
  attach_π_injective_of_apexTorus hμ hn T hF
example {n : ℕ} [NeZero (n + 1)] {H : Subgroup (Rotation n)} [Finite H] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {μ : F → ℝ}
    {ρ : H →* (F ≃L[ℝ] F)} {hρ : ∀ h v, μ (ρ h v) = μ v}
    (hμ : IsDiskGauge μ) {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    {hA : IsAttachment (attSphere H ρ hρ) Q Φ} {eQ : Q ≃ₜ Qd n} (hn : n = 4 ∨ n = 5)
    (T : ApexTorus H ρ hρ hA eQ) (hF : 1 + 1 = finrank ℝ F)
    (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) (y : Hs Y 2) :
    attachHTwoEquivZModTwoOfApexTorus hμ hn T hF hnor y =
      attachTopEquivZModTwo H ρ hρ hμ hA hnor (attachRelMap (degreeEquiv hF Y y)) :=
  attachHTwoEquivZModTwoOfApexTorus_apply hμ hn T hF hnor y

-- The apex torus data `ApexTorus` (a hypothesis), pinned field by field: the attaching map on
-- `SO(d) × ∂P` is `(g, v) ↦ Φ [g, v]`, and a term of `ApexTorus` is exactly the following data.
section ApexTorusFields

variable {n : ℕ} {H : Subgroup (Rotation n)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : F → ℝ} {ρ : H →* (F ≃L[ℝ] F)} {hρ : ∀ h v, μ (ρ h v) = μ v} {Y : TopCat.{0}} {Q : Set Y}
  {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y} {hA : IsAttachment (attSphere H ρ hρ) Q Φ}
  {eQ : Q ≃ₜ Qd n}

example (g : Rotation n) (v : sphereIn μ) :
    ((attachSphereMap H ρ hρ hA (g, v) : Q) : Y) =
      Φ (attMk H ρ hρ ((g, (v : Disk μ)) : Rotation n × Disk μ)) :=
  rfl
example (rot : H) (rot_fix : ∀ v, ρ rot v = v) (path : C(ℝ, Rotation n))
    (path_add_one : ∀ t, path (t + 1) = path t * rot) (bdry : C(ℝ, sphereIn μ))
    (bdry_add_one : ∀ y, bdry (y + 1) = bdry y)
    (equivariant : ∀ (k g : Rotation n) (v : sphereIn μ),
      eQ (attachSphereMap H ρ hρ hA (k * g, v)) = k • eQ (attachSphereMap H ρ hρ hA (g, v)))
    (frame : C(ℝ, Rotation n)) (ringMono apexMono : alternatingGroup (Vertices n))
    (frame_lifts : ∀ y, qmk n (frame y) = eQ (attachBoundary H ρ hρ hA (bdry y)))
    (frame_add_one : ∀ y, frame (y + 1) = frame y * alternatingRotation n ringMono)
    (apex : (rot : Rotation n) * frame 0 = frame 0 * alternatingRotation n apexMono)
    (h3 : (ringMono : Equiv.Perm (Vertices n)).IsThreeCycle)
    (h3' : (apexMono : Equiv.Perm (Vertices n)).IsThreeCycle)
    (disjoint : (apexMono : Equiv.Perm (Vertices n)).Disjoint ringMono) :
    ApexTorus H ρ hρ hA eQ :=
  ⟨rot, rot_fix, path, path_add_one, bdry, bdry_add_one, equivariant, frame, ringMono, apexMono,
    frame_lifts, frame_add_one, apex, h3, h3', disjoint⟩
example (T : ApexTorus H ρ hρ hA eQ) (v : F) : ρ T.rot v = v := T.rot_fix v
example (T : ApexTorus H ρ hρ hA eQ) (t : ℝ) : T.path (t + 1) = T.path t * T.rot :=
  T.path_add_one t
example (T : ApexTorus H ρ hρ hA eQ) (y : ℝ) : T.bdry (y + 1) = T.bdry y := T.bdry_add_one y
example (T : ApexTorus H ρ hρ hA eQ) (k g : Rotation n) (v : sphereIn μ) :
    eQ (attachSphereMap H ρ hρ hA (k * g, v)) = k • eQ (attachSphereMap H ρ hρ hA (g, v)) :=
  T.equivariant k g v
example (T : ApexTorus H ρ hρ hA eQ) (y : ℝ) :
    qmk n (T.frame y) = eQ (attachBoundary H ρ hρ hA (T.bdry y)) := T.frame_lifts y
example (T : ApexTorus H ρ hρ hA eQ) (y : ℝ) :
    T.frame (y + 1) = T.frame y * alternatingRotation n T.ringMono := T.frame_add_one y
example (T : ApexTorus H ρ hρ hA eQ) :
    (T.rot : Rotation n) * T.frame 0 = T.frame 0 * alternatingRotation n T.apexMono := T.apex
example (T : ApexTorus H ρ hρ hA eQ) :
    (T.ringMono : Equiv.Perm (Vertices n)).IsThreeCycle := T.ringMono_isThreeCycle
example (T : ApexTorus H ρ hρ hA eQ) :
    (T.apexMono : Equiv.Perm (Vertices n)).IsThreeCycle := T.apexMono_isThreeCycle
example (T : ApexTorus H ρ hρ hA eQ) :
    (T.apexMono : Equiv.Perm (Vertices n)).Disjoint T.ringMono := T.disjoint

end ApexTorusFields

#check @ApexTorus
#check @ApexTorus.ofPentagonLoop
#check @subMap_eq_zero_of_pentagonLoop
#check @attachHTwoEquivZModTwoOfPentagonLoop

/-- info: 'SphericalRips.Torus.commChain_mem_cycles₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.commChain_mem_cycles₂

/-- info: 'SphericalRips.Torus.commClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.commClass

/-- info: 'SphericalRips.Torus.map_commClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.map_commClass

/-- info: 'SphericalRips.Torus.commClass_one_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.commClass_one_right

/-- info: 'SphericalRips.Torus.evalChain_eq_zero_of_mem_boundaries₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.evalChain_eq_zero_of_mem_boundaries₂

/-- info: 'SphericalRips.Torus.commClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.commClass_ne_zero

/-- info: 'SphericalRips.Torus.exists_extension_op' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.exists_extension_op

/-- info: 'SphericalRips.Torus.isBinaryCover_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.isBinaryCover_conj

/-- info: 'SphericalRips.Torus.exists_perm_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.exists_perm_six

/-- info: 'SphericalRips.Torus.exists_eq_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.exists_eq_cycle

/-- info: 'SphericalRips.Torus.exists_extension_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.exists_extension_of_disjoint

/-- info: 'SphericalRips.Torus.commClass_spinSimplex_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.commClass_spinSimplex_ne_zero

/-- info: 'SphericalRips.Torus.balancedSwap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.balancedSwap

/-- info: 'SphericalRips.Torus.balancedMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.balancedMap

/-- info: 'SphericalRips.Torus.coverHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.coverHomologyIso

/-- info: 'SphericalRips.Torus.coverHomologyIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.coverHomologyIso_naturality

/-- info: 'SphericalRips.Torus.isWeakHomotopyEquivalence_coverProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.isWeakHomotopyEquivalence_coverProj

/-- info: 'SphericalRips.Torus.coverProj_isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.coverProj_isNConnected

/-- info: 'SphericalRips.Torus.torusCovering' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.torusCovering

/-- info: 'SphericalRips.Torus.torusClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.torusClass

/-- info: 'SphericalRips.Torus.latticeHom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.latticeHom

/-- info: 'SphericalRips.Torus.apply_add_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.apply_add_zsmul

/-- info: 'SphericalRips.Torus.hmap_torusClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.hmap_torusClass_ne_zero

/-- info: 'SphericalRips.Torus.isCoveringMap_spinProjection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.isCoveringMap_spinProjection

/-- info: 'SphericalRips.Torus.exists_deck_of_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.exists_deck_of_lift

/-- info: 'SphericalRips.Torus.hmap_torusClass_ne_zero_of_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.hmap_torusClass_ne_zero_of_frame

/-- info: 'SphericalRips.Torus.torusLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.torusLift

/-- info: 'SphericalRips.Torus.torusHomotopyLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.torusHomotopyLift

/-- info: 'SphericalRips.Torus.torusFst' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.torusFst

/-- info: 'SphericalRips.Torus.hmap_torusFst_torusClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.hmap_torusFst_torusClass

/-- info: 'SphericalRips.Torus.attMk_mul_of_fix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.attMk_mul_of_fix

/-- info: 'SphericalRips.Torus.attachSphereMap_mul_of_fix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.attachSphereMap_mul_of_fix

/-- info: 'SphericalRips.Torus.apply_add_int' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.apply_add_int

/-- info: 'SphericalRips.Torus.ApexTorus.rot_mul_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.ApexTorus.rot_mul_frame

/-- info: 'SphericalRips.Torus.ApexTorus.hmap_torusMap_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.ApexTorus.hmap_torusMap_ne_zero

/-- info: 'SphericalRips.Torus.ApexTorus.exists_zsmul_torusMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.ApexTorus.exists_zsmul_torusMap

/-- info: 'SphericalRips.Torus.ApexTorus.subMap_hmap_torusMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.ApexTorus.subMap_hmap_torusMap

/-- info: 'SphericalRips.Torus.subMap_eq_zero_of_apexTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.subMap_eq_zero_of_apexTorus

/-- info: 'SphericalRips.Torus.exists_δ_eq_of_apexTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.exists_δ_eq_of_apexTorus

/-- info: 'SphericalRips.Torus.attach_π_injective_of_apexTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.attach_π_injective_of_apexTorus

/-- info: 'SphericalRips.Torus.attachHTwoEquivZModTwoOfApexTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.attachHTwoEquivZModTwoOfApexTorus

/-- info: 'SphericalRips.Torus.continuous_of_forall_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.continuous_of_forall_Icc

/-- info: 'SphericalRips.Torus.twistExt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.twistExt

/-- info: 'SphericalRips.Torus.twistExt_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.twistExt_add_one

/-- info: 'SphericalRips.Torus.loopExt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.loopExt

/-- info: 'SphericalRips.Torus.ApexTorus.ofPentagonLoop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.ApexTorus.ofPentagonLoop

/-- info: 'SphericalRips.Torus.subMap_eq_zero_of_pentagonLoop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.subMap_eq_zero_of_pentagonLoop

/-- info: 'SphericalRips.Torus.attachHTwoEquivZModTwoOfPentagonLoop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Torus.attachHTwoEquivZModTwoOfPentagonLoop

end TorusHom

section KatzProof

/-! ## Katz's tiling lemma (modules `RipsKatzProof{Det,XI21,Local,Gap,Flower,Uncond}`):
`KatzTiling` (Katz 1989, Lemma 3.2) is proved (`katzTiling`), so the results of `RipsKatzCount`,
`RipsKatzConnect`, `RipsAreaTiling` and `RipsAreaCardinal` that assumed it hold unconditionally
(suffix `_uncond`). This supersedes the earlier descriptions of `KatzTiling` as an input. -/

example : KatzTiling := katzTiling

#check @SphericalRips.IsConvexPolygon
#check @SphericalRips.normals

example (x y z : Eu 3) : det3 x y z =
    x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
      x 2 * (y 0 * z 1 - y 1 * z 0) := rfl

example {ι : Type*} [DecidableEq ι] {ν : Eu 3} {V : Finset ι} {σ : ι → ι} {z : ι → Eu 3}
    (hV : 3 ≤ V.card) (hz : ∀ v ∈ V, 0 < ⟪ν, z v⟫) (hP : IsConvexPolygon V σ z) :
    ∑ v ∈ V, InnerProductGeometry.angle (z v) (z (σ v)) ≤ 2 * π :=
  sum_angle_le_two_pi hV hz hP

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) {m : Eu 3}
    (hm : m ∈ normals S) : ∃ y ∈ S, m = (-a)⁻¹ • y :=
  hS.exists_eq_of_mem_normals ha hm

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    polarBody S a ⊆ convexHull ℝ (S : Set (Eu 3)) :=
  (polarBody_eq_convexHull_uncond hS ha).subset

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4 :=
  hS.sum_card_tightNbrs_eq_uncond ha

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 :=
  hS.card_tightPairs_eq_uncond ha

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    polarBody S a = convexHull ℝ (S : Set (Eu 3)) :=
  polarBody_eq_convexHull_uncond hS ha

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {G : Set (Eu 3)} (hG : Convex.IsFacet (convexHull ℝ (S : Set (Eu 3))) G) :
    ∃ x ∈ S, G = tightFace S a x :=
  exists_eq_tightFace_of_isFacet_uncond hS ha hG

example : HasKatzAreaTiling ↔ ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a →
      ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  hasKatzAreaTiling_iff_uncond

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    (tightCover S a).Connected :=
  hS.connected_tightCover_uncond ha

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    (tightGraph S a).Connected :=
  hS.connected_tightGraph_uncond ha

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 ∧
      (∀ x ∈ S, 3 ≤ (tightNbrs S a x).card) ∧
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (tightNbrs S a y ∩ tightNbrs S a z).card ≤ 2) ∧
      TopComb.IsPlanarGraph (tightCover S a) ∧ (tightCover S a).Connected ∧
      (tightGraph S a).Connected :=
  hS.tightGraph_reduction_uncond ha

example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2)
    (R : (x : S) → PolarRep S a x) : ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  hS.sum_triArea_uncond ha R

example : ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 → IsStressedSet S a →
    ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  katzArea_clause_uncond

example : HasKatzAreaTiling := hasKatzAreaTiling_uncond

example : HasPolarTiling := hasPolarTiling_uncond

example : HasPolarPartition := hasPolarPartition_uncond

example {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p)
    (hS : IsStressedSet S a) : S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_uncond hp3 h13 ha hS

example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a)
    (ha : a ≤ aP p) (hS : IsStressedSet S a) (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i :=
  cardinal_eq_pyramid_uncond hp hp3 h13 ha hS hcard

example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {ι : Type} [Fintype ι] (x : ι → Eu 3)
    (hx : SphericalRips.IsUnit x) {D : ℝ} (hD0 : 0 < D) (hDp : D ≤ rP p)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    (stressedSupport x w).card ≤ p + 1 ∧ (D < rP p → (stressedSupport x w).card ≤ p) ∧
      ((stressedSupport x w).card = p + 1 ↔ D = rP p ∧
        ∃ e : Option (Fin p) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
          ∀ i, L (pyramid p i) = e i) :=
  thm_cardinal_uncond hp hp3 x hx hD0 hDp hb hw hw0

-- gap faces avoid every vertex
example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2) {m : Eu 3}
    (hm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1) (hgap : ∀ y ∈ S, m ≠ (-a)⁻¹ • y) {u : Eu 3} (hu : u ∈ S) :
    Avoids S a u (coneOf {w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪m, w⟫ = 1}) :=
  avoids_coneOf_normal hS ha hm hgap hu

/-- info: 'SphericalRips.katzTiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.katzTiling

/-- info: 'SphericalRips.sum_angle_le_two_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.sum_angle_le_two_pi

/-- info: 'SphericalRips.polygon_angle_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.polygon_angle_sum

/-- info: 'SphericalRips.IsStressedSet.exists_inner_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.exists_inner_neg

/-- info: 'SphericalRips.convex_union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.convex_union

/-- info: 'SphericalRips.cosector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cosector

/-- info: 'SphericalRips.avoids_coneOf_normal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.avoids_coneOf_normal

/-- info: 'SphericalRips.IsStressedSet.exists_mem_coneOf_faceOf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.exists_mem_coneOf_faceOf

/-- info: 'SphericalRips.IsStressedSet.zero_mem_interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.zero_mem_interior

/-- info: 'SphericalRips.IsStressedSet.exists_gapBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.exists_gapBoundary

/-- info: 'SphericalRips.not_gapBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_gapBoundary

/-- info: 'SphericalRips.IsStressedSet.exists_eq_of_mem_normals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.exists_eq_of_mem_normals

/-- info: 'SphericalRips.IsStressedSet.sum_card_tightNbrs_eq_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.sum_card_tightNbrs_eq_uncond

/-- info: 'SphericalRips.IsStressedSet.card_tightPairs_eq_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.card_tightPairs_eq_uncond

/-- info: 'SphericalRips.polarBody_eq_convexHull_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.polarBody_eq_convexHull_uncond

/-- info: 'SphericalRips.exists_eq_tightFace_of_isFacet_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_eq_tightFace_of_isFacet_uncond

/-- info: 'SphericalRips.hasKatzAreaTiling_iff_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasKatzAreaTiling_iff_uncond

/-- info: 'SphericalRips.IsStressedSet.connected_tightCover_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.connected_tightCover_uncond

/-- info: 'SphericalRips.IsStressedSet.connected_tightGraph_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.connected_tightGraph_uncond

/-- info: 'SphericalRips.IsStressedSet.tightGraph_reduction_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.tightGraph_reduction_uncond

/-- info: 'SphericalRips.IsStressedSet.sum_triArea_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.sum_triArea_uncond

/-- info: 'SphericalRips.katzArea_clause_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.katzArea_clause_uncond

/-- info: 'SphericalRips.hasKatzAreaTiling_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasKatzAreaTiling_uncond

/-- info: 'SphericalRips.hasPolarTiling_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarTiling_uncond

/-- info: 'SphericalRips.hasPolarPartition_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.hasPolarPartition_uncond

/-- info: 'SphericalRips.card_le_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_le_uncond

/-- info: 'SphericalRips.cardinal_eq_pyramid_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_pyramid_uncond

/-- info: 'SphericalRips.thm_cardinal_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.thm_cardinal_uncond

end KatzProof

section SphereSpectrum

/-! ## The stationary spectrum of `S²` through `r₉` with no named input (module
`RipsSpecUncond`): `KatzTiling` is proved (`katzTiling`), so `TightGraphCover`, Proposition
`prop:cert`, the classification on `(r₅, r₉]` and Theorem `thm:s2spectrum` on `(r₅, r₉]` hold
unconditionally (suffix `_uncond`); with `s2_spectrum_upto_r5` this covers `[ζ₂, r₉]` -/

example : TightGraphCover := tightGraphCover_uncond

example {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert_uncond h7 h9 hS hq

example {S : Finset (Eu 3)} {a : ℝ}
    (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) :=
  s2_classify_uncond h5 h9 hS

example :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9_uncond

#check @SphericalRips.tightGraphCover_uncond
/-- info: 'SphericalRips.tightGraphCover_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.tightGraphCover_uncond

#check @SphericalRips.prop_cert_uncond
/-- info: 'SphericalRips.prop_cert_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.prop_cert_uncond

#check @SphericalRips.s2_classify_uncond
/-- info: 'SphericalRips.s2_classify_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_classify_uncond

#check @SphericalRips.s2_spectrum_r5_r9_uncond
/-- info: 'SphericalRips.s2_spectrum_r5_r9_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_spectrum_r5_r9_uncond

end SphereSpectrum

/-! ## Lemma `lem:attach` in the non-merging law spaces, the pentagonal attachment `Y_d`, and
`B'_N(r*_n) ≃ Y_d` (modules `RipsAttach*`) -/

section CriticalAttachment

open SphericalRips.Attach SphericalRips.Law

/-- `B'_N(r*_n) ≃ Y_d` for `n = k + 1 ≥ 2`, `N ≥ d + 3`. -/
example (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : k + 5 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (k + 2) N (-Real.cos (rStar (k + 1))) fun _ => True)
      (Yd hk), e.toFun = attachMap (bandParam_αs k) (critData k) (critCond k hk)
        (cAdm_pentFree (bandParam_αs k)) hereditary_pentFree
        (recZero (n := k + 1) (bandParam_αs k)) (fCrit hk) (fCrit_compat hk N) :=
  exists_homotopyEquiv_Yd hk hN

example (k : ℕ) (hk : 1 ≤ k) : Yd hk = AttSp (SStarCrit k) (fCrit hk) := rfl

example (k : ℕ) (hk : 1 ≤ k) : fCrit hk = (recZero (n := k + 1) (N := k + 5) (bandParam_αs k)).comp
    (lawStar hk) := rfl

-- the hypotheses of Lemma `lem:attach`, field by field
example {m : ℕ} {α : ℝ} {ι : Type} [Fintype ι] (X : ι → Eu m) :
    AttData m α X ↔ Function.Injective X ∧ SphericalRips.IsUnit X ∧ PairBound X α ∧ 0 ≤ α ∧
      HasIntPt X :=
  ⟨fun h => ⟨h.inj, h.unit, h.pair, h.nonneg, h.intPt⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

example {m : ℕ} {α : ℝ} {ι : Type} (C : Finset (Eu m) → Prop) (X : ι → Eu m) :
    AttCond C X α ↔ Rigid X α ∧ ∀ {N : ℕ} (x : Fin N → Eu m), x ∈ bandTup m (Fin N) α →
      FullPosSpan x → (¬ C (univ.image x) ↔ ∃ g : SOg m, ∀ e, rot m g (X e) ∈ Set.range x) :=
  ⟨fun h => ⟨h.rigid, h.fail⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

example (k : ℕ) : DStarCrit k = DStar (critData k).inj := rfl

example (k : ℕ) : SStarCrit k = SStar (critData k).inj := rfl

example (k : ℕ) (hk : 1 ≤ k) : lawStar hk =
    (lawC (bandParam_αs k) (critData k) (critCond k hk) (cAdm_pentFree (bandParam_αs k))).comp
      (unsplitS (critData k) (card_critIdx k).le) := rfl

#check @SphericalRips.Attach.isPushout_attach
/-- info: 'SphericalRips.Attach.isPushout_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isPushout_attach

#check @SphericalRips.Attach.exists_homotopyEquiv_attach
/-- info: 'SphericalRips.Attach.exists_homotopyEquiv_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_homotopyEquiv_attach

#check @SphericalRips.Attach.exists_homotopyEquiv_Yd
/-- info: 'SphericalRips.Attach.exists_homotopyEquiv_Yd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_homotopyEquiv_Yd

#check @SphericalRips.Attach.exists_homotopyEquiv_pad_rStar
/-- info: 'SphericalRips.Attach.exists_homotopyEquiv_pad_rStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_homotopyEquiv_pad_rStar

#check @SphericalRips.Attach.exists_homotopyEquiv_pad
/-- info: 'SphericalRips.Attach.exists_homotopyEquiv_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_homotopyEquiv_pad

#check @SphericalRips.Attach.attachMap_pad
/-- info: 'SphericalRips.Attach.attachMap_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.attachMap_pad

#check @SphericalRips.Attach.critCond
/-- info: 'SphericalRips.Attach.critCond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.critCond

#check @SphericalRips.Attach.critData
/-- info: 'SphericalRips.Attach.critData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.critData

#check @SphericalRips.Attach.fCrit_compat
/-- info: 'SphericalRips.Attach.fCrit_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.fCrit_compat

#check @SphericalRips.Attach.recF_eq_of_mass
/-- info: 'SphericalRips.Attach.recF_eq_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.recF_eq_of_mass

#check @SphericalRips.Attach.isAttachment_Yd
/-- info: 'SphericalRips.Attach.isAttachment_Yd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isAttachment_Yd

#check @SphericalRips.Attach.isPushout_Yd
/-- info: 'SphericalRips.Attach.isPushout_Yd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isPushout_Yd

#check @SphericalRips.Attach.isAttachment_attSp
/-- info: 'SphericalRips.Attach.isAttachment_attSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isAttachment_attSp

#check @SphericalRips.Attach.isPushout_attSp
/-- info: 'SphericalRips.Attach.isPushout_attSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isPushout_attSp

#check @SphericalRips.Attach.hasHomotopyExtensionProperty_SN
/-- info: 'SphericalRips.Attach.hasHomotopyExtensionProperty_SN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.hasHomotopyExtensionProperty_SN

#check @SphericalRips.Attach.hasHomotopyExtensionProperty_sStar
/-- info: 'SphericalRips.Attach.hasHomotopyExtensionProperty_sStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.hasHomotopyExtensionProperty_sStar

#check @SphericalRips.Attach.dEquiv
/-- info: 'SphericalRips.Attach.dEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.dEquiv

#check @SphericalRips.Attach.sEquiv
/-- info: 'SphericalRips.Attach.sEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.sEquiv

#check @SphericalRips.Attach.lawKey_conc
/-- info: 'SphericalRips.Attach.lawKey_conc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.lawKey_conc

#check @SphericalRips.Attach.mem_SN_iff_cond
/-- info: 'SphericalRips.Attach.mem_SN_iff_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.mem_SN_iff_cond

#check @SphericalRips.Attach.pGauge_eq_one_iff
/-- info: 'SphericalRips.Attach.pGauge_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.pGauge_eq_one_iff

#check @SphericalRips.Attach.isDiskGauge_pGauge
/-- info: 'SphericalRips.Attach.isDiskGauge_pGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isDiskGauge_pGauge

#check @SphericalRips.Attach.finite_attGrp
/-- info: 'SphericalRips.Attach.finite_attGrp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.finite_attGrp

#check @SphericalRips.Attach.exists_rot_copy
/-- info: 'SphericalRips.Attach.exists_rot_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_rot_copy

#check @SphericalRips.Attach.finrank_plane_critM
/-- info: 'SphericalRips.Attach.finrank_plane_critM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.finrank_plane_critM

#check @SphericalRips.Attach.det_pRep_pos_one
/-- info: 'SphericalRips.Attach.det_pRep_pos_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.det_pRep_pos_one

#check @SphericalRips.Attach.exists_det_pRep_neg
/-- info: 'SphericalRips.Attach.exists_det_pRep_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_det_pRep_neg

#check @SphericalRips.Attach.finite_attGrp_critM
/-- info: 'SphericalRips.Attach.finite_attGrp_critM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.finite_attGrp_critM

end CriticalAttachment

section StackSphere

/-! ### Proposition `prop:stacksphere`: pentagonal six-tuples, the facets of `P_s`, divisibility
(modules `RipsStackPent`, `RipsStackFacet`) -/

open SphericalRips.Law SphericalRips.StackSphere

example (α : ℝ) : PentTup α =
    {x : Fin 6 → Eu 3 | x ∈ bandTup 3 (Fin 6) α ∧ 5 ≤ (posBasesOf x).card} := rfl

example : stackBases =
    {{zS, vS 0, vS 1, vS 2},
      {uS 0, uS 1, uS 2, vS 0}, {uS 0, uS 1, uS 2, vS 1}, {uS 0, uS 1, uS 2, vS 2},
      {vS 0, zS, uS 1, uS 2}, {vS 1, zS, uS 0, uS 2}, {vS 2, zS, uS 0, uS 1},
      {uS 0, vS 1, vS 2, zS}, {uS 1, vS 0, vS 2, zS}, {uS 2, vS 0, vS 1, zS}} := rfl

example {x : Fin 6 → Eu 3} (hx : x ∈ PentTup (aP 9)) :
    ∃ y, JoinedIn (PentTup (aP 9)) x y ∧ y ∈ PentTup (aP 5) ∧
      ∃ e : Option (Fin 5) ≃ Fin 6, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, y (e i) = L (pyramid 5 i) :=
  exists_joinedIn_pyramid hx

example {D : ℝ} (h1 : rP 5 < D) (h2 : D ≤ rP 9) : ¬ StationaryN 2 6 D :=
  not_stationaryN_six h1 h2

example : posBasesOf stack = stackBases := posBasesOf_stack

example (i : Fin 3) :
    (basesIn stack (univ.erase (vS i))).card = 5 ∧
      (basesIn stack (univ.erase (uS i))).card = 4 ∧
      (basesIn stack (univ.erase zS)).card = 3 :=
  ⟨card_basesIn_stack_erase_v i, card_basesIn_stack_erase_u i, card_basesIn_stack_erase_z⟩

example (i : Fin 3) {f : Fin 6 → StackIdx} (hf : Function.Injective f)
    (hI : ∀ k, f k ≠ vS i) : stack ∘ f ∈ PentTup (aP 9) :=
  stack_comp_mem_pentTup i hf hI

example {H : Type} [AddCommGroup H] (j : H →+ ℤ) (hj : Function.Injective j)
    (hrange : ∀ n : ℤ, (∃ h, j h = n) ↔ (3 : ℤ) ∣ n) (c : H) (ε : Fin 3 → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hc : j c = ∑ i, ε i) (d : ℤ →+ H) (hd : d 1 = c) :
    Function.Bijective d :=
  boundary_bijective j hj hrange c ε hε hc d hd

#check @SphericalRips.StackSphere.isClosed_pentTup
/-- info: 'SphericalRips.StackSphere.isClosed_pentTup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.isClosed_pentTup

#check @SphericalRips.StackSphere.isCompact_pentTup
/-- info: 'SphericalRips.StackSphere.isCompact_pentTup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.isCompact_pentTup

#check @SphericalRips.StackSphere.isClopen_pent
/-- info: 'SphericalRips.StackSphere.isClopen_pent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.isClopen_pent

#check @SphericalRips.StackSphere.not_stationaryN_six
/-- info: 'SphericalRips.StackSphere.not_stationaryN_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.not_stationaryN_six

#check @SphericalRips.StackSphere.exists_joinedIn_descent
/-- info: 'SphericalRips.StackSphere.exists_joinedIn_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.exists_joinedIn_descent

#check @SphericalRips.StackSphere.exists_ball_joinedIn
/-- info: 'SphericalRips.StackSphere.exists_ball_joinedIn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.exists_ball_joinedIn

#check @SphericalRips.StackSphere.exists_level_near
/-- info: 'SphericalRips.StackSphere.exists_level_near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.exists_level_near

#check @SphericalRips.StackSphere.PentTup.injective
/-- info: 'SphericalRips.StackSphere.PentTup.injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.PentTup.injective

#check @SphericalRips.StackSphere.PentTup.exists_far
/-- info: 'SphericalRips.StackSphere.PentTup.exists_far' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.PentTup.exists_far

#check @SphericalRips.StackSphere.pentTup_five_pyramid
/-- info: 'SphericalRips.StackSphere.pentTup_five_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.pentTup_five_pyramid

#check @SphericalRips.StackSphere.exists_joinedIn_pentTup_five
/-- info: 'SphericalRips.StackSphere.exists_joinedIn_pentTup_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.exists_joinedIn_pentTup_five

#check @SphericalRips.StackSphere.exists_joinedIn_pyramid
/-- info: 'SphericalRips.StackSphere.exists_joinedIn_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.exists_joinedIn_pyramid

#check @SphericalRips.StackSphere.isPosBasis_comp_iff
/-- info: 'SphericalRips.StackSphere.isPosBasis_comp_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.isPosBasis_comp_iff

#check @SphericalRips.StackSphere.card_posBasesOf_comp
/-- info: 'SphericalRips.StackSphere.card_posBasesOf_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.card_posBasesOf_comp

#check @SphericalRips.StackSphere.not_isPosBasis_of_inner_pos
/-- info: 'SphericalRips.StackSphere.not_isPosBasis_of_inner_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.not_isPosBasis_of_inner_pos

#check @SphericalRips.StackSphere.isPosBasis_stack_four
/-- info: 'SphericalRips.StackSphere.isPosBasis_stack_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.isPosBasis_stack_four

#check @SphericalRips.StackSphere.posBasesOf_stack
/-- info: 'SphericalRips.StackSphere.posBasesOf_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.posBasesOf_stack

#check @SphericalRips.StackSphere.card_basesIn_stack_erase_v
/-- info: 'SphericalRips.StackSphere.card_basesIn_stack_erase_v' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.card_basesIn_stack_erase_v

#check @SphericalRips.StackSphere.card_basesIn_stack_erase_u
/-- info: 'SphericalRips.StackSphere.card_basesIn_stack_erase_u' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.card_basesIn_stack_erase_u

#check @SphericalRips.StackSphere.card_basesIn_stack_erase_z
/-- info: 'SphericalRips.StackSphere.card_basesIn_stack_erase_z' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.card_basesIn_stack_erase_z

#check @SphericalRips.StackSphere.finrank_facet_stack
/-- info: 'SphericalRips.StackSphere.finrank_facet_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.finrank_facet_stack

#check @SphericalRips.StackSphere.card_posBasesOf_stack_comp
/-- info: 'SphericalRips.StackSphere.card_posBasesOf_stack_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.card_posBasesOf_stack_comp

#check @SphericalRips.StackSphere.stack_comp_mem_pentTup
/-- info: 'SphericalRips.StackSphere.stack_comp_mem_pentTup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.stack_comp_mem_pentTup

#check @SphericalRips.StackSphere.stack_facet_joinedIn_pyramid
/-- info: 'SphericalRips.StackSphere.stack_facet_joinedIn_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.stack_facet_joinedIn_pyramid

#check @SphericalRips.StackSphere.pentFree_stack_comp_u
/-- info: 'SphericalRips.StackSphere.pentFree_stack_comp_u' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.pentFree_stack_comp_u

#check @SphericalRips.StackSphere.pentFree_stack_comp_z
/-- info: 'SphericalRips.StackSphere.pentFree_stack_comp_z' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.pentFree_stack_comp_z

#check @SphericalRips.StackSphere.pentFreePts_of_card_le
/-- info: 'SphericalRips.StackSphere.pentFreePts_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.pentFreePts_of_card_le

#check @SphericalRips.StackSphere.boundary_generator
/-- info: 'SphericalRips.StackSphere.boundary_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.boundary_generator

#check @SphericalRips.StackSphere.boundary_bijective
/-- info: 'SphericalRips.StackSphere.boundary_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackSphere.boundary_bijective

end StackSphere

/-! ## Theorem `thm:s2types` (modules `RipsS2Types{Pair,Cover,Min,First,Isol,Attach,Thm,Levels}`):
pair-covering sets (Lemma `lem:paircovering`), Lemma `lem:firstoccur`, `η₉` without (MW3), the
configuration content of Propositions `prop:third` and `prop:fourth`, and Theorem `thm:s2types`
from the homotopy types just to the right of `r₅`, `r₇`, `r₉` (`S2RightModel`), from
`cor:rightplateau` at every level (`RightPlateauS2`, not proved) and law-space models
(`S2LawModel`), or from `cor:rightplateau` one level at a time (`S2LevelData`). At `r₅` the level
data and the law-space model hold with `Y_3`; at `r₇` and `r₉` they hold with the attached models
`Y7` and `Y9` (`s2LevelData_seven`, `s2LevelData_nine`). -/

section S2Types

open SphericalRips.Law

example {m : ℕ} (X : Finset (Eu m)) : PairCovering X =
    ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∃ B ⊆ X, IsPosBasis (id : Eu m → Eu m) B ∧ u ∈ B ∧ v ∈ B := rfl

example {m : ℕ} (k : ℕ) (P : Finset (Eu m)) :
    NoPairCov k P = ∀ T ⊆ P, T.card = k → ¬ PairCovering T := rfl

example {m : ℕ} {κ : Type} (z : κ → Eu m) (S : Finset (Eu m)) :
    IsCopyOf z S = ∃ e : κ ≃ S, ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∀ i, L (z i) = e i := rfl

example : condSeven = NoPairCov 8 := rfl

example : condNine = fun P => NoPairCov 7 P ∧ NoPairCov 10 P := rfl

example (t : ℝ) (Y : Type) [TopologicalSpace Y] : S2RightModel t Y =
    ∃ ε > 0, ∀ r (h0 : 0 < r), t < r → r < t + ε →
      Nonempty (ContinuousMap.HomotopyEquiv
        (vietorisRipsComplex (GeoSphere 2) r h0).Realization
        (TopComb.QuotientJoin (TopComb.Examples.Sphere 2) Y)) := rfl

#check @SphericalRips.Law.RightPlateauS2
#check @SphericalRips.Law.S2InclHE
#check @SphericalRips.Law.S2LawModel

example : (∀ p : ℕ, Odd p → 3 ≤ p → PairCovering (univ.image (poly p))) ∧
    (∀ p : ℕ, Odd p → 3 ≤ p → PairCovering (univ.image (pyramid p))) ∧
    PairCovering (univ.image stack) := lem_paircovering

example {X : Finset (Eu 3)} (hcard : X.card = 8) (hunit : ∀ v ∈ X, ‖v‖ = 1)
    (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    rP 7 ≤ t ∧ (t = rP 7 → IsCopyOf (pyramid 7) X) :=
  firstoccur_eight_uncond hcard hunit hpc ht0 htπ hb

example {X : Finset (Eu 3)} (hcard : X.card = 7) (hunit : ∀ v ∈ X, ‖v‖ = 1)
    (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    rP 9 ≤ t ∧ (t = rP 9 → IsCopyOf stack X) :=
  firstoccur_seven_uncond hcard hunit hpc ht0 htπ hb

example {X : Finset (Eu 3)} (hcard : X.card = 10) (hunit : ∀ v ∈ X, ‖v‖ = 1)
    (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    rP 9 ≤ t ∧ (t = rP 9 → IsCopyOf (pyramid 9) X) :=
  firstoccur_ten_uncond hcard hunit hpc ht0 htπ hb

example {p : ℕ} (hp3 : 3 ≤ p) {X : Finset (Eu 2)} (hcard : X.card = p)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    π - π / p ≤ t ∧ (t = π - π / p → Odd p ∧
      ∃ g : OrthEu 2, (X : Set (Eu 2)) = Set.range (fun i => g (poly p i))) :=
  firstoccur_circle hp3 hcard hunit hpc ht0 htπ hb

example : ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
    ∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D := exists_eta_nine_uncond

example : RigidLevel 2 (rP 9) := rigidLevel_rP_nine_uncond

example {P : Finset (Eu 3)} (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 7) ≤ ⟪v, u⟫) :
    ¬ condSeven P ↔ ∃ T ⊆ P, IsCopyOf (pyramid 7) T := not_condSeven_iff_uncond hunit hb

example {P : Finset (Eu 3)} (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 9) ≤ ⟪v, u⟫) :
    ¬ condNine P ↔ (∃ T ⊆ P, IsCopyOf stack T) ∨ (∃ T ⊆ P, IsCopyOf (pyramid 9) T) :=
  not_condNine_iff_uncond hunit hb

#check @SphericalRips.Law.lem_paircovering
/-- info: 'SphericalRips.Law.lem_paircovering' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.lem_paircovering

#check @SphericalRips.Law.pairCovering_poly
/-- info: 'SphericalRips.Law.pairCovering_poly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pairCovering_poly

#check @SphericalRips.Law.pairCovering_pyramid
/-- info: 'SphericalRips.Law.pairCovering_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pairCovering_pyramid

#check @SphericalRips.Law.pairCovering_stack
/-- info: 'SphericalRips.Law.pairCovering_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pairCovering_stack

#check @SphericalRips.Law.cAdm_noPairCov
/-- info: 'SphericalRips.Law.cAdm_noPairCov' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.cAdm_noPairCov

#check @SphericalRips.Law.hereditary_noPairCov
/-- info: 'SphericalRips.Law.hereditary_noPairCov' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.hereditary_noPairCov

#check @SphericalRips.Law.pairCovering_map
/-- info: 'SphericalRips.Law.pairCovering_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pairCovering_map

#check @SphericalRips.Law.pairCovLab_iff_image
/-- info: 'SphericalRips.Law.pairCovLab_iff_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pairCovLab_iff_image

#check @SphericalRips.Law.not_noPairCov_iff
/-- info: 'SphericalRips.Law.not_noPairCov_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_noPairCov_iff

#check @SphericalRips.Law.exists_stress_of_localMax_minIn
/-- info: 'SphericalRips.Law.exists_stress_of_localMax_minIn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_stress_of_localMax_minIn

#check @SphericalRips.Law.exists_stress_of_isMax_nhds
/-- info: 'SphericalRips.Law.exists_stress_of_isMax_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_stress_of_isMax_nhds

#check @SphericalRips.Law.s2_support_cases
/-- info: 'SphericalRips.Law.s2_support_cases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2_support_cases

#check @SphericalRips.Law.key_s2
/-- info: 'SphericalRips.Law.key_s2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.key_s2

#check @SphericalRips.Law.key_s1
/-- info: 'SphericalRips.Law.key_s1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.key_s1

#check @SphericalRips.Law.firstoccur_eight
/-- info: 'SphericalRips.Law.firstoccur_eight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_eight

#check @SphericalRips.Law.firstoccur_seven
/-- info: 'SphericalRips.Law.firstoccur_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_seven

#check @SphericalRips.Law.firstoccur_ten
/-- info: 'SphericalRips.Law.firstoccur_ten' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_ten

#check @SphericalRips.Law.firstoccur_circle
/-- info: 'SphericalRips.Law.firstoccur_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_circle

#check @SphericalRips.Law.firstoccur_eight_uncond
/-- info: 'SphericalRips.Law.firstoccur_eight_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_eight_uncond

#check @SphericalRips.Law.firstoccur_seven_uncond
/-- info: 'SphericalRips.Law.firstoccur_seven_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_seven_uncond

#check @SphericalRips.Law.firstoccur_ten_uncond
/-- info: 'SphericalRips.Law.firstoccur_ten_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.firstoccur_ten_uncond

#check @SphericalRips.Law.isStressedSet_map_linear
/-- info: 'SphericalRips.Law.isStressedSet_map_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isStressedSet_map_linear

#check @SphericalRips.Law.exists_plane_map
/-- info: 'SphericalRips.Law.exists_plane_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_plane_map

#check @SphericalRips.Law.rigidLevel_rP_nine
/-- info: 'SphericalRips.Law.rigidLevel_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rigidLevel_rP_nine

#check @SphericalRips.Law.rigidLevel_rP_nine_uncond
/-- info: 'SphericalRips.Law.rigidLevel_rP_nine_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rigidLevel_rP_nine_uncond

#check @SphericalRips.Law.not_near_nonagon
/-- info: 'SphericalRips.Law.not_near_nonagon' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_near_nonagon

#check @SphericalRips.Law.not_nearSet_rP_nine
/-- info: 'SphericalRips.Law.not_nearSet_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_nearSet_rP_nine

#check @SphericalRips.Law.exists_eta_nine
/-- info: 'SphericalRips.Law.exists_eta_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_eta_nine

#check @SphericalRips.Law.exists_eta_nine_uncond
/-- info: 'SphericalRips.Law.exists_eta_nine_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_eta_nine_uncond

#check @SphericalRips.Law.condSeven_of_lt
/-- info: 'SphericalRips.Law.condSeven_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.condSeven_of_lt

#check @SphericalRips.Law.condNine_of_lt
/-- info: 'SphericalRips.Law.condNine_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.condNine_of_lt

#check @SphericalRips.Law.cAdm_condSeven
/-- info: 'SphericalRips.Law.cAdm_condSeven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.cAdm_condSeven

#check @SphericalRips.Law.cAdm_condNine
/-- info: 'SphericalRips.Law.cAdm_condNine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.cAdm_condNine

#check @SphericalRips.Law.not_stationaryC_condSeven
/-- info: 'SphericalRips.Law.not_stationaryC_condSeven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_stationaryC_condSeven

#check @SphericalRips.Law.not_stationaryC_condNine
/-- info: 'SphericalRips.Law.not_stationaryC_condNine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_stationaryC_condNine

#check @SphericalRips.Law.prop_third_descent
/-- info: 'SphericalRips.Law.prop_third_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.prop_third_descent

#check @SphericalRips.Law.prop_third_inclusion
/-- info: 'SphericalRips.Law.prop_third_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.prop_third_inclusion

#check @SphericalRips.Law.prop_third_inclusion_uncond
/-- info: 'SphericalRips.Law.prop_third_inclusion_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.prop_third_inclusion_uncond

#check @SphericalRips.Law.prop_fourth_descent
/-- info: 'SphericalRips.Law.prop_fourth_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.prop_fourth_descent

#check @SphericalRips.Law.prop_fourth_inclusion
/-- info: 'SphericalRips.Law.prop_fourth_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.prop_fourth_inclusion

#check @SphericalRips.Law.prop_fourth_inclusion_uncond
/-- info: 'SphericalRips.Law.prop_fourth_inclusion_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.prop_fourth_inclusion_uncond

#check @SphericalRips.Law.not_condSeven_iff
/-- info: 'SphericalRips.Law.not_condSeven_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_condSeven_iff

#check @SphericalRips.Law.not_condNine_iff
/-- info: 'SphericalRips.Law.not_condNine_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_condNine_iff

#check @SphericalRips.Law.not_condSeven_iff_uncond
/-- info: 'SphericalRips.Law.not_condSeven_iff_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_condSeven_iff_uncond

#check @SphericalRips.Law.not_condNine_iff_uncond
/-- info: 'SphericalRips.Law.not_condNine_iff_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.not_condNine_iff_uncond

#check @SphericalRips.Law.condSeven_of_ssubset
/-- info: 'SphericalRips.Law.condSeven_of_ssubset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.condSeven_of_ssubset

#check @SphericalRips.Law.condNine_of_ssubset_stack
/-- info: 'SphericalRips.Law.condNine_of_ssubset_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.condNine_of_ssubset_stack

#check @SphericalRips.Law.condNine_of_ssubset_nonagon
/-- info: 'SphericalRips.Law.condNine_of_ssubset_nonagon' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.condNine_of_ssubset_nonagon

#check @SphericalRips.Law.noPairCov_seven_nonagon
/-- info: 'SphericalRips.Law.noPairCov_seven_nonagon' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.noPairCov_seven_nonagon

#check @SphericalRips.Law.noPairCov_seven_nonagon_uncond
/-- info: 'SphericalRips.Law.noPairCov_seven_nonagon_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.noPairCov_seven_nonagon_uncond

#check @SphericalRips.Law.condNine_of_ssubset_nonagon_uncond
/-- info: 'SphericalRips.Law.condNine_of_ssubset_nonagon_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.condNine_of_ssubset_nonagon_uncond

#check @SphericalRips.Law.extend_rightModel
/-- info: 'SphericalRips.Law.extend_rightModel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.extend_rightModel

#check @SphericalRips.Law.s2_inclusions
/-- info: 'SphericalRips.Law.s2_inclusions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2_inclusions

#check @SphericalRips.Law.s2_inclusions_uncond
/-- info: 'SphericalRips.Law.s2_inclusions_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2_inclusions_uncond

#check @SphericalRips.Law.thm_s2types
/-- info: 'SphericalRips.Law.thm_s2types' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_s2types

#check @SphericalRips.Law.thm_s2types_uncond
/-- info: 'SphericalRips.Law.thm_s2types_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_s2types_uncond

#check @SphericalRips.Law.thm_s2types_of_laws
/-- info: 'SphericalRips.Law.thm_s2types_of_laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_s2types_of_laws

#check @SphericalRips.Law.thm_s2types_of_laws_uncond
/-- info: 'SphericalRips.Law.thm_s2types_of_laws_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_s2types_of_laws_uncond

-- Corollary `cor:rightplateau` on `S²` at one level (module `RipsS2TypesLevels`)
example (t : ℝ) (Y : Type) [TopologicalSpace Y] : S2LevelData t Y =
    ∃ ε > 0, ∃ m, RightPlateauHyp 2 t ε m ∧
      Nonempty (ContinuousMap.HomotopyEquiv (BLaw 3 m (-cos t) fun _ => True) Y) := rfl

example {t ε : ℝ} {m : ℕ} (H : RightPlateauHyp 2 t ε m) (hε : 0 < ε) {Y : Type}
    [TopologicalSpace Y] [TauCeti.CWType Y]
    (e : ContinuousMap.HomotopyEquiv (BLaw 3 m (-cos t) fun _ => True) Y) :
    S2RightModel t Y :=
  s2RightModel_of_rightPlateauHyp H hε e

example {t : ℝ} {Y : Type} [TopologicalSpace Y] [TauCeti.CWType Y] (h : S2LevelData t Y) :
    S2RightModel t Y :=
  s2RightModel_of_levelData h

-- the level `r₅ = r*_2`
example : S2LevelData (rP 5) (Attach.Yd (k := 1) le_rfl) := s2LevelData_rP_five

example : S2LawModel (rP 5) (bandParam_rP (by norm_num)) (Attach.Yd (k := 1) le_rfl) :=
  s2LawModel_rP_five

example [TauCeti.CWType (Attach.Yd (k := 1) le_rfl)] :
    S2RightModel (rP 5) (Attach.Yd (k := 1) le_rfl) :=
  s2RightModel_rP_five inferInstance

#check @SphericalRips.Law.s2RightModel_of_rightPlateauHyp
/-- info: 'SphericalRips.Law.s2RightModel_of_rightPlateauHyp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2RightModel_of_rightPlateauHyp

#check @SphericalRips.Law.s2RightModel_of_levelData
/-- info: 'SphericalRips.Law.s2RightModel_of_levelData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2RightModel_of_levelData

#check @SphericalRips.Law.thm_s2types_of_levels
/-- info: 'SphericalRips.Law.thm_s2types_of_levels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_s2types_of_levels

#check @SphericalRips.Law.s2LevelData_rP_five
/-- info: 'SphericalRips.Law.s2LevelData_rP_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2LevelData_rP_five

#check @SphericalRips.Law.s2LawModel_rStar_two
/-- info: 'SphericalRips.Law.s2LawModel_rStar_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2LawModel_rStar_two

#check @SphericalRips.Law.s2LawModel_rP_five
/-- info: 'SphericalRips.Law.s2LawModel_rP_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2LawModel_rP_five

#check @SphericalRips.Law.s2RightModel_rP_five
/-- info: 'SphericalRips.Law.s2RightModel_rP_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2RightModel_rP_five

end S2Types

/-! ## Passage right of a rigid critical bound; Corollary `cor:rightplateau`; Theorem `thm:second`
(modules `RipsRight*`) -/

section RightCritical

open SphericalRips.Law SphericalRips.JoinDec SphericalRips.Attach
open scoped ContinuousMap

-- definitions
example (m q N : ℕ) (X : Fin q → Eu m) (y : Fin N → Eu m) : IsModel X y =
    ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∃ c : Fin N → Fin q, Function.Surjective c ∧
      ∀ i, y i = L (X (c i)) := rfl
example (m q N : ℕ) (X : Fin q → Eu m) (δ : ℝ) (x : Fin N → Eu m) : NearModel X δ x =
    ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∃ c : Fin N → Fin q,
      (Function.Surjective c ∧ ∀ i, ‖x i - L (X (c i))‖ < δ) := rfl

-- rigid model data, field by field
example (m q : ℕ) (αt : ℝ) (C₀ : Finset (Eu m) → Prop) (X : Fin q → Eu m) :
    RigidModel m q αt C₀ X ↔ Spans X ∧ (∀ a, ‖X a‖ = 1) ∧ (∀ a b, -αt ≤ ⟪X a, X b⟫) ∧
      (∀ {N : ℕ} (y : Fin N → Eu m), IsModel X y → ¬ C₀ (univ.image y)) ∧
      ∀ {N : ℕ} (y : Fin N → Eu m), y ∈ bandTup m (Fin N) αt → FullPosSpan y →
        ¬ C₀ (univ.image y) → IsModel X y :=
  ⟨fun h => ⟨h.spans, h.unit, h.bound, h.model, h.classify⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

-- the hypotheses of Corollary `cor:rightplateau`, field by field
example (n : ℕ) (t ε : ℝ) (m : ℕ) :
    RightPlateauHyp n t ε m ↔ zeta n < t ∧ t + ε ≤ π ∧
      (∀ b, t ≤ b → b < t + ε → BandParam (n + 1) (-cos b)) ∧
      (∀ N, m ≤ N → ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ
        (BLaw (n + 1) N (-cos t) fun _ => True), ∀ k, (e.toFun k).key = k.key) ∧
      ∀ N b, t < b → b < t + ε → ∃ e : (BLaw (n + 1) N (-cos t) fun _ => True) ≃ₕ
        (BLaw (n + 1) N (-cos b) fun _ => True), ∀ q, (e.toFun q).key = q.key :=
  ⟨fun h => ⟨h.t_pos, h.le_pi, h.band, h.pad, h.right⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

-- Proposition `prop:right` at a rigid critical bound (non-merging law spaces)
example {q n : ℕ} (hn : 1 ≤ n) {t ε : ℝ} (ht : zeta n < t) (htε : t + ε < zeta (n - 1))
    {C₀ : Finset (Eu (n + 1)) → Prop} {X : Fin q → Eu (n + 1)}
    (hM : RigidModel (n + 1) q (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b < t + ε → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D < t + ε → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D < t + ε → ¬ StationaryDiam n D) (N : ℕ) {b : ℝ} (htb : t < b)
    (hb : b < t + ε) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos t) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True),
      e.toFun = BLaw.mono (neg_cos_le' (pos_of_zeta_lt ht) htb.le
        (lt_pi_of_lt_zeta (hb.trans htε))) :=
  bLaw_right_rigid hn ht htε hM hadm hstC hst N htb hb

-- Theorem `thm:second`
example {k : ℕ} (hk : 1 ≤ k) [TauCeti.CWType (Yd hk)] :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          TopComb.QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) :=
  thm_second hk

#check @SphericalRips.Law.fitTup_model
/-- info: 'SphericalRips.Law.fitTup_model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.fitTup_model

#check @SphericalRips.Law.exists_snapRad
/-- info: 'SphericalRips.Law.exists_snapRad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_snapRad

#check @SphericalRips.Law.continuousOn_snap
/-- info: 'SphericalRips.Law.continuousOn_snap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.continuousOn_snap

#check @SphericalRips.Law.exists_bLaw_homotopyEquiv_of_pairData
/-- info: 'SphericalRips.Law.exists_bLaw_homotopyEquiv_of_pairData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_bLaw_homotopyEquiv_of_pairData

#check @SphericalRips.Law.PairData.union
/-- info: 'SphericalRips.Law.PairData.union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.PairData.union

#check @SphericalRips.Law.PairData.sandwich
/-- info: 'SphericalRips.Law.PairData.sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.PairData.sandwich

#check @SphericalRips.Law.snapRet_mono
/-- info: 'SphericalRips.Law.snapRet_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.snapRet_mono

#check @SphericalRips.Law.pairDataSnap
/-- info: 'SphericalRips.Law.pairDataSnap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pairDataSnap

#check @SphericalRips.Law.exists_level_near
/-- info: 'SphericalRips.Law.exists_level_near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_level_near

#check @SphericalRips.Law.exists_pairData_right
/-- info: 'SphericalRips.Law.exists_pairData_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_pairData_right

#check @SphericalRips.Law.bLaw_right_rigid
/-- info: 'SphericalRips.Law.bLaw_right_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_right_rigid

#check @SphericalRips.Law.mergeB_mem_lawSpace
/-- info: 'SphericalRips.Law.mergeB_mem_lawSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.mergeB_mem_lawSpace

#check @SphericalRips.Law.mergeB_liftA
/-- info: 'SphericalRips.Law.mergeB_liftA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.mergeB_liftA

#check @SphericalRips.Law.continuous_liftAFun
/-- info: 'SphericalRips.Law.continuous_liftAFun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.continuous_liftAFun

#check @SphericalRips.Law.mixB
/-- info: 'SphericalRips.Law.mixB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.mixB

#check @SphericalRips.Law.key_mixB_zero
/-- info: 'SphericalRips.Law.key_mixB_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.key_mixB_zero

#check @SphericalRips.Law.key_mixB_one
/-- info: 'SphericalRips.Law.key_mixB_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.key_mixB_one

#check @SphericalRips.Law.exists_mk_supp
/-- info: 'SphericalRips.Law.exists_mk_supp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_mk_supp

#check @SphericalRips.Law.lift_comp_homotopic
/-- info: 'SphericalRips.Law.lift_comp_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.lift_comp_homotopic

#check @SphericalRips.Law.approx_lift_homotopic
/-- info: 'SphericalRips.Law.approx_lift_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.approx_lift_homotopic

#check @SphericalRips.Law.bLaw_compare_weq
/-- info: 'SphericalRips.Law.bLaw_compare_weq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_compare_weq

#check @SphericalRips.Law.bLaw_compare
/-- info: 'SphericalRips.Law.bLaw_compare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_compare

#check @SphericalRips.Law.bLaw_compare_natural
/-- info: 'SphericalRips.Law.bLaw_compare_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_compare_natural

#check @SphericalRips.Law.joinHomotopyEquivRight
/-- info: 'SphericalRips.Law.joinHomotopyEquivRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.joinHomotopyEquivRight

#check @SphericalRips.Law.right_plateau_zSlice
/-- info: 'SphericalRips.Law.right_plateau_zSlice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.right_plateau_zSlice

#check @SphericalRips.Law.right_plateau
/-- info: 'SphericalRips.Law.right_plateau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.right_plateau

#check @SphericalRips.Law.right_plateau_incl
/-- info: 'SphericalRips.Law.right_plateau_incl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.right_plateau_incl

#check @SphericalRips.Law.rigidModel_rStar
/-- info: 'SphericalRips.Law.rigidModel_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rigidModel_rStar

#check @SphericalRips.Law.bLaw_right_rStar
/-- info: 'SphericalRips.Law.bLaw_right_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_right_rStar

#check @SphericalRips.Law.rightPlateauHyp_rStar
/-- info: 'SphericalRips.Law.rightPlateauHyp_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rightPlateauHyp_rStar

#check @SphericalRips.Law.right_rStar_weq
/-- info: 'SphericalRips.Law.right_rStar_weq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.right_rStar_weq

#check @SphericalRips.Law.thm_second
/-- info: 'SphericalRips.Law.thm_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_second

end RightCritical

section ConnABV

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopComb
open TopComb.CriticalSphere.RegularFrame SphericalRips SphericalRips.Attach SphericalRips.Conn

-- Joins with spheres: `conn(Sⁿ ∗ Z) = n + j + 1` when `H_{j+1}(Z)` is the first nonzero
-- homology group of a compact Hausdorff path-connected `Z` (`n ≥ 1`).
example {n : ℕ} (hn : 1 ≤ n) (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [Nonempty Z] [PathConnectedSpace Z] {j : ℕ}
    (hlow : ∀ i, 1 ≤ i → i ≤ j → IsZero (Hz Z i)) (hne : ¬ IsZero (Hz Z (j + 1))) :
    conn (QuotientJoin (Examples.Sphere n) Z) = (((n + j + 1 : ℕ) : ℤ) : WithTop ℤ) :=
  conn_sphereJoin hn Z hlow hne

-- `conn` (`TopComb.conn`) is the homotopy connectivity.
example {X : Type} [TopologicalSpace X] (k : ℕ) :
    conn X = ((k : ℤ) : WithTop ℤ) ↔ IsConnBelow (k + 1) X ∧ ¬ IsConnBelow (k + 2) X :=
  conn_eq_natCast_iff k

-- The conjecture of Adams, Bush and Virk (ABV, Conjecture 7.1).
example : ABVConjecture ↔ ∀ (n : ℕ) (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), r ≤ r' →
    conn (AbstractSimplicialComplex.vietorisRipsComplex (Rips.GeoSphere n) r h0).Realization ≤
      conn (AbstractSimplicialComplex.vietorisRipsComplex (Rips.GeoSphere n) r' h0').Realization :=
  Iff.rfl

-- `thm:main-conn` for `Y_d` (`n = k + 1`).
example {k : ℕ} (hk : 1 ≤ k) (hR : RightOfRStar (k + 1) (Yd hk)) (D : PentagonFrameData k hk) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  main_conn_Yd hk hR D

-- `cor:ABV` for `Y_d` (`n = 3` or `n ≥ 6`): the only input is `RightOfRStar`.
example {k : ℕ} (hk : 1 ≤ k) (hn : k + 1 = 3 ∨ 6 ≤ k + 1) (hR : RightOfRStar (k + 1) (Yd hk)) :
    ¬ ABVConjecture :=
  not_abvConjecture_Yd hk hn hR

-- The round three-sphere.
example (hR : RightOfRStar 3 (Yd (k := 2) (by norm_num))) : ¬ ABVConjecture :=
  not_abvConjecture_three hR

-- With `thm:second` (`SphericalRips.Law.thm_second`): the only remaining input for the
-- round three-sphere is that `Y₄` has the homotopy type of a CW complex. It is discharged by the
-- instance `Attach.cwType_Yd`, so the refutation holds with no hypothesis
-- (`not_abvConjecture_uncond`, section `MainTheorems`).
example (hCW : TauCeti.CWType (Yd (k := 2) (by norm_num))) : ¬ ABVConjecture :=
  not_abvConjecture_of_cwType_three hCW


/-- info: 'SphericalRips.Conn.hzIsoOfHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.hzIsoOfHomotopyEquiv

/-- info: 'SphericalRips.Conn.conn_eq_natCast_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.conn_eq_natCast_iff

/-- info: 'SphericalRips.Conn.isConnBelow_sphereJoin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isConnBelow_sphereJoin

/-- info: 'SphericalRips.Conn.simplyConnectedSpace_sphereJoin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.simplyConnectedSpace_sphereJoin

/-- info: 'SphericalRips.Conn.sphereJoinHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.sphereJoinHomologyIso

/-- info: 'SphericalRips.Conn.conn_sphereJoin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.conn_sphereJoin

/-- info: 'SphericalRips.Conn.conn_of_homotopyEquiv_sphereJoin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.conn_of_homotopyEquiv_sphereJoin

/-- info: 'SphericalRips.Conn.homologyIsoOfHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.homologyIsoOfHomotopyEquiv

/-- info: 'SphericalRips.Conn.not_isZero_qd_one_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_isZero_qd_one_two

/-- info: 'SphericalRips.Conn.isZero_qd_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isZero_qd_one

/-- info: 'SphericalRips.Conn.isZero_qd_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isZero_qd_two

/-- info: 'SphericalRips.Conn.nonempty_qd_two_addEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.nonempty_qd_two_addEquiv

/-- info: 'SphericalRips.Conn.not_isZero_qd_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_isZero_qd_three

/-- info: 'SphericalRips.Conn.conn_of_homotopyEquiv_plateau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.conn_of_homotopyEquiv_plateau

/-- info: 'SphericalRips.Conn.homology_of_homotopyEquiv_plateau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.homology_of_homotopyEquiv_plateau

/-- info: 'SphericalRips.Conn.conn_of_homotopyEquiv_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.conn_of_homotopyEquiv_second

/-- info: 'SphericalRips.Conn.isZero_of_homotopyEquiv_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isZero_of_homotopyEquiv_second

/-- info: 'SphericalRips.Conn.homology_of_homotopyEquiv_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.homology_of_homotopyEquiv_second

/-- info: 'SphericalRips.Conn.isEmpty_homotopyEquiv_plateau_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isEmpty_homotopyEquiv_plateau_second

/-- info: 'SphericalRips.Conn.conn_vrSphere_plateau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.conn_vrSphere_plateau

/-- info: 'SphericalRips.Conn.main_conn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.main_conn

/-- info: 'SphericalRips.Conn.ABVConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.ABVConjecture

/-- info: 'SphericalRips.Conn.cor_ABV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.cor_ABV

/-- info: 'SphericalRips.Conn.exists_conn_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.exists_conn_lt

/-- info: 'SphericalRips.Conn.not_abvConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_abvConjecture

/-- info: 'SphericalRips.Conn.isCompact_diskSet_pGauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isCompact_diskSet_pGauge

/-- info: 'SphericalRips.Conn.compactSpace_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.compactSpace_Yd

/-- info: 'SphericalRips.Conn.t2Space_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.t2Space_Yd

/-- info: 'SphericalRips.Conn.pathConnectedSpace_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.pathConnectedSpace_Yd

/-- info: 'SphericalRips.Conn.isZero_Yd_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isZero_Yd_one

/-- info: 'SphericalRips.Conn.nonempty_Yd_two_int' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.nonempty_Yd_two_int

/-- info: 'SphericalRips.Conn.nonempty_Yd_two_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.nonempty_Yd_two_zmod

/-- info: 'SphericalRips.Conn.secondModelHomology_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.secondModelHomology_Yd

/-- info: 'SphericalRips.Conn.main_conn_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.main_conn_Yd

/-- info: 'SphericalRips.Conn.cor_ABV_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.cor_ABV_Yd

/-- info: 'SphericalRips.Conn.not_abvConjecture_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_abvConjecture_Yd

/-- info: 'SphericalRips.Conn.isZero_Yd_one_of_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.isZero_Yd_one_of_two_le

/-- info: 'SphericalRips.Conn.nonempty_Yd_two_zmod_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.nonempty_Yd_two_zmod_of

/-- info: 'SphericalRips.Conn.secondModelHomology_Yd_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.secondModelHomology_Yd_of

/-- info: 'SphericalRips.Conn.main_conn_Yd_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.main_conn_Yd_of

/-- info: 'SphericalRips.Conn.not_abvConjecture_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_abvConjecture_three

/-- info: 'SphericalRips.Conn.rightOfRStar_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.rightOfRStar_Yd

/-- info: 'SphericalRips.Conn.main_conn_of_cwType' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.main_conn_of_cwType

/-- info: 'SphericalRips.Conn.main_conn_of_cwType'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.main_conn_of_cwType'

/-- info: 'SphericalRips.Conn.cor_ABV_of_cwType' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.cor_ABV_of_cwType

/-- info: 'SphericalRips.Conn.not_abvConjecture_of_cwType' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_abvConjecture_of_cwType

/-- info: 'SphericalRips.Conn.not_abvConjecture_of_cwType_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_abvConjecture_of_cwType_three

end ConnABV

-- CWY (RipsYdCW*): the space Y_d has the homotopy type of a CW complex
section YdCWType

open SphericalRips.Attach SphericalRips.YdCW CategoryTheory

/-- `Y_d = Q_d ∪_f D_*` has the homotopy type of a CW complex, for `d = k + 2`, `k ≥ 1`
(found by instance search). -/
example (k : ℕ) (hk : 1 ≤ k) : TauCeti.CWType (Yd hk) := inferInstance

/-- Pushouts along cofibrations of spaces of CW type, the cofibration having a finite CW model. -/
example {A B Z P : TopCat.{0}} {i : A ⟶ B} {g : A ⟶ Z} {j : B ⟶ P} {k : Z ⟶ P}
    (h : IsPushout i g j k) (hi : Topology.IsEmbedding i)
    (hiA : TauCeti.HasHomotopyExtensionProperty (Set.range i)) [TauCeti.FiniteCWType A]
    [TauCeti.CWType B] [TauCeti.CWType Z] : TauCeti.CWType P :=
  cwType_of_isPushout h hi hiA

example (k : ℕ) : TauCeti.FiniteCWType (SStarCrit k) := finiteCWType_sStarCrit
example (k : ℕ) : TauCeti.FiniteCWType (DStarCrit k) := finiteCWType_dStarCrit

/-- info: 'SphericalRips.Attach.cwType_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.cwType_Yd

/-- info: 'SphericalRips.Attach.finiteCWType_sStarCrit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.finiteCWType_sStarCrit

/-- info: 'SphericalRips.Attach.finiteCWType_dStarCrit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.finiteCWType_dStarCrit

/-- info: 'SphericalRips.Attach.finiteCWType_simplexSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.finiteCWType_simplexSpace

/-- info: 'SphericalRips.YdCW.cwType_of_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.cwType_of_isPushout

/-- info: 'SphericalRips.YdCW.cwType_homotopyPushout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.cwType_homotopyPushout

/-- info: 'SphericalRips.YdCW.isPushout_homotopyPushout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.isPushout_homotopyPushout

/-- info: 'SphericalRips.YdCW.cwType_of_finite_relCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.cwType_of_finite_relCWComplex

/-- info: 'SphericalRips.YdCW.finiteCWType_attDisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.finiteCWType_attDisk

/-- info: 'SphericalRips.YdCW.finiteCWType_attSphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.finiteCWType_attSphere

/-- info: 'SphericalRips.YdCW.attSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.attSphereHomeomorph

/-- info: 'SphericalRips.YdCW.attDiskHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.attDiskHomotopyEquiv

/-- info: 'SphericalRips.YdCW.finiteCWType_orbitRel_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.finiteCWType_orbitRel_quotient

/-- info: 'SphericalRips.YdCW.isManifold_orbitRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.isManifold_orbitRel

/-- info: 'SphericalRips.YdCW.exists_lieGroup_SOg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.exists_lieGroup_SOg

/-- info: 'SphericalRips.YdCW.finiteCWType_rotTot_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.finiteCWType_rotTot_quotient

/-- info: 'SphericalRips.YdCW.finiteCWType_sphTot_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.YdCW.finiteCWType_sphTot_quotient

end YdCWType

/-! ## Passage right of a critical bound with finitely many rigid configurations; `r₉` on `S²`
(modules `RipsRightMulti*`) -/

section RightMulti

open SphericalRips.Law
open scoped ContinuousMap

-- definitions
example (m q : ℕ) (Y : Fin q → Eu m) (δ : ℝ) (S : Finset (Eu m)) : NearCopy Y δ S =
    ∃ (N : ℕ) (y : Fin N → Eu m), univ.image y = S ∧ NearModel Y δ y := rfl
example (m q : ℕ) (C₀ : Finset (Eu m) → Prop) (Y : Fin q → Eu m) (δ : ℝ) (S : Finset (Eu m)) :
    pieceCond C₀ Y δ S = (C₀ S ∨ ¬ NearCopy Y δ S) := rfl
example : nineModels =
    ![⟨10, pyramid 9 ∘ pyrIdx.symm⟩, ⟨7, stack ∘ stackIdx.symm⟩] := rfl
example (m : ℕ) {ι : Type*} (αt : ℝ) (C₀ : Finset (Eu m) → Prop)
    (X : ι → Σ q : ℕ, Fin q → Eu m) : RigidModelFamily m αt C₀ X ↔
    (∀ j, Spans (X j).2) ∧ (∀ j a, ‖(X j).2 a‖ = 1) ∧
    (∀ j a b, -αt ≤ ⟪(X j).2 a, (X j).2 b⟫) ∧ (∀ j, Function.Injective (X j).2) ∧
    (∀ j {N : ℕ} (y : Fin N → Eu m), IsModel (X j).2 y → ¬ C₀ (univ.image y)) ∧
    (∀ {N : ℕ} (y : Fin N → Eu m), y ∈ bandTup m (Fin N) αt → FullPosSpan y →
      ¬ C₀ (univ.image y) → ∃ j, IsModel (X j).2 y) ∧
    (∀ j j', j ≠ j' → ∀ {N : ℕ} (y : Fin N → Eu m), IsModel (X j).2 y →
      ¬ IsModel (X j').2 y) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

-- Proposition `prop:right` with finitely many rigid configurations (non-merging law spaces)
example {ι : Type*} [Finite ι] {n : ℕ} (hn : 1 ≤ n) {t ε : ℝ} (ht : zeta n < t)
    (htε : t + ε < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop}
    {X : ι → Σ q : ℕ, Fin q → Eu (n + 1)} (hM : RigidModelFamily (n + 1) (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b < t + ε → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D < t + ε → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D < t + ε → ¬ StationaryDiam n D) (N : ℕ) {b : ℝ} (htb : t < b)
    (hb : b < t + ε) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos t) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True),
      e.toFun = BLaw.mono (neg_cos_le' (pos_of_zeta_lt ht) htb.le
        (lt_pi_of_lt_zeta (hb.trans htε))) :=
  bLaw_right_rigidFamily hn ht htε hM hadm hstC hst N htb hb

-- the nonagon pyramid and `Σ` at `r₉`
example : RigidModelFamily 3 (-cos (rP 9)) condNine nineModels := rigidModelFamily_rP_nine

-- Proposition `prop:right` at `r₉`
example {δ : ℝ} (hδb : rP 9 + δ < 2 * π / 3)
    (hno : ∀ D, rP 9 < D → D < rP 9 + δ → ¬ StationaryDiam 2 D) (N : ℕ) {b : ℝ}
    (htb : rP 9 < b) (hb : b < rP 9 + δ) (h : -cos (rP 9) ≤ -cos b) :
    ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ (BLaw 3 N (-cos b) fun _ => True),
      e.toFun = BLaw.mono h :=
  bLaw_right_rP_nine hδb hno N htb hb h

-- the hypotheses of Corollary `cor:rightplateau` at `r₉`
example (hα : BandParam 3 (-cos (rP 9))) {m : ℕ}
    (hpad : ∀ N, m ≤ N → ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ
      (BLaw 3 (N + 1) (-cos (rP 9)) fun _ => True), e.toFun = BLaw.pad hα) :
    ∃ ε > 0, rP 9 + ε < 2 * π / 3 ∧ RightPlateauHyp 2 (rP 9) ε m :=
  rightPlateauHyp_rP_nine hα hpad

-- Corollary `cor:rightplateau` on `S²` at `r₉`
example (δ : ℝ) (Y : Type) [TopologicalSpace Y] (hδ : 0 < δ)
    (hδb : rP 9 + δ < 2 * π / 3) (hno : ∀ D, rP 9 < D → D < rP 9 + δ → ¬ StationaryDiam 2 D)
    (hY : TauCeti.CWType Y) (hα : BandParam 3 (-cos (rP 9))) (m : ℕ)
    (hpad : ∀ N, m ≤ N → ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ
      (BLaw 3 (N + 1) (-cos (rP 9)) fun _ => True), e.toFun = BLaw.pad hα)
    (he : Nonempty ((BLaw 3 m (-cos (rP 9)) fun _ => True) ≃ₕ Y)) :
    S2RightModel (rP 9) Y :=
  rightPlateauS2_rP_nine δ Y hδ hδb hno hY hα m hpad he

-- the level data and the right model at `r₉` from the law-space model
example {Y : Type} [TopologicalSpace Y] (h : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y) :
    S2LevelData (rP 9) Y := s2LevelData_rP_nine h
example {Y : Type} [TopologicalSpace Y] [TauCeti.CWType Y]
    (h : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y) : S2RightModel (rP 9) Y :=
  s2RightModel_rP_nine h

/-- info: 'SphericalRips.Law.PieceCover.cover'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.PieceCover.cover'

/-- info: 'SphericalRips.Law.PieceCover.idx_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.PieceCover.idx_eq

/-- info: 'SphericalRips.Law.pieceCase_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pieceCase_eq

/-- info: 'SphericalRips.Law.pieceCase_good' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pieceCase_good

/-- info: 'SphericalRips.Law.PairData.pieceUnion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.PairData.pieceUnion

/-- info: 'SphericalRips.Law.NearModel.mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.NearModel.mono

/-- info: 'SphericalRips.Law.eventually_not_near_both' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.eventually_not_near_both

/-- info: 'SphericalRips.Law.eventually_point_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.eventually_point_gap

/-- info: 'SphericalRips.Law.RigidModelFamily.exists_sepRad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.RigidModelFamily.exists_sepRad

/-- info: 'SphericalRips.Law.nearCopy_image_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.nearCopy_image_iff

/-- info: 'SphericalRips.Law.RigidModelFamily.rigidModel_piece' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.RigidModelFamily.rigidModel_piece

/-- info: 'SphericalRips.Law.cAdm_piece' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.cAdm_piece

/-- info: 'SphericalRips.Law.pieceCover_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.pieceCover_of

/-- info: 'SphericalRips.Law.exists_level_near_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_level_near_family

/-- info: 'SphericalRips.Law.exists_pairData_right_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_pairData_right_family

/-- info: 'SphericalRips.Law.exists_pairData_right_family_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_pairData_right_family_le

/-- info: 'SphericalRips.Law.bLaw_right_rigidFamily' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_right_rigidFamily

/-- info: 'SphericalRips.Law.spans_comp_of_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.spans_comp_of_rigid

/-- info: 'SphericalRips.Law.bound_comp_of_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bound_comp_of_pairBound

/-- info: 'SphericalRips.Law.isCopyOf_image_of_isModel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isCopyOf_image_of_isModel

/-- info: 'SphericalRips.Law.isModel_of_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isModel_of_copy

/-- info: 'SphericalRips.Law.isModel_of_copy_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.isModel_of_copy_rigid

/-- info: 'SphericalRips.Law.neg_cos_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.neg_cos_rP_nine

/-- info: 'SphericalRips.Law.rigidModelFamily_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rigidModelFamily_rP_nine

/-- info: 'SphericalRips.Law.zeta_two_lt_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.zeta_two_lt_rP_nine

/-- info: 'SphericalRips.Law.bLaw_right_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.bLaw_right_rP_nine

/-- info: 'SphericalRips.Law.exists_pad_key' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.exists_pad_key

/-- info: 'SphericalRips.Law.rightPlateauHyp_rP_nine_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rightPlateauHyp_rP_nine_of

/-- info: 'SphericalRips.Law.rightPlateauHyp_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rightPlateauHyp_rP_nine

/-- info: 'SphericalRips.Law.rightPlateauS2_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.rightPlateauS2_rP_nine

/-- info: 'SphericalRips.Law.s2LevelData_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2LevelData_rP_nine

/-- info: 'SphericalRips.Law.s2RightModel_rP_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2RightModel_rP_nine

end RightMulti

/-! ## Attachments at r₇ and r₉ (modules `RipsMarked{Attach,Copy,Seven,Nine,Levels}`): `lem:attach`
relative to an ambient condition, rigid models from the attachment data, the heptagonal and
nonagon attachments (Propositions `prop:third`, `prop:fourth`), the models `Y^{(7)}`,
`Y^{(9)}_0`, `Y^{(9)}`, and Theorem `thm:s2types` for them -/

section MarkedAttach

example : SphericalRips.Marked.Y7 =
    SphericalRips.Attach.AttSp (SphericalRips.Attach.SStar SphericalRips.Marked.attData_seven.inj)
      SphericalRips.Marked.fSeven := rfl

example : SphericalRips.Marked.Y9zero =
    SphericalRips.Attach.AttSp (SphericalRips.Attach.SStar SphericalRips.Marked.attData_nonagon.inj)
      SphericalRips.Marked.fNine := rfl

example : SphericalRips.Marked.Y9 =
    SphericalRips.Attach.AttSp (SphericalRips.Attach.SStar SphericalRips.Marked.attData_stack.inj)
      SphericalRips.Marked.fStackZero := rfl

-- The attaching maps `f₇`, `f₉` and `f_s`: the boundary law maps followed by the chosen
-- (`Classical.choice`) equivalences `eqvSeven` and `eqvNine`.
section AttachingMaps

open SphericalRips.Marked SphericalRips.Attach

example : fSeven = (eqvSeven 8 (by norm_num)).toFun.comp lawSSeven := rfl
example :
    eqvSeven 8 (by norm_num) = Classical.choice (exists_hequiv_condSeven_Y3 8 (by norm_num)) :=
  rfl
example : fNine = eqvNine.toFun.comp ((lawCRel relCond_nonagon bandParam_nine attData_nonagon
    attCond_nonagon cAdm_nine).comp (unsplitS attData_nonagon (hN_nonagon le_rfl))) := rfl
example : fStack = eqvNine.toFun.comp
    ((lawCStackIn 10).comp (unsplitS attData_stack (hN_stack (by norm_num)))) := rfl
example : eqvNine = Classical.choice (exists_hequiv_condNine_Y7 10 (by norm_num)) := rfl
example : fStackZero = (attIn (SStar attData_nonagon.inj) fNine).comp fStack := rfl

end AttachingMaps

example : SphericalRips.Law.S2LawModel (rP 7) (SphericalRips.Law.bandParam_rP (by norm_num))
    SphericalRips.Marked.Y7 := SphericalRips.Marked.s2LawModel_seven

example : SphericalRips.Law.S2LevelData (rP 7) SphericalRips.Marked.Y7 :=
  SphericalRips.Marked.s2LevelData_seven

example : SphericalRips.Law.S2LevelData (rP 9) SphericalRips.Marked.Y9 :=
  SphericalRips.Marked.s2LevelData_nine

#check @SphericalRips.Attach.RelCond
#check @SphericalRips.Marked.thm_s2types_marked

/-- info: 'SphericalRips.Attach.rigidModel_of_attCond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.rigidModel_of_attCond

/-- info: 'SphericalRips.Attach.isPushout_attachRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.isPushout_attachRel

/-- info: 'SphericalRips.Attach.exists_hequiv_attSp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_hequiv_attSp

/-- info: 'SphericalRips.Attach.exists_pad_hequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.exists_pad_hequiv

/-- info: 'SphericalRips.Attach.attCond_of_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.attCond_of_copy

/-- info: 'SphericalRips.Attach.fullPosSpan_of_pairCovering' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.fullPosSpan_of_pairCovering

/-- info: 'SphericalRips.Marked.attCond_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.attCond_seven

/-- info: 'SphericalRips.Marked.rigidModel_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.rigidModel_seven

/-- info: 'SphericalRips.Marked.exists_hequiv_condSeven_Y3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_hequiv_condSeven_Y3

/-- info: 'SphericalRips.Marked.exists_hequiv_Y7' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_hequiv_Y7

/-- info: 'SphericalRips.Marked.exists_pad_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_pad_seven

/-- info: 'SphericalRips.Marked.s2LawModel_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.s2LawModel_seven

/-- info: 'SphericalRips.Marked.exists_right_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_right_seven

/-- info: 'SphericalRips.Marked.rightPlateauHyp_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.rightPlateauHyp_seven

/-- info: 'SphericalRips.Marked.s2LevelData_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.s2LevelData_seven

/-- info: 'SphericalRips.Marked.s2RightModel_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.s2RightModel_seven

/-- info: 'SphericalRips.Marked.attCond_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.attCond_stack

/-- info: 'SphericalRips.Marked.attCond_nonagon' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.attCond_nonagon

/-- info: 'SphericalRips.Marked.isPushout_nonagon' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.isPushout_nonagon

/-- info: 'SphericalRips.Marked.isPushout_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.isPushout_stack

/-- info: 'SphericalRips.Marked.exists_hequiv_condNine_Y7' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_hequiv_condNine_Y7

/-- info: 'SphericalRips.Marked.exists_hequiv_Y9zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_hequiv_Y9zero

/-- info: 'SphericalRips.Marked.exists_hequiv_Y9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_hequiv_Y9

/-- info: 'SphericalRips.Marked.exists_pad_noPairCov7' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_pad_noPairCov7

/-- info: 'SphericalRips.Marked.exists_pad_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.exists_pad_nine

/-- info: 'SphericalRips.Marked.s2LawModel_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.s2LawModel_nine

/-- info: 'SphericalRips.Marked.s2LevelData_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.s2LevelData_nine

/-- info: 'SphericalRips.Marked.s2RightModel_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.s2RightModel_nine

/-- info: 'SphericalRips.Marked.thm_s2types_marked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.thm_s2types_marked

end MarkedAttach

section YdHom

open CategoryTheory CategoryTheory.Limits TopComb TopComb.CriticalSphere.RegularFrame
open SphericalRips SphericalRips.Attach SphericalRips.AttHom SphericalRips.Mono SphericalRips.Conn

-- `lem:monodromy` and the apex data for the concrete `Y_d`: the frame data of `Y_d`.
noncomputable example {k : ℕ} (hk : 1 ≤ k) : PentagonFrameData k hk := Yd.pentagonFrameData k hk

-- `prop:Yhom` for `Y_d`, every `d = k + 2 ≥ 3`, with no hypothesis beyond the dimension.
example {k : ℕ} (hk : 1 ≤ k) : SecondModelHomology (k + 1) (Yd hk) :=
  Yd.secondModelHomology_Yd_uncond hk

-- `Y_d` is path-connected.
example {k : ℕ} (hk : 1 ≤ k) : PathConnectedSpace (Yd hk) := Yd.pathConnectedSpace_Yd' hk

-- `H₁(Y_d) = 0`.
example {k : ℕ} (hk : 1 ≤ k) : IsZero (Hs (TopCat.of (Yd hk)) 1) := Yd.isZero_Yd_one_uncond hk

-- `H₂(Y₃) ≅ ℤ`, with image `3ℤ` in `H₂(Y₃, Q₃) ≅ ℤ`.
example : ∃ e : Hs (TopCat.of (Yd (k := 1) le_rfl)) 2 ≃+ ℤ, ∀ y,
    attachTopEquivInt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _)
      (isDiskGauge_pGauge _ (critM_hasIntPt 1)) (isAttachment_Yd' le_rfl) det_pRep_pos_one
      (attachRelMap (degreeEquiv (finrank_plane_eq 1) _ y)) = 3 * e y :=
  Yd.exists_Yd_two_int

-- `H₂(Y_d) ≅ ℤ/2` for `d = 4`, `d = 5, 6` and `d ≥ 7`.
example {k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) : Nonempty (Hs (TopCat.of (Yd hk)) 2 ≃+ ZMod 2) :=
  Yd.nonempty_Yd_two_zmod_uncond hk hk2

-- `thm:main-conn` for every `n = k + 1 ≥ 2`, from `RightOfRStar` alone.
example {k : ℕ} (hk : 1 ≤ k) (hR : RightOfRStar (k + 1) (Yd hk)) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  Yd.main_conn_Yd_uncond hk hR

#check @Yd.pentagonLoop_Yd
#check @Yd.apexData_Yd

-- The frame monodromy of the pentagon loop of `Y_d` is the conjugate `π⁻¹ σ⁻¹ π` of the
-- three-cycle `σ = ringSigma k`, which fixes every apex label.
example {k : ℕ} (hk : 1 ≤ k) :
    ((Yd.pentagonLoop_Yd hk).mono : Equiv.Perm (Vertices (k + 1))) =
      (Yd.loopPerm k)⁻¹ * (Yd.ringSigma k)⁻¹ * Yd.loopPerm k := rfl
example {k : ℕ} (a : Fin k) : Yd.ringSigma k (Yd.apexC k a) = Yd.apexC k a := Yd.ringSigma_apexC a
example {k : ℕ} : (Yd.ringSigma k).IsThreeCycle := Yd.ringSigma_isThreeCycle

-- The apex data `YdApexData` and the frame data `PentagonFrameData` of `Y_d`, pinned field by
-- field: a term is exactly the following data.
example {k : ℕ} (hk : 1 ≤ k) (L : YdPentagonLoop k hk) (rot : attGrp (critM k))
    (rot_fix : ∀ v, pRep (critM_injective k) rot v = v)
    (rotPath : Path (1 : Rotation (k + 1)) (rot : Rotation (k + 1)))
    (equivariant : ∀ (g h : Rotation (k + 1)) (v : sphereIn (pGauge (critM_injective k))),
      eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
          (pGauge_pRep _) (isAttachment_Yd' hk) (g * h, v)) =
        g • eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
          (pGauge_pRep _) (isAttachment_Yd' hk) (h, v)))
    (apexMono : alternatingGroup (Vertices (k + 1)))
    (h3 : (apexMono : Equiv.Perm (Vertices (k + 1))).IsThreeCycle)
    (disjoint : (apexMono : Equiv.Perm (Vertices (k + 1))).Disjoint L.mono)
    (apex : (rot : Rotation (k + 1)) * L.frame 0 =
      L.frame 0 * alternatingRotation (k + 1) apexMono) :
    YdApexData hk L :=
  ⟨rot, rot_fix, rotPath, equivariant, apexMono, h3, disjoint, apex⟩
example {k : ℕ} (hk : 1 ≤ k) (loop : YdPentagonLoop k hk)
    (apexData : k = 3 ∨ k = 4 → YdApexData hk loop) : PentagonFrameData k hk :=
  ⟨loop, apexData⟩
example {k : ℕ} (hk : 1 ≤ k) : YdPentagonLoop k hk =
    PentagonLoop (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)
      (Y := TopCat.of (Yd hk)) (Φ := TopCat.ofHom (attDk (SStarCrit k) (fCrit hk)))
      (isAttachment_Yd hk) (eQY hk) := rfl
example {k : ℕ} (hk : 1 ≤ k) : (Yd.pentagonFrameData k hk).loop = Yd.pentagonLoop_Yd hk := rfl
example {k : ℕ} (hk : 1 ≤ k) (h : k = 3 ∨ k = 4) :
    (Yd.pentagonFrameData k hk).apexData h = Yd.apexData_Yd (hk := hk) (by omega) := rfl

/-- info: 'SphericalRips.Yd.frameM_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.frameM_mulVec

/-- info: 'SphericalRips.Yd.frameM_eq_frameMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.frameM_eq_frameMatrix

/-- info: 'SphericalRips.Yd.frameM_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.frameM_comp_perm

/-- info: 'SphericalRips.Yd.rot_mul_frameM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.rot_mul_frameM

/-- info: 'SphericalRips.Yd.exists_perm_det_frameM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.exists_perm_det_frameM

/-- info: 'SphericalRips.Yd.qmk_eq_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.qmk_eq_law

/-- info: 'SphericalRips.Yd.liftRot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.liftRot

/-- info: 'SphericalRips.Yd.Path.trans_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.Path.trans_rel

/-- info: 'SphericalRips.Yd.vtxW_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.vtxW_ne_zero_iff

/-- info: 'SphericalRips.Yd.plane_apex_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.plane_apex_eq_zero

/-- info: 'SphericalRips.Yd.ydLoop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.ydLoop

/-- info: 'SphericalRips.Yd.mem_balLab_xz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.mem_balLab_xz

/-- info: 'SphericalRips.Yd.mass_xz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.mass_xz

/-- info: 'SphericalRips.Yd.isColoring_of_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.isColoring_of_pair

/-- info: 'SphericalRips.Yd.isColoring_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.isColoring_edge

/-- info: 'SphericalRips.Yd.sptCol_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.sptCol_edge

/-- info: 'SphericalRips.Yd.recVec_congr_x' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.recVec_congr_x

/-- info: 'SphericalRips.Yd.recVec_reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.recVec_reindex

/-- info: 'SphericalRips.Yd.exists_fCrit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.exists_fCrit_eq

/-- info: 'SphericalRips.Yd.fCrit_eq_of_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.fCrit_eq_of_mass

/-- info: 'SphericalRips.Yd.fCrit_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.fCrit_mul

/-- info: 'SphericalRips.Yd.eQd_rotateLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.eQd_rotateLaw

/-- info: 'SphericalRips.Yd.eQY_attachSphereMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.eQY_attachSphereMap_mul

/-- info: 'SphericalRips.Yd.fCrit_edgePt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.fCrit_edgePt

/-- info: 'SphericalRips.Yd.recA_junction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.recA_junction

/-- info: 'SphericalRips.Yd.recA_close' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.recA_close

/-- info: 'SphericalRips.Yd.ringSigma_isThreeCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.ringSigma_isThreeCycle

/-- info: 'SphericalRips.Yd.isThreeCycle_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.isThreeCycle_conj

/-- info: 'SphericalRips.Yd.loopRel_loop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.loopRel_loop

/-- info: 'SphericalRips.Yd.pentagonLoop_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.pentagonLoop_Yd

/-- info: 'SphericalRips.Yd.apexRot_fix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.apexRot_fix

/-- info: 'SphericalRips.Yd.rot_recA00' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.rot_recA00

/-- info: 'SphericalRips.Yd.disjoint_apexZeta_ringSigma' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.disjoint_apexZeta_ringSigma

/-- info: 'SphericalRips.Yd.apexData_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.apexData_Yd

/-- info: 'SphericalRips.Yd.pentagonFrameData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.pentagonFrameData

/-- info: 'SphericalRips.Yd.secondModelHomology_Yd_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.secondModelHomology_Yd_uncond

/-- info: 'SphericalRips.Yd.pathConnectedSpace_Yd'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.pathConnectedSpace_Yd'

/-- info: 'SphericalRips.Yd.isZero_Yd_one_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.isZero_Yd_one_uncond

/-- info: 'SphericalRips.Yd.exists_Yd_two_int' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.exists_Yd_two_int

/-- info: 'SphericalRips.Yd.nonempty_Yd_two_zmod_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.nonempty_Yd_two_zmod_uncond

/-- info: 'SphericalRips.Yd.main_conn_Yd_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.main_conn_Yd_uncond

end YdHom

section MarkedCW

open CategoryTheory TopComb TopComb.CriticalSphere SphericalRips.Attach SphericalRips.Law
  SphericalRips.Marked
open scoped ContinuousMap

-- Theorem `thm:s2types` (Theorem 50) with the attachment models `Y^{(5)} = Y_3`, `Y^{(7)}` and
-- `Y^{(9)}`, with no hypothesis.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (Yd (k := 1) le_rfl))) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y7)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y9)) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) :=
  thm_s2types_models


/-- info: 'SphericalRips.Marked.cwType_Y7' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.cwType_Y7

/-- info: 'SphericalRips.Marked.cwType_Y9zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.cwType_Y9zero

/-- info: 'SphericalRips.Marked.cwType_Y9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.cwType_Y9

/-- info: 'SphericalRips.Marked.thm_s2types_models' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Marked.thm_s2types_models

end MarkedCW

section MainTheorems

open CategoryTheory CategoryTheory.Limits TopComb TopComb.CriticalSphere
open TopComb.CriticalSphere.RegularFrame SphericalRips.Attach SphericalRips.Mono
open SphericalRips.AttHom SphericalRips.Conn
open scoped ContinuousMap

-- Theorem `thm:second` (second line of Theorem `thm:main-drop`), with no hypothesis.
example {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          TopComb.QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) :=
  SphericalRips.Law.thm_second_uncond hk

-- Theorem `thm:main-drop` (first theorem of the introduction), both lines and both inclusion
-- clauses, with no hypothesis (`n = k + 1 ≥ 2`).
example {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > 0,
      (∀ r (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1)) (SimplexRotationQuotient (k + 1)))) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          TopComb.QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), zeta (k + 1) < r →
        r' ≤ rStar (k + 1) →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) :=
  SphericalRips.theorem1 hk

-- Theorem 2 of the manuscript under the name `theorem2` (the statement of `theorem1`).
example {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > 0,
      (∀ r (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1)) (SimplexRotationQuotient (k + 1)))) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          TopComb.QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), zeta (k + 1) < r →
        r' ≤ rStar (k + 1) →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) :=
  SphericalRips.theorem2 hk

-- Proposition `prop:Yhom` for every `d = k + 2 ≥ 3`.
example {k : ℕ} (hk : 1 ≤ k) : SecondModelHomology (k + 1) (Yd hk) :=
  SphericalRips.Yd.prop_Yhom hk

example {k : ℕ} (hk : 1 ≤ k) : IsZero (Hs (TopCat.of (Yd hk)) 1) :=
  SphericalRips.Yd.isZero_homology_one hk

example :
    ∃ e : Hs (TopCat.of (Yd (k := 1) le_rfl)) 2 ≃+ ℤ, ∀ y,
      attachTopEquivInt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _)
        (isDiskGauge_pGauge _ (critM_hasIntPt 1)) (isAttachment_Yd' le_rfl) det_pRep_pos_one
        (attachRelMap (degreeEquiv (finrank_plane_eq 1) _ y)) = 3 * e y :=
  SphericalRips.Yd.homology_two_three

example {k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) : Nonempty (Hs (TopCat.of (Yd hk)) 2 ≃+ ZMod 2) :=
  SphericalRips.Yd.homology_two_zmod hk hk2

-- The connectivity on the first plateau in Theorem `thm:main-conn`.
example (n : ℕ) :
    plateauConn n = if n = 2 then n + 1 else if n = 4 ∨ n = 5 then n + 2 else n + 3 := rfl

-- Theorem `thm:main-conn` for every `n = k + 1 ≥ 2`, with no hypothesis.
example {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  SphericalRips.Conn.main_conn_uncond hk

-- Corollary `cor:ABV` for `n = k + 1` with `n = 3` or `n ≥ 6`, with no hypothesis.
example {k : ℕ} (hk : 1 ≤ k) (hn : k + 1 = 3 ∨ 6 ≤ k + 1) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 3 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ)) :=
  SphericalRips.Conn.cor_ABV_uncond hk hn

-- The conjecture of Adams, Bush and Virk (ABV, Conjecture 7.1) is false.
example : ¬ ABVConjecture :=
  SphericalRips.Conn.not_abvConjecture_uncond

-- `VR(S²; r) ≃ S² ∗ Y_3` just to the right of `r₅`, with no hypothesis.
example : SphericalRips.Law.S2RightModel (rP 5) (Yd (k := 1) le_rfl) :=
  SphericalRips.Law.s2RightModel_rP_five_uncond

/-- info: 'SphericalRips.Attach.cwType_Yd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Attach.cwType_Yd

/-- info: 'SphericalRips.Law.thm_second_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.thm_second_uncond

/-- info: 'SphericalRips.theorem1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.theorem1

/-- info: 'SphericalRips.theorem2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.theorem2

/-- info: 'SphericalRips.Yd.prop_Yhom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.prop_Yhom

/-- info: 'SphericalRips.Yd.isZero_homology_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.isZero_homology_one

/-- info: 'SphericalRips.Yd.homology_two_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.homology_two_three

/-- info: 'SphericalRips.Yd.homology_two_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.homology_two_zmod

/-- info: 'SphericalRips.Yd.pentagonFrameData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Yd.pentagonFrameData

/-- info: 'SphericalRips.Conn.main_conn_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.main_conn_uncond

/-- info: 'SphericalRips.Conn.cor_ABV_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.cor_ABV_uncond

/-- info: 'SphericalRips.Conn.not_abvConjecture_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Conn.not_abvConjecture_uncond

/-- info: 'SphericalRips.Law.s2RightModel_rP_five_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Law.s2RightModel_rP_five_uncond

end MainTheorems

/-! ## The `S²` pyramid models (modules `RipsModelHom*`): `prop:Wpmodels` in degrees `≥ 3`.
`Bun T = SO(3) ×_K T` for a `K`-space `T` (`K` the rotations about the pole), `Amark = SO(3)/C₃`,
`Q3 = SO(3)/A₄`, `Wmodel T t₀ h₀ = M ∪^h_A Q₃` the double mapping cylinder of the triangle map
`A → M` and the map `A → Q₃` forgetting the marked apex; `HS X k = H_k(X; ℤ)`. -/

section RipsModelHomAudit

open SphericalRips.ModelHom CategoryTheory CategoryTheory.Limits

example (T : Type) [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
    (h₀ : ∀ c ∈ C3, c • t₀ = t₀) :
    Wmodel T t₀ h₀ = DMC (triangleMap t₀ h₀) forgetApex := rfl

-- The covering `A → Q₃` has degree `±4` on `H₃ ≅ ℤ`.
example : ∃ s : ℤ, (s = 4 ∨ s = -4) ∧
    (hs (TopCat.ofHom forgetApex) 3).hom genA = s • genQ := forgetApex_HThree

-- Homology of `A`.
example : IsZero (HS (TopCat.of Amark) 2) := isZero_A_two
example {k : ℕ} (hk : 4 ≤ k) : IsZero (HS (TopCat.of Amark) k) := isZero_A_of_four_le hk

-- Homology of `M = SO(3) ×_K T` for `T` with the homology of `S^m`, `m ≥ 3`.
example {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] {m : ℕ}
    (hT : HasSphereHomology T m) (hm : 3 ≤ m) {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm : k ≠ m)
    (hkm2 : k ≠ m + 2) : IsZero (HS (TopCat.of (Bun T)) k) := Bun.isZero_bun hT hm hk0 hk2 hkm hkm2
example {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] {m : ℕ}
    (hT : HasSphereHomology T m) (hm : 3 ≤ m) (a : SO3) :
    IsIso (hs (TopCat.ofHom (Bun.fibMap (T := T) a)) m) := Bun.isIso_fibMap hT hm a

-- `prop:Wpmodels` for `W_7` and `W_9` (degrees `≥ 3`).
example {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
    (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (hT5 : HasSphereHomology T 5) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ZMod 4) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ Rz) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 6) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 7 ≅ Rz) ∧
      ∀ k, 8 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  Wpmodels_seven t₀ h₀ hT5
example {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
    (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (hT7 : HasSphereHomology T 7) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ZMod 4) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 5) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 6) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 7 ≅ Rz) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 8) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 9 ≅ Rz) ∧
      ∀ k, 10 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  Wpmodels_nine t₀ h₀ hT7

-- `prop:Wpmodels` for `W_5`, given the degree `n ≡ 2 (mod 4)` of the triangle map on `H₃`.
example {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
    (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (hT3 : HasSphereHomology T 3) {gM : HS (TopCat.of (Bun T)) 3}
    (hgM : ∀ y, ∃ c : ℤ, c • gM = y) {n : ℤ} (hn : n % 4 = 2)
    (hdeg : (hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA = n • gM) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ℤ × ZMod 2) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ Rz) ∧
      ∀ k, 6 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  Wpmodels_five t₀ h₀ hT3 hgM hn hdeg

/-- info: 'SphericalRips.ModelHom.Wpmodels_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.Wpmodels_seven

/-- info: 'SphericalRips.ModelHom.Wpmodels_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.Wpmodels_nine

/-- info: 'SphericalRips.ModelHom.Wpmodels_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.Wpmodels_five

/-- info: 'SphericalRips.ModelHom.forgetApex_HThree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.forgetApex_HThree

/-- info: 'SphericalRips.ModelHom.isZero_A_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.isZero_A_two

/-- info: 'SphericalRips.ModelHom.Bun.isIso_fibMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.Bun.isIso_fibMap

/-- info: 'SphericalRips.ModelHom.Bun.isIso_proj_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.Bun.isIso_proj_of_lt

/-- info: 'SphericalRips.ModelHom.Bun.serreFibration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.Bun.serreFibration

/-- info: 'SphericalRips.ModelHom.DMC.exact₁' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.DMC.exact₁

/-- info: 'SphericalRips.ModelHom.DMC.exact₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.DMC.exact₂

/-- info: 'SphericalRips.ModelHom.DMC.exact₃' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.DMC.exact₃

/-- info: 'SphericalRips.ModelHom.conj_mem_simplexRotationGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelHom.conj_mem_simplexRotationGroup

end RipsModelHomAudit

section RipsSmallAudit

/-! ### `VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n` (Introduction; `cor:finite`; proof of `thm:main-s2`)

Proved with no cited input (Lim–Mémoli–Okutan's theorem). The barycentric map is a homotopy
equivalence at every scale `0 < r ≤ ζ_n` and commutes with the inclusions, which are homotopy
equivalences. -/

open SphericalRips SphericalRips.Small TopComb TopComb.Rips AbstractSimplicialComplex
open CategoryTheory CategoryTheory.Limits SphericalRips.Conn
open scoped ContinuousMap

example : SphereTypeUpTo = fun (n : ℕ) (t : ℝ) => ∀ (r : ℝ) (hr : 0 < r), r ≤ t →
    Nonempty ((vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ
      TopComb.Examples.Sphere n) := rfl

example (n : ℕ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    ∃ e : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ TopComb.Examples.Sphere n,
      e.toFun = baryMap hr hrz := baryMap_homotopyEquiv hr hrz

example (n : ℕ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n)
    (x : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    baryMap hr hrz x = Discontinuity.AngSphere.homeomorph (Discontinuity.AngSphere.normalize
      (CriticalSphere.sphereMean (lawMap hr x).1) (sphereMean_ne_zero_of_le_zeta hr hrz _)) :=
  baryMap_apply hr hrz x

example (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (hsz : s ≤ zeta n) :
    (baryMap hs hsz).comp (MWGap.vrIncl (n := n) hr hs hrs) = baryMap hr (hrs.trans hsz) :=
  baryMap_comp_incl hr hs hrs hsz

example (n : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ zeta n) :
    ∃ e : (vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ
        (vietorisRipsComplex (GeoSphere n) s (hr.trans_le hrs)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ hr (hr.trans_le hrs) hrs) :=
  vrIncl_homotopyEquiv_of_le_zeta hr hrs hs

example (n : ℕ) : SphereTypeUpTo n (zeta n) := sphereTypeUpTo_zeta n

example (n : ℕ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ
      TopComb.Examples.Sphere n) := vr_homotopyEquiv_sphere hr hrz

example : SphereTypeUpTo 2 (rP 3) := sphereTypeUpTo_r3

example (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) :
    SimplyConnectedSpace (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  simplyConnectedSpace_vr hn hr hrz

example (n : ℕ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta n) (q : ℕ) (hq : q + 1 ≠ n) :
    IsZero (Hz (vietorisRipsComplex (GeoSphere n) r hr).Realization (q + 1)) :=
  isZero_hz_vr hr hrz q hq

example (k : ℕ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta (k + 1)) :
    Nonempty (Hz (vietorisRipsComplex (GeoSphere (k + 1)) r hr).Realization (k + 1) ≅
      ModuleCat.of ℤ ℤ) := hzVrIso hr hrz

example (k : ℕ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ zeta (k + 1)) :
    conn (vietorisRipsComplex (GeoSphere (k + 1)) r hr).Realization = ((k : ℤ) : WithTop ℤ) :=
  conn_vr hr hrz

example {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) :
    IsZero (Hz (vietorisRipsComplex (GeoSphere 2) r hr).Realization 4) :=
  isZero_hz_vr_two_four hr hr3

example {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) :
    conn (vietorisRipsComplex (GeoSphere 2) r hr).Realization = ((1 : ℤ) : WithTop ℤ) :=
  conn_vr_two hr hr3

#check @SphericalRips.Small.baryMap_homotopyEquiv
#check @SphericalRips.Small.sphereTypeUpTo_zeta

/-- info: 'SphericalRips.Small.baryMap_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.baryMap_homotopyEquiv

/-- info: 'SphericalRips.Small.vr_homotopyEquiv_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.vr_homotopyEquiv_sphere

/-- info: 'SphericalRips.Small.baryMap_comp_incl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.baryMap_comp_incl

/-- info: 'SphericalRips.Small.vrIncl_homotopyEquiv_of_le_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.vrIncl_homotopyEquiv_of_le_zeta

/-- info: 'SphericalRips.Small.sphereTypeUpTo_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.sphereTypeUpTo_zeta

/-- info: 'SphericalRips.Small.sphereTypeUpTo_r3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.sphereTypeUpTo_r3

/-- info: 'SphericalRips.Small.simplyConnectedSpace_vr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.simplyConnectedSpace_vr

/-- info: 'SphericalRips.Small.isZero_hz_vr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.isZero_hz_vr

/-- info: 'SphericalRips.Small.hzVrIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.hzVrIso

/-- info: 'SphericalRips.Small.conn_vr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.conn_vr

/-- info: 'SphericalRips.Small.isZero_hz_vr_two_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.isZero_hz_vr_two_four

/-- info: 'SphericalRips.Small.conn_vr_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Small.conn_vr_two

end RipsSmallAudit

/-! ## Circle law spaces (modules `RipsCircLaw{Act,Tri,Cond,Step,Pad,Equiv}`): the rotation
action of the stabilizer `K ≅ SO(2)` of the pole on `C_N(t) = B'_N(t)` (`m = 2`), the regular
triangle laws, Proposition `prop:circle`(1) and (2) for every odd `p` (in particular `p = 5, 7, 9`),
the path-connectedness of `T_p = C_N(u_p)`, and the equivariance of the attachments -/

section CircLaw

open SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom SphericalRips.CircLaw
open SphericalRips.ModelHom (K C3 angle)

-- definitions
example (p : ℕ) : uP p = π - π / p := rfl
example : kRot = circRot.comp angle := rfl
example (N : ℕ) (α : ℝ) (k : K) (q : BLaw 2 N α fun _ => True) : k • q = rotB (kRot k) q := rfl
example (N : ℕ) (α : ℝ) (k : K) (q : BLaw 2 N α (NoPairCov 5)) : k • q = rotB (kRot k) q := rfl
example {p : ℕ} (hp5 : 5 ≤ p) (N : ℕ) : circIncl hp5 N =
    (BLaw.mono (neg_cos_uP_le (by omega) (by omega))).comp
      (BLaw.cond (noPairCov_of_two (N := N) hp5)) := rfl

-- the triangle laws `K ⧸ C₃ → C_N(b)` near `u₃ = ζ₁`
example {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (K ⧸ C3) (BLaw 2 N (-cos (zeta 1)) fun _ => True),
      e.toFun = triIncl hN (le_neg_cos_zeta 1) := triangle_hequiv_crit hN
example : ∃ ε > 0, zeta 1 + ε < π ∧ ∀ b (hb : zeta 1 ≤ b), b ≤ zeta 1 + ε → ∀ (hbπ : b ≤ π)
    (N : ℕ) (hN : 3 ≤ N), ∃ e : ContinuousMap.HomotopyEquiv (K ⧸ C3)
      (BLaw 2 N (-cos b) fun _ => True), e.toFun = triIncl hN (one_div_le_neg_cos hb hbπ) :=
  triangle_hequiv
example {N : ℕ} {α : ℝ} (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) (k k' : K) :
    triIncl hN hα (QuotientGroup.mk (k * k')) = k • triIncl hN hα (QuotientGroup.mk k') :=
  triIncl_mul hN hα k k'
example {N : ℕ} {α : ℝ} (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) {c : K} (hc : c ∈ C3) :
    c • triBase hN hα = triBase hN hα := triBase_fixed hN hα hc

-- Proposition `prop:circle`(1): the inclusion and the attachment
example {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP (p - 2))) fun _ => True)
      (BLaw 2 N (-cos (uP p)) (NoPairCov p)), e.toFun = circIncl hp5 N :=
  circle_incl_hequiv hp hp5 hN
example {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) (N : ℕ) :
    CategoryTheory.IsPushout (TopCat.ofHom (snIncl (attData_polyM hp hp3) N))
      (TopCat.ofHom (lawC (bandParam_circ hp3) (attData_polyM hp hp3) (attCond_polyM hp hp3)
        (cAdm_noPairCov (N := N) (bandParam_circ hp3) p)))
      (TopCat.ofHom (lawD (polyM p) N (-cos (uP p)))) (TopCat.ofHom forgetC) :=
  circle_isPushout hp hp3 N
example {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv
      (AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) (TLaw 2 N (-cos (uP p))),
      e.toFun = circAttMap hp hp3 hN := circle_attach_hequiv hp hp3 hN
-- the three instances used on `S²`
example {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP 3)) fun _ => True)
      (BLaw 2 N (-cos (uP 5)) (NoPairCov 5)), e.toFun = circIncl (p := 5) le_rfl N :=
  circle_incl_hequiv (p := 5) (by decide) le_rfl hN
example {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP 5)) fun _ => True)
      (BLaw 2 N (-cos (uP 7)) (NoPairCov 7)), e.toFun = circIncl (p := 7) (by norm_num) N :=
  circle_incl_hequiv (p := 7) (by decide) (by norm_num) hN
example {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP 7)) fun _ => True)
      (BLaw 2 N (-cos (uP 9)) (NoPairCov 9)), e.toFun = circIncl (p := 9) (by norm_num) N :=
  circle_incl_hequiv (p := 9) (by decide) (by norm_num) hN

-- Proposition `prop:circle`(2) and the fibre `T_p`
example {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) (hα : BandParam 2 (-cos (uP p))) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) fun _ => True)
      (BLaw 2 (N + 1) (-cos (uP p)) fun _ => True), e.toFun = BLaw.pad hα :=
  circle_pad hp hp3 hN hα
example {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) (hα : BandParam 2 (-cos (uP p)))
    (k : ℕ) : ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) fun _ => True)
      (BLaw 2 (N + k) (-cos (uP p)) fun _ => True), e.toFun = padIter hα k :=
  circle_padIter hp hp3 hN hα k
example {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) :
    PathConnectedSpace (BLaw 2 N (-cos (uP p)) fun _ => True) := pathConnectedSpace_circ hp hp3 hN
example {p : ℕ} (hp3 : 3 ≤ p) (N : ℕ) : CompactSpace (BLaw 2 N (-cos (uP p)) fun _ => True) :=
  compactSpace_circ hp3 N

-- equivariance of the attachment
example {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) (k : K)
    (y : AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :
    circAttMap hp hp3 hN (k • y) = k • circAttMap hp hp3 hN y := circAttMap_kSmul hp hp3 hN k y

-- the circle of triangle laws inside `C^{(5)}_N(u₅)` (the orbit of `triBase` under `K`)
example {N : ℕ} (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ -cos (uP 3)) :
    ∃ e : ContinuousMap.HomotopyEquiv (K ⧸ C3) (BLaw 2 N (-cos (uP 5)) (NoPairCov 5)),
      e.toFun = (circIncl (p := 5) le_rfl N).comp (triIncl hN hα) := orbit_five_hequiv hN hα

#check @circle_right
#check @rigidModel_poly
#check @attCond_polyM
#check @pad_hequiv_of_attach

/-- info: 'SphericalRips.CircLaw.triangle_hequiv_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triangle_hequiv_crit

/-- info: 'SphericalRips.CircLaw.triangle_hequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triangle_hequiv

/-- info: 'SphericalRips.CircLaw.triIncl_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triIncl_mul

/-- info: 'SphericalRips.CircLaw.triIncl_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triIncl_eq_smul

/-- info: 'SphericalRips.CircLaw.triBase_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triBase_fixed

/-- info: 'SphericalRips.CircLaw.mono_comp_triIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.mono_comp_triIncl

/-- info: 'SphericalRips.CircLaw.pad_comp_triIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.pad_comp_triIncl

/-- info: 'SphericalRips.CircLaw.triHomeo_mk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triHomeo_mk

/-- info: 'SphericalRips.CircLaw.noPairCov_image_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.noPairCov_image_iff

/-- info: 'SphericalRips.CircLaw.pairCovering_image_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.pairCovering_image_iff

/-- info: 'SphericalRips.CircLaw.mono_rotB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.mono_rotB

/-- info: 'SphericalRips.CircLaw.pad_rotB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.pad_rotB

/-- info: 'SphericalRips.CircLaw.forgetC_rotB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.forgetC_rotB

/-- info: 'SphericalRips.CircLaw.continuous_rotB_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.continuous_rotB_apply

/-- info: 'SphericalRips.CircLaw.not_stationaryDiam_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.not_stationaryDiam_gap

/-- info: 'SphericalRips.CircLaw.noPairCov_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.noPairCov_of_lt

/-- info: 'SphericalRips.CircLaw.not_stationaryC_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.not_stationaryC_right

/-- info: 'SphericalRips.CircLaw.not_stationaryC_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.not_stationaryC_left

/-- info: 'SphericalRips.CircLaw.rigidModel_poly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.rigidModel_poly

/-- info: 'SphericalRips.CircLaw.attData_polyM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.attData_polyM

/-- info: 'SphericalRips.CircLaw.attCond_polyM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.attCond_polyM

/-- info: 'SphericalRips.CircLaw.circle_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_right

/-- info: 'SphericalRips.CircLaw.circle_incl_hequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_incl_hequiv

/-- info: 'SphericalRips.CircLaw.circIncl_kSmul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circIncl_kSmul

/-- info: 'SphericalRips.CircLaw.forgetC_circIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.forgetC_circIncl

/-- info: 'SphericalRips.CircLaw.circle_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_isPushout

/-- info: 'SphericalRips.CircLaw.circle_attach_hequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_attach_hequiv

/-- info: 'SphericalRips.CircLaw.pad_hequiv_of_attach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.pad_hequiv_of_attach

/-- info: 'SphericalRips.CircLaw.circle_pad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_pad

/-- info: 'SphericalRips.CircLaw.circle_pad_cond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_pad_cond

/-- info: 'SphericalRips.CircLaw.circle_padIter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circle_padIter

/-- info: 'SphericalRips.CircLaw.pathConnectedSpace_circ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.pathConnectedSpace_circ

/-- info: 'SphericalRips.CircLaw.compactSpace_circ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.compactSpace_circ

/-- info: 'SphericalRips.CircLaw.nonempty_sStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.nonempty_sStar

/-- info: 'SphericalRips.CircLaw.lawD_dRot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.lawD_dRot

/-- info: 'SphericalRips.CircLaw.merge_dRot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.merge_dRot

/-- info: 'SphericalRips.CircLaw.unsplit_attLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.unsplit_attLeft

/-- info: 'SphericalRips.CircLaw.lawC_dRot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.lawC_dRot

/-- info: 'SphericalRips.CircLaw.circAttF_rot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circAttF_rot

/-- info: 'SphericalRips.CircLaw.circAttMap_kSmul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.circAttMap_kSmul

/-- info: 'SphericalRips.CircLaw.triangle_hequiv_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.triangle_hequiv_three

/-- info: 'SphericalRips.CircLaw.orbit_five_hequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.orbit_five_hequiv

/-- info: 'SphericalRips.CircLaw.orbit_five_mk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircLaw.orbit_five_mk

end CircLaw

section S2Hom

open CategoryTheory CategoryTheory.Limits TopComb TopComb.CriticalSphere SphericalRips.Attach
  SphericalRips.Law SphericalRips.Marked SphericalRips.Conn SphericalRips.ModelHom
  SphericalRips.S2Hom
open scoped ContinuousMap

-- The named inputs of the S² homology table (`thm:main-s2`), pinned by `rfl`.
example (h : S2WIdent) : ∃ D : WModelData 3, WModelIdent Y5 D := h.five
example (h : S2WIdent) : ∃ D : WModelData 5, WModelIdent Y7 D := h.seven
example (h : S2WIdent) : ∃ D : WModelData 7, WModelIdent Y9zero D := h.nine
example (h5 : ∃ D : WModelData 3, WModelIdent Y5 D) (h7 : ∃ D : WModelData 5, WModelIdent Y7 D)
    (h9 : ∃ D : WModelData 7, WModelIdent Y9zero D) : S2WIdent := ⟨h5, h7, h9⟩
example {m : ℕ} (T : Type) [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
    (fix : ∀ c ∈ C3, c • t₀ = t₀) (sphere : HasSphereHomology T m) : WModelData m :=
  { T := T, t₀ := t₀, fix := fix, sphere := sphere }
example {m : ℕ} (D : WModelData m) :
    D = { T := D.T, t₀ := D.t₀, fix := D.fix, sphere := D.sphere } := rfl
example {m : ℕ} (D : WModelData m) : ∀ c ∈ C3, c • D.t₀ = D.t₀ := D.fix
example {m : ℕ} (D : WModelData m) : HasSphereHomology D.T m := D.sphere
example {m : ℕ} (D : WModelData m) : D.W = Wmodel D.T D.t₀ D.fix := rfl
example (D : WModelData 3) :
    TriangleDegree D = ∃ (gM : HS (TopCat.of (Bun D.T)) 3) (n : ℤ),
      (∀ y, ∃ c : ℤ, c • gM = y) ∧ n % 4 = 2 ∧
        (hs (TopCat.ofHom (triangleMap D.t₀ D.fix)) 3).hom genA = n • gM := rfl
example (h : StackRelHigh) : IsZero (stackRel 5) := h.five
example (h : StackRelHigh) : Nonempty (stackRel 6 ≃+ ℤ) := h.six
example (h : StackRelHigh) : ∀ j, 7 ≤ j → IsZero (stackRel j) := h.high
example (h5 : IsZero (stackRel 5)) (h6 : Nonempty (stackRel 6 ≃+ ℤ))
    (h7 : ∀ j, 7 ≤ j → IsZero (stackRel j)) : StackRelHigh := ⟨h5, h6, h7⟩
example {m : ℕ} (Y : Type) [TopologicalSpace Y] (D : WModelData m) :
    WModelIdent Y D = ∀ k, 3 ≤ k → Nonempty (HS (TopCat.of Y) k ≅ HS (TopCat.of D.W) k) := rfl
example : S2WIdentFive = ∃ D : WModelData 3, WModelIdent Y5 D ∧ TriangleDegree D := rfl
example : StackRelFour = Nonempty (stackRel 4 ≃+ ZMod 6) := rfl
example : StackSphereBoundary = Function.Bijective (δMap 2) := rfl
example : RotationSweepOrderTwo = (Nat.card (δMap 3).range = 2) := rfl

-- Theorem `thm:main-s2`: the homotopy type of `VR(S²; r)` changes exactly at `r₃, r₅, r₇, r₉`.
example (hW : S2WIdent) (hR : StackRelHigh) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
            (vietorisRipsComplex (GeoSphere 2) s hs).Realization) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) :=
  thm_main_s2_changes hW hR

-- With no input: the types on `(0, r₃]` and `(r₃, r₅]` differ from each other and from all later.
example :
    ∃ η₉ > 0, ∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ rP 5 → plateau r < plateau s →
      s < rP 9 + η₉ → IsEmpty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
        (vietorisRipsComplex (GeoSphere 2) s hs).Realization) :=
  not_homotopyEquiv_of_le_r5

-- Proposition `prop:Y9hom`.
example (hW : S2WIdent) (h4 : StackRelFour) (hR : StackRelHigh) (hB : StackSphereBoundary)
    (hS : RotationSweepOrderTwo) :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology hW h4 hR hB hS

#check @thm_main_s2_table

/-- info: 'SphericalRips.S2Hom.compactSpace_attSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.compactSpace_attSp

/-- info: 'SphericalRips.S2Hom.t2Space_attSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.t2Space_attSp

/-- info: 'SphericalRips.S2Hom.pathConnectedSpace_attSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.pathConnectedSpace_attSp

/-- info: 'SphericalRips.S2Hom.lowBijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.lowBijective

/-- info: 'SphericalRips.S2Hom.lowSurjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.lowSurjective

/-- info: 'SphericalRips.S2Hom.isZero_Y7_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.isZero_Y7_one

/-- info: 'SphericalRips.S2Hom.isZero_Y9zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.isZero_Y9zero_one

/-- info: 'SphericalRips.S2Hom.isZero_Y9_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.isZero_Y9_one

/-- info: 'SphericalRips.S2Hom.Y7_two_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y7_two_equiv

/-- info: 'SphericalRips.S2Hom.Y9zero_two_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9zero_two_equiv

/-- info: 'SphericalRips.S2Hom.Y9_two_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_two_surjective

/-- info: 'SphericalRips.S2Hom.Y5_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y5_homology

/-- info: 'SphericalRips.S2Hom.Y5_homology_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y5_homology_three

/-- info: 'SphericalRips.S2Hom.Y7_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y7_homology

/-- info: 'SphericalRips.S2Hom.Y9zero_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9zero_homology

/-- info: 'SphericalRips.S2Hom.isZero_Y9_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.isZero_Y9_two

/-- info: 'SphericalRips.S2Hom.Y9_three_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_three_equiv

/-- info: 'SphericalRips.S2Hom.Y9_four_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_four_equiv

/-- info: 'SphericalRips.S2Hom.Y9_homology_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_homology_high

/-- info: 'SphericalRips.S2Hom.Y9_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_homology

/-- info: 'SphericalRips.S2Hom.join_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.join_shift

/-- info: 'SphericalRips.S2Hom.row_one_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.row_one_of

/-- info: 'SphericalRips.S2Hom.row_two_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.row_two_of

/-- info: 'SphericalRips.S2Hom.row_three_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.row_three_of

/-- info: 'SphericalRips.S2Hom.row_four_high_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.row_four_high_of

/-- info: 'SphericalRips.S2Hom.row_four_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.row_four_of

/-- info: 'SphericalRips.S2Hom.thm_main_s2_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2_table

/-- info: 'SphericalRips.S2Hom.isZero_iff_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.isZero_iff_plateau

/-- info: 'SphericalRips.S2Hom.plateau_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.plateau_eq_iff

/-- info: 'SphericalRips.S2Hom.exists_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.exists_separating

/-- info: 'SphericalRips.S2Hom.thm_main_s2_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2_changes

/-- info: 'SphericalRips.S2Hom.not_homotopyEquiv_of_le_r5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.not_homotopyEquiv_of_le_r5

end S2Hom

/-! ## The degree of the triangle map `A → M₅` (modules `RipsModelDeg5*`): `prop:Wpmodels`, `p = 5`.
The triangle map is multiplication by `n ≡ 2 (mod 4)` on `H₃` when `M₅` is obtained from the image
of `M⁰₅ = SO(3) ×_K T'` by attaching `SO(3) ×_H (P, ∂P)`, `H` of odd order (`C₅` in the
manuscript); this discharges the degree hypothesis of `Wpmodels_five`. Tools: the transfer of a
finite quotient covering of pairs, `H₁(SO(3))` of order two, comparison of bundles over `S²`. -/

section RipsModelDeg5Audit

open SphericalRips.ModelHom SphericalRips.ModelDeg5 SphericalRips.AttHom CategoryTheory
  CategoryTheory.Limits

-- The transfer of a finite quotient covering of pairs: `p_* τ = |H|` and `τ p_* = ∑ h_*`.
example {H : Type} [Group H] [Finite H] {E B : TopCat.{0}} [MulAction H E]
    (p : E ⟶ B) (hp : IsQuotientCoveringMap p H) (S : Set B) (n : ℕ)
    (y : Hr (TopPair.ofSubset S) n) :
    TopPair.singularHomologyMap (coverPairMap p S) AttHom.Rz n (relTransferH p hp S n y) =
      (Nat.card H) • y := cover_relTransferH p hp S n y
example {H : Type} [Group H] [Fintype H] {E B : TopCat.{0}} [MulAction H E]
    [ContinuousConstSMul H E] (p : E ⟶ B) (hp : IsQuotientCoveringMap p H) (S : Set B) (n : ℕ)
    (x : Hr (TopPair.ofSubset (p ⁻¹' S)) n) :
    relTransferH p hp S n (TopPair.singularHomologyMap (coverPairMap p S) AttHom.Rz n x) =
      ∑ h : H, TopPair.singularHomologyMap (translPairMap p hp S h) AttHom.Rz n x :=
  relTransferH_cover p hp S n x

-- `H₁(SO(3))` has two elements.
example : Nat.card (HS (TopCat.of SO3) 1) = 2 := card_HOne_SO3

-- `H₃(Y, Q)` for an attachment of `SO(3) ×_H (P, ∂P)`, `|H| = d` odd: killed by `2d`, not by `d`.
example {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H] (ρ : H →* (F ≃L[ℝ] F))
    (hρ : ∀ h v, μ (ρ h v) = μ v) (hF : Module.finrank ℝ F = 2) (hodd : Odd (Nat.card H))
    {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ) :
    (∀ y : Hr (TopPair.ofSubset Q) 3, (2 * Nat.card H) • y = 0) ∧
      ∃ y : Hr (TopPair.ofSubset Q) 3, (Nat.card H) • y ≠ 0 :=
  attach_three hμ H ρ hρ hF hodd hA

-- The degree of `A → M₅` on `H₃`, from the attachment and `M⁰₅ ≃ A` in homology.
example {T T' : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]
    [TopologicalSpace T'] [MulAction K T'] [ContinuousSMul K T'] (hT3 : HasSphereHomology T 3)
    {ι : C(T', T)} (hι : ∀ (k : K) t, ι (k • t) = k • ι t) (hemb : Topology.IsEmbedding ι)
    {t₀' : T'} (h₀' : ∀ c ∈ C3, c • t₀' = t₀')
    (horb : ∀ q ≤ 3, IsIso (hs (TopCat.ofHom (orbitC3 t₀' h₀')) q))
    {t₀ : T} (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (ht : ι t₀' = t₀)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun T)}
    (hA : IsAttachment (attSphere H ρ hρ) (Set.range (Bun.map ι hι)) Φ) :
    ∃ gM : HS (TopCat.of (Bun T)) 3, (∀ y, ∃ c : ℤ, c • gM = y) ∧
      ∃ n : ℤ, n ∣ 2 * Nat.card H ∧ n % 4 = 2 ∧
        (hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA = n • gM :=
  hdeg_five hT3 hemb h₀' horb h₀ ht hF hμ H hodd ρ hρ hA

-- `prop:Wpmodels` for `W₅` with the degree proved.
example {T T' : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]
    [TopologicalSpace T'] [MulAction K T'] [ContinuousSMul K T'] (hT3 : HasSphereHomology T 3)
    {ι : C(T', T)} (hι : ∀ (k : K) t, ι (k • t) = k • ι t) (hemb : Topology.IsEmbedding ι)
    {t₀' : T'} (h₀' : ∀ c ∈ C3, c • t₀' = t₀')
    (horb : ∀ q ≤ 3, IsIso (hs (TopCat.ofHom (orbitC3 t₀' h₀')) q))
    {t₀ : T} (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (ht : ι t₀' = t₀)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun T)}
    (hA : IsAttachment (attSphere H ρ hρ) (Set.range (Bun.map ι hι)) Φ) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ℤ × ZMod 2) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ ModelHom.Rz) ∧
      ∀ k, 6 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) :=
  Wpmodels_five_of_circAttach hT3 hemb h₀' horb h₀ ht hF hμ H hodd ρ hρ hA

#check @SphericalRips.ModelDeg5.hdeg_of_attach
#check @SphericalRips.ModelDeg5.triangleDegree_of_attach

/-- info: 'SphericalRips.ModelDeg5.relTransfer_comp_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.relTransfer_comp_cover

/-- info: 'SphericalRips.ModelDeg5.cover_comp_relTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.cover_comp_relTransfer

/-- info: 'SphericalRips.ModelDeg5.card_HOne_SO3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.card_HOne_SO3

/-- info: 'SphericalRips.ModelDeg5.attPair_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.attPair_three

/-- info: 'SphericalRips.ModelDeg5.attach_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.attach_three

/-- info: 'SphericalRips.ModelDeg5.hdeg_of_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.hdeg_of_attach

/-- info: 'SphericalRips.ModelDeg5.Wpmodels_five_of_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.Wpmodels_five_of_attach

/-- info: 'SphericalRips.ModelDeg5.isIso_hs_bunMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.isIso_hs_bunMap

/-- info: 'SphericalRips.ModelDeg5.bunRangeHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.bunRangeHomeo

/-- info: 'SphericalRips.ModelDeg5.hdeg_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.hdeg_five

/-- info: 'SphericalRips.ModelDeg5.Wpmodels_five_of_circAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.Wpmodels_five_of_circAttach

/-- info: 'SphericalRips.ModelDeg5.triangleDegree_of_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.ModelDeg5.triangleDegree_of_attach

end RipsModelDeg5Audit

section StackRel

open CategoryTheory CategoryTheory.Limits SphericalRips.Attach SphericalRips.AttHom
  SphericalRips.Marked SphericalRips.S2Hom SphericalRips.StackRel TopComb TopComb.CriticalSphere
  SphericalRips.Law SphericalRips.Conn
open scoped ContinuousMap

-- The relative groups of the stack bundle (`eq:stackrel`), proved.
example : Nonempty (stackRel 4 ≃+ ZMod 6) := stackRelFour
example :
    IsZero (stackRel 5) ∧ Nonempty (stackRel 6 ≃+ ℤ) ∧ ∀ j, 7 ≤ j → IsZero (stackRel j) :=
  ⟨stackRelHigh.five, stackRelHigh.six, stackRelHigh.high⟩
example : StackRelFour := stackRelFour
example : StackRelHigh := stackRelHigh

-- `Hⱼ(Y⁽⁹⁾, Y⁽⁹⁾₀) ≅ H_{j-3}(SO(3)/C₃)` and the homology of `SO(3)/C₃`.
noncomputable example (k : ℕ) : stackRel (k + 3) ≅ ModelHom.HS (TopCat.of ModelHom.Aq) k :=
  stackRelShiftIso k
noncomputable example : ModelHom.HS (TopCat.of ModelHom.Aq) 1 ≃+ ZMod 6 :=
  hOneAqEquiv
example : Nat.card ModelHom.SpinC3 = 6 := card_SpinC3

-- The trivialization `(D_s, S_s) ≅ SO(3)/C₃ × (D³, S²)`.
noncomputable example : DStar attData_stack.inj ≃ₜ ModelHom.Aq × Disk (fun w : Eu 3 ↦ ‖w‖) :=
  stackHomeo
noncomputable example :
    attPair (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj) ≅
    diskPair ModelHom.Aq (fun w : Eu 3 ↦ ‖w‖) := stackPairIso
example (g : SOg 3) : g ∈ attGrp stack ↔ cS⁻¹ * g * cS ∈ ModelHom.C3G := conj_mem_iff g
example : Module.finrank ℝ (plane stack) = 3 := finrank_plane_stack

-- Consequences: `prop:Y9hom` in degrees `≥ 5`, and `thm:main-s2` ("changes exactly at
-- `r₃, r₅, r₇, r₉`"), now with the W-model identification as the only input.
example (hW : S2WIdent) :
    IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧ Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧
      Nonempty (Hz Y9 9 ≃+ ℤ) ∧ ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology_high hW stackRelHigh
example (hW : S2WIdent) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
            (vietorisRipsComplex (GeoSphere 2) s hs).Realization) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) :=
  thm_main_s2_changes hW stackRelHigh
example (hW : S2WIdent) (hB : StackSphereBoundary) (hS : RotationSweepOrderTwo) :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology hW stackRelFour stackRelHigh hB hS

/-- info: 'SphericalRips.StackRel.stackRelFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.stackRelFour

/-- info: 'SphericalRips.StackRel.stackRelHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.stackRelHigh

/-- info: 'SphericalRips.StackRel.stackRelShiftIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.stackRelShiftIso

/-- info: 'SphericalRips.StackRel.stackRelIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.stackRelIso

/-- info: 'SphericalRips.StackRel.dStackIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.dStackIso

/-- info: 'SphericalRips.StackRel.stackHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.stackHomeo

/-- info: 'SphericalRips.StackRel.stackPairIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.stackPairIso

/-- info: 'SphericalRips.StackRel.conj_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.conj_mem_iff

/-- info: 'SphericalRips.StackRel.tEquiv_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.tEquiv_rot

/-- info: 'SphericalRips.StackRel.tLin_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.tLin_mem

/-- info: 'SphericalRips.StackRel.card_attGrp_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.card_attGrp_stack

/-- info: 'SphericalRips.StackRel.hOneAqEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.hOneAqEquiv

/-- info: 'SphericalRips.StackRel.card_SpinC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.card_SpinC3

/-- info: 'SphericalRips.StackRel.isCyclic_SpinC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.isCyclic_SpinC3

/-- info: 'SphericalRips.StackRel.isZero_Aq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.isZero_Aq_two

/-- info: 'SphericalRips.StackRel.Aq_three_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.Aq_three_equiv

/-- info: 'SphericalRips.StackRel.isZero_Aq_of_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackRel.isZero_Aq_of_four_le

end StackRel

/-! ## The marked lift (modules `RipsMarkLift*`): Section `sec:marked`, first steps of
Theorem `thm:marked`. The lift `L_a` of circle laws to laws on `S²` with a marked apex at the
pole (balanced, pair bound `-a` between apex and ring, key-compatible, jointly continuous in the
lift parameter, equivariant for the rotations about the pole), its associated map on
`SO(3) ×_K B_N(θ)`, the Hausdorff property of associated bundles, and the passage from fibre
attachments to attachments of associated disk bundles. -/

section RipsMarkLiftAudit

open SphericalRips.MarkLift SphericalRips.Law SphericalRips.AttHom SphericalRips.CircLaw
open SphericalRips.ModelHom (K SO3 Bun)

-- The lifted configuration: apex–ring inner product `-a`, ring–ring `a² + (1 - a²)⟪y, y'⟫`.
example (a : ℝ) (y : Eu 2) : ⟪apexPt, ringPt a y⟫ = -a := inner_apexPt_ringPt y
example {a : ℝ} (ha : a ^ 2 ≤ 1) (y y' : Eu 2) :
    ⟪ringPt a y, ringPt a y'⟫ = a ^ 2 + (1 - a ^ 2) * ⟪y, y'⟫ := inner_ringPt ha y y'

-- The key of the lift is a function of the key of the ring.
example {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (z : (Fin N → Eu 2) × (Fin N → ℝ)) :
    lawKey (liftTup a z.1, liftW a z.2) = liftKey a (lawKey z) := lawKey_lift ha z

-- Equivariance of the marked lift on law spaces.
example {N : ℕ} {α α' a₀ a₁ : ℝ} {C : Finset (Eu 2) → Prop} {C' : Finset (Eu 3) → Prop}
    [RotInv 2 C] [RotInv 3 C'] (hD : LiftData N α α' a₀ a₁ C C') (a : Set.Icc a₀ a₁) (k : K)
    (q : BLaw 2 N α C) : liftB hD (a, k • q) = rotB (kS k) (liftB hD (a, q)) :=
  liftB_kSmul hD a k q

-- `SO(3) ×_K T` is Hausdorff.
example {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] [T2Space T] :
    T2Space (Bun T) := t2Space_bun

#check @isAttachment_bun

/-- info: 'SphericalRips.MarkLift.lawKey_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lawKey_lift
/-- info: 'SphericalRips.MarkLift.isBal_liftW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isBal_liftW
/-- info: 'SphericalRips.MarkLift.liftTup_mem_bandTup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftTup_mem_bandTup
/-- info: 'SphericalRips.MarkLift.liftB_kSmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftB_kSmul
/-- info: 'SphericalRips.MarkLift.liftB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftB
/-- info: 'SphericalRips.MarkLift.bunLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bunLift
/-- info: 'SphericalRips.MarkLift.t2Space_bun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2Space_bun
/-- info: 'SphericalRips.MarkLift.isAttachment_bun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isAttachment_bun

end RipsMarkLiftAudit

/-! ## The circle law spaces `T_p = C_N(u_p)` right of `u_p` (module `RipsCircRight`):
Proposition `prop:circle`(3). For odd `p ≥ 5` and `N ≥ p`, `C_N(u_p)` has the homotopy type of a
CW complex, Corollary `cor:rightplateau` holds for the circle at the rigid bound `u_p` (the regular
`p`-gon), `|VR(S¹; r)| ≃ S¹ ∗ C_N(u_p)` for `u_p < r < u_{p+2}`, and `T_p` is path-connected with
the integral homology of `S^{p-2}`; this supplies the fibre data of the models `W_p`. -/

section CircRightAudit

open SphericalRips.CircLaw SphericalRips.Law SphericalRips.ModelHom
open SphericalRips.Attach (TLaw)
open scoped ContinuousMap

-- `C_N(u_p)` has CW type.
example {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) :
    TauCeti.CWType (BLaw 2 N (-cos (uP p)) fun _ => True) := cwType_circ hp hp3 hN

-- The hypotheses of `cor:rightplateau` for the circle at `t = u_p`.
example {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : p ≤ N) :
    RightPlateauHyp 1 (uP p) (uP (p + 2) - uP p) N := rightPlateauHyp_circ hp hp5 hN

-- `|VR(S¹; r)| ≃ S¹ ∗ C_N(u_p)` for `u_p < r < u_{p+2}`.
example {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : p ≤ N) {r : ℝ} (h0 : 0 < r)
    (h1 : uP p < r) (h2 : r < uP (p + 2)) :
    Nonempty (Realization (vietorisRipsComplex (GeoSphere 1) r h0) ≃ₕ
      TopComb.QuotientJoin (TopComb.Examples.Sphere 1) (BLaw 2 N (-cos (uP p)) fun _ => True)) :=
  vr_circle_join hp hp5 hN h0 h1 h2

-- `prop:circle`(3): `T_p` has the integral homology of `S^{p-2}`.
example (p : ℕ) (hp : Odd p) (hp5 : 5 ≤ p) (N : ℕ) (hN : p ≤ N) :
    HasSphereHomology (TLaw 2 N (-cos (uP p))) (p - 2) := hasSphereHomology_circ p hp hp5 N hN

-- The inclusions `|VR(S¹; r)| ↪ |VR(S¹; r')|` for `u_p < r ≤ r' < u_{p+2}`.
example {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {r r' : ℝ} (h0 : 0 < r) (h0' : 0 < r')
    (h1 : uP p < r) (hrr : r ≤ r') (h2 : r' < uP (p + 2)) :
    ∃ e : Realization (vietorisRipsComplex (GeoSphere 1) r h0) ≃ₕ
        Realization (vietorisRipsComplex (GeoSphere 1) r' h0'),
      e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
        continuous_realizationMap _⟩ :=
  vr_circle_incl hp hp5 h0 h0' h1 hrr h2

-- The fibre of the model `W_p` is `T_p`.
example (p : ℕ) (hp : Odd p) (hp5 : 5 ≤ p) (N : ℕ) (hN : p ≤ N) :
    (wModelData_circ p hp hp5 N hN).T = TLaw 2 N (-cos (uP p)) := rfl

#check @vr_circle_incl

/-- info: 'SphericalRips.CircLaw.finrank_plane_polyM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finrank_plane_polyM
/-- info: 'SphericalRips.CircLaw.cwType_attSp_circ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cwType_attSp_circ
/-- info: 'SphericalRips.CircLaw.cwType_circ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cwType_circ
/-- info: 'SphericalRips.CircLaw.circle_right_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circle_right_gap
/-- info: 'SphericalRips.CircLaw.rightPlateauHyp_circ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rightPlateauHyp_circ
/-- info: 'SphericalRips.CircLaw.vr_circle_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vr_circle_join
/-- info: 'SphericalRips.CircLaw.vr_circle_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vr_circle_incl
/-- info: 'SphericalRips.CircLaw.circ_homology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circ_homology_sphere
/-- info: 'SphericalRips.CircLaw.hasSphereHomology_circ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasSphereHomology_circ
/-- info: 'SphericalRips.CircLaw.wModelData_circ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wModelData_circ

end CircRightAudit

/-! ## The circle attachment of associated bundles and the pentagonal triangle degree
(modules `RipsCircBunAtt*`): `prop:circle`(1) in the bundles `SO(3) ×_K (−)` of `sec:marked`,
and the proof of `prop:Wpmodels` for `p = 5`. For odd `p ≥ 3` and `p` labels,
`SO(3) ×_K C_p(u_p)` is obtained from the image of `SO(3) ×_K C^{(p)}_p(u_p)` by attaching
`SO(3) ×_{C_p} (P°_p, ∂P°_p)`; `|C_p|` divides `p`. For `p = 5` this gives `TriangleDegree` of
the pentagonal model data `wModelData_circ 5 … 5 …` with no hypothesis. -/

section CircBunAttAudit

open SphericalRips.CircBunAtt SphericalRips.CircLaw SphericalRips.Law SphericalRips.Attach
  SphericalRips.AttHom SphericalRips.MarkLift

-- The rotation group `C_p ⊆ K` of the regular `p`-gon, its action on `P°_p`, and its order.
example (p : ℕ) [NeZero p] : cGrp p = ((attGrp (polyM p)).comap kRot).map ModelHom.K.subtype :=
  rfl
example (p : ℕ) [NeZero p] : Nat.card (cGrp p) ∣ p := card_cGrp_dvd p
example (p : ℕ) [NeZero p] (hp : Odd p) : Odd (Nat.card (cGrp p)) := odd_card_cGrp p hp

-- The fibre map `φ v = law [1, v]` (unsplit, `p` labels).
example {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p)
    (v : Disk (pGauge (polyM_injective (p := p)))) :
    phiC hp hp3 v = lawD (polyM p) p (-cos (uP p)) (unsplit (card_zmod_le le_rfl)
      (attData_polyM hp hp3) (attMk _ _ _ (((1 : SOg 2), v) : SOg 2 × Disk _))) := rfl

-- The circle attachment of associated bundles.
example {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    IsAttachment (attSphere (cGrp p) (cRep p) (cRep_gauge p))
      (Set.range (ModelHom.Bun.map (forgetC : C(BLaw 2 p (-cos (uP p)) (NoPairCov p),
        TLaw 2 p (-cos (uP p)))) forgetC_kSmul_circ))
      (attBun (cGrp p) (cRep p) (cRep_gauge p) (cGrp_le_K p) (phiC hp hp3) (phiC_smul hp hp3)) :=
  isAttachment_circ hp hp3

-- The triangle degree of the pentagonal model, unconditionally.
example : S2Hom.TriangleDegree (wModelData_circ 5 (by decide) le_rfl 5 le_rfl) :=
  triangleDegree_five
#check @triangleDegree_five

/-- info: 'SphericalRips.CircBunAtt.circRot_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.circRot_surjective

/-- info: 'SphericalRips.CircBunAtt.kRot_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.kRot_surjective

/-- info: 'SphericalRips.CircBunAtt.eq_one_of_rot_kRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.eq_one_of_rot_kRot

/-- info: 'SphericalRips.CircBunAtt.card_dvd_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.card_dvd_of_free

/-- info: 'SphericalRips.CircBunAtt.card_cGrp_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.card_cGrp_dvd

/-- info: 'SphericalRips.CircBunAtt.odd_card_cGrp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.odd_card_cGrp

/-- info: 'SphericalRips.CircBunAtt.sum_fib_eq_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.sum_fib_eq_wt

/-- info: 'SphericalRips.CircBunAtt.lawD_unsplit_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.lawD_unsplit_merge

/-- info: 'SphericalRips.CircBunAtt.lawD_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.lawD_injOn

/-- info: 'SphericalRips.CircBunAtt.mem_SN_of_lawD_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.mem_SN_of_lawD_mem

/-- info: 'SphericalRips.CircBunAtt.phiC_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.phiC_smul

/-- info: 'SphericalRips.CircBunAtt.phiC_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.phiC_inj

/-- info: 'SphericalRips.CircBunAtt.phiC_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.phiC_cover

/-- info: 'SphericalRips.CircBunAtt.compactSpace_cDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.compactSpace_cDisk

/-- info: 'SphericalRips.CircBunAtt.isAttachment_circ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.isAttachment_circ

/-- info: 'SphericalRips.CircBunAtt.isIso_hs_orbitC3_triFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.isIso_hs_orbitC3_triFive

/-- info: 'SphericalRips.CircBunAtt.forgetC_triFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.forgetC_triFive

/-- info: 'SphericalRips.CircBunAtt.triangleDegree_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.CircBunAtt.triangleDegree_five

end CircBunAttAudit

/-! ## The marked lift in relative homology (modules `RipsMarkRel*`): Theorem `thm:marked`,
the relative step. For `p = 5, 7, 9` (with `p` circle labels and `p + 1` sphere labels) the marked
lift `Λ_p : M_p = SO(3) ×_K C_p(u_p) → B'_{p+1}(r_p)` is a map of pairs
`(M_p, M⁰_p) → (B'_{p+1}(r_p), B'⁰)` (pentagon-free laws for `p = 5`, `condSeven` for `p = 7`,
`condNine` inside `B'_{10}(r₉)` for `p = 9`) that maps `M_p ∖ M⁰_p` bijectively onto the
complement; both pairs are attachments of the same disk bundle `SO(3) ×_{C_p} (P°_p, ∂P°_p)`,
so `Λ_p` induces isomorphisms on relative singular homology in every degree. -/

section RipsMarkRelAudit

open SphericalRips.MarkRel SphericalRips.MarkLift SphericalRips.Law SphericalRips.AttHom
  SphericalRips.CircLaw SphericalRips.Marked SphericalRips.Attach
open SphericalRips.ModelHom (K SO3 Bun)

-- The spaces and maps of pairs.
example (p : ℕ) : M0 p = Set.range (Bun.map (forgetC : C(BLaw 2 p (-cos (uP p)) (NoPairCov p),
    TLaw 2 p (-cos (uP p)))) forgetC_kSmul) := rfl
example : B07 = Set.range (forgetC : BLaw 3 8 α7 condSeven → TLaw 3 8 α7) := rfl
example : B05 = Set.range (forgetC : BLaw 3 6 (αs 1) PentFreePts → TLaw 3 6 (αs 1)) := rfl
example : B09 = Set.range (forgetRel relCond_nonagon (N := 10)) := rfl
example (g : SO3) (t : Tp 7) :
    lam7 (Bun.mk g t) = rotB (soCast g) (liftB liftData_seven (aPt 7, t)) := rfl

-- The scale identity `a₅ = α*_2`.
example : aP 5 = αs 1 := aP_five_eq

-- The lifted conditions and the relative homeomorphism properties.
example : Set.MapsTo lam7 (M0 7) B07 := lam7_mapsTo
example : Set.InjOn lam9 (M0 9)ᶜ := lamOf_injOn liftData_nine (by decide) (by norm_num)

-- **Theorem `thm:marked`, relative form**, `p = 5, 7, 9`.
example (R : ModuleCat.{0} ℤ) (n : ℕ) :
    CategoryTheory.IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (Y := TopCat.of (TLaw 3 6 (αs 1))) (TopCat.ofHom lam5) lam5_mapsTo) R n) := isIso_lam5 R n
example (R : ModuleCat.{0} ℤ) (n : ℕ) :
    CategoryTheory.IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (Y := TopCat.of (TLaw 3 8 α7)) (TopCat.ofHom lam7) lam7_mapsTo) R n) := isIso_lam7 R n
example (R : ModuleCat.{0} ℤ) (n : ℕ) :
    CategoryTheory.IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (Y := TopCat.of (BLaw 3 10 α9 (NoPairCov 7))) (TopCat.ofHom lam9) lam9_mapsTo) R n) :=
  isIso_lam9 R n

#check @isIso_rel_of_attach

/-- info: 'SphericalRips.MarkRel.isIso_rel_of_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.isIso_rel_of_attach

/-- info: 'SphericalRips.MarkRel.noPairCov_liftSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.noPairCov_liftSet

/-- info: 'SphericalRips.MarkRel.noPairCov_seven_liftSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.noPairCov_seven_liftSet

/-- info: 'SphericalRips.MarkRel.pentFree_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.pentFree_lift

/-- info: 'SphericalRips.MarkRel.lamOf_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.lamOf_cover

/-- info: 'SphericalRips.MarkRel.lamOf_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.lamOf_injOn

/-- info: 'SphericalRips.MarkRel.aP_five_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.aP_five_eq

/-- info: 'SphericalRips.MarkRel.isIso_lam5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.isIso_lam5

/-- info: 'SphericalRips.MarkRel.isIso_lam7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.isIso_lam7

/-- info: 'SphericalRips.MarkRel.isIso_lam9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkRel.isIso_lam9

end RipsMarkRelAudit

/-! ## The marked ladders (modules `RipsMarkLadder*`): Theorem `thm:marked` in homology.
Homological pushout squares (the Barratt–Whitehead ladder of a map of pairs with relative
isomorphisms, the Mayer–Vietoris sequence of `W = M ∪^h_A Q₃`), the absolute comparisons and
parameter homotopies of the marked lifts, and the regular tetrahedron at `a = 1/3`. This discharges
`S2WIdent` and `S2WIdentFive` and proves `TetraGeneratesSeven`. -/

section RipsMarkLadderAudit

-- The identification of `Y^{(5)}`, `Y^{(7)}`, `Y^{(9)}_0` with the marked-apex models.
example : SphericalRips.S2Hom.S2WIdent := SphericalRips.MarkLadder.s2WIdent
example : SphericalRips.S2Hom.S2WIdentFive := SphericalRips.MarkLadder.s2WIdentFive

-- The models are those of the circle law spaces `T_p = C_p(u_p)`.
example : SphericalRips.S2Hom.WModelIdent SphericalRips.Marked.Y7
    (SphericalRips.CircLaw.wModelData_circ 7 (by decide) (by norm_num) 7 le_rfl) :=
  (SphericalRips.MarkLadder.markedLadder SphericalRips.MarkLadder.tetraSquare).ident7

-- The regular-tetrahedron class generates `H₃(B₈(r₇)) ≅ ℤ/4`.
example : SphericalRips.MarkLadder.TetraGeneratesSeven :=
  SphericalRips.MarkLadder.tetraGeneratesSeven
example : SphericalRips.MarkLadder.TetraGeneratesSeven =
    (Function.Surjective (SphericalRips.ModelHom.hs
        (_root_.TopCat.ofHom SphericalRips.MarkLadder.tetraSeven) 3).hom ∧
      Nonempty (SphericalRips.ModelHom.HS
        (_root_.TopCat.of (SphericalRips.Law.BLaw 3 8 SphericalRips.Marked.α7 fun _ => True)) 3 ≃+
          ZMod 4)) := rfl

-- The comparison of homological pushouts of the same diagram.
#check @SphericalRips.MarkLadder.IsPushSq.nonempty_iso

/-- info: 'SphericalRips.MarkLadder.isPushSq_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.isPushSq_pair

/-- info: 'SphericalRips.MarkLadder.isPushSq_dmc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.isPushSq_dmc

/-- info: 'SphericalRips.MarkLadder.IsPushSq.nonempty_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.IsPushSq.nonempty_iso

/-- info: 'SphericalRips.MarkLadder.nonempty_iso_wmodel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.nonempty_iso_wmodel

/-- info: 'SphericalRips.MarkLadder.sq_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.sq_seven

/-- info: 'SphericalRips.MarkLadder.sq_nine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.sq_nine

/-- info: 'SphericalRips.MarkLadder.tetraSquare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.tetraSquare

/-- info: 'SphericalRips.MarkLadder.s2WIdent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.s2WIdent

/-- info: 'SphericalRips.MarkLadder.s2WIdentFive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.s2WIdentFive

/-- info: 'SphericalRips.MarkLadder.tetraGeneratesSeven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.MarkLadder.tetraGeneratesSeven

end RipsMarkLadderAudit

section RipsSweepAudit

open SphericalRips.Sweep SphericalRips.ModelHom

-- The sweep and the relative sweep: `act_* (x × κ)`.
example {X T : Type} [TopologicalSpace X] [TopologicalSpace T] (κ : HAbs T 1)
    (act : C(X × T, X)) (p : ℕ) (x : HAbs X p) :
    sweep κ act p x = (absMap act (p + 1)).hom (crossK κ p x) := rfl
example {X T : Type} [TopologicalSpace X] [TopologicalSpace T] (κ : HAbs T 1)
    (act : C(X × T, X)) (B : Set X) (hB : Set.MapsTo act (Prod.fst ⁻¹' B) B) (p : ℕ)
    (x : HRel B p) :
    sweepRel κ act B hB p x = (relMap act hB (p + 1)).hom (crossRelK κ B p x) := rfl

-- The rotations about the pole, their class, and the actions.
example : kClass = kEquiv.symm 1 := rfl
example (g : SO3) (k : K) : actG (g, k) = (k : SO3) * g := rfl
example (q : Q3) (k : K) : actQ (q, k) = (k : SO3) • q := rfl
example (g : SO3) : psiC g = QuotientGroup.mk (g * rv⁻¹ : SO3) := rfl
example (k : K) : cqMap (QuotientGroup.mk k) = psiC k := rfl
example : CQ = Set.range cqMap := rfl
example : yTwo = (relMap sec mapsTo_sec 2).hom wGen := rfl

-- The section disk `σ(a + i b)`: the rotation of the unit quaternion `(a, b, c, 0)` with
-- `c = √(1 - a² - b²)`; the circle `K` and its class.
example (z : ℂ) : normC z = ‖z‖ := rfl
example (a b c : ℝ) : secMat a b c =
    !![1 - 2 * c ^ 2, 2 * b * c, 2 * a * c; 2 * b * c, 1 - 2 * b ^ 2, -(2 * a * b);
      -(2 * a * c), 2 * a * b, 1 - 2 * b ^ 2 - 2 * c ^ 2] := rfl
example (z : ℂ) : cOf z = Real.sqrt (1 - Complex.normSq z) := rfl
example (z : D2) :
    ((sec z : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) = secMat z.1.re z.1.im (cOf z.1) := rfl
example (z : Circle) : ((kHomeo z : K) : SO3) = rotAbout z := rfl
example : kEquiv = ((hsIso kHomeo 1).symm ≪≫ Circle.singularHomologyOneIso Rz).toLinearEquiv :=
  rfl
example : genQ = HThreeQIso.symm 1 := rfl
example : HThreeQIso = TopComb.CriticalSphere.rotationQuotientTopHomologyLinearEquiv 2 := rfl
example : (relπ (K : Set SO3) 3).hom genG =
    sweepRel kClass actG (K : Set SO3) mapsTo_actG 2 yTwo := relπ_genG

-- The section disk: its sweep generates `H₃(SO(3), K)`, and its boundary is even.
example : Submodule.span ℤ {sweepRel kClass actG (K : Set SO3) mapsTo_actG 2 yTwo} = ⊤ :=
  span_sweepRel_yTwo
example : ∃ b : HS (TopCat.of K) 1,
    ((TopPair.ofSubset (X := TopCat.of SO3) (K : Set SO3)).singularHomologyδ Rz 2 1 rfl).hom
      yTwo = (2 : ℤ) • b := exists_δ_yTwo_eq_two_smul

-- The covering `SO(3) → Q₃` has degree `±12`.
example : ∃ s : ℤ, (s = 12 ∨ s = -12) ∧ (hs (TopCat.ofHom psiC) 3).hom genG = s • genQ :=
  psiQ_HThree

-- **The relative sweep on `(Q₃, C_Q)` is `±6 [Q₃]`**, a step of an elementary proof of
-- `prop:sweep` (not the manuscript's).
example : ∃ (g : HRel CQ 2) (c : ℤ), (c = 6 ∨ c = -6) ∧
    sweepRel kClass actQ CQ mapsTo_actQ 2 g = (relπ CQ 3).hom (c • genQ) := sweepQ_eq

#check @sweepQ_eq

/-- info: 'SphericalRips.Sweep.sweepRel_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.sweepRel_naturality

/-- info: 'SphericalRips.Sweep.sweepRel_relπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.sweepRel_relπ

/-- info: 'SphericalRips.Sweep.sweep_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.sweep_naturality

/-- info: 'SphericalRips.Sweep.sweepRel_relMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.sweepRel_relMap

/-- info: 'SphericalRips.Sweep.crossRelK_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.crossRelK_naturality

/-- info: 'SphericalRips.Sweep.crossRelK_relπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.crossRelK_relπ

/-- info: 'SphericalRips.Sweep.isIso_relMap_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.isIso_relMap_psi

/-- info: 'SphericalRips.Sweep.span_crossRelK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.span_crossRelK

/-- info: 'SphericalRips.Sweep.span_sweepRel_yTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.span_sweepRel_yTwo

/-- info: 'SphericalRips.Sweep.eq_zsmul_genG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.eq_zsmul_genG

/-- info: 'SphericalRips.Sweep.genG_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.genG_ne_zero

/-- info: 'SphericalRips.Sweep.relπ_genG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.relπ_genG

/-- info: 'SphericalRips.Sweep.hs_sqMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.hs_sqMap

/-- info: 'SphericalRips.Sweep.exists_δ_yTwo_eq_two_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.exists_δ_yTwo_eq_two_smul

/-- info: 'SphericalRips.Sweep.cqMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.cqMap_injective

/-- info: 'SphericalRips.Sweep.isZero_CQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.isZero_CQ

/-- info: 'SphericalRips.Sweep.psiQ_HThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.psiQ_HThree

/-- info: 'SphericalRips.Sweep.exists_two_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.exists_two_smul_eq

/-- info: 'SphericalRips.Sweep.eq_of_two_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.eq_of_two_smul_eq

/-- info: 'SphericalRips.Sweep.sweepQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.Sweep.sweepQ_eq

end RipsSweepAudit

section S2Final

open CategoryTheory CategoryTheory.Limits TopComb TopComb.CriticalSphere SphericalRips.Attach
  SphericalRips.Law SphericalRips.Marked SphericalRips.Conn SphericalRips.ModelHom
  SphericalRips.S2Hom
open scoped ContinuousMap

-- The S² results with the proved inputs substituted (module `RipsS2Final`). Here the full
-- `prop:Y9hom` and row 4 of `tab:homology` in degrees 1 to 7 and its connectivity are stated from
-- `StackSphereBoundary` (`prop:stacksphere`) and `RotationSweepOrderTwo` (`prop:sweep`); both are
-- proved (sections `StackSphereTransport`, `RipsSweepLawAudit`) and substituted in section
-- `MainS2`.
example (n : ℕ) (t : ℝ) : Small.SphereTypeUpTo n t = ∀ (r : ℝ) (hr : 0 < r), r ≤ t →
    Nonempty ((vietorisRipsComplex (GeoSphere n) r hr).Realization ≃ₕ Examples.Sphere n) := rfl

-- The rows of `tab:homology`, field by field.
example (X : Type) [TopologicalSpace X] : RowOne X ↔
    conn X = (((3 : ℕ) : ℤ) : WithTop ℤ) ∧ Nonempty (Hz X 4 ≃+ ZMod 3) ∧
      Nonempty (Hz X 6 ≃+ ℤ) ∧ ∀ j, 1 ≤ j → j ≠ 4 → j ≠ 6 → IsZero (Hz X j) :=
  ⟨fun h ↦ ⟨h.conn, h.four, h.six, h.zero⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩
example (X : Type) [TopologicalSpace X] : RowTwo X ↔
    conn X = (((4 : ℕ) : ℤ) : WithTop ℤ) ∧ Nonempty (Hz X 5 ≃+ ℤ) ∧
      Nonempty (Hz X 6 ≃+ ℤ × ZMod 2) ∧ Nonempty (Hz X 8 ≃+ ℤ) ∧
      ∀ j, 1 ≤ j → j ≠ 5 → j ≠ 6 → j ≠ 8 → IsZero (Hz X j) :=
  ⟨fun h ↦ ⟨h.conn, h.five, h.six, h.eight, h.zero⟩, fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩⟩
example (X : Type) [TopologicalSpace X] : RowThree X ↔
    conn X = (((4 : ℕ) : ℤ) : WithTop ℤ) ∧ Nonempty (Hz X 5 ≃+ ℤ) ∧
      Nonempty (Hz X 6 ≃+ ZMod 4) ∧ Nonempty (Hz X 8 ≃+ ℤ) ∧ Nonempty (Hz X 10 ≃+ ℤ) ∧
      ∀ j, 1 ≤ j → j ≠ 5 → j ≠ 6 → j ≠ 8 → j ≠ 10 → IsZero (Hz X j) :=
  ⟨fun h ↦ ⟨h.conn, h.five, h.six, h.eight, h.ten, h.zero⟩,
    fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩⟩
example (X : Type) [TopologicalSpace X] : RowFour X ↔
    conn X = (((5 : ℕ) : ℤ) : WithTop ℤ) ∧ Nonempty (Hz X 6 ≃+ ZMod 2) ∧
      Nonempty (Hz X 7 ≃+ ZMod 3) ∧ Nonempty (Hz X 9 ≃+ ℤ) ∧ Nonempty (Hz X 10 ≃+ ℤ) ∧
      Nonempty (Hz X 12 ≃+ ℤ) ∧
      ∀ j, 1 ≤ j → j ≠ 6 → j ≠ 7 → j ≠ 9 → j ≠ 10 → j ≠ 12 → IsZero (Hz X j) :=
  ⟨fun h ↦ ⟨h.conn, h.six, h.seven, h.nine, h.ten, h.twelve, h.zero⟩,
    fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩
example (X : Type) [TopologicalSpace X] : RowFourHigh X ↔
    Nonempty (Hz X 9 ≃+ ℤ) ∧ Nonempty (Hz X 10 ≃+ ℤ) ∧ Nonempty (Hz X 12 ≃+ ℤ) ∧
      ∀ j, 8 ≤ j → j ≠ 9 → j ≠ 10 → j ≠ 12 → IsZero (Hz X j) :=
  ⟨fun h ↦ ⟨h.nine, h.ten, h.twelve, h.zero⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

-- Theorem `thm:main-s2`: the homotopy type of `VR(S²; r)` changes exactly at `r₃, r₅, r₇, r₉`.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
            (vietorisRipsComplex (GeoSphere 2) s hs).Realization) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) :=
  thm_main_s2_changes_uncond

-- Theorem `thm:main-s2` as stated in the manuscript, with `VR(S²; r) ≃ S²` on `(0, r₃]`, the
-- types on the four intervals and the table.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      Small.SphereTypeUpTo 2 (rP 3) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) (Yd (k := 1) le_rfl))) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) Y7)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) Y9)) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
            (vietorisRipsComplex (GeoSphere 2) s hs).Realization) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        RowOne (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        RowTwo (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        RowThree (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFourHigh (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (StackSphereBoundary → RotationSweepOrderTwo →
        ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
          RowFour (vietorisRipsComplex (GeoSphere 2) r h0).Realization) :=
  thm_main_s2

-- Table `tab:homology`: rows 1 to 3, and row 4 in degrees `≥ 8`, with no hypothesis.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        RowOne (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 9 →
        conn (vietorisRipsComplex (GeoSphere 2) r h0).Realization =
          (((4 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        RowTwo (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        RowThree (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFourHigh (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (StackSphereBoundary → RotationSweepOrderTwo →
        ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
          RowFour (vietorisRipsComplex (GeoSphere 2) r h0).Realization) :=
  thm_main_s2_table_uncond

-- Proposition `prop:Wpmodels`.
example : Nonempty (Hz Y5 3 ≃+ ℤ × ZMod 2) := Y5_homology_three_uncond
example :
    IsZero (Hz Y5 1) ∧ Nonempty (Hz Y5 2 ≃+ ℤ) ∧ IsZero (Hz Y5 4) ∧
      Nonempty (Hz Y5 5 ≃+ ℤ) ∧ ∀ k, 6 ≤ k → IsZero (Hz Y5 k) :=
  Y5_homology_uncond
example :
    IsZero (Hz Y7 1) ∧ Nonempty (Hz Y7 2 ≃+ ℤ) ∧ Nonempty (Hz Y7 3 ≃+ ZMod 4) ∧
      IsZero (Hz Y7 4) ∧ Nonempty (Hz Y7 5 ≃+ ℤ) ∧ IsZero (Hz Y7 6) ∧
      Nonempty (Hz Y7 7 ≃+ ℤ) ∧ ∀ k, 8 ≤ k → IsZero (Hz Y7 k) :=
  Y7_homology_uncond
example :
    IsZero (Hz Y9zero 1) ∧ Nonempty (Hz Y9zero 2 ≃+ ℤ) ∧ Nonempty (Hz Y9zero 3 ≃+ ZMod 4) ∧
      IsZero (Hz Y9zero 4) ∧ IsZero (Hz Y9zero 5) ∧ IsZero (Hz Y9zero 6) ∧
      Nonempty (Hz Y9zero 7 ≃+ ℤ) ∧ IsZero (Hz Y9zero 8) ∧ Nonempty (Hz Y9zero 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9zero k) :=
  Y9zero_homology_uncond

-- Proposition `prop:Y9hom`: degrees `≥ 5` with no hypothesis; in full, from `prop:stacksphere`
-- and `prop:sweep`.
example :
    IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧ Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧
      Nonempty (Hz Y9 9 ≃+ ℤ) ∧ ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology_high_uncond
example (hB : StackSphereBoundary) (hS : RotationSweepOrderTwo) :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology_of_sweep hB hS

/-- info: 'SphericalRips.S2Hom.thm_main_s2_changes_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2_changes_uncond

/-- info: 'SphericalRips.S2Hom.thm_main_s2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2

/-- info: 'SphericalRips.S2Hom.thm_main_s2_table_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2_table_uncond

/-- info: 'SphericalRips.S2Hom.Y5_homology_three_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y5_homology_three_uncond

/-- info: 'SphericalRips.S2Hom.Y5_homology_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y5_homology_uncond

/-- info: 'SphericalRips.S2Hom.Y7_homology_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y7_homology_uncond

/-- info: 'SphericalRips.S2Hom.Y9zero_homology_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9zero_homology_uncond

/-- info: 'SphericalRips.S2Hom.Y9_homology_high_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_homology_high_uncond

/-- info: 'SphericalRips.S2Hom.Y9_homology_of_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_homology_of_sweep

end S2Final

section StackSphereTransport

/-! ### Proposition `prop:stacksphere`, homology transport: `∂₃` of the stack attachment is
bijective (modules `RipsStackTrans{Y,Disk,Pair,Facet,Loc,Hom}`) -/

open CategoryTheory Module SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom
open SphericalRips.Marked SphericalRips.S2Hom SphericalRips.StackTrans

example : StackSphereBoundary = Function.Bijective (δMap 2) := rfl

example : stackSphereClass = ContinuousMap.singularHomologyMap ℤ 2 sphLaw bdryGenS := rfl

example : BB = BLaw 3 10 α9 condNine := rfl

example : BBzero = Set.range cond9 := rfl

example : B5 = TLaw 3 10 (αs 1) := rfl

example : Kset = {w : Sph | ∀ k, Wt w (StackSphere.vS k) = 0 →
    ∃ I, I ≠ StackSphere.vS k ∧ Wt w I = 0} := rfl

example : StackSphereBoundary := stackSphereBoundary

example : ∀ x : Conn.Hz BB 2, ∃ k : ℤ, x = k • stackSphereClass := stackSphere_generator

example (h : ∀ x : Conn.Hz BB 2, ∃ k : ℤ, x = k • stackSphereClass) : StackSphereBoundary :=
  stackSphereBoundary_of h

example {N : ℕ} {x : Fin N → Eu 3} (hx : x ∈ bandTup 3 (Fin N) α9)
    (hpf : PentFreePts (Finset.univ.image x)) : condNine (Finset.univ.image x) :=
  pentFree_condNine hx hpf

example : IsIso (TopPair.singularHomologyMap pairMapI Rz 2) := isIso_pairMapI

example (n : ℕ) : IsIso (TopPair.singularHomologyMap pairMapA Rz n) := isIso_pairMapA n

example : ∃ (e : Conn.Hz B5 2 ≃+ ℤ) (φ : Hr pair5 2),
    (∀ k : ℤ, k • φ = 0 → k = 0) ∧
    (∀ y, pair5.singularHomologyπ Rz 2 y = (3 * e y) • φ) ∧
    (∀ ψ : Hr pair5 2, (JY (TopPair.singularHomologyMap pairMapA Rz 2 ψ) = 1 ∨
      JY (TopPair.singularHomologyMap pairMapA Rz 2 ψ) = -1) → ψ = φ ∨ ψ = -φ) :=
  exists_j5

example : ∃ ε : Fin 3 → ℤ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
    PK.singularHomologyπ Rz 2 bdryGenS =
      ∑ k, ε k • TopPair.singularHomologyMap (hkK k) Rz 2 g0 := exists_decomp

example (k : Fin 3) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    TopPair.singularHomologyMap sigmaK Rz 2 (TopPair.singularHomologyMap (hkK k) Rz 2 g0) =
      e • TopPair.singularHomologyMap pairMapI Rz 2 φ5 := facet_class k

example (k : Fin 3) : Set.range (hk k) = Fk k := range_hk k

example (k : Fin 3) : PolyFrame (xk k) Bk1 Bk2 5 := polyFrame_xk k

#check @SphericalRips.StackTrans.stackSphereBoundary
/-- info: 'SphericalRips.StackTrans.stackSphereBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.stackSphereBoundary

/-- info: 'SphericalRips.StackTrans.stackSphere_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.stackSphere_generator

/-- info: 'SphericalRips.StackTrans.stackSphereBoundary_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.stackSphereBoundary_of

/-- info: 'SphericalRips.StackTrans.δ_bijective_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.δ_bijective_of

/-- info: 'SphericalRips.StackTrans.pentFree_condNine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.pentFree_condNine

/-- info: 'SphericalRips.StackTrans.isIso_pairMapI' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.isIso_pairMapI

/-- info: 'SphericalRips.StackTrans.isIso_pairMapA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.isIso_pairMapA

/-- info: 'SphericalRips.StackTrans.ιmap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.ιmap_bijective

/-- info: 'SphericalRips.StackTrans.exists_j5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.exists_j5

/-- info: 'SphericalRips.StackTrans.exists_decomp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.exists_decomp

/-- info: 'SphericalRips.StackTrans.facet_class' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.facet_class

/-- info: 'SphericalRips.StackTrans.pyr_class' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.pyr_class

/-- info: 'SphericalRips.StackTrans.isIso_KN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.isIso_KN

/-- info: 'SphericalRips.StackTrans.isIso_hkA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.isIso_hkA

/-- info: 'SphericalRips.StackTrans.isIso_hkP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.isIso_hkP

/-- info: 'SphericalRips.StackTrans.eq_of_images' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.eq_of_images

/-- info: 'SphericalRips.StackTrans.range_hk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.range_hk

/-- info: 'SphericalRips.StackTrans.contractibleSpace_compl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.contractibleSpace_compl

/-- info: 'SphericalRips.StackTrans.continuous_rhoW' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.continuous_rhoW

/-- info: 'SphericalRips.StackTrans.exists_polyMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.exists_polyMap_eq

/-- info: 'SphericalRips.StackTrans.continuous_polyMap_fam' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.continuous_polyMap_fam

/-- info: 'SphericalRips.StackTrans.polyMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.polyMap_injective

/-- info: 'SphericalRips.StackTrans.frameL_poly_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.StackTrans.frameL_poly_injective

end StackSphereTransport

section RipsSweepLawAudit

open SphericalRips.SweepLaw SphericalRips.Sweep SphericalRips.ModelHom SphericalRips.S2Hom
open SphericalRips.MarkLadder SphericalRips.StackTrans SphericalRips.Law

-- The pole subspace `K_B = L_{[1/3, a₇]}(T₃) ∪ L_{a₇}(T₇)` of `B₈(r₇)` and the action of `K`.
example : KB = Set.range cylMap ∪ Set.range topMap := rfl
example (x : B7) (k : K) : actB (x, k) = CircLaw.rotB (MarkLift.kS k) x := rfl
example (x : BB) (k : K) : actBB (x, k) = CircLaw.rotB (MarkLift.kS k) x := rfl
example : tetClass = (hs (TopCat.ofHom tetraSeven) 3).hom genQ := rfl

-- `H₁(K_B) = H₃(K_B) = 0`; `j : (Q₃, C_Q) → (B₇, K_B)` is a `K`-map of pairs.
example {k : ℕ} (hk0 : k ≠ 0) (hk5 : k ≠ 5) :
    CategoryTheory.Limits.IsZero (HS (TopCat.of KB) k) := isZero_KB hk0 hk5
example : Set.MapsTo tetraSeven CQ KB := mapsTo_tetraSeven_CQ
example (q : ModelHom.Q3) (k : K) : tetraSeven (actQ (q, k)) = actB (tetraSeven q, k) :=
  tetraSeven_actQ q k

-- The sweep on `B₈(r₇)` takes the value `2 j_*[Q₃] ≠ 0`.
example : ∃ y : HAbs B7 2, sweep kClass actB 2 y = (2 : ℤ) • tetClass := sweep_seven_eq_two
example : (4 : ℤ) • tetClass = 0 ∧ (2 : ℤ) • tetClass ≠ 0 := tetClass_spec

-- Transport to `𝓑` by the equivariant map `B₇ → 𝓑`; the sweep of the stack sphere class.
example (x : B7) (k : K) : bNineRaw (actB (x, k)) = actBB (bNineRaw x, k) := bNineRaw_actB x k
example : sClass = stackSphereClass := rfl
example : sweep kClass actBB 2 sClass ≠ 0 := sweep_stackSphereClass_ne_zero

-- The boundary of the swept fibre, and **`prop:sweep`**.
example : ∃ z : stackRel 4,
    δMap 3 z = (hs (TopCat.ofHom toSub) 3).hom (sweep kClass actBB 2 sClass) := δMap_three_swept
example : RotationSweepOrderTwo := rotationSweepOrderTwo

#check @rotationSweepOrderTwo

/-- info: 'SphericalRips.SweepLaw.isZero_KB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.isZero_KB

/-- info: 'SphericalRips.SweepLaw.mapsTo_actB_KB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.mapsTo_actB_KB

/-- info: 'SphericalRips.SweepLaw.tetraSeven_actQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.tetraSeven_actQ

/-- info: 'SphericalRips.SweepLaw.mapsTo_tetraSeven_CQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.mapsTo_tetraSeven_CQ

/-- info: 'SphericalRips.SweepLaw.parK_liftKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.parK_liftKey

/-- info: 'SphericalRips.SweepLaw.liftKey_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.liftKey_injective

/-- info: 'SphericalRips.SweepLaw.homotopy_KB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.homotopy_KB

/-- info: 'SphericalRips.SweepLaw.exists_sweep_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.exists_sweep_seven

/-- info: 'SphericalRips.SweepLaw.tetClass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.tetClass_spec

/-- info: 'SphericalRips.SweepLaw.sweep_seven_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.sweep_seven_eq_two

/-- info: 'SphericalRips.SweepLaw.sweep_seven_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.sweep_seven_ne_zero

/-- info: 'SphericalRips.SweepLaw.bNineRaw_actB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.bNineRaw_actB

/-- info: 'SphericalRips.SweepLaw.sweep_nine_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.sweep_nine_ne_zero

/-- info: 'SphericalRips.SweepLaw.sweep_stackSphereClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.sweep_stackSphereClass_ne_zero

/-- info: 'SphericalRips.SweepLaw.lawCStack_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.lawCStack_rot

/-- info: 'SphericalRips.SweepLaw.crossK_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.crossK_naturality

/-- info: 'SphericalRips.SweepLaw.swSnd_eSph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.swSnd_eSph

/-- info: 'SphericalRips.SweepLaw.isZero_diskK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.isZero_diskK

/-- info: 'SphericalRips.SweepLaw.toSub_injective_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.toSub_injective_three

/-- info: 'SphericalRips.SweepLaw.δMap_three_swept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.δMap_three_swept

/-- info: 'SphericalRips.SweepLaw.exists_δMap_three_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.exists_δMap_three_ne_zero

/-- info: 'SphericalRips.SweepLaw.rotationSweepOrderTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.SweepLaw.rotationSweepOrderTwo

end RipsSweepLawAudit

section MainS2

open CategoryTheory CategoryTheory.Limits TopComb TopComb.CriticalSphere SphericalRips.Attach
  SphericalRips.Law SphericalRips.Marked SphericalRips.Conn SphericalRips.ModelHom
  SphericalRips.S2Hom
open scoped ContinuousMap

-- Theorem `thm:main-s2` (Theorem 5) and Table `tab:homology` with no hypothesis (module
-- `RipsMainS2`): the propositions `StackSphereBoundary` (`prop:stacksphere`) and
-- `RotationSweepOrderTwo` (`prop:sweep`) are proved and substituted.
example : StackSphereBoundary = Function.Bijective (δMap 2) := rfl
example : RotationSweepOrderTwo = (Nat.card (δMap 3).range = 2) := rfl

-- Proposition `prop:stacksphere`: `[∂P_s]` generates `H₂(𝓑)`, `H₂(Y^{(9)}_0) ≅ ℤ` is generated by
-- the boundary class of the fibre generator, and `∂₃` is bijective.
example :
    (∀ x : Hz StackTrans.BB 2, ∃ k : ℤ, x = k • StackTrans.stackSphereClass) ∧
      Nonempty (Hz Y9zero 2 ≃+ ℤ) ∧
      (∀ y : Hz Y9zero 2, ∃ k : ℤ, y = k • (subEquiv 2).symm StackTrans.bdryClassS) ∧
      StackSphereBoundary :=
  prop_stacksphere

-- Proposition `prop:sweep`, in the form used for `prop:Y9hom`.
example : RotationSweepOrderTwo := prop_sweep

-- Proposition `prop:Y9hom` with no hypothesis.
example :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology_uncond

-- Table `tab:homology`: all four rows, in all degrees, with the connectivities.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        RowOne (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 9 →
        conn (vietorisRipsComplex (GeoSphere 2) r h0).Realization =
          (((4 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        RowTwo (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        RowThree (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFourHigh (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFour (vietorisRipsComplex (GeoSphere 2) r h0).Realization) :=
  thm_main_s2_table_full

-- Theorem `thm:main-s2` in full: `VR(S²; r) ≃ S²` on `(0, r₃]`, the types on the four intervals
-- after `r₃, r₅, r₇, r₉`, the changes exactly at these scales, and the four rows of the table.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      Small.SphereTypeUpTo 2 (rP 3) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) (Yd (k := 1) le_rfl))) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) Y7)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) Y9)) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
            (vietorisRipsComplex (GeoSphere 2) s hs).Realization) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        RowOne (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        RowTwo (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        RowThree (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFourHigh (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFour (vietorisRipsComplex (GeoSphere 2) r h0).Realization) :=
  thm_main_s2_full

-- Theorem 5 of the introduction: the same statement.
example :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      Small.SphereTypeUpTo 2 (rP 3) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) (Yd (k := 1) le_rfl))) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) Y7)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (Examples.Sphere 2) Y9)) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty ((vietorisRipsComplex (GeoSphere 2) r hr).Realization ≃ₕ
            (vietorisRipsComplex (GeoSphere 2) s hs).Realization) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        RowOne (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        RowTwo (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        RowThree (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFourHigh (vietorisRipsComplex (GeoSphere 2) r h0).Realization) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFour (vietorisRipsComplex (GeoSphere 2) r h0).Realization) :=
  theorem5

#check @SphericalRips.theorem5
#check @SphericalRips.S2Hom.thm_main_s2_full
#check @SphericalRips.S2Hom.thm_main_s2_table_full

/-- info: 'SphericalRips.S2Hom.prop_stacksphere' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.prop_stacksphere

/-- info: 'SphericalRips.S2Hom.prop_sweep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.prop_sweep

/-- info: 'SphericalRips.S2Hom.Y9_homology_uncond' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.Y9_homology_uncond

/-- info: 'SphericalRips.S2Hom.thm_main_s2_table_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2_table_full

/-- info: 'SphericalRips.S2Hom.thm_main_s2_full' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.S2Hom.thm_main_s2_full

/-- info: 'SphericalRips.theorem5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.theorem5

end MainS2
