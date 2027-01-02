import SphericalRips.RipsFinal
import SphericalRips.RipsCardinalEqStack

/-!
# Final audit of the spherical Rips formalization

Statement pins for every headline theorem of the `Rips*` modules, grouped by the numbered
statements of the manuscript (`SphericalRips.tex`), and `#guard_msgs`-checked
`#print axioms` for each of them. Every pin is an `example` whose statement is copied from the
theorem and which is proved by the theorem itself, so any change of a statement breaks the
build. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

The named propositions that appear as hypotheses are pinned by `rfl` below: `MWCriterion n`
((MW1) with (MW2), cited from Mémoli–Wang; used only by `first_plateau_inclusion`)
(proved: `mwCriterion`; hypothesis-free forms `_uncond`) and
`HasPolarPartition` (the polar area partition of Section `sec:s2stat`; used only by the
cardinality bound and the first step of its equality case). `PentagonBound` and
`PentagonEquality` are theorems (`pentagonBound`, `pentagonEquality`).
-/

open Real Finset SphericalRips TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace Matrix Topology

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


/-! ## Scales (Section `subsec:lifts`, Section `sec:s2stat`) -/

-- `zeta_lt_rStar_lt_zeta_pred` (RipsScales)
example {n : ℕ} (hn : 2 ≤ n) :
    zeta n < rStar n ∧ rStar n < zeta (n - 1) :=
  zeta_lt_rStar_lt_zeta_pred (n := n) (hn := hn)

-- `cos_rStar` (RipsScales)
example {n : ℕ} (hn : 1 ≤ n) : cos (rStar n) = -alphaStar n :=
  cos_rStar (n := n) (hn := hn)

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

/-! ## Lemma `lem:norm` (no small circuits) -/

-- `norm_sq_wsum_ge` (RipsCircuits)
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (α : ℝ)
    (hpair : ∀ i j, i ≠ j → -α ≤ ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (1 + α) * ∑ i, p i ^ 2 - α ≤ ‖∑ i, p i • x i‖ ^ 2 :=
  norm_sq_wsum_ge (E := E) (ι := ι) (x := x) (hx := hx) (α := α) (hpair := hpair) (p := p)
    (hp := hp) (hsum := hsum)

-- `wsum_ne_zero` (RipsCircuits)
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) {α : ℝ} (hα : 0 ≤ α)
    (hk : α * ((Fintype.card ι : ℝ) - 1) < 1)
    (hpair : ∀ i j, i ≠ j → -α ≤ ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, p i • x i ≠ 0 :=
  wsum_ne_zero (E := E) (ι := ι) (x := x) (hx := hx) (α := α) (hα := hα) (hk := hk) (hpair := hpair)
    (p := p) (hp := hp) (hsum := hsum)

-- `wsum_ne_zero_of_strict` (RipsCircuits)
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) {α : ℝ} (hα : 0 ≤ α)
    (hk : α * ((Fintype.card ι : ℝ) - 1) ≤ 1)
    (hpair : ∀ i j, i ≠ j → -α < ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, p i • x i ≠ 0 :=
  wsum_ne_zero_of_strict (E := E) (ι := ι) (x := x) (hx := hx) (α := α) (hα := hα) (hk := hk)
    (hpair := hpair) (p := p) (hp := hp) (hsum := hsum)

-- `IsStressedSet.regular_of_zeta` (RipsGapSpectrum)
example {m : ℕ} (hm : 2 ≤ m) {S : Finset (Eu m)}
    (hS : IsStressedSet S (1 / m)) :
    S.card = m + 1 ∧ ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ⟪v, u⟫ = -1 / m :=
  IsStressedSet.regular_of_zeta (m := m) (hm := hm) (S := S) (hS := hS)

/-! ## Lemma `lem:band` (vertices, edges, extreme points) -/

-- `isVert_iff_mem_extremePoints` (RipsGapBand)
example {m : ℕ} {ι : Type*} {x : ι → Eu m} {S : Finset ι} [DecidableEq ι] (hN : NoSmall x S)
    (p : ι → ℝ) :
    IsVert x S p ↔ p ∈ Set.extremePoints ℝ {q | IsBal x S q} :=
  isVert_iff_mem_extremePoints (m := m) (ι := ι) (x := x) (S := S) (hN := hN) (p := p)

-- `exists_exchange` (RipsGapBand)
example {m : ℕ} {ι : Type*} {x : ι → Eu m} {S : Finset ι} [DecidableEq ι] (hN : NoSmall x S)
    {p : ι → ℝ} (hp : IsVert x S p) {U : Finset ι} (hUS : U ⊆ S)
    (hU : U.card = m + 2) (hpU : spt S p ⊆ U) :
    ∃ q, IsVert x S q ∧ spt S q ⊆ U ∧ q ≠ p :=
  exists_exchange (m := m) (ι := ι) (x := x) (S := S) (hN := hN) (p := p) (hp := hp) (U := U)
    (hUS := hUS) (hU := hU) (hpU := hpU)

-- `not_three_verts` (RipsGapBand)
example {m : ℕ} {ι : Type*} {x : ι → Eu m} {S : Finset ι} [DecidableEq ι] (hN : NoSmall x S)
    {U : Finset ι} (hU : U.card = m + 2) {p₁ p₂ p₃ : ι → ℝ}
    (h₁ : IsVert x S p₁) (h₂ : IsVert x S p₂) (h₃ : IsVert x S p₃) (s₁ : spt S p₁ ⊆ U)
    (s₂ : spt S p₂ ⊆ U) (s₃ : spt S p₃ ⊆ U) (n₁₂ : p₁ ≠ p₂) (n₁₃ : p₁ ≠ p₃)
    (n₂₃ : p₂ ≠ p₃) : False :=
  not_three_verts (m := m) (ι := ι) (x := x) (S := S) (hN := hN) (U := U) (hU := hU) (p₁ := p₁)
    (p₂ := p₂) (p₃ := p₃) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃)
    (n₁₂ := n₁₂) (n₁₃ := n₁₃) (n₂₃ := n₂₃)

-- `BandConfig.mem_extremePoints_iff` (RipsThresholdMain)
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu d} {α : ℝ} (hB : BandConfig x α)
    (p : ι → ℝ) :
    p ∈ Set.extremePoints ℝ {q | Balanced x q} ↔ IsVertex x p :=
  BandConfig.mem_extremePoints_iff (d := d) (ι := ι) (x := x) (α := α) (hB := hB) (p := p)

-- `BandConfig.eventually_ZP` (RipsThresholdOpen)
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu d} {α : ℝ} (hB : BandConfig x α)
    {a b : ι} (hab : a ≠ b)
    (h : ZP x a b) : ∀ᶠ y in 𝓝 x, ZP y a b :=
  BandConfig.eventually_ZP (d := d) (ι := ι) (x := x) (α := α) (hB := hB) (a := a) (b := b)
    (hab := hab) (h := h)

/-! ## Lemma `lem:regular` (the interpolation inequality of its proof) -/

-- `interp_pair_bound` (RipsCircuits)
example {d : Type*} [Fintype d] (A B : Matrix d d ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u v : d → ℝ) {c : ℝ} (hc : c < 0)
    (hAuv : c * √((u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v)) < u ⬝ᵥ A *ᵥ v)
    (hBuv : c * √((u ⬝ᵥ B *ᵥ u) * (v ⬝ᵥ B *ᵥ v)) < u ⬝ᵥ B *ᵥ v)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let M := (1 - t) • A + t • B
    c * √((u ⬝ᵥ M *ᵥ u) * (v ⬝ᵥ M *ᵥ v)) < u ⬝ᵥ M *ᵥ v :=
  interp_pair_bound (d := d) (A := A) (B := B) (hA := hA) (hB := hB) (u := u) (v := v) (c := c)
    (hc := hc) (hAuv := hAuv) (hBuv := hBuv) (t := t) (ht₀ := ht₀) (ht₁ := ht₁)

/-! ## Lemma `lem:simple` -/

-- `exists_adj_zero` (RipsGapSimple)
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι} (hN : NoSmall x S)
    (hF : FewVerts x S) {i : ι} (hq : ∃ q, IsBal x S q ∧ q i = 0) :
    ∀ u, IsVert x S u → 0 < u i →
      ∃ z, IsVert x S z ∧ z i = 0 ∧ ∃ l, spt S z ⊆ insert l (spt S u) :=
  exists_adj_zero (m := m) (ι := ι) (x := x) (S := S) (hN := hN) (hF := hF) (i := i) (hq := hq)

/-! ## (MW2), `eq:stress`: stressed supports -/

-- `isStressedSet_stressedSupport` (RipsGap)
example {m : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu m) (hx : IsUnit x) {α : ℝ} (hα : α ≠ -1)
    (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w) (hw0 : w ≠ 0) :
    IsStressedSet (stressedSupport x w) α :=
  isStressedSet_stressedSupport (m := m) (ι := ι) (x := x) (hx := hx) (α := α) (hα := hα) (hb := hb)
    (w := w) (hw := hw) (hw0 := hw0)

-- `IsStressedSet.tight_degree` (RipsCardinalEq)
example {m : ℕ} {S : Finset (Eu m)} {α : ℝ} (hS : IsStressedSet S α) (hα : 0 < α)
    (hk : α * ((m : ℝ) - 1) < 1) {v : Eu m} (hv : v ∈ S) :
    m ≤ (S.filter (fun u => u ≠ v ∧ ⟪v, u⟫ = -α)).card :=
  IsStressedSet.tight_degree (m := m) (S := S) (α := α) (hS := hS) (hα := hα) (hk := hk) (v := v)
    (hv := hv)

/-! ## Lemma `lem:cone` -/

-- `eq_neg_of_mem_cone` (RipsCircuits)
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} (s : Finset ι)
    (Y : ι → E) (x : E) (hx : ‖x‖ = 1) (α : ℝ)
    (htight : ∀ i ∈ s, ⟪Y i, x⟫ = -α) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (v : E) (hv : v = ∑ i ∈ s, a i • Y i) (hvn : ‖v‖ = 1) (hbound : ∀ i ∈ s, ⟪Y i, v⟫ ≤ α) :
    v = -x :=
  eq_neg_of_mem_cone (E := E) (ι := ι) (s := s) (Y := Y) (x := x) (hx := hx) (α := α)
    (htight := htight) (a := a) (ha := ha) (v := v) (hv := hv) (hvn := hvn) (hbound := hbound)

-- `eq_of_positive_basis_exchange` (RipsCircuits)
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} (s : Finset ι)
    (Y : ι → E) (x x' : E) (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (α : ℝ) (htight : ∀ i ∈ s, ⟪Y i, x⟫ = -α) (hcompat : ∀ i ∈ s, -α ≤ ⟪Y i, x'⟫)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (c' : ℝ) (hc' : 0 < c')
    (hdep : ∑ i ∈ s, c i • Y i + c' • x' = 0) : x' = x :=
  eq_of_positive_basis_exchange (E := E) (ι := ι) (s := s) (Y := Y) (x := x) (x' := x') (hx := hx)
    (hx' := hx') (α := α) (htight := htight) (hcompat := hcompat) (c := c) (hc := hc) (c' := c')
    (hc' := hc') (hdep := hdep)

/-! ## Section `subsec:lifts`: lifts and the critical configuration `X^*_d` -/

-- `lift_unit` (RipsLift)
example {m : ℕ} {ι : Type*} {h : ℝ} (x : ι → Eu m) (hh : h ^ 2 ≤ 1) (hx : IsUnit x) : IsUnit
    (lift h x):=
  lift_unit (m := m) (ι := ι) (h := h) (x := x) (hh := hh) (hx := hx)

-- `lift_pairBound` (RipsLift)
example {m : ℕ} {ι : Type*} {h : ℝ} (x : ι → Eu m) {a : ℝ} (ha : 0 ≤ a) (hrel : h * (1 + a) = a)
    (hx : PairBound x a) :
    PairBound (lift h x) h :=
  lift_pairBound (m := m) (ι := ι) (h := h) (x := x) (a := a) (ha := ha) (hrel := hrel) (hx := hx)

-- `lift_rigid` (RipsLift)
example {m : ℕ} {ι : Type*} {h : ℝ} (x : ι → Eu m) {a : ℝ} (ha : 0 < a) (hrel : h * (1 + a) = a)
    (hrig : Rigid x a) (htight : AllTight x a) : Rigid (lift h x) h :=
  lift_rigid (m := m) (ι := ι) (h := h) (x := x) (a := a) (ha := ha) (hrel := hrel) (hrig := hrig)
    (htight := htight)

-- `lift_posStressed` (RipsLift)
example {m : ℕ} {ι : Type*} [Fintype ι] {h : ℝ} (x : ι → Eu m) [Nonempty ι] {a : ℝ} (ha : 0 < a)
    (hrel : h * (1 + a) = a)
    (hx : PosStressed x a) : PosStressed (lift h x) h :=
  lift_posStressed (m := m) (ι := ι) (h := h) (x := x) (a := a) (ha := ha) (hrel := hrel) (hx := hx)

-- `balanced_lift_iff` (RipsLift)
example {m : ℕ} {ι : Type*} [Fintype ι] {h : ℝ} (x : ι → Eu m) (hh0 : 0 < h) (hh1 : h < 1)
    (q : Option ι → ℝ) :
    Balanced (lift h x) q ↔ ∃ p, Balanced x p ∧ q = liftWeights h p :=
  balanced_lift_iff (m := m) (ι := ι) (h := h) (x := x) (hh0 := hh0) (hh1 := hh1) (q := q)

-- `crit_card_unit_injective` (RipsCritical)
example (k : ℕ) :
    Fintype.card (Idx k) = (k + 1) + 4 ∧ IsUnit (crit k) ∧ Function.Injective (crit k) :=
  crit_card_unit_injective (k := k)

-- `crit_closed_diameter` (RipsCritical)
example (k : ℕ) :
    (∀ i j, arccos ⟪crit k i, crit k j⟫ ≤ rStar (k + 1)) ∧
      ∃ i j, i ≠ j ∧ arccos ⟪crit k i, crit k j⟫ = rStar (k + 1) :=
  crit_closed_diameter (k := k)

-- `crit_strict_clique_iff` (RipsCritical)
example (k : ℕ) (r : ℝ) :
    (∀ i j, arccos ⟪crit k i, crit k j⟫ < r) ↔ rStar (k + 1) < r :=
  crit_strict_clique_iff (k := k) (r := r)

-- `crit_posStressed` (RipsCritical)
example (k : ℕ) : PosStressed (crit k) (alphaStar (k + 1)) :=
  crit_posStressed (k := k)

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

-- `stationary_rStar` (RipsStationary)
example (k : ℕ) : StationaryDiam (k + 1) (rStar (k + 1)) :=
  stationary_rStar (k := k)

/-! ## Theorem `thm:pent` -/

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

-- `posStress_of_le_rStar` (RipsThresholdMain)
example {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y) (hpb : ∀ i j, i ≠ j → -alphaStar n ≤ ⟪y i, y j⟫)
    (hV : FiveVertices y) : ∃ w, PosStressSupport y (alphaStar n) w :=
  posStress_of_le_rStar (ι := ι) (n := n) (hn := hn) (hcard := hcard) (y := y) (hy := hy)
    (hpb := hpb) (hV := hV)

-- `pentagonBound` (RipsThresholdBridge)
example {n : ℕ} (hn : 2 ≤ n) : PentagonBound n :=
  pentagonBound (n := n) (hn := hn)

-- `pentagonEquality` (RipsThresholdBridge)
example {k : ℕ} (hk : 1 ≤ k) : PentagonEquality k :=
  pentagonEquality (k := k) (hk := hk)

-- `critSet_mem_vietorisRips_iff` (RipsVR)
example (k : ℕ) {r : ℝ} (hr : 0 < r) :
    critSet k ∈ vietorisRipsComplex (GeoSphere (k + 1)) r hr ↔ rStar (k + 1) < r :=
  critSet_mem_vietorisRips_iff (k := k) (r := r) (hr := hr)

/-! ## `eq:theta` for `m = 5` (finite certificate, used by `prop:pentstress`) -/

-- `C5_theta_bound` (FiniteCertificate)
example (s : ℝ) (hs : s = Real.sqrt 5)
    (H : Matrix (Fin 5) (Fin 5) ℝ) (hH : H.PosSemidef)
    (hz : ∀ i j : Fin 5, (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val → H i j = 0) :
    (SphericalRipsCertificate.ones5 * H).trace ≤ s * H.trace :=
  SphericalRipsCertificate.C5_theta_bound (s := s) (hs := hs) (H := H) (hH := hH) (hz := hz)

/-! ## Lemma `lem:rigid` -/

-- `crit_rigid` (RipsCritical)
example (k : ℕ) : Rigid (crit k) (alphaStar (k + 1)) :=
  crit_rigid (k := k)

-- `critSet_maximal` (RipsVR)
example (k : ℕ) (y : GeoSphere (k + 1))
    (hy : ∀ u ∈ critSet k, dist y u ≤ rStar (k + 1)) : y ∈ critSet k :=
  critSet_maximal (k := k) (y := y) (hy := hy)

/-! ## Proposition `prop:pentstress` -/

-- `PosStressSupport.pentstress` (RipsThresholdCore)
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu d} {α : ℝ} {w : ι → ι → ℝ}
    (hS : PosStressSupport x α w) (hV : FiveVertices x) :
    1 ≤ ((d : ℝ) - 3 + √5) * α ∧
      ∃ u : ℕ → ι, (∀ a b, u a = u b ↔ a % 5 = b % 5) ∧ (∀ t, NT x α (u t) (u (t + 1))) ∧
        (∀ v ∈ V0 x, ∀ i, (∀ t, u t ≠ i) → v i = 0) ∧
        (∀ p, IsVertex x p → ∀ a, p a = 0 → ∃ t, u t = a) :=
  PosStressSupport.pentstress (d := d) (ι := ι) (x := x) (α := α) (w := w) (hS := hS) (hV := hV)

-- `PosStressSupport.not_six` (RipsThresholdSupport)
example {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu d} {α : ℝ} {w : ι → ι → ℝ}
    (hS : PosStressSupport x α w) (hV : FiveVertices x)
    (p : Fin 6 → ι → ℝ) (hpinj : Function.Injective p) (hpv : ∀ k, IsVertex x (p k)) :
    False :=
  PosStressSupport.not_six (d := d) (ι := ι) (x := x) (α := α) (w := w) (hS := hS) (hV := hV)
    (p := p) (hpinj := hpinj) (hpv := hpv)

-- `pentstress_uniqueness` (RipsUniqueBridge)
example {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Eu (k + 2)} {α : ℝ} {w : ι → ι → ℝ} (hS : PosStressSupport x α w)
    (hV : FiveVertices x) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) :=
  pentstress_uniqueness (k := k) (ι := ι) (x := x) (α := α) (w := w) (hS := hS) (hV := hV)

-- `eq_crit_of_fiveCycleTight` (RipsUnique)
example {k : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = k + 5) (x : ι → Eu (k + 2)) (hx : IsUnit x) {α : ℝ}
    (hα : 0 < α) {c : Fin 5 → ι} (hc : Function.Injective c) (h : FiveCycleTight x α c)
    (hdep : ∃ p : ι → ℝ, ∑ i, p i = 1 ∧ ∑ i, p i • x i = 0) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) :=
  eq_crit_of_fiveCycleTight (k := k) (ι := ι) (hcard := hcard) (x := x) (hx := hx) (α := α)
    (hα := hα) (c := c) (hc := hc) (h := h) (hdep := hdep)

-- `crit_posStressSupport` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) :
    ∃ w, PosStressSupport (crit k) (alphaStar (k + 1)) w :=
  crit_posStressSupport (k := k) (hk := hk)

/-! ## Proposition `prop:nopentstat` -/

-- `stressed_small_of_fewVerts` (RipsGapSimple)
example {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι} (hinj : Set.InjOn x S)
    (hx : ∀ i ∈ S, ‖x i‖ = 1)
    {α : ℝ} (hα : 0 < α) (hk : α * ((m : ℝ) - 1) < 1)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -α ≤ ⟪x i, x j⟫) (w : ι → ι → ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hwt : ∀ i j, w i j ≠ 0 → j ∈ S ∧ i ≠ j ∧ ⟪x i, x j⟫ = -α)
    (heq : ∀ i ∈ S, ∑ j ∈ S, w i j • x j = (-α * ∑ j ∈ S, w i j) • x i)
    (hdeg : ∀ i ∈ S, 0 < ∑ j ∈ S, w i j) (hF : FewVerts x S) (hne : S.Nonempty) :
    α * m = 1 ∧ S.card = m + 1 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪x i, x j⟫ = -α :=
  stressed_small_of_fewVerts (m := m) (ι := ι) (x := x) (S := S) (hinj := hinj) (hx := hx) (α := α)
    (hα := hα) (hk := hk) (hpair := hpair) (w := w) (hw0 := hw0) (hwt := hwt) (heq := heq)
    (hdeg := hdeg) (hF := hF) (hne := hne)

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

/-! ## Theorem `thm:gap` -/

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

-- `gap_theorem` (RipsFinal)
example {k : ℕ} (hk : 1 ≤ k) :
    (∀ D, zeta (k + 1) < D → D < rStar (k + 1) → ¬ StationaryDiam (k + 1) D) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) ∧
    StationaryDiam (k + 1) (rStar (k + 1)) :=
  gap_theorem (k := k) (hk := hk)

/-! ## Corollary `cor:nopentstat` -/

-- `alpha_eq_of_pentFree` (RipsGap)
example {ι : Type*} [Fintype ι] {n : ℕ} (x : ι → Eu (n + 1)) (hx : IsUnit x) {α : ℝ}
    (hα : 0 < α) (hk : α * n < 1) (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w)
    (hw0 : w ≠ 0) (hpf : PentFreePts (Finset.univ.image x)) :
    α * (n + 1) = 1 ∧ (stressedSupport x w).card = n + 2 ∧
      ∀ v ∈ stressedSupport x w, ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -α :=
  alpha_eq_of_pentFree (ι := ι) (n := n) (x := x) (hx := hx) (α := α) (hα := hα) (hk := hk)
    (hb := hb) (w := w) (hw := hw) (hw0 := hw0) (hpf := hpf)

-- `not_stationary_of_pentFree` (RipsGap)
example {ι : Type*} [Fintype ι] {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (h1 : zeta n < D)
    (h2 : D < zeta (n - 1)) (x : ι → Eu (n + 1)) (hx : IsUnit x) (hb : PairBound x (-cos D))
    {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hpf : PentFreePts (Finset.univ.image x)) : False :=
  not_stationary_of_pentFree (ι := ι) (n := n) (hn := hn) (D := D) (h1 := h1) (h2 := h2) (x := x)
    (hx := hx) (hb := hb) (w := w) (hw := hw) (hw0 := hw0) (hpf := hpf)

/-! ## (MW3) and the spectrum up to `r*_n` -/

-- `not_stationaryDiam_of_lt_zeta` (RipsGapSpectrum)
example {n : ℕ} {D : ℝ} (h0 : 0 < D) (h1 : D < zeta n) :
    ¬ StationaryDiam n D :=
  not_stationaryDiam_of_lt_zeta (n := n) (D := D) (h0 := h0) (h1 := h1)

-- `stationary_zeta` (RipsGapSpectrum)
example (k : ℕ) : StationaryDiam (k + 1) (zeta (k + 1)) :=
  stationary_zeta (k := k)

-- `stressedSupport_regular_of_zeta` (RipsGapSpectrum)
example {k : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu (k + 2))
    (hx : IsUnit x) (hb : PairBound x (-cos (zeta (k + 1)))) {w : ι → ι → ℝ}
    (hw : IsStress x (-cos (zeta (k + 1))) w) (hw0 : w ≠ 0) :
    (stressedSupport x w).card = k + 3 ∧ ∀ v ∈ stressedSupport x w,
      ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -1 / ((k : ℝ) + 2) :=
  stressedSupport_regular_of_zeta (k := k) (ι := ι) (x := x) (hx := hx) (hb := hb) (w := w)
    (hw := hw) (hw0 := hw0)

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

/-! ## Theorem `thm:firstplateau`, inclusion part (given `MWCriterion`) -/

-- `first_plateau_inclusion` (RipsFinal)
example {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {r s : ℝ}
    (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  first_plateau_inclusion (n := n) (hn := hn) (hMW := hMW) (r := r) (s := s) (hr := hr) (hrs := hrs)
    (hs := hs)

/-! ## `eq:angle` and Theorem `thm:cardinal` -/

-- `angle_bounds` (RipsArea)
example {p : ℕ} (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ π) (hlo : -a ≤ a ^ 2 + (1 - a ^ 2) * cos Δ)
    (hhi : a ^ 2 + (1 - a ^ 2) * cos Δ ≤ 4 * a ^ 2 / (1 - a) - 1) :
    2 * π / p ≤ Δ ∧ Δ ≤ π - π / p :=
  angle_bounds (p := p) (hp3 := hp3) (a := a) (Δ := Δ) (ha0 := ha0) (ha := ha) (hΔ0 := hΔ0)
    (hΔ1 := hΔ1) (hlo := hlo) (hhi := hhi)

-- `triArea_ge` (RipsArea)
example {p : ℕ} (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (h1 : 2 * π / p ≤ Δ) (h2 : Δ ≤ π - π / p) : π / p ≤ triArea a Δ :=
  triArea_ge (p := p) (hp3 := hp3) (a := a) (Δ := Δ) (ha0 := ha0) (ha := ha) (h1 := h1) (h2 := h2)

-- `triArea_gt_of_lt` (RipsArea)
example {p : ℕ} (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a < aP p)
    (h1 : 2 * π / p ≤ Δ) (h2 : Δ ≤ π - π / p) : π / p < triArea a Δ :=
  triArea_gt_of_lt (p := p) (hp3 := hp3) (a := a) (Δ := Δ) (ha0 := ha0) (ha := ha) (h1 := h1)
    (h2 := h2)

-- `triArea_endpoints` (RipsArea)
example {p : ℕ} (hp3 : 2 < p) :
    triArea (aP p) (2 * π / p) = π / p ∧ triArea (aP p) (π - π / p) = π / p :=
  triArea_endpoints (p := p) (hp3 := hp3)

-- `card_le_of_partition` (RipsArea)
example {p : ℕ} (hp3 : 2 < p) {a : ℝ} {q : ℕ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (hq : 1 ≤ q) (P : PolarAreaPartition a q) :
    q ≤ p + 1 ∧ (a < aP p → 2 ≤ q → q ≤ p) :=
  card_le_of_partition (p := p) (hp3 := hp3) (a := a) (q := q) (ha0 := ha0) (ha := ha) (hq := hq)
    (P := P)

-- `card_le_of_stressedSet` (RipsCardinalEq)
example (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) :
    S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_of_stressedSet (hP := hP) (p := p) (hp3 := hp3) (S := S) (a := a) (h13 := h13) (ha := ha)
    (hS := hS)

-- `partition_eq_of_card` (RipsCardinalEq)
example {p : ℕ} (hp3 : 2 < p) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (P : PolarAreaPartition a (p + 1)) :
    a = aP p ∧ ∀ k, P.Δ k = 2 * π / p ∨ P.Δ k = π - π / p :=
  partition_eq_of_card (p := p) (hp3 := hp3) (a := a) (ha0 := ha0) (ha := ha) (P := P)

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

-- `cardinal_eq_five_polar` (RipsFinal)
example (hP : HasPolarPartition) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP 5) (hS : IsStressedSet S a) (hcard : S.card = 6) :
    a = aP 5 ∧ ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i :=
  cardinal_eq_five_polar (hP := hP) (S := S) (a := a) (h13 := h13) (ha := ha) (hS := hS)
    (hcard := hcard)

-- `pyramid_isStressedSet` (RipsCardinalEq)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) :
    IsStressedSet (pyramidPts p) (aP p) ∧ (pyramidPts p).card = p + 1 :=
  pyramid_isStressedSet (p := p) (hp := hp) (hp3 := hp3)

/-! ## Lemma `lem:circle` (second assertion) and Lemma `lem:pyramid` -/

-- `poly_rigid` (RipsPolygon)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : Rigid (poly p) (cos (π / p)) :=
  poly_rigid (p := p) (hp := hp) (hp3 := hp3)

-- `poly_posStressed` (RipsPolygon)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : PosStressed (poly p) (cos (π / p)) :=
  poly_posStressed (p := p) (hp := hp) (hp3 := hp3)

-- `pyramid_posStressed` (RipsCritical)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : PosStressed (pyramid p) (aP p) :=
  pyramid_posStressed (p := p) (hp := hp) (hp3 := hp3)

-- `pyramid_rigid` (RipsCritical)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : Rigid (pyramid p) (aP p) :=
  pyramid_rigid (p := p) (hp := hp) (hp3 := hp3)

-- `stationary_rP` (RipsStationary)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) : StationaryDiam 2 (rP p) :=
  stationary_rP (p := p) (hp := hp) (hp3 := hp3)

-- `pyramidSet_mem_vietorisRips_iff` (RipsVR)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {r : ℝ}
    (hr : 0 < r) :
    pyramidSet p hp3 ∈ vietorisRipsComplex (GeoSphere 2) r hr ↔ rP p < r :=
  pyramidSet_mem_vietorisRips_iff (p := p) (hp := hp) (hp3 := hp3) (r := r) (hr := hr)

-- `pyramidSet_maximal` (RipsVR)
example {p : ℕ} (hp : Odd p) (hp3 : 2 < p) (y : GeoSphere 2)
    (hy : ∀ u ∈ pyramidSet p hp3, dist y u ≤ rP p) : y ∈ pyramidSet p hp3 :=
  pyramidSet_maximal (p := p) (hp := hp) (hp3 := hp3) (y := y) (hy := hy)

/-! ## `eq:cubic` and Lemma `lem:stack` -/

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

-- `stack_unit` (RipsStack)
example : IsUnit stack :=
  stack_unit

-- `stack_injective` (RipsStack)
example : Function.Injective stack :=
  stack_injective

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

-- `stack_posStressed` (RipsStack)
example : PosStressed stack (aP 9) :=
  stack_posStressed

-- `stationary_rP_nine_stack` (RipsStack)
example : StationaryDiam 2 (rP 9) :=
  stationary_rP_nine_stack

-- `stack_rigid` (RipsCardinalEqStack)
example : Rigid stack (aP 9) :=
  stack_rigid

/-! ## Proposition `prop:seven`, first part -/

-- `stressedSet_six_s2` (RipsUniqueBridge)
example {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (h13 : 1 / 3 < a) (h12 : a < 1 / 2) (hcard : S.card ≤ 6) :
    S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i :=
  stressedSet_six_s2 (S := S) (a := a) (hS := hS) (h13 := h13) (h12 := h12) (hcard := hcard)

/-! ## Theorem `thm:s2spectrum` on `[ζ₂, r₅]` -/

-- `s2_spectrum_upto_r5` (RipsFinal)
example :
    (StationaryDiam 2 (rP 3) ∧ StationaryDiam 2 (rP 5)) ∧
      (∀ D, rP 3 < D → D < rP 5 → ¬ StationaryDiam 2 D) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 5) →
        ∀ w, IsStress x (aP 5) w → w ≠ 0 →
          ∃ e : Option (Fin 5) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 5 i) = e i :=
  s2_spectrum_upto_r5

/-! ## Axioms: only `propext`, `Classical.choice`, `Quot.sound` -/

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

/-- info: 'SphericalRips.r3_lt_r5_lt_r7_lt_r9' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.r3_lt_r5_lt_r7_lt_r9

/-- info: 'SphericalRips.rP_lt_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.rP_lt_two_pi_div_three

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

/-- info: 'SphericalRips.IsStressedSet.regular_of_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.regular_of_zeta

/-- info: 'SphericalRips.isVert_iff_mem_extremePoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isVert_iff_mem_extremePoints

/-- info: 'SphericalRips.exists_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_exchange

/-- info: 'SphericalRips.not_three_verts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_three_verts

/-- info: 'SphericalRips.BandConfig.mem_extremePoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.mem_extremePoints_iff

/-- info: 'SphericalRips.BandConfig.eventually_ZP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.BandConfig.eventually_ZP

/-- info: 'SphericalRips.interp_pair_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.interp_pair_bound

/-- info: 'SphericalRips.exists_adj_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.exists_adj_zero

/-- info: 'SphericalRips.isStressedSet_stressedSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.isStressedSet_stressedSupport

/-- info: 'SphericalRips.IsStressedSet.tight_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.tight_degree

/-- info: 'SphericalRips.eq_neg_of_mem_cone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_neg_of_mem_cone

/-- info: 'SphericalRips.eq_of_positive_basis_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_of_positive_basis_exchange

/-- info: 'SphericalRips.lift_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.lift_unit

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

/-- info: 'SphericalRips.crit_card_unit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_card_unit_injective

/-- info: 'SphericalRips.crit_closed_diameter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_closed_diameter

/-- info: 'SphericalRips.crit_strict_clique_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_strict_clique_iff

/-- info: 'SphericalRips.crit_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_posStressed

/-- info: 'SphericalRips.balanced_crit_pentagon_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.balanced_crit_pentagon_iff

/-- info: 'SphericalRips.fiveVertices_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.fiveVertices_crit

/-- info: 'SphericalRips.crit_balancing_ncard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_balancing_ncard

/-- info: 'SphericalRips.stationary_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rStar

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

/-- info: 'SphericalRips.posStress_of_le_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.posStress_of_le_rStar

/-- info: 'SphericalRips.pentagonBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagonBound

/-- info: 'SphericalRips.pentagonEquality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentagonEquality

/-- info: 'SphericalRips.critSet_mem_vietorisRips_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSet_mem_vietorisRips_iff

/-- info: 'SphericalRipsCertificate.C5_theta_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRipsCertificate.C5_theta_bound

/-- info: 'SphericalRips.crit_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_rigid

/-- info: 'SphericalRips.critSet_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.critSet_maximal

/-- info: 'SphericalRips.PosStressSupport.pentstress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.pentstress

/-- info: 'SphericalRips.PosStressSupport.not_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.PosStressSupport.not_six

/-- info: 'SphericalRips.pentstress_uniqueness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pentstress_uniqueness

/-- info: 'SphericalRips.eq_crit_of_fiveCycleTight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.eq_crit_of_fiveCycleTight

/-- info: 'SphericalRips.crit_posStressSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.crit_posStressSupport

/-- info: 'SphericalRips.stressed_small_of_fewVerts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressed_small_of_fewVerts

/-- info: 'SphericalRips.stressedSet_eq_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_eq_crit

/-- info: 'SphericalRips.stressedSupport_eq_crit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_eq_crit

/-- info: 'SphericalRips.stationary_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_gap

/-- info: 'SphericalRips.IsStressedSet.congr_crit_of_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.IsStressedSet.congr_crit_of_rStar

/-- info: 'SphericalRips.stressedSupport_congr_crit_of_rStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_congr_crit_of_rStar

/-- info: 'SphericalRips.gap_theorem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.gap_theorem

/-- info: 'SphericalRips.alpha_eq_of_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.alpha_eq_of_pentFree

/-- info: 'SphericalRips.not_stationary_of_pentFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_stationary_of_pentFree

/-- info: 'SphericalRips.not_stationaryDiam_of_lt_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.not_stationaryDiam_of_lt_zeta

/-- info: 'SphericalRips.stationary_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_zeta

/-- info: 'SphericalRips.stressedSupport_regular_of_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSupport_regular_of_zeta

/-- info: 'SphericalRips.stationary_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_spectrum

/-- info: 'SphericalRips.stationary_spectrum_supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_spectrum_supports

/-- info: 'SphericalRips.first_plateau_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.first_plateau_inclusion

/-- info: 'SphericalRips.angle_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.angle_bounds

/-- info: 'SphericalRips.triArea_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_ge

/-- info: 'SphericalRips.triArea_gt_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_gt_of_lt

/-- info: 'SphericalRips.triArea_endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.triArea_endpoints

/-- info: 'SphericalRips.card_le_of_partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.card_le_of_partition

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

/-- info: 'SphericalRips.cardinal_eq_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_three

/-- info: 'SphericalRips.cardinal_eq_five_s2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_five_s2

/-- info: 'SphericalRips.cardinal_eq_five_polar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.cardinal_eq_five_polar

/-- info: 'SphericalRips.pyramid_isStressedSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_isStressedSet

/-- info: 'SphericalRips.poly_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_rigid

/-- info: 'SphericalRips.poly_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.poly_posStressed

/-- info: 'SphericalRips.pyramid_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_posStressed

/-- info: 'SphericalRips.pyramid_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramid_rigid

/-- info: 'SphericalRips.stationary_rP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rP

/-- info: 'SphericalRips.pyramidSet_mem_vietorisRips_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramidSet_mem_vietorisRips_iff

/-- info: 'SphericalRips.pyramidSet_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.pyramidSet_maximal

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

/-- info: 'SphericalRips.stack_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_unit

/-- info: 'SphericalRips.stack_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_injective

/-- info: 'SphericalRips.stack_pairBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_pairBound

/-- info: 'SphericalRips.stack_tight_uu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_tight_uu

/-- info: 'SphericalRips.stack_tight_uv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_tight_uv

/-- info: 'SphericalRips.stack_posStressed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_posStressed

/-- info: 'SphericalRips.stationary_rP_nine_stack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stationary_rP_nine_stack

/-- info: 'SphericalRips.stack_rigid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stack_rigid

/-- info: 'SphericalRips.stressedSet_six_s2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.stressedSet_six_s2

/-- info: 'SphericalRips.s2_spectrum_upto_r5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphericalRips.s2_spectrum_upto_r5
