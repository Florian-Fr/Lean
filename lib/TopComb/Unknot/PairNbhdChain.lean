module

public import TopComb.Unknot.PairNbhdLocal
public import TopComb.Unknot.ExpansionInv
public import TopComb.PLMfd.ConeGauge

@[expose] public section

/-!
# C4: chaining pair expansion invariance down to a point

A collapse `D = X₀ ↘ X₁ ↘ … ↘ {x₀}` of the ball `D`, each step of which satisfies expansion
invariance *relative to `D`* (`ExpansionInv P Xᵢ Xᵢ₊₁ D`, the predicate with `V := D`, but without
`V ⊆ Xᵢ₊₁`), carries the neighbourhood pair `({ψ ≤ ε}, D)` to a small neighbourhood pair of the
point `x₀`, which is a cone neighbourhood pair, hence standard
(`TopComb.IsProperBallPair.isStdBallPair_coneNbhd`).

## Main results

* `TopComb.expansionInv_of_reflTransGen`: expansion invariance relative to a fixed `V`
  (`ExpansionInv.refl`, `ExpansionInv.trans`) composes along chains.
* `TopComb.IsProperBallPair.eventually_isStdBallPair_point`: for a neighbourhood function `χ` of a
  point `x ∈ D`, the small pairs `({χ ≤ ε}, {χ ≤ ε} ∩ D)` are standard. Route: compare `χ` with the
  cone gauge of a cone neighbourhood (C1 relative to `D`); a gauge sublevel set is the image of
  the cone under a homothety at `x`, which preserves `D` near `x`.
* `TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv`: if
  `ExpansionInv P D {x₀} D`, then `({ψ ≤ ε}, D)` is standard for every neighbourhood function `ψ`
  of `D` and all small `ε` (the conclusion of `PairNbhdStmt`).
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Chains.** Expansion invariance relative to `V` along a chain of steps, each between
compact subpolyhedra of `P`. -/
theorem expansionInv_of_reflTransGen {P V : Set E} (hP : IsCompactPolyhedron P)
    (hV : IsCompactPolyhedron V) (hVP : V ⊆ P) {R : Set E → Set E → Prop}
    (hRpoly : ∀ X Y, R X Y → IsCompactPolyhedron Y ∧ Y ⊆ P)
    (hRinv : ∀ X Y, R X Y → ExpansionInv P X Y V) {X Z : Set E}
    (hch : Relation.ReflTransGen R X Z) : ExpansionInv P X Z V := by
  induction hch using Relation.ReflTransGen.head_induction_on with
  | refl => exact ExpansionInv.refl hP hV hVP
  | head hXY _ ih =>
    obtain ⟨hY, hYP⟩ := hRpoly _ _ hXY
    exact ExpansionInv.trans hP hY hYP (hRinv _ _ hXY) ih

end Chain

section Point

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- In a cone neighbourhood `x * L` whose trace on `D` is the subcone, a cone point lies in `D`
iff it is the apex or its base point lies in `D`. -/
theorem cone_mem_iff_of_trace {x : E} {L D : Set E} (hx : x ∈ D) (hi : IsConeInjective x L)
    (hcone : coneSet x L ∩ D = coneSet x (L ∩ D)) {y : E} (hy : y ∈ L) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t • y + (1 - t) • x ∈ D ↔ t = 0 ∨ y ∈ D := by
  constructor
  · intro hz
    have : t • y + (1 - t) • x ∈ coneSet x (L ∩ D) := hcone ▸ ⟨⟨y, hy, t, ht, rfl⟩, hz⟩
    obtain ⟨y', hy', s, hs, hEq⟩ := this
    rcases hi y hy y' hy'.1 t ht s hs hEq with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exact Or.inl h0
    · exact Or.inr hy'.2
  · rintro (rfl | hyD)
    · simpa using hx
    · have : t • y + (1 - t) • x ∈ coneSet x L ∩ D := hcone ▸ ⟨y, ⟨hy, hyD⟩, t, ht, rfl⟩
      exact this.2

/-- **Small neighbourhoods of a point of `D` are standard.** In a proper `(q+1, n+1)` ball pair of
codimension `≥ 3`, for a neighbourhood function `χ` of a point `x ∈ D`, the pairs
`({χ ≤ ε}, {χ ≤ ε} ∩ D)` are standard for all small `ε`, given `Pₙ` and `Sₙ`. -/
theorem IsProperBallPair.eventually_isStdBallPair_point {q n : ℕ} (hP : UnknotBallStmt n)
    (hS : UnknotSphereStmt n) (hq : n + 3 ≤ q) {P D : Set E}
    (h : IsProperBallPair (q + 1) (n + 1) P D) {x : E} (hx : x ∈ D) {χ : E → ℝ}
    (hχ : IsNbhdFn P {x} χ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsStdBallPair (q + 1) (n + 1) {z ∈ P | χ z ≤ ε} ({z ∈ P | χ z ≤ ε} ∩ D) := by
  classical
  obtain ⟨L, hN, hcone, -, -⟩ := linkPairBallStmt_of boundaryStmt linkBoundaryStmt q n E P D h x hx
  have hstd := h.isStdBallPair_coneNbhd hP hS hq hx hN hcone
  obtain ⟨hLpoly, hxL, hi, hCP, hCN⟩ := hN
  set C := coneSet x L with hCdef
  have hCpoly : IsCompactPolyhedron C := isCompactPolyhedron_coneSet hLpoly
  have hPpoly : IsCompactPolyhedron P := by
    obtain ⟨e⟩ := h.1.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  set γ := coneGauge x L
  have hγ : TauCeti.IsPLOn γ C := (isPiecewiseAffineOn_coneGauge hLpoly hxL hi).isPLOn
  have hγz : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, γ (t • y + (1 - t) • x) = t := fun y hy t ht =>
    coneGauge_eq hi hy ht
  have hγnn : ∀ z ∈ C, 0 ≤ γ z := by
    rintro _ ⟨y, hy, t, ht, rfl⟩; rw [hγz y hy t ht]; exact ht.1
  have hγ0 : ∀ z ∈ C, γ z = 0 ↔ z = x := by
    rintro _ ⟨y, hy, t, ht, rfl⟩
    rw [hγz y hy t ht]
    constructor
    · rintro rfl; simp
    · intro h0
      by_contra ht0
      have hyx : y = x := by
        have : t • (y - x) = 0 := by rw [← sub_eq_zero] at h0; rw [← h0]; module
        exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ht0)
      exact hxL (hyx ▸ hy)
  have hxP : x ∈ P := h.1.2.2 hx
  have hxC : x ∈ C := mem_of_mem_nhdsWithin hxP hCN
  have hDpoly : IsCompactPolyhedron D := by
    obtain ⟨e⟩ := h.1.2.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hCD : IsCompactPolyhedron (C ∩ D) := hCpoly.inter hDpoly
  have hχC : IsNbhdFn C {x} χ := ⟨hχ.1.mono hCP, fun z hz => hχ.2.1 z (hCP hz),
    fun z hz => hχ.2.2 z (hCP hz)⟩
  have hC1 := eventually_exists_sublevel_plEquiv_rel hCpoly hγ hχC.1 hγnn hχC.2.1
    (fun z hz => by rw [hγ0 z hz, hχC.2.2 z hz, mem_singleton_iff])
    (V := fun _ : Unit => C ∩ D) (fun _ => hCD) (fun _ => inter_subset_left)
  obtain ⟨c, hc, hcC⟩ := hχ.exists_pos_lt hPpoly.isClosed
    (U := C) (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hCN) hPpoly.isCompact
  filter_upwards [hC1, Ioo_mem_nhdsGT (lt_min hc one_pos)] with ε ⟨Φ, hΦ⟩ ⟨hε0, hεc⟩
  have hεc' : ε < c := hεc.trans_le (min_le_left _ _)
  have hε1 : ε < 1 := hεc.trans_le (min_le_right _ _)
  -- the sublevel set in `P` is the sublevel set in the cone
  have hNC : {z ∈ C | χ z ≤ ε} = {z ∈ P | χ z ≤ ε} := by
    ext z
    exact ⟨fun hz => ⟨hCP hz.1, hz.2⟩, fun hz => ⟨hcC z hz.1 (lt_of_le_of_lt hz.2 hεc'), hz.2⟩⟩
  -- the homothety of ratio `ε` at `x`
  let H : E →ᴬ[ℝ] E := ε • (ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E ((1 - ε) • x)
  have hH : ∀ z, H z = ε • z + (1 - ε) • x := fun z => by simp [H]
  have hHc : ∀ y : E, ∀ t : ℝ, H (t • y + (1 - t) • x) = (ε * t) • y + (1 - ε * t) • x :=
    fun y t => by rw [hH]; module
  have hHinj : Function.Injective H := fun z z' hzz => by
    rw [hH, hH] at hzz
    exact smul_right_injective E hε0.ne' (add_right_cancel hzz)
  have hHim : H '' C = {z ∈ C | γ z ≤ ε} := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      have ht' : ε * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε0.le ht.1, by nlinarith [ht.1, ht.2]⟩
      rw [hHc]
      exact ⟨⟨y, hy, _, ht', rfl⟩, by rw [hγz y hy _ ht']; nlinarith [ht.2]⟩
    · rintro ⟨⟨y, hy, s, hs, rfl⟩, hsε⟩
      rw [hγz y hy s hs] at hsε
      have hs' : s / ε ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hε0.le, (div_le_one hε0).2 hsε⟩
      refine ⟨_, ⟨y, hy, s / ε, hs', rfl⟩, ?_⟩
      rw [hHc, mul_div_cancel₀ s hε0.ne']
  let eH : PLEquiv C {z ∈ C | γ z ≤ ε} :=
    PLEquiv.ofInjOn' hCpoly (isPLOn_continuousAffineMap H _) hHinj.injOn hHim
  have heH : ∀ z : C, (eH.toHomeomorph z : E) = H z := fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z
  have heHD : ∀ z : C, (eH.toHomeomorph z : E) ∈ D ↔ (z : E) ∈ D := fun z => by
    obtain ⟨y, hy, t, ht, hzt⟩ := z.2
    have ht' : ε * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε0.le ht.1, by nlinarith [ht.1, ht.2]⟩
    rw [heH, hzt, hHc, cone_mem_iff_of_trace hx hi hcone hy ht',
      cone_mem_iff_of_trace hx hi hcone hy ht, mul_eq_zero, or_assoc]
    simp [hε0.ne']
  obtain ⟨hnq, -, e, he⟩ := hstd
  refine ⟨hnq, inter_subset_left, (e.trans (eH.trans Φ)).cast rfl hNC, fun w => ?_⟩
  rw [PLEquiv.cast_apply]
  show (Φ.toHomeomorph (eH.toHomeomorph (e.toHomeomorph w)) : E) ∈ {z ∈ P | χ z ≤ ε} ∩ D ↔ _
  have h1 := hΦ () (eH.toHomeomorph (e.toHomeomorph w))
  have hmem : (Φ.toHomeomorph (eH.toHomeomorph (e.toHomeomorph w)) : E) ∈ C :=
    (Φ.toHomeomorph _).2.1
  have hmem' : (eH.toHomeomorph (e.toHomeomorph w) : E) ∈ C := (eH.toHomeomorph _).2.1
  rw [← he w, ← hcone]
  have h2 := heHD (e.toHomeomorph w)
  constructor
  · rintro ⟨-, hD⟩
    exact ⟨(e.toHomeomorph w).2, h2.1 (h1.1 ⟨hmem, hD⟩).2⟩
  · rintro ⟨-, hD⟩
    have hN : (Φ.toHomeomorph (eH.toHomeomorph (e.toHomeomorph w)) : E) ∈ {z ∈ P | χ z ≤ ε} := by
      rw [← hNC]; exact (Φ.toHomeomorph _).2
    exact ⟨hN, (h1.2 ⟨hmem', h2.2 hD⟩).2⟩

/-- **C4 from a chain to a point.** If the neighbourhoods of `D` and of a point `x₀ ∈ D` are related
by expansion invariance relative to `D`, then `({ψ ≤ ε}, D)` is a standard pair for every
neighbourhood function `ψ` of `D` and all small `ε` (given `Pₙ`, `Sₙ`). -/
theorem IsProperBallPair.eventually_isStdBallPair_of_expansionInv {q n : ℕ}
    (hP : UnknotBallStmt n) (hS : UnknotSphereStmt n) (hq : n + 3 ≤ q) {P D : Set E}
    (h : IsProperBallPair (q + 1) (n + 1) P D) {x₀ : E} (hx₀ : x₀ ∈ D)
    (hinv : ExpansionInv P D {x₀} D) {ψ : E → ℝ} (hψ : IsNbhdFn P D ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair (q + 1) (n + 1) {x ∈ P | ψ x ≤ ε} D := by
  classical
  have hPpoly : IsCompactPolyhedron P := by
    obtain ⟨e⟩ := h.1.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hDP : D ⊆ P := h.1.2.2
  obtain ⟨χ, hχ⟩ := exists_isNbhdFn hPpoly
    (by simpa using isCompactPolyhedron_convexHull_finset ({x₀} : Finset E))
    (singleton_subset_iff.2 (hDP hx₀))
  filter_upwards [hinv ψ χ hψ hχ, h.eventually_isStdBallPair_point hP hS hq hx₀ hχ,
    self_mem_nhdsWithin] with ε ⟨Φ, hΦ⟩ hstd hε
  refine hstd.of_pairPLHomeomorphic (fun x hx => ⟨hDP hx, ?_⟩) ⟨Φ.symm, fun y => ?_⟩
  · rw [(hψ.2.2 x (hDP hx)).2 hx]; exact le_of_lt hε
  · have := hΦ (Φ.toHomeomorph.symm y)
    rw [Homeomorph.apply_symm_apply] at this
    show (Φ.toHomeomorph.symm y : E) ∈ D ↔ (y : E) ∈ {z ∈ P | χ z ≤ ε} ∩ D
    rw [← this]
    exact ⟨fun h' => ⟨y.2, h'⟩, fun h' => h'.2⟩

end Point

end TopComb
