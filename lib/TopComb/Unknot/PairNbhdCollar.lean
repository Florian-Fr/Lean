module

public import TopComb.Unknot.PairNbhdCharts
public import TopComb.Unknot.BallCollapse
public import TopComb.Unknot.CubeBridge
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.ConeStdBridge
public import TopComb.Unknot.S0Pair

@[expose] public section

/-!
# C4: the boundary step by an external collar, and the assembly

The chain of located collapses (`PairNbhdChain.lean`) reduces C4 for a proper pair `(P, D)` to the
*boundary step* `ExpansionInv P D X D` for some compact `X ⊆ D − ∂D` collapsing to a point
(`TopComb.IsProperBallPair.eventually_isStdBallPair_of_boundaryStep`). This file supplies it after
attaching an external collar.

**The collar trick.** In `E × ℝ` put `P⁺ = P × 0 ∪ ∂P × [0,1]` and `D⁺ = D × 0 ∪ ∂D × [0,1]`. Then
`D₀ = D × 0` lies in `D⁺ − ∂D⁺`, and the boundary step `ExpansionInv P⁺ D⁺ D₀ D⁺` is explicit: for a
neighbourhood function `ψ₀` of `D` in `P`, the functions `ψ₀ (x)` and `max (ψ₀ x) t` (at `(x, t)`)
are neighbourhood functions of `D⁺` and `D₀` in `P⁺`, and the linear map `(x, t) ↦ (x, ε t)` carries
the first sublevel set onto the second, preserving `D⁺`
(`TopComb.PairCollar.expansionInv_extCollar`). The sublevel comparison swaps in arbitrary
neighbourhood functions. So C4 holds for `(P⁺, D⁺)`, and it transfers to `(P, D)` along a pair PL
homeomorphism `(P, D) ≅ (P⁺, D⁺)`. That homeomorphism is the **pair collar**
(`TopComb.PairCollarStmt`), an interface statement (RS 2.26 with a pair clause; the collar push made
pair-aware).

## Main definitions

* `TopComb.extCollar A L`: `A × 0 ∪ L × [0,1]` in `E × ℝ`.
* `TopComb.PairCollarStmt q n`: the pair collar (interface statement).

## Main results

* `TopComb.PairCollar.expansionInv_extCollar`: the boundary step in the collared pair.
* `TopComb.PairCollar.exists_collapses_of_isPLBall`: a PL ball collapses onto one of its points.
* `TopComb.PairCollar.eventually_isStdBallPair_of_plEquiv`: C4's conclusion transfers along pair
  PL homeomorphisms.
* `TopComb.pairNbhdStmt_of_S0`: **C4**, `PairNbhdStmt (n + 1)` from `S0PairStmt`, the pair collar,
  `Pₙ` and `Sₙ`; `TopComb.pairNbhdStmt_of_collar`, the same with `TopComb.s0PairStmt`.
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

/-- The **external collar** `A × 0 ∪ L × [0,1]` in `E × ℝ`. -/
def extCollar {E : Type*} (A L : Set E) : Set (E × ℝ) :=
  (fun x => (x, (0 : ℝ))) '' A ∪ L ×ˢ Icc 0 1

/-- **The pair collar** (interface statement; RS 2.26 with a pair clause: the collar
push `TopComb.UKCollar.exists_plEquiv_union_collar`, made pair-aware). A proper, locally flat
`(q, n)` ball pair `(P, D)` is PL homeomorphic as a pair to `(P⁺, D⁺)`, the pair with the external
collar `(∂P × [0,1], ∂D × [0,1])` attached in `E × ℝ`, by a map carrying `∂P` onto the outer end
`∂P × 1`. -/
def PairCollarStmt (q n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (P D : Set E),
    IsProperBallPair q n P D → IsLocallyFlatPair q n P D →
    ∃ Φ : PLEquiv P (extCollar P (plBoundary q P)),
      Φ.MapsPair D (extCollar D (plBoundary n D)) ∧
      ∀ x : P, (x : E) ∈ plBoundary q P ↔ (Φ.toHomeomorph x : E × ℝ).2 = 1

namespace PairCollar

/-- Membership in the external collar. -/
theorem mem_extCollar {E : Type*} {A L : Set E} {z : E × ℝ} :
    z ∈ extCollar A L ↔ (z.1 ∈ A ∧ z.2 = 0) ∨ (z.1 ∈ L ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) := by
  obtain ⟨x, t⟩ := z
  simp only [extCollar, mem_union, mem_image, Prod.mk.injEq, mem_prod, mem_Icc]
  constructor
  · rintro (⟨y, hy, rfl, rfl⟩ | h)
    · exact Or.inl ⟨hy, rfl⟩
    · exact Or.inr h
  · rintro (⟨hx, rfl⟩ | h)
    · exact Or.inl ⟨x, hx, rfl, rfl⟩
    · exact Or.inr h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-! ### Polyhedral tools -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A product of cells is a cell. -/
theorem isCell_prod {C : Set E} {D : Set F} (hC : IsConvexCell C) (hD : IsConvexCell D) :
    IsConvexCell (C ×ˢ D) := by
  refine ⟨?_, hC.2.prod hD.2⟩
  have h1 := hC.1.preimage (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  have h2 := hD.1.preimage (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  convert h1.inter h2 using 1
  ext; simp [mem_prod]

/-- A product of compact polyhedra is a compact polyhedron. -/
theorem isCompactPolyhedron_prod {X : Set E} {Y : Set F} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ×ˢ Y) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  obtain ⟨T, hTf, hT, rfl⟩ := isCompactPolyhedron_iff_cells.1 hY
  refine isCompactPolyhedron_iff_cells.2 ⟨(fun p : Set E × Set F => p.1 ×ˢ p.2) '' (S ×ˢ T),
    (hSf.prod hTf).image _, ?_, ?_⟩
  · rintro _ ⟨⟨C, D⟩, ⟨hC, hD⟩, rfl⟩
    exact isCell_prod (hS C hC) (hT D hD)
  · ext ⟨x, y⟩
    simp only [mem_prod, mem_sUnion, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨C, hC, hxC⟩, ⟨D, hD, hyD⟩⟩
      exact ⟨_, ⟨C, D, ⟨hC, hD⟩, rfl⟩, hxC, hyD⟩
    · rintro ⟨_, ⟨C, D, ⟨hC, hD⟩, rfl⟩, hxC, hyD⟩
      exact ⟨⟨C, hC, hxC⟩, ⟨D, hD, hyD⟩⟩

/-- A closed interval is a compact polyhedron. -/
theorem isCompactPolyhedron_Icc (a b : ℝ) : IsCompactPolyhedron (Icc a b) := by
  rcases lt_or_ge b a with h | h
  · rw [Icc_eq_empty_of_lt h]; exact isCompactPolyhedron_empty
  · have := isCompactPolyhedron_convexHull_finset ({a, b} : Finset ℝ)
    rwa [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc h] at this

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `x ↦ (x, 0)` as a continuous affine map. -/
def incl : E →ᴬ[ℝ] E × ℝ := (ContinuousLinearMap.inl ℝ E ℝ).toContinuousAffineMap

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `incl x = (x, 0)`. -/
theorem incl_apply (x : E) : incl x = (x, (0 : ℝ)) := rfl

/-- The external collar of compact polyhedra is a compact polyhedron. -/
theorem isCompactPolyhedron_extCollar {A L : Set E} (hA : IsCompactPolyhedron A)
    (hL : IsCompactPolyhedron L) : IsCompactPolyhedron (extCollar A L) :=
  (hA.image (isPLOn_continuousAffineMap incl A)).union
    (isCompactPolyhedron_prod hL (isCompactPolyhedron_Icc 0 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The external collar is monotone. -/
theorem extCollar_mono {A L A' L' : Set E} (hA : A ⊆ A') (hL : L ⊆ L') :
    extCollar A L ⊆ extCollar A' L' :=
  union_subset_union (image_mono hA) (prod_mono hL subset_rfl)

/-! ### The boundary step in the collared pair -/

/-- **The boundary step after collaring.** Let `D ⊆ P` and `L ⊆ P` be compact polyhedra with
`L ∩ D = M`. In `P⁺ = P × 0 ∪ L × [0,1]`, neighbourhoods of `D⁺ = D × 0 ∪ M × [0,1]` and of
`D × 0` are related by expansion invariance relative to `D⁺`. -/
theorem expansionInv_extCollar {P D L M : Set E} (hP : IsCompactPolyhedron P)
    (hD : IsCompactPolyhedron D) (hDP : D ⊆ P) (hL : IsCompactPolyhedron L) (hLP : L ⊆ P)
    (hM : IsCompactPolyhedron M) (hLDM : L ∩ D = M) :
    ExpansionInv (extCollar P L) (extCollar D M) ((fun x => (x, (0 : ℝ))) '' D)
      (extCollar D M) := by
  classical
  intro ψ ψ' hψ hψ'
  obtain ⟨ψ₀, hψ₀⟩ := exists_isNbhdFn hP hD hDP
  have hML : M ⊆ L := hLDM ▸ inter_subset_left
  have hMD : M ⊆ D := hLDM ▸ inter_subset_right
  set P' := extCollar P L with hP'def
  set D' := extCollar D M with hD'def
  set D₀ : Set (E × ℝ) := (fun x => (x, (0 : ℝ))) '' D with hD₀def
  have hP' : IsCompactPolyhedron P' := isCompactPolyhedron_extCollar hP hL
  have hD' : IsCompactPolyhedron D' := isCompactPolyhedron_extCollar hD hM
  have hD'P' : D' ⊆ P' := extCollar_mono hDP (hML)
  have hfst : MapsTo Prod.fst P' P := fun z hz => by
    rcases mem_extCollar.1 hz with h | h
    · exact h.1
    · exact hLP h.1
  have hsnd : ∀ z ∈ P', 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz => by
    rcases mem_extCollar.1 hz with h | h
    · rw [h.2]; exact ⟨le_rfl, zero_le_one⟩
    · exact h.2
  have hfstPL : TauCeti.IsPLOn (fun z : E × ℝ => ψ₀ z.1) P' :=
    hψ₀.1.comp (isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) hfst
  have hsndPL : TauCeti.IsPLOn (fun z : E × ℝ => z.2) P' :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _
  -- the two model neighbourhood functions
  set ψ₁ : E × ℝ → ℝ := fun z => ψ₀ z.1 with hψ₁def
  set ψ₂ : E × ℝ → ℝ := fun z => max (ψ₀ z.1) z.2 with hψ₂def
  have h₁ : IsNbhdFn P' D' ψ₁ := by
    refine ⟨hfstPL, fun z hz => hψ₀.2.1 _ (hfst hz), fun z hz => ?_⟩
    show ψ₀ z.1 = 0 ↔ z ∈ D'
    rw [hψ₀.2.2 _ (hfst hz), mem_extCollar]
    rcases mem_extCollar.1 hz with h | h
    · exact ⟨fun hz1 => Or.inl ⟨hz1, h.2⟩, fun h' => h'.elim And.left fun h' => hMD h'.1⟩
    · refine ⟨fun hz1 => Or.inr ⟨hLDM ▸ ⟨h.1, hz1⟩, h.2⟩, fun h' => h'.elim And.left
        fun h' => hMD h'.1⟩
  have h₂ : IsNbhdFn P' D₀ ψ₂ := by
    refine ⟨isPLOn_max hfstPL hsndPL, fun z hz => le_max_of_le_left (hψ₀.2.1 _ (hfst hz)),
      fun z hz => ?_⟩
    show max (ψ₀ z.1) z.2 = 0 ↔ z ∈ D₀
    have hn := hψ₀.2.1 _ (hfst hz)
    have ht := (hsnd z hz).1
    constructor
    · intro h0
      have ha : ψ₀ z.1 = 0 := le_antisymm (h0 ▸ le_max_left _ _) hn
      have hb : z.2 = 0 := le_antisymm (h0 ▸ le_max_right _ _) ht
      exact ⟨z.1, (hψ₀.2.2 _ (hfst hz)).1 ha, by rw [← hb]⟩
    · rintro ⟨x, hx, rfl⟩
      simp [(hψ₀.2.2 x (hDP hx)).2 hx]
  -- C1 swaps
  have hA := eventually_exists_sublevel_plEquiv_rel hP' hψ.1 h₁.1 hψ.2.1 h₁.2.1
    (fun z hz => by rw [hψ.2.2 z hz, h₁.2.2 z hz]) (V := fun _ : Unit => D') (fun _ => hD')
    (fun _ => hD'P')
  have hB := eventually_exists_sublevel_plEquiv_rel hP' h₂.1 hψ'.1 h₂.2.1 hψ'.2.1
    (fun z hz => by rw [h₂.2.2 z hz, hψ'.2.2 z hz]) (V := fun _ : Unit => D') (fun _ => hD')
    (fun _ => hD'P')
  filter_upwards [hA, hB, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε ⟨Φ1, hΦ1⟩ ⟨Φ2, hΦ2⟩ ⟨hε0, hε1⟩
  -- the vertical stretch `(x, t) ↦ (x, ε t)`
  set S : E × ℝ →ᴬ[ℝ] E × ℝ :=
    ((ContinuousLinearMap.id ℝ E).prodMap (ε • ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
    with hSdef
  have hS : ∀ z : E × ℝ, S z = (z.1, ε * z.2) := fun z => by simp [hSdef]; rfl
  have hSinj : Function.Injective S := fun z w h => by
    rw [hS, hS, Prod.mk.injEq] at h
    exact Prod.ext h.1 (mul_left_cancel₀ hε0.ne' h.2)
  have hSP' : ∀ z ∈ P', S z ∈ P' := fun z hz => by
    rw [hS, mem_extCollar]
    rcases mem_extCollar.1 hz with h | h
    · exact Or.inl ⟨h.1, by rw [h.2, mul_zero]⟩
    · exact Or.inr ⟨h.1, mul_nonneg hε0.le h.2.1, by nlinarith [h.2.1, h.2.2]⟩
  have hSD' : ∀ z ∈ P', (S z ∈ D' ↔ z ∈ D') := fun z hz => by
    have ht := hsnd z hz
    rw [hS, mem_extCollar, mem_extCollar]
    simp only [mul_eq_zero, hε0.ne', false_or]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h.1, ht⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h.1, mul_nonneg hε0.le h.2.1, by nlinarith [h.2.1, h.2.2]⟩
  have hSim : S '' {z ∈ P' | ψ₁ z ≤ ε} = {z ∈ P' | ψ₂ z ≤ ε} := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hzε⟩, rfl⟩
      refine ⟨hSP' z hz, ?_⟩
      show max (ψ₀ (S z).1) (S z).2 ≤ ε
      rw [hS]
      exact max_le hzε (by nlinarith [(hsnd z hz).2])
    · rintro ⟨hw, hwε⟩
      have hwε' : max (ψ₀ w.1) w.2 ≤ ε := hwε
      refine ⟨(w.1, w.2 / ε), ⟨?_, (le_max_left _ _).trans hwε'⟩, ?_⟩
      · rw [mem_extCollar]
        rcases mem_extCollar.1 hw with h | h
        · exact Or.inl ⟨h.1, by simp [h.2]⟩
        · refine Or.inr ⟨h.1, div_nonneg h.2.1 hε0.le, (div_le_one hε0).2 ?_⟩
          exact (le_max_right _ _).trans hwε'
      · rw [hS]
        exact Prod.ext rfl (mul_div_cancel₀ _ hε0.ne')
  have hN₁ : IsCompactPolyhedron {z ∈ P' | ψ₁ z ≤ ε} :=
    isCompactPolyhedron_sublevel hP' h₁.1 h₁.2.1 ε
  let Φs : PLEquiv {z ∈ P' | ψ₁ z ≤ ε} {z ∈ P' | ψ₂ z ≤ ε} :=
    PLEquiv.ofInjOn' hN₁ (isPLOn_continuousAffineMap S _) hSinj.injOn hSim
  have hΦs : ∀ z, (Φs.toHomeomorph z : E × ℝ) = S z := fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z
  refine ⟨Φ1.trans (Φs.trans Φ2), fun z => ?_⟩
  show (Φ2.toHomeomorph (Φs.toHomeomorph (Φ1.toHomeomorph z)) : E × ℝ) ∈ D' ↔ (z : E × ℝ) ∈ D'
  rw [hΦ2 (), hΦs, hSD' _ (Φ1.toHomeomorph z).2.1, hΦ1 ()]

/-! ### Transfer along a pair homeomorphism -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **C4's conclusion transfers along pair PL homeomorphisms.** If every neighbourhood function of
`D'` in `P'` has standard small sublevel pairs, so does every neighbourhood function of `D` in `P`,
for `(P, D) ≅ (P', D')`. -/
theorem eventually_isStdBallPair_of_plEquiv {q n : ℕ} {P D : Set E} {P' D' : Set F}
    (Φ : PLEquiv P P') (hΦ : Φ.MapsPair D D')
    (h' : ∀ ψ' : F → ℝ, IsNbhdFn P' D' ψ' →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair q n {z ∈ P' | ψ' z ≤ ε} D')
    {ψ : E → ℝ} (hψ : IsNbhdFn P D ψ) (hDP : D ⊆ P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair q n {x ∈ P | ψ x ≤ ε} D := by
  classical
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := Φ.exists_maps
  have hgP : ∀ y ∈ P', g y ∈ P := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact (Φ.toHomeomorph.symm ⟨y, hy⟩).2
  have hgΦ : ∀ x : P, g (Φ.toHomeomorph x) = x := fun x => by
    rw [hge]; simp
  have hψ' : IsNbhdFn P' D' (fun y => ψ (g y)) := by
    refine ⟨hψ.1.comp hg hgP, fun y hy => hψ.2.1 _ (hgP y hy), fun y hy => ?_⟩
    show ψ (g y) = 0 ↔ y ∈ D'
    rw [hψ.2.2 _ (hgP y hy)]
    have := hΦ (Φ.toHomeomorph.symm ⟨y, hy⟩)
    rw [Homeomorph.apply_symm_apply] at this
    rw [hge ⟨y, hy⟩]
    exact this.symm
  filter_upwards [h' _ hψ', self_mem_nhdsWithin] with ε hstd (hε : (0 : ℝ) < ε)
  have hmaps : Φ.MapsPair {x ∈ P | ψ x ≤ ε} {z ∈ P' | ψ (g z) ≤ ε} := fun x => by
    show ((Φ.toHomeomorph x : F) ∈ P' ∧ ψ (g (Φ.toHomeomorph x)) ≤ ε) ↔ ((x : E) ∈ P ∧ ψ x ≤ ε)
    rw [hgΦ]
    exact ⟨fun h => ⟨x.2, h.2⟩, fun h => ⟨(Φ.toHomeomorph x).2, h.2⟩⟩
  let ΦN := Φ.restrictPair (A := {x ∈ P | ψ x ≤ ε}) (B := {z ∈ P' | ψ (g z) ≤ ε})
    (fun x hx => hx.1) (fun z hz => hz.1) hmaps
  have hΦN : ΦN.MapsPair D D' := fun x => by
    have := PLEquiv.restrictPair_apply Φ (A := {x ∈ P | ψ x ≤ ε}) (B := {z ∈ P' | ψ (g z) ≤ ε})
      (fun x hx => hx.1) (fun z hz => hz.1) hmaps x
    show (ΦN.toHomeomorph x : F) ∈ D' ↔ (x : E) ∈ D
    rw [this]
    exact hΦ _
  have hDN : D ⊆ {x ∈ P | ψ x ≤ ε} := fun x hx =>
    ⟨hDP hx, by rw [(hψ.2.2 x (hDP hx)).2 hx]; exact hε.le⟩
  exact hstd.of_pairPLHomeomorphic hDN ⟨ΦN.symm, hΦN.symm⟩

/-! ### Balls collapse to a point -/

omit [FiniteDimensional ℝ F] in
/-- A PL ball collapses onto one of its points (`collapses_image_cube`, through the affine
map `[-1,1]^m → [0,1]^m`). -/
theorem exists_collapses_of_isPLBall {m : ℕ} {B : Set E} (hB : IsPLBallE m B) :
    ∃ x₀ ∈ B, Collapses B {x₀} := by
  obtain ⟨e⟩ := hB
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  have hfB : ∀ x ∈ TopComb.unitCube m, f x ∈ B := fun x hx => by
    rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph _).2
  have hfinj : InjOn f (TopComb.unitCube m) := fun x hx y hy h => by
    rw [hfe ⟨x, hx⟩, hfe ⟨y, hy⟩] at h
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext h))
  have hfim : f '' TopComb.unitCube m = B := by
    refine Subset.antisymm (fun _ ⟨x, hx, h⟩ => h ▸ hfB x hx) fun y hy => ?_
    refine ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
    rw [hfe (e.toHomeomorph.symm ⟨y, hy⟩)]; simp
  set φ : (Fin m → ℝ) → E := fun x => f (cubeAffInv m x)
  have hφ : TauCeti.IsPLOn φ (Cube m) :=
    hf.comp (isPLOn_continuousAffineMap _ _) (mapsTo_cubeAffInv m)
  have hφinj : InjOn φ (Cube m) := fun x hx y hy h => by
    have := hfinj (mapsTo_cubeAffInv m hx) (mapsTo_cubeAffInv m hy) h
    rw [← cubeAff_cubeAffInv x, this, cubeAff_cubeAffInv]
  have hφim : φ '' Cube m = B := by
    rw [← hfim, show φ = f ∘ cubeAffInv m from rfl, image_comp]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 (mapsTo_cubeAffInv m)) fun x hx => ?_
    exact ⟨cubeAff m x, mapsTo_cubeAff m hx, cubeAffInv_cubeAff x⟩
  have h0 : (0 : Fin m → ℝ) ∈ Metric.ball (0 : Fin m → ℝ) 1 := Metric.mem_ball_self one_pos
  refine ⟨φ 0, hφim ▸ mem_image_of_mem φ (Metric.ball_subset_closedBall h0), ?_⟩
  rw [← hφim]
  exact collapses_image_cube m hφ hφinj h0

end PairCollar

open PairCollar in
/-- **C4** (`PairNbhdStmt (n + 1)`), from the supported pair step `S0PairStmt`, the
pair collar `PairCollarStmt`, `Pₙ` and `Sₙ`. `BallComplementStmt` is not used. -/
theorem pairNbhdStmt_of_S0 (hS0 : S0PairStmt)
    (hcol : ∀ n, UnknotBallStmt n → ∀ q, n + 3 ≤ q → PairCollarStmt (q + 1) (n + 1)) (n : ℕ)
    (hP : UnknotBallStmt n) (hS : UnknotSphereStmt n) : PairNbhdStmt (n + 1) := by
  classical
  intro q' hq' E _ _ _ P D ψ h hψ
  obtain ⟨q, rfl⟩ : ∃ q, q' = q + 1 := ⟨q' - 1, by omega⟩
  have hq : n + 3 ≤ q := by omega
  have hlf : IsLocallyFlatPair (q + 1) (n + 1) P D :=
    h.isLocallyFlatPair_of_unknot (n := n + 1) hP hS hq'
  have hPp : IsCompactPolyhedron P := by
    obtain ⟨e⟩ := h.1.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hDp : IsCompactPolyhedron D := by
    obtain ⟨e⟩ := h.1.2.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hDP : D ⊆ P := h.1.2.2
  have hLp : IsCompactPolyhedron (plBoundary (q + 1) P) := by
    obtain ⟨eL⟩ := h.1.1.isPLSphere_plBoundary
    exact eL.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (q + 1))
  have hMp : IsCompactPolyhedron (plBoundary (n + 1) D) := by
    obtain ⟨eL⟩ := h.1.2.1.isPLSphere_plBoundary
    exact eL.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (n + 1))
  have hLDM : plBoundary (q + 1) P ∩ D = plBoundary (n + 1) D := by
    rw [inter_comm]; exact h.2
  have hML : plBoundary (n + 1) D ⊆ plBoundary (q + 1) P := hLDM ▸ inter_subset_left
  set P' := extCollar P (plBoundary (q + 1) P)
  set D' := extCollar D (plBoundary (n + 1) D)
  set D₀ : Set (E × ℝ) := (fun x => (x, (0 : ℝ))) '' D with hD₀def
  have hD'P' : D' ⊆ P' := extCollar_mono hDP hML
  obtain ⟨Φ, hΦD, hΦb⟩ := hcol n hP q hq E P D h hlf
  have h' : IsProperBallPair (q + 1) (n + 1) P' D' := h.of_pairPLHomeomorphic hD'P' ⟨Φ, hΦD⟩
  -- the boundary of `P⁺` is the outer end
  have hbP' : ∀ z ∈ plBoundary (q + 1) P', z.2 = 1 := by
    intro z hz
    rw [Φ.plBoundary_target h.1.1] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact (hΦb x).1 hx
  have hD₀D' : D₀ ⊆ D' := fun z hz => Or.inl hz
  have hD₀b : ∀ z ∈ D₀, z ∉ plBoundary (n + 1) D' := by
    rintro _ ⟨x, -, rfl⟩ hz
    have hz' : (x, (0 : ℝ)) ∈ plBoundary (q + 1) P' := by
      rw [← h'.2] at hz; exact hz.2
    have := hbP' _ hz'
    norm_num at this
  have hD₀p : IsCompactPolyhedron D₀ := hDp.image (isPLOn_continuousAffineMap incl D)
  have hD₀ball : IsPLBallE (n + 1) D₀ :=
    h.1.2.1.of_plEquiv (PLEquiv.ofInjOn' hDp (isPLOn_continuousAffineMap incl D)
      (fun x _ y _ hxy => congrArg Prod.fst hxy) rfl)
  obtain ⟨x₀, hx₀, hcolD₀⟩ := exists_collapses_of_isPLBall hD₀ball
  have hbd : ExpansionInv P' D' D₀ D' :=
    expansionInv_extCollar hPp hDp hDP hLp (plBoundary_subset _ _) hMp hLDM
  exact eventually_isStdBallPair_of_plEquiv Φ hΦD
    (fun ψ' hψ' => h'.eventually_isStdBallPair_of_boundaryStep hS0 hP hS hq hD₀p hD₀D' hD₀b
      hx₀ hcolD₀ hbd hψ') hψ hDP

/-- **C4** (`PairNbhdStmt (n + 1)`) from the pair collar, `Pₙ` and `Sₙ`; `S0PairStmt` is
`TopComb.s0PairStmt`. -/
theorem pairNbhdStmt_of_collar (hcol : ∀ q n, PairCollarStmt q n) (n : ℕ)
    (hP : UnknotBallStmt n) (hS : UnknotSphereStmt n) : PairNbhdStmt (n + 1) :=
  pairNbhdStmt_of_S0 s0PairStmt (fun n _ q _ => hcol (q + 1) (n + 1)) n hP hS

end TopComb
