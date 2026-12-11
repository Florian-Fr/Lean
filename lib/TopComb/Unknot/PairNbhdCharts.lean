module

public import TopComb.Unknot.PairNbhdInterior

@[expose] public section

/-!
# C4: centred charts at interior points of `D`

At a point `x ∈ D − ∂D` of a proper `(q+1, n+1)` ball pair of codimension `≥ 3`, the link pair is
a sphere pair (B2), standard by `Sₙ`; coning its chart from `x` gives a standard chart
`(crossBall, coordSub) ≅ (x * L, x * (L ∩ D))` sending `0` to `x`. Rescaling the model by a small
factor makes the image of the open model ball a neighbourhood in `P` of each of its points (the
hypothesis of `TopComb.expansionInv_of_centredCharts`).

## Main results

* `TopComb.exists_rescaled_chart`: the rescaling.
* `TopComb.IsProperBallPair.exists_centredChart`.
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem zero_mem_crossBall (q : ℕ) : (0 : Fin q → ℝ) ∈ crossBall q := by
  simp [mem_crossBall, l1Norm_zero]

/-- **Rescaling a chart.** A chart `Φ : crossBall ≅ U ⊆ P` with `U` a neighbourhood in `P` of
`Φ 0`, carrying `coordSub` onto `D`, restricts (after rescaling the model) to a chart `e` with the
same centre whose open part is a neighbourhood in `P` of each of its points. -/
theorem exists_rescaled_chart {q n : ℕ} {P D U : Set E} (Φ : PLEquiv (crossBall q) U)
    (hUP : U ⊆ P) (hΦD : Φ.MapsPair (coordSub q n) D)
    (hU : U ∈ 𝓝[P] (Φ.toHomeomorph ⟨0, zero_mem_crossBall q⟩ : E)) :
    ∃ (U' : Set E) (e : PLEquiv (crossBall q) U'), U' ⊆ P ∧ e.MapsPair (coordSub q n) D ∧
      (e.toHomeomorph ⟨0, zero_mem_crossBall q⟩ : E) =
        Φ.toHomeomorph ⟨0, zero_mem_crossBall q⟩ ∧
      ∀ p : crossBall q, l1Norm (p : Fin q → ℝ) < 1 → U' ∈ 𝓝[P] (e.toHomeomorph p : E) := by
  classical
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := Φ.exists_maps
  have h0 := zero_mem_crossBall q
  set x := (Φ.toHomeomorph ⟨0, h0⟩ : E)
  have hfB : ∀ p (hp : p ∈ crossBall q), f p = (Φ.toHomeomorph ⟨p, hp⟩ : E) := fun p hp =>
    hfe ⟨p, hp⟩
  obtain ⟨V, hVo, hxV, hVU⟩ := mem_nhdsWithin.1 hU
  -- `f` is continuous on the model ball; choose `ρ` with `f (ρ-ball) ⊆ V`
  have hfc : ContinuousWithinAt f (crossBall q) 0 := hf.continuousOn 0 h0
  have hf0 : f 0 = x := hfB 0 h0
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo x hxV
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 hfc ε hε
  -- `ℓ¹` dominates the sup norm
  set ρ : ℝ := min (1 / 2) (δ / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (half_pos hδ)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsmall : ∀ p : Fin q → ℝ, l1Norm p ≤ ρ → p ∈ crossBall q ∧ f p ∈ V := fun p hp => by
    have hpB : p ∈ crossBall q := by
      show l1Norm p ≤ 1; linarith
    refine ⟨hpB, hεV ?_⟩
    rw [← hf0]
    refine hδf hpB ?_
    rw [dist_zero_right]
    exact lt_of_le_of_lt (norm_le_l1Norm p) (by
      have : ρ ≤ δ / 2 := min_le_right _ _
      linarith)
  -- the rescaled chart
  set U' : Set E := f '' l1Ball q ρ
  have hsc : ∀ p ∈ crossBall q, ρ • p ∈ l1Ball q ρ := fun p hp => by
    show l1Norm (ρ • p) ≤ ρ
    rw [l1Norm_smul, abs_of_pos hρ]
    nlinarith [mem_crossBall.1 hp, l1Norm_nonneg p]
  have hscB : ∀ p ∈ crossBall q, ρ • p ∈ crossBall q := fun p hp => (hsmall _ (hsc p hp)).1
  have hinj : InjOn (fun p => f (ρ • p)) (crossBall q) := fun p hp p' hp' h => by
    simp only at h
    rw [hfB _ (hscB p hp), hfB _ (hscB p' hp')] at h
    have := congrArg Subtype.val (Φ.toHomeomorph.injective (Subtype.ext h))
    exact smul_right_injective _ hρ.ne' this
  have him : (fun p => f (ρ • p)) '' crossBall q = U' := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨ρ • p, hsc p hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨ρ⁻¹ • p, ?_, by simp [smul_smul, hρ.ne']⟩
      show l1Norm (ρ⁻¹ • p) ≤ 1
      rw [l1Norm_smul, abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ, mul_one]
      exact hp
  have hpl : TauCeti.IsPLOn (fun p => f (ρ • p)) (crossBall q) :=
    hf.comp (isPLOn_continuousAffineMap
      (ρ • ContinuousLinearMap.id ℝ (Fin q → ℝ)).toContinuousAffineMap _) fun p hp => hscB p hp
  let e : PLEquiv (crossBall q) U' :=
    PLEquiv.ofInjOn' (isCompactPolyhedron_crossBall q) hpl hinj him
  have he : ∀ p : crossBall q, (e.toHomeomorph p : E) = f (ρ • (p : Fin q → ℝ)) := fun p =>
    PLEquiv.ofInjOn'_apply _ _ _ _ p
  have hU'U : U' ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hfB p (hsmall p hp).1]; exact Subtype.coe_prop _
  refine ⟨U', e, hU'U.trans hUP, fun p => ?_, ?_, fun p hp => ?_⟩
  · rw [he, hfB _ (hscB p p.2), hΦD]
    constructor
    · intro h i hi
      have := h i hi
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hρ.ne'
    · intro h
      exact smul_mem_coordSub ρ h
  · rw [he]; simp [hf0, x]
  · -- `U'` is a neighbourhood in `P` of `e p`
    have hyl : l1Norm (ρ • (p : Fin q → ℝ)) < ρ := by
      rw [l1Norm_smul, abs_of_pos hρ]; nlinarith
    have hyV : (e.toHomeomorph p : E) ∈ V := by rw [he]; exact (hsmall _ hyl.le).2
    set y := (e.toHomeomorph p : E)
    have hyU : y ∈ U := hVU ⟨hyV, hUP (hU'U (e.toHomeomorph p).2)⟩
    have hgc : ContinuousOn g U := hg.continuousOn
    obtain ⟨O, hOo, hO⟩ := (continuousOn_iff'.1 hgc) {z | l1Norm z < ρ}
      (isOpen_lt continuous_l1Norm continuous_const)
    have hgy : g y = ρ • (p : Fin q → ℝ) := by
      rw [hge ⟨y, hyU⟩]
      have : (⟨y, hyU⟩ : U) = Φ.toHomeomorph ⟨ρ • (p : Fin q → ℝ), hscB p p.2⟩ :=
        Subtype.ext (by rw [he, hfB])
      rw [this]; simp
    have hyO : y ∈ O := by
      have : y ∈ g ⁻¹' {z | l1Norm z < ρ} ∩ U := ⟨by show l1Norm (g y) < ρ; rw [hgy]; exact hyl, hyU⟩
      rw [hO] at this; exact this.1
    refine mem_nhdsWithin.2 ⟨O ∩ V, hOo.inter hVo, ⟨hyO, hyV⟩, fun w hw => ?_⟩
    have hwU : w ∈ U := hVU ⟨hw.1.2, hw.2⟩
    have hwg : l1Norm (g w) < ρ := by
      have : w ∈ g ⁻¹' {z | l1Norm z < ρ} ∩ U := by rw [hO]; exact ⟨hw.1.1, hwU⟩
      exact this.1
    refine ⟨g w, hwg.le, ?_⟩
    rw [hge ⟨w, hwU⟩, hfB _ ((hge ⟨w, hwU⟩) ▸ (Φ.toHomeomorph.symm ⟨w, hwU⟩).2)]
    simp

/-- **Centred charts at interior points of `D`.** In a proper `(q+1, n+1)` ball pair of
codimension `≥ 3`, every `x ∈ D − ∂D` has a standard chart of `(P, D)` centred at `x` whose open part
is a neighbourhood in `P` of each of its points, given `Sₙ`. -/
theorem IsProperBallPair.exists_centredChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q n : ℕ} (hS : UnknotSphereStmt n) (hq : n + 3 ≤ q) {P D : Set E}
    (h : IsProperBallPair (q + 1) (n + 1) P D) {x : E} (hx : x ∈ D)
    (hxb : x ∉ plBoundary (n + 1) D) :
    ∃ (U : Set E) (e : PLEquiv (crossBall (q + 1)) U), U ⊆ P ∧
      e.MapsPair (coordSub (q + 1) (n + 1)) D ∧
      (e.toHomeomorph ⟨0, zero_mem_crossBall (q + 1)⟩ : E) = x ∧
      ∀ p : crossBall (q + 1), l1Norm (p : Fin (q + 1) → ℝ) < 1 →
        U ∈ 𝓝[P] (e.toHomeomorph p : E) := by
  obtain ⟨L, hN, hcone, hint, -⟩ :=
    linkPairBallStmt_of boundaryStmt linkBoundaryStmt q n E P D h x hx
  obtain ⟨-, -, φ, hφ⟩ := hS q hq E L (L ∩ D) (hint hxb)
  obtain ⟨Φ, hΦ, -, hΦ0⟩ := exists_coneExtension_model (Nat.succ_pos n) (by omega)
    inter_subset_left φ hφ hN.2.2.1
  have hΦD : Φ.MapsPair (coordSub (q + 1) (n + 1)) D := fun y => by
    rw [← hΦ y, ← hcone]
    exact ⟨fun h' => ⟨(Φ.toHomeomorph y).2, h'⟩, fun h' => h'.2⟩
  have hU : coneSet x L ∈ 𝓝[P] (Φ.toHomeomorph ⟨0, zero_mem_crossBall (q + 1)⟩ : E) := by
    rw [hΦ0]; exact hN.2.2.2.2
  obtain ⟨U', e, hU'P, heD, he0, hopen⟩ := exists_rescaled_chart Φ hN.2.2.2.1 hΦD hU
  exact ⟨U', e, hU'P, heD, he0.trans hΦ0, hopen⟩

/-- **C4 modulo the boundary step.** Let `(P, D)` be a proper `(q+1, n+1)` ball pair of
codimension `≥ 3`, and `X ⊆ D − ∂D` a compact polyhedron collapsing to a point `x₀ ∈ X`. If
`ExpansionInv P D X D` (the boundary step: shrinking `D` onto `X` relative to `D`), then
`({ψ ≤ ε}, D)` is standard for every neighbourhood function `ψ` of `D` and all small `ε`,
given `S0PairStmt`, `Pₙ` and `Sₙ`. -/
theorem IsProperBallPair.eventually_isStdBallPair_of_boundaryStep {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hS0 : S0PairStmt) {q n : ℕ}
    (hP : UnknotBallStmt n) (hS : UnknotSphereStmt n) (hq : n + 3 ≤ q) {P D : Set E}
    (h : IsProperBallPair (q + 1) (n + 1) P D) {X : Set E} {x₀ : E} (hX : IsCompactPolyhedron X)
    (hXD : X ⊆ D) (hXb : ∀ x ∈ X, x ∉ plBoundary (n + 1) D) (hx₀ : x₀ ∈ X)
    (hcol : Collapses X {x₀}) (hbd : ExpansionInv P D X D) {ψ : E → ℝ} (hψ : IsNbhdFn P D ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair (q + 1) (n + 1) {x ∈ P | ψ x ≤ ε} D := by
  have hPp : IsCompactPolyhedron P := by
    obtain ⟨e⟩ := h.1.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hDp : IsCompactPolyhedron D := by
    obtain ⟨e⟩ := h.1.2.1
    exact e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hDP : D ⊆ P := h.1.2.2
  have hinner : ExpansionInv P X {x₀} D :=
    expansionInv_of_centredCharts hS0 hPp hDp hDP hX hXD hcol fun x hx =>
      h.exists_centredChart hS hq (hXD hx) (hXb x hx)
  exact h.eventually_isStdBallPair_of_expansionInv hP hS hq (hXD hx₀)
    (ExpansionInv.trans hPp hX (hXD.trans hDP) hbd hinner) hψ

end TopComb
