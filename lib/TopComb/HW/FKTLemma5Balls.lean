module

public import TopComb.HW.FKTWeberGP
public import TopComb.MW.PLB.GenPos
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# Step B of Weber's theorem: sublevel balls with proper sub-balls

* `isPLBallE_of_isSublevelBall`: the ball of `collapsibleSublevelBall` and its boundary;
  `eventually_sublevel_ball`: the small sublevel sets of a neighbourhood function of a collapsible
  polyhedron are PL balls in any given neighbourhood of it.
* `eventually_sublevel_properPair`: a sublevel ball meets a submanifold in a proper ball when the
  zero set does so collapsibly.
* `IsPLSphere.isPLInteriorPoint`: points of a PL sphere are interior points.
* `weberE`: the outer sublevel set `{x ∈ Q | G x ≥ 1, ψ x ≤ ε}` (Weber's `E`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.HW

/-! ### Sublevel balls with proper sub-balls -/

section Sublevel

variable {s : ℕ}

/-- **The ball of a sublevel ball and its boundary**: if `IsSublevelBall n M f t`, then
`{x ∈ M | f x ≤ t}` is a PL `n`-ball whose boundary is the level set `{f = t}`. -/
theorem isPLBallE_of_isSublevelBall {n : ℕ} {M : Set (Fin s → ℝ)} {f : (Fin s → ℝ) → ℝ} {t : ℝ}
    (h : IsSublevelBall n M f t) :
    IsPLBallE n {x ∈ M | f x ≤ t} ∧
      ∀ x ∈ {x ∈ M | f x ≤ t}, x ∈ plBoundary n {x ∈ M | f x ≤ t} ↔ f x = t := by
  obtain ⟨g, hg, hi, him, hlev⟩ := h
  let e := PLEquiv.ofInjOn' (isCell_closedBall n).isCompactPolyhedron hg.isPLOn hi him
  have ev (x : closedBall (0 : Fin n → ℝ) 1) : (e.toHomeomorph x : Fin s → ℝ) = g x :=
    PLEquiv.ofInjOn'_apply _ _ _ _ _
  refine ⟨(isPLBall_closedBall n).of_plEquiv e, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := him.ge hx
  rw [← ev ⟨z, hz⟩, e.image_plBoundary (isPLBall_closedBall n), plBoundary_closedBall, ev]
  exact (hlev z hz).symm

/-- **Sublevel balls.** Let `ψ` be a neighbourhood function of a collapsible `C` in a PL
`m`-manifold `M`, with the points of `C` PL interior points of `M`. Then for all small `ε > 0`,
`B = {x ∈ M | ψ x ≤ ε}` is a PL `m`-ball whose boundary is the level set `{ψ = ε}`, it contains
`C` off its boundary, and it lies in any given open set `U ⊇ C`. -/
theorem eventually_sublevel_ball {m : ℕ} {M C : Set (Fin s → ℝ)} {ψ : (Fin s → ℝ) → ℝ}
    (hM : IsPLManifold m M) (hψ : IsNbhdFn M C ψ) (hcol : ∃ x₀ ∈ C, Collapses C {x₀})
    (hCM : C ⊆ M) (hint : ∀ x ∈ C, IsPLInteriorPoint m M x) {U : Set (Fin s → ℝ)}
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE m {x ∈ M | ψ x ≤ ε} ∧
      (∀ x ∈ {x ∈ M | ψ x ≤ ε}, x ∈ plBoundary m {x ∈ M | ψ x ≤ ε} ↔ ψ x = ε) ∧
      C ⊆ {x ∈ M | ψ x ≤ ε} \ plBoundary m {x ∈ M | ψ x ≤ ε} ∧ {x ∈ M | ψ x ≤ ε} ⊆ U := by
  have fm := hψ.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hM.1.isCompact
  have mb := collapsibleSublevelBall supportedC2Stmt hM hcol hCM hint fm hψ.2.1 hψ.2.2
  have small := eventually_sublevel_subset hM.1.isCompact hψ.1.continuousOn hψ.2.1 hU
    fun x hx he => hCU ((hψ.2.2 x hx).1 he)
  filter_upwards [mb, small, self_mem_nhdsWithin] with ε hε hsm (hε0 : 0 < ε)
  obtain ⟨hball, hbd⟩ := isPLBallE_of_isSublevelBall hε
  refine ⟨hball, hbd, fun x hx => ?_, hsm⟩
  have hx0 : ψ x = 0 := (hψ.2.2 x (hCM hx)).2 hx
  have hxB : x ∈ {x ∈ M | ψ x ≤ ε} := ⟨hCM hx, by rw [hx0]; exact hε0.le⟩
  exact ⟨hxB, fun h => by rw [(hbd x hxB).1 h] at hx0; exact hε0.ne' hx0⟩

/-- **Sublevel balls with proper sub-balls.** If moreover `V ⊆ M` is a PL `k`-manifold such that
`C ∩ V` is collapsible and its points are PL interior points of `V`, then for all small `ε > 0`
the sublevel ball `{x ∈ M | ψ x ≤ ε}` meets `V` in a proper `k`-ball. -/
theorem eventually_sublevel_properPair {m k : ℕ} {M V C : Set (Fin s → ℝ)}
    {ψ : (Fin s → ℝ) → ℝ} (hM : IsPLManifold m M) (hV : IsPLManifold k V) (hVM : V ⊆ M)
    (hψ : IsNbhdFn M C ψ) (hcol : ∃ x₀ ∈ C, Collapses C {x₀}) (hCM : C ⊆ M)
    (hint : ∀ x ∈ C, IsPLInteriorPoint m M x)
    (hcolV : ∃ x₀ ∈ C ∩ V, Collapses (C ∩ V) {x₀})
    (hintV : ∀ x ∈ C ∩ V, IsPLInteriorPoint k V x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsProperBallPair m k {x ∈ M | ψ x ≤ ε} ({x ∈ M | ψ x ≤ ε} ∩ V) := by
  have fm := hψ.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hM.1.isCompact
  have fl := (hψ.1.mono hVM).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    hV.1.isCompact
  have mb := collapsibleSublevelBall supportedC2Stmt hM hcol hCM hint fm hψ.2.1 hψ.2.2
  have lb := collapsibleSublevelBall supportedC2Stmt (X := C ∩ V) hV hcolV inter_subset_right
    hintV fl (fun x hx => hψ.2.1 x (hVM hx))
    (fun x hx => by rw [hψ.2.2 x (hVM hx)]; exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩)
  filter_upwards [mb, lb] with t mt lt
  obtain ⟨mball, mbd⟩ := isPLBallE_of_isSublevelBall mt
  obtain ⟨dball, dbd⟩ := isPLBallE_of_isSublevelBall lt
  have heq : {x ∈ M | ψ x ≤ t} ∩ V = {x ∈ V | ψ x ≤ t} := by
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hVM h.1, h.2⟩, h.1⟩⟩
  rw [heq]
  have sub : {x ∈ V | ψ x ≤ t} ⊆ {x ∈ M | ψ x ≤ t} := fun x hx => ⟨hVM hx.1, hx.2⟩
  refine ⟨⟨mball, dball, sub⟩, ?_⟩
  ext x
  by_cases hx : x ∈ {x ∈ V | ψ x ≤ t}
  · rw [mem_inter_iff, and_iff_right hx, mbd x (sub hx), dbd x hx]
  · exact iff_of_false (fun h => hx h.1) (fun h => hx (plBoundary_subset _ _ h))

end Sublevel

/-! ### Points of a PL sphere are interior points -/

/-- **The points of a PL `n`-sphere (`n ≥ 1`) are PL interior points.** -/
theorem IsPLSphere.isPLInteriorPoint {s n : ℕ} (hn : 0 < n) {S : Set (Fin s → ℝ)}
    (hS : IsPLSphere n S) {x : Fin s → ℝ} (hx : x ∈ S) : IsPLInteriorPoint n S x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨N, e, ns, e0, -⟩ := UKCollar.exists_hemisphere_chart hS hx
  have hb := (isPLBall_crossBall (j + 1)).of_plEquiv e
  have nb : x ∉ plBoundary (j + 1) N := by
    rw [← e0, e.image_plBoundary (isPLBall_crossBall (j + 1)), plBoundary_crossBall]
    simp [crossSphere]
  exact ⟨N, ns, hb, UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hS.isPLManifold hb ns
    (e0 ▸ (e.toHomeomorph _).2) nb, nb⟩

/-! ### The ball `E` -/

section BallE

variable {d : ℕ}

/-- The outer sublevel set `{x ∈ closedBall 0 R | G x ≥ 1, ψ x ≤ ε}` (Weber's `E` for the gauge
`G` of `N`). -/
def weberE (G : (Fin d → ℝ) → ℝ) (R : ℝ) (ψ : (Fin d → ℝ) → ℝ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 1 ≤ G x ∧ ψ x ≤ ε}

end BallE

end TopComb.HW
