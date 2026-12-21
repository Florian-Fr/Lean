module

public import TopComb.HW.FKTExteriorProduct
public import TopComb.HW.FKTNbhdFn
public import TopComb.HW.FKTCubeSphere
public import TopComb.HW.FKTSliceWeber
public import TopComb.Unknot.SublevelBall
public import TopComb.Unknot.SublevelBoundary
public import TopComb.Unknot.CornerC2
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.BallLocal
public import TopComb.Unknot.CubeForms
public import TopComb.Unknot.Model
public import TopComb.PLMfd.Sphere

@[expose] public section

/-!
# Step B of Weber's theorem: the balls `E` and `B` of Lemma 5 (W4)

The ball `J` of Weber's Lemma 5 is built from two balls ([We67, §6], (viii) of the proof of
Lemma 5; here `J` is taken to be `J = E ∪ κ ((Δ * B) × [0, η])`):

* `E`, a relative regular neighbourhood of Weber's `C₄` in `ℝ^m − N̊`: the outer sublevel set
  `{x ∈ Q | G x ≥ 1, ψ x ≤ ε}` of a neighbourhood function `ψ` of `C₄` that is constant along the
  lines of the collar of `∂N` (`exists_weberE`, from `exists_trace_exterior_product` and
  `eventually_relSublevel_ball_of_product`). It is a PL `m`-ball, a product along the half
  collar, with boundary the level set together with `E ∩ ∂N`, and it lies in any given
  neighbourhood of `C₄` for small `ε`.
* `B`, a regular neighbourhood of Weber's `C₃` in the link sphere `S = Φ.link δ`
  (`TubeFrame.exists_weberB`): a PL `(m₀ - 1)`-ball with `C₃` in its interior, in any given
  neighbourhood of `C₃`, which meets given PL submanifolds `Vⱼ ⊆ S` (Weber's `f(Λ_σ)`,
  `f(Λ_τ)`) in proper balls, provided `C₃ ∩ Vⱼ` is collapsible and interior in `Vⱼ` (f) 3), 4)).

General pieces: `isPLBallE_of_isSublevelBall` (the ball of `collapsibleSublevelBall` and its
boundary), `eventually_sublevel_properPair` (a sublevel ball meets a submanifold in a proper ball
when the zero set does so collapsibly), `IsPLSphere.isPLInteriorPoint` (points of a PL sphere are
interior points) and `TubeFrame.isPLSphere_link` (the link sphere is a PL sphere).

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

/-! ### The link sphere -/

section Link

variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ι → Fin d → ℝ}

/-- **The link sphere `Φ.link δ` of Weber's neighbourhood is a PL `n`-sphere** (`m₀ = n + 1`
transversal coordinates): the affine section `Φ.sec` maps the cube sphere of radius `δ` onto it. -/
theorem TubeFrame.isPLSphere_link {n : ℕ} (Φ : TubeFrame a (n + 1)) {δ : ℝ} (hδ : 0 < δ) :
    IsPLSphere n (Φ.link δ) := by
  have h0 : IsPLSphere n (sphere (0 : Fin (n + 1) → ℝ) δ) := by
    rw [← frontier_closedBall' (0 : Fin (n + 1) → ℝ) δ]
    exact isPLSphere_frontier_of_mem_interior (isConvexCell_closedBall 0 δ)
      (ball_subset_interior_closedBall (mem_ball_self hδ))
  have him : Φ.sec '' sphere 0 δ = Φ.link δ := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Φ.sec_mem_link hw
    · intro hy
      exact ⟨Φ.ω y, mem_sphere_zero_iff_norm.2 hy.2, Φ.sec_ω_of_mem_link hy⟩
  exact h0.of_plEquiv (PLEquiv.ofInjOn' h0.isPLManifold.1
    (isPiecewiseAffineOn_affineMap Φ.sec _).isPLOn Φ.sec_injective.injOn him)

/-- **Weber's ball `B`** ([We67, §6], (viii) and f) of Lemma 5). Let `S = Φ.link δ` be the link
sphere (an `n`-sphere, `n ≥ 1`) and `C ⊆ S` a collapsible compact polyhedron (Weber's `C₃`).
Some neighbourhood function `ψ` of `C` in `S` has, for all small `ε > 0`, the sublevel set
`B = {y ∈ S | ψ y ≤ ε}` a PL `n`-ball with boundary the level set `{ψ = ε}`, containing `C` off
its boundary, inside a given open `U ⊇ C`, and meeting each given PL `kⱼ`-manifold `Vⱼ ⊆ S`
(Weber's `f(Λ_σ)`, `f(Λ_τ)`) in a proper `kⱼ`-ball, provided `C ∩ Vⱼ` is collapsible and
consists of PL interior points of `Vⱼ` (f) 3), 4)). -/
theorem TubeFrame.exists_weberB {n : ℕ} (Φ : TubeFrame a (n + 1)) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) {C : Set (Fin d → ℝ)} (hcol : ∃ z, Collapses C {z}) (hCS : C ⊆ Φ.link δ)
    {r : ℕ} (V : Fin r → Set (Fin d → ℝ)) (kV : Fin r → ℕ) (hV : ∀ j, IsPLManifold (kV j) (V j))
    (hVS : ∀ j, V j ⊆ Φ.link δ) (hcolV : ∀ j, ∃ z ∈ C ∩ V j, Collapses (C ∩ V j) {z})
    (hintV : ∀ j, ∀ x ∈ C ∩ V j, IsPLInteriorPoint (kV j) (V j) x) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ ψ : (Fin d → ℝ) → ℝ, IsNbhdFn (Φ.link δ) C ψ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPLBallE n {y ∈ Φ.link δ | ψ y ≤ ε} ∧
      (∀ y ∈ {y ∈ Φ.link δ | ψ y ≤ ε}, y ∈ plBoundary n {y ∈ Φ.link δ | ψ y ≤ ε} ↔ ψ y = ε) ∧
      C ⊆ {y ∈ Φ.link δ | ψ y ≤ ε} \ plBoundary n {y ∈ Φ.link δ | ψ y ≤ ε} ∧
      {y ∈ Φ.link δ | ψ y ≤ ε} ⊆ U ∧
      ∀ j, IsProperBallPair n (kV j) {y ∈ Φ.link δ | ψ y ≤ ε} ({y ∈ Φ.link δ | ψ y ≤ ε} ∩ V j) := by
  obtain ⟨z, hz⟩ := hcol
  have hcol' : ∃ x₀ ∈ C, Collapses C {x₀} := ⟨z, hz.subset (mem_singleton z), hz⟩
  have hS := Φ.isPLSphere_link hδ
  have hSm := hS.isPLManifold
  obtain ⟨ψ, hψ⟩ := exists_isNbhdFn hSm.1 (isCompactPolyhedron_of_collapses_point hz) hCS
  have hint : ∀ x ∈ C, IsPLInteriorPoint n (Φ.link δ) x := fun x hx =>
    IsPLSphere.isPLInteriorPoint hn hS (hCS hx)
  refine ⟨ψ, hψ, ?_⟩
  have hpairs := (Filter.eventually_all (ι := Fin r)).2 fun j =>
    eventually_sublevel_properPair hSm (hV j) (hVS j) hψ hcol' hCS hint (hcolV j) (hintV j)
  filter_upwards [eventually_sublevel_ball hSm hψ hcol' hCS hint hU hCU, hpairs] with ε h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩

end Link

/-! ### The ball `E` -/

section BallE

variable {d : ℕ}

/-- The outer sublevel set `{x ∈ closedBall 0 R | G x ≥ 1, ψ x ≤ ε}` (Weber's `E` for the gauge
`G` of `N`). -/
def weberE (G : (Fin d → ℝ) → ℝ) (R : ℝ) (ψ : (Fin d → ℝ) → ℝ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 1 ≤ G x ∧ ψ x ≤ ε}

/-- **Weber's ball `E`** ([We67, §6], (v), (vii), (viii) of the proof of Lemma 5). In the
situation of `exists_trace_exterior_product` with the cube `Q = closedBall 0 R`,
`R > 5 |r₁| + 2`: Weber's `C₄` (a collapsible compact polyhedron `C ⊇ X ∪ A` in `{G ≥ 1}`, of
dimension `≤ k + 1`, a product along the collar with base `A = C ∩ ∂N`, meeting each `Zⱼ` only
in `X ∪ κ (A × [0,1])`) has a neighbourhood function `ψ ≥ 0`, PL on `Q`, with zero set `C` on
`{G ≥ 1}`, constant along the lines of the half collar, such that for every open `U ⊇ C` and all
small `ε > 0` the set `E = weberE G R ψ ε` is a PL `d`-ball, with boundary the level set
`{G ≥ 1, ψ = ε}` together with `E ∩ ∂N = {y ∈ ∂N | ψ y ≤ ε}`, inside `U`, containing `C` (whose
points on `∂E` lie in `∂N`), and a product along the half collar: `κ (y, t) ∈ E ↔ y ∈ E` for
`y ∈ ∂N`, `0 ≤ t ≤ 1/2`. The other zero points of `ψ` down to the bottom of the half collar
lie on the lines over `C ∩ ∂N`, which lie in the interior of the cube with `C`. -/
theorem exists_weberE {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}
    {m : ℕ} (Φ : TubeFrame a m) {lam δ θ : ℝ} (hlam0 : 0 < lam) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {R : ℝ} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
    {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar (closedBall 0 R) {z | Φ.gauge lam δ z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x))
    (hg1 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ Φ.gauge lam δ x) ∧
      (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹))
    {k : ℤ} {X A : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty)
    (hXk : DimLE X k) (hAp : IsCompactPolyhedron A) (hAk : DimLE A k) (hk : 2 * k + 3 ≤ d)
    (hAL : A ⊆ {z | Φ.gauge lam δ z = 1})
    (hXA : ∀ x ∈ X, Φ.gauge lam δ x ≤ (1 - θ)⁻¹ → x ∈ κ '' (A ×ˢ Icc (0 : ℝ) 1))
    {r : ℕ} (Z : Fin r → Set (Fin d → ℝ)) (mZ : Fin r → ℤ) (hZ : ∀ j, DimLE (Z j) (mZ j))
    (hZk : ∀ j, k + mZ j + 2 ≤ d) {r₁ : ℝ}
    (hr₁ : X ∪ {z | Φ.gauge lam δ z ≤ (1 - θ)⁻¹} ∪ ⋃ j, Z j ⊆ closedBall 0 r₁)
    (hR : 5 * |r₁| + 2 < R) :
    ∃ C : Set (Fin d → ℝ), ((∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ A ⊆ C ∧ (∀ x ∈ C, 1 ≤ Φ.gauge lam δ x) ∧
      (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ A)) ∧
      C ∩ {z | Φ.gauge lam δ z = 1} = A ∧
      ∀ j, C ∩ Z j ⊆ X ∪ κ '' (A ×ˢ Icc (0 : ℝ) 1)) ∧
    ∃ ψ : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ψ (closedBall 0 R) ∧
      (∀ x ∈ closedBall (0 : Fin d → ℝ) R, 0 ≤ ψ x) ∧
      (∀ x ∈ closedBall (0 : Fin d → ℝ) R, 1 ≤ Φ.gauge lam δ x → (ψ x = 0 ↔ x ∈ C)) ∧
      (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ψ (κ (y, t)) = ψ y) ∧
      (∀ x ∈ closedBall (0 : Fin d → ℝ) R, ψ x = 0 → -1 / 2 ≤ g x →
        x ∈ C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0)) ∧
      C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0) ⊆
        interior (closedBall 0 R) ∧
      ∀ U : Set (Fin d → ℝ), IsOpen U → C ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsPLBallE d (weberE (Φ.gauge lam δ) R ψ ε) ∧
        plBoundary d (weberE (Φ.gauge lam δ) R ψ ε) =
          {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 1 ≤ Φ.gauge lam δ x ∧ ψ x = ε} ∪
            {y | Φ.gauge lam δ y = 1 ∧ ψ y ≤ ε} ∧
        weberE (Φ.gauge lam δ) R ψ ε ⊆ U ∧ C ⊆ weberE (Φ.gauge lam δ) R ψ ε ∧
        C ∩ plBoundary d (weberE (Φ.gauge lam δ) R ψ ε) ⊆ {z | Φ.gauge lam δ z = 1} ∧
        ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
          (κ (y, t) ∈ weberE (Φ.gauge lam δ) R ψ ε ↔ y ∈ weberE (Φ.gauge lam δ) R ψ ε) := by
  classical
  set G := Φ.gauge lam δ with hG_def
  have hR0 : 0 < R := by linarith [abs_nonneg r₁]
  have hball : closedBall (0 : Fin d → ℝ) (5 * |r₁| + 2) ⊆ interior (closedBall 0 R) :=
    (closedBall_subset_ball hR).trans ball_subset_interior_closedBall
  obtain ⟨C, hcol, hCp, hCk, hXC, hAC, hCQ, hCG, hprod, hCL, hCZ, hCb⟩ :=
    exists_trace_exterior_product Φ hlam0 hδ hθ0 hθ1 hc hg0 hg1 hXp hXne hXk hAp hAk hk hAL hXA
      Z mZ hZ hZk hr₁ (closedBall_subset_closedBall hR.le)
  have hr : r₁ ≤ 5 * |r₁| + 2 := by linarith [le_abs_self r₁, abs_nonneg r₁]
  have hCg : ∀ x ∈ C, 0 ≤ g x := fun x hx => (hg0 x (hCQ hx)).2 (hCG x hx)
  have hprod' : ∀ y ∈ {z | G z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ C) := by
    intro y hy t ht
    rw [hprod y hy t ht]
    refine ⟨fun h => hAC h, fun h => ?_⟩
    rw [← hCL]
    exact ⟨h, hy⟩
  have hint : C ∪ κ '' ((C ∩ {z | G z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0) ⊆
      interior (closedBall 0 R) := by
    rintro x (hx | ⟨⟨y, t⟩, ⟨⟨-, hy⟩, ht⟩, rfl⟩)
    · exact hball (hCb hx)
    · have hm : (y, t) ∈ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hy, by linarith [ht.1], by linarith [ht.2]⟩
      have hQ1 := hc.mapsTo hm
      have hGB : G (κ (y, t)) ≤ (1 - θ)⁻¹ :=
        ((hg1 _ hQ1).2).1 (by rw [hc.gκ _ hm]; show t ≤ 1; linarith [ht.2])
      exact hball (closedBall_subset_closedBall hr (hr₁ (Or.inl (Or.inr hGB))))
  obtain ⟨hz, hzC⟩ : ∃ z ∈ C, Collapses C {z} := by
    obtain ⟨z, hz⟩ := hcol
    exact ⟨z, hz.subset (mem_singleton z), hz⟩
  obtain ⟨ψ, hψpl, hψ0, hψZ, hψκ, hlow, hev⟩ := eventually_relSublevel_ball_of_product
    (isPLManifold_closedBall hR0) hc hCp hCQ hCg hprod' ⟨_, hzC.1, hzC.2⟩ hint
  have hψZ' : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 1 ≤ G x → (ψ x = 0 ↔ x ∈ C) :=
    fun x hx h1 => hψZ x hx ((hg0 x hx).2 h1)
  refine ⟨C, ⟨hcol, hCp, hCk, hXC, hAC, hCG, hprod, hCL, hCZ⟩, ψ, hψpl, hψ0, hψZ', hψκ, hlow,
    hint, fun U hU hCU => ?_⟩
  have hLQ := hc.subset
  -- the outer sublevel sets in terms of `G`
  have hEeq : ∀ ε, {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 0 ≤ g x ∧ ψ x ≤ ε} =
      weberE G R ψ ε := fun ε => by
    ext x
    exact ⟨fun h => ⟨h.1, (hg0 x h.1).1 h.2.1, h.2.2⟩,
      fun h => ⟨h.1, (hg0 x h.1).2 h.2.1, h.2.2⟩⟩
  have hlev : ∀ ε, {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 0 ≤ g x ∧ ψ x = ε} =
      {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 1 ≤ G x ∧ ψ x = ε} := fun ε => by
    ext x
    exact ⟨fun h => ⟨h.1, (hg0 x h.1).1 h.2.1, h.2.2⟩,
      fun h => ⟨h.1, (hg0 x h.1).2 h.2.1, h.2.2⟩⟩
  -- smallness
  have hGc : Continuous G :=
    continuousOn_univ.1 (Φ.isPiecewiseAffineOn_gauge lam δ univ).continuousOn
  set P := {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 1 ≤ G x} with hP
  have hPc : IsCompact P :=
    (isCompact_closedBall (0 : Fin d → ℝ) R).inter_right (isClosed_le continuous_const hGc)
  have hsmall := eventually_sublevel_subset hPc (hψpl.continuousOn.mono fun x hx => hx.1)
    (fun x hx => hψ0 x hx.1) hU fun x hx he => hCU ((hψZ' x hx.1 hx.2).1 he)
  filter_upwards [hev, hsmall, self_mem_nhdsWithin] with ε ⟨hJ, hJb⟩ hsm (hε0 : 0 < ε)
  rw [hEeq, hlev] at hJb
  rw [hEeq] at hJ
  have hCE : C ⊆ weberE G R ψ ε := fun x hx =>
    ⟨hCQ hx, hCG x hx, by rw [(hψZ' x (hCQ hx) (hCG x hx)).2 hx]; exact hε0.le⟩
  refine ⟨hJ, hJb, fun x hx => hsm ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩, hCE, ?_, ?_⟩
  · rintro x ⟨hxC, hxb⟩
    rw [hJb] at hxb
    rcases hxb with ⟨-, -, hψε⟩ | ⟨hxL, -⟩
    · rw [(hψZ' x (hCQ hxC) (hCG x hxC)).2 hxC] at hψε
      exact absurd hψε.symm hε0.ne'
    · exact hxL
  · intro y hy t ht
    have hm : (y, t) ∈ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hy, by linarith [ht.1], by linarith [ht.2]⟩
    have hQ1 := hc.mapsTo hm
    have hG1 : 1 ≤ G (κ (y, t)) := (hg0 _ hQ1).1 (by rw [hc.gκ _ hm]; exact ht.1)
    have hψe : ψ (κ (y, t)) = ψ y := hψκ y hy t ⟨by linarith [ht.1], ht.2⟩
    have hyQ : y ∈ closedBall (0 : Fin d → ℝ) R := hLQ hy
    have hy1 : 1 ≤ G y := le_of_eq (Eq.symm hy)
    constructor
    · rintro ⟨-, -, hle⟩
      exact ⟨hyQ, hy1, by rw [← hψe]; exact hle⟩
    · rintro ⟨-, -, hle⟩
      exact ⟨hQ1, hG1, by rw [hψe]; exact hle⟩

end BallE

end TopComb.HW
