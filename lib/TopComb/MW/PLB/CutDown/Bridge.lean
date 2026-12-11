module

public import TopComb.MW.PLB.CutDown.Stmt
public import TopComb.Unknot.AmbientStar
public import TopComb.PLMfd.BallBoundary

@[expose] public section

/-!
# `SliceBallStmt` from Lemma X and the collapsible-sublevel-ball statement

* `CollapsibleSublevelBallStmt` (relative RS 3.27 for sublevel sets): small sublevel sets of a PL
  neighbourhood function of a nonempty collapsible `X` in the interior of a compact PL
  `m`-manifold `M ⊆ ℝˢ` are PL `m`-balls whose boundary spheres are the level sets.
* `CutDown.SliceManifoldNewStmt`: Lemma X (the same text as `SliceManifoldStmt` in
  `PLB/Statements.lean`): the slice of a PL manifold in an exactly vertical chart is a PL
  manifold of codimension `c`, interior points matching.
* `sliceBallStmt_of`: the two give `SliceBallStmt`. The sheet `σᵢ = Fᵢ (Cube nᵢ)` is a PL ball
  (`sheet_isPLBall`), vertical over all of `ℝˢ` because it lies over `closedBall 0 1`; points of
  `Cᵢ × {b}` are images of interior points of the cube (properness), hence PL interior points of
  `σᵢ` (`PLEquiv.plBoundary_eq`), hence of `Mᵢ`.
* `cutDownStmt_of'`: the endpoint, from Lemma X and `CollapsibleSublevelBallStmt`.
-/

noncomputable section

open Set Metric Filter Topology TopComb TopComb.RegNbhd

namespace TopComb.MW.L4

/-- A polyhedrally collapsible set is nonempty (it collapses to a vertex). -/
theorem _root_.TopComb.PolyCollapsible.nonempty {s : ℕ} {X : Set (Fin s → ℝ)}
    (h : PolyCollapsible X) : X.Nonempty := by
  obtain ⟨K, hK, hc⟩ := h
  obtain ⟨v, hv⟩ := PreAbstractSimplicialComplex.collapsible_iff.1 hc
  have h2 := hv.le (PreAbstractSimplicialComplex.mem_point.2 rfl)
  rw [← hK.2]
  refine ⟨v, Geometry.SimplicialComplex.mem_space_iff.2 ⟨{v}, h2, ?_⟩⟩
  simp

/-- **Collapsible sublevel balls** (relative RS 3.27 for sublevel sets of a neighbourhood
function): if `X` is a nonempty collapsible polyhedron in the interior of a compact PL
`m`-manifold `M ⊆ ℝˢ` and `ψ ≥ 0` is PL on `M` with zero set `X`, then for all small `ε > 0` the
set `{x ∈ M | ψ x ≤ ε}` is a PL `m`-ball through an injective PL chart of `[-1,1]^m` sending the
boundary sphere exactly to the level set `{ψ = ε}`. -/
def CollapsibleSublevelBallStmt : Prop :=
  ∀ (s m : ℕ) (M X : Set (Fin s → ℝ)) (ψ : (Fin s → ℝ) → ℝ),
    IsPLManifold m M → (∃ x₀ ∈ X, Collapses X {x₀}) → X ⊆ M →
    (∀ x ∈ X, IsPLInteriorPoint m M x) →
    TauCeti.IsPiecewiseAffineOn ψ M → (∀ x ∈ M, 0 ≤ ψ x) → (∀ x ∈ M, ψ x = 0 ↔ x ∈ X) →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a : (Fin m → ℝ) → Fin s → ℝ,
      TauCeti.IsPiecewiseAffineOn a (Cube m) ∧ InjOn a (Cube m) ∧
      a '' Cube m = {x ∈ M | ψ x ≤ ε} ∧ ∀ u ∈ Cube m, (ψ (a u) = ε ↔ u ∈ sphere 0 1)

namespace CutDown

/-- **Lemma X** (the same text as `SliceManifoldStmt`, proved as `sliceManifoldNewStmt`): the
slice of a PL `n`-manifold, exactly vertical over `ball b δ`, is a PL `(n - c)`-manifold, and
interior points correspond. -/
def SliceManifoldNewStmt : Prop :=
  ∀ (s c n : ℕ) (σ : Set ((Fin s → ℝ) × (Fin c → ℝ))) (b : Fin c → ℝ) (δ : ℝ), 0 < δ →
    IsPLManifold n σ → (∀ x, ∀ u ∈ ball b δ, ((x, u) ∈ σ ↔ (x, b) ∈ σ)) →
    IsPLManifold (n - c) {x | (x, b) ∈ σ} ∧
      ∀ x, (x, b) ∈ σ →
        (IsPLInteriorPoint (n - c) {x | (x, b) ∈ σ} x ↔ IsPLInteriorPoint n σ (x, b))

variable {q s c : ℕ} {n : Fin q → ℕ}

/-- The cube `[-1,1]^n` onto `[0,1]^n`. -/
def toUnit (n : ℕ) : (Fin n → ℝ) ≃ᴬ[ℝ] (Fin n → ℝ) :=
  scaleShift (1 / 2 : ℝ) (by norm_num) (fun _ : Fin n => (1 / 2 : ℝ))

theorem toUnit_image (n : ℕ) : toUnit n '' Cube n = unitCube n :=
  image_closedBall_scaleShift n

theorem toUnit_symm_mem {n : ℕ} {z : Fin n → ℝ} (hz : z ∈ unitCube n) :
    (toUnit n).symm z ∈ Cube n := by
  rw [← toUnit_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rwa [ContinuousAffineEquiv.symm_apply_apply]

theorem toUnit_symm_image (n : ℕ) : (toUnit n).symm '' unitCube n = Cube n := by
  rw [← toUnit_image, image_image]
  simp

/-- The PL homeomorphism `[0,1]^n ≅ σᵢ` of a sheet. -/
def sheetEquiv (S : SlicedConfig q s c n) (i : Fin q) :
    PLEquiv (unitCube (n i)) (S.F i '' Cube (n i)) :=
  PLEquiv.ofInjOn' (f := fun z => S.F i ((toUnit (n i)).symm z))
    (isCell_unitCube (n i)).isCompactPolyhedron
    (((S.pl i).comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (toUnit (n i)).symm.toContinuousAffineMap _) fun z hz => toUnit_symm_mem hz).isPLOn)
    (fun z hz z' hz' h => (toUnit (n i)).symm.injective
      (S.inj i (toUnit_symm_mem hz) (toUnit_symm_mem hz') h))
    (by rw [← toUnit_symm_image, image_image])

theorem sheetEquiv_apply (S : SlicedConfig q s c n) (i : Fin q) (z : unitCube (n i)) :
    ((sheetEquiv S i).toHomeomorph z : (Fin s → ℝ) × (Fin c → ℝ)) =
      S.F i ((toUnit (n i)).symm z) :=
  PLEquiv.ofInjOn'_apply _ _ _ _ z

/-- A sheet is a PL ball. -/
theorem sheet_isPLBall (S : SlicedConfig q s c n) (i : Fin q) :
    IsPLBallE (n i) (S.F i '' Cube (n i)) :=
  ⟨sheetEquiv S i⟩

/-- Points of a sheet inside the open unit ball are PL interior points of the sheet. -/
theorem isPLInteriorPoint_sheet (S : SlicedConfig q s c n) (i : Fin q) {y : Fin (n i) → ℝ}
    (hy : y ∈ Cube (n i)) (h1 : ‖S.F i y‖ < 1) :
    IsPLInteriorPoint (n i) (S.F i '' Cube (n i)) (S.F i y) := by
  refine ⟨_, subset_rfl, sheet_isPLBall S i, self_mem_nhdsWithin, ?_⟩
  rw [(sheetEquiv S i).plBoundary_eq]
  rintro ⟨z, hz, hzy⟩
  rw [sheetEquiv_apply] at hzy
  have hzc : (toUnit (n i)).symm z ∈ Cube (n i) := toUnit_symm_mem z.2
  have heq : (toUnit (n i)).symm z = y := S.inj i hzc hy hzy.symm
  -- `y` is in the open ball: otherwise `F y` would be on the sphere
  have hyb : y ∈ ball (0 : Fin (n i) → ℝ) 1 := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun hne => ?_
    have := ((S.proper i).2 y hy).2 (mem_sphere_zero_iff_norm.2 hne)
    rw [mem_sphere_zero_iff_norm] at this
    exact h1.ne this
  have hint : (z : Fin (n i) → ℝ) ∈ interior (unitCube (n i)) := by
    have := (toUnit (n i)).toHomeomorph.image_interior (Cube (n i))
    rw [show ⇑(toUnit (n i)).toHomeomorph = ⇑(toUnit (n i)) from rfl, toUnit_image,
      interior_closedBall (0 : Fin (n i) → ℝ) one_ne_zero] at this
    rw [← this]
    refine ⟨y, hyb, ?_⟩
    rw [← heq, ContinuousAffineEquiv.apply_symm_apply]
  exact hz.2 hint

/-- The norm of a pair is the maximum of the norms. -/
theorem norm_pair_lt {x : Fin s → ℝ} {u : Fin c → ℝ} (hx : ‖x‖ < 1) (hu : ‖u‖ < 1) :
    ‖(x, u)‖ < 1 := by
  rw [Prod.norm_def]
  exact max_lt hx hu

end CutDown

open CutDown in
/-- **`SliceBallStmt` from Lemma X and collapsible sublevel balls.** -/
theorem sliceBallStmt_of (hX : SliceManifoldNewStmt) (hC : CollapsibleSublevelBallStmt) :
    SliceBallStmt := by
  intro q s c n S i m hm X hXc hXM hXb ρ hρ hρ0 hρX
  set σ := S.F i '' Cube (n i)
  have hσ1 : ∀ x u, (x, u) ∈ σ → x ∈ closedBall (0 : Fin s → ℝ) 1 := by
    rintro x u ⟨y, hy, hyx⟩
    have := (S.proper i).1 hy
    rw [hyx, mem_closedBall_zero_iff] at this
    exact mem_closedBall_zero_iff.2 ((norm_fst_le _).trans this)
  have hvert : ∀ x, ∀ u ∈ ball S.b S.δ, ((x, u) ∈ σ ↔ (x, S.b) ∈ σ) := by
    intro x u hu
    constructor
    · intro h
      exact (S.vert i x (hσ1 x u h) u (ball_subset_closedBall hu)).1 h
    · intro h
      exact (S.vert i x (hσ1 x _ h) u (ball_subset_closedBall hu)).2 h
  obtain ⟨hMman, hMint⟩ := hX s c (n i) σ S.b S.δ S.δ_pos (sheet_isPLBall S i).isPLManifold hvert
  have hnc : n i - c = m := by omega
  rw [hnc] at hMman hMint
  have hbb : ‖S.b‖ < 1 := mem_ball_zero_iff.1 (S.ball_sub (mem_closedBall_self S.δ_pos.le))
  have hXint : ∀ x ∈ X, IsPLInteriorPoint m (S.M i) x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hXM hx
    refine (hMint x ⟨y, hy, hyx⟩).2 ?_
    rw [← hyx]
    refine isPLInteriorPoint_sheet S i hy ?_
    rw [hyx]
    exact norm_pair_lt (mem_ball_zero_iff.1 (hXb hx)) hbb
  exact hC s m (S.M i) X ρ hMman hXc hXM hXint (hρ.mono (subset_univ _))
    (fun x _ => hρ0 x) hρX

/-- **`CutDownStmt` (at least one sheet) from Lemma X and collapsible sublevel balls.** -/
theorem cutDownStmt_of' (hX : CutDown.SliceManifoldNewStmt) (hC : CollapsibleSublevelBallStmt)
    (w : ℕ) :
    ∀ (q s c : ℕ) (n m : Fin q → ℕ), 0 < q → (∀ i, m i + c = n i) →
    ∀ (S : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ)),
      (∀ i, (∃ x₀ ∈ C i, Collapses (C i) {x₀}) ∧ S.Z ⊆ C i ∧ C i ⊆ S.M i ∧ C i ⊆ ball 0 1 ∧
        DimLE (C i) (w + 1) ∧ ∀ j, j ≠ i → C i ∩ S.M j ⊆ S.Z) →
      (∀ i, n i + w + 3 ≤ s + c) →
      ∃ (V : Set (Fin s → ℝ)) (φ φ' : (Fin s → ℝ) → Fin s → ℝ)
        (a : ∀ i, (Fin (m i) → ℝ) → Fin s → ℝ),
        V ⊆ ball 0 1 ∧ S.Z ⊆ interior V ∧ MapsTo φ S.Z (ball 0 1) ∧
        TauCeti.IsPiecewiseAffineOn φ V ∧ TauCeti.IsPiecewiseAffineOn φ' (Cube s) ∧
        MapsTo φ V (Cube s) ∧ MapsTo φ' (Cube s) V ∧ LeftInvOn φ' φ V ∧ LeftInvOn φ φ' (Cube s) ∧
        (∀ i, TauCeti.IsPiecewiseAffineOn (a i) (Cube (m i)) ∧ InjOn (a i) (Cube (m i)) ∧
          a i '' Cube (m i) = V ∩ S.M i) ∧
        IsProperFamily (fun i => φ ∘ a i) ∧
        MapsTo (tup fun i => φ ∘ a i) (CubeProdBd m) (OffDiag q s (Cube s)) :=
  cutDownStmt_of (sliceBallStmt_of hX hC) w

end TopComb.MW.L4
