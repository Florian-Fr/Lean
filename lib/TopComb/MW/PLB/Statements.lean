module

public import TopComb.MW.Global.Interfaces
public import TopComb.MW.R2.Basic
public import TopComb.PLMfd.Polyhedron
public import TopComb.PLMfd.Manifold
public import TopComb.PLMfd.CellFrontier
public import TopComb.PLMfd.PLEquiv
public import TopComb.PLMfd.Cone
public import TopComb.Unknot.Collapse
public import TopComb.Unknot.AmbientStar

@[expose] public section

/-!
# The local theorems for `r ≥ 3`: component statements

Statements only. Each `…Stmt` is one component of the PL proof (PL-B) of the local theorems for
`r ≥ 3`, in the cube model of the interfaces of the globalization; the labels C0–C10 name the
components:

* `ZeemanU1PLStmt` (C1), `SlicingStmt`, `TriangulateStmt`, `SliceManifoldStmt` (C2);
* `AnnulusStmt` (C8, the PL annulus theorem);
* `SlicedConfig`, `ConeBuildStmt` (C3), `CutDownStmt` (C4);
* `prodPt`, `PDrInjStmt` (C5);
* `LinModel`, `FrOntoLinStmt` (C9a), `FingerStmt` (C9b);
* `RelPLApproxStmt` (C10);
* the assemblies `LocalDisjunctionOfParts`, `LocalRealizationOfParts` (C0), with the pairing
  `FamilyClass.pl` of `TopComb.MW.Global.Interfaces`.
-/

noncomputable section

open Set Metric TopComb

namespace TopComb.MW.L4

open TopComb.MW.R2 (append AgreeAlong)

/-! ### C1 Product normal form: U1 with a PL homeomorphism -/

/-- **U1-PL**: `ZeemanU1Stmt` with `H` and `H'` PL. -/
def ZeemanU1PLStmt : Prop :=
  ∀ p c : ℕ, 3 ≤ c → ∀ φ : (Fin p → ℝ) → Fin (p + c) → ℝ,
    R2.IsProperMap φ → TauCeti.IsPiecewiseAffineOn φ (Cube p) → InjOn φ (Cube p) →
    ∃ H H' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ,
      TauCeti.IsPiecewiseAffineOn H (Cube (p + c)) ∧ TauCeti.IsPiecewiseAffineOn H' (Cube (p + c)) ∧
      MapsTo H (Cube (p + c)) (Cube (p + c)) ∧ MapsTo H' (Cube (p + c)) (Cube (p + c)) ∧
      LeftInvOn H' H (Cube (p + c)) ∧ LeftInvOn H H' (Cube (p + c)) ∧
      (∀ y ∈ Cube (p + c), H y ∈ CubeBd (p + c) ↔ y ∈ CubeBd (p + c)) ∧
      ∀ x ∈ Cube p, H (φ x) = append x 0

/-! ### C2 Slicing (ambient form, with Lemma X) -/

/-- **Slicing**: finitely many compact polyhedra `σ j` in `I^s × I^c` have, for some level `b` near
`0` and some `δ > 0`, a PL self-homeomorphism `χ̂` of the cube, fibre-preserving and the identity on
the fibre over `b`, such that over `closedBall b δ` the transported polyhedra are exact products:
`χ̂ (x, u) ∈ σ j` iff `(x, b) ∈ σ j`. (Built from the vertical chart over `closedBall b δ` by radial
interpolation of the fibre maps on `closedBall b (2δ) − ball b δ`.) Transporting the configuration
by `χ̂⁻¹` makes the chart the identity. -/
def SlicingStmt : Prop :=
  ∀ (s c q : ℕ) (σ : Fin q → Set ((Fin s → ℝ) × (Fin c → ℝ))), (∀ j, IsCompactPolyhedron (σ j)) →
    ∀ ε > (0 : ℝ), ∃ b : Fin c → ℝ, ‖b‖ < ε ∧ ∃ δ > (0 : ℝ), closedBall b δ ⊆ ball 0 1 ∧
    ∃ χ χ' : (Fin s → ℝ) × (Fin c → ℝ) → (Fin s → ℝ) × (Fin c → ℝ),
      TauCeti.IsPiecewiseAffineOn χ (closedBall 0 1) ∧
      TauCeti.IsPiecewiseAffineOn χ' (closedBall 0 1) ∧
      MapsTo χ (closedBall 0 1) (closedBall 0 1) ∧ MapsTo χ' (closedBall 0 1) (closedBall 0 1) ∧
      LeftInvOn χ' χ (closedBall 0 1) ∧ LeftInvOn χ χ' (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : (Fin s → ℝ) × (Fin c → ℝ)) 1, χ z ∈ sphere 0 1 ↔ z ∈ sphere 0 1) ∧
      (∀ x u, (χ (x, u)).2 = u) ∧ (∀ x, χ (x, b) = (x, b)) ∧
      ∀ j, ∀ x ∈ closedBall (0 : Fin s → ℝ) 1, ∀ u ∈ closedBall b δ,
        (χ (x, u) ∈ σ j ↔ (x, b) ∈ σ j)

/-- **Triangulating the data** (RS 2.14–2.16; proved, not cited): the cube
`I^s × I^c` has a finite triangulation in which given compact polyhedra are subcomplexes and the
projection to `I^c` is simplicial. The input of `SlicingStmt`'s proof. -/
def TriangulateStmt : Prop :=
  ∀ (s c q : ℕ) (σ : Fin q → Set ((Fin s → ℝ) × (Fin c → ℝ))), (∀ j, IsCompactPolyhedron (σ j)) →
    ∃ (K : Geometry.SimplicialComplex ℝ ((Fin s → ℝ) × (Fin c → ℝ)))
      (L : Geometry.SimplicialComplex ℝ (Fin c → ℝ)),
      K.faces.Finite ∧ K.space = closedBall 0 1 ∧
      (∀ j, ∃ S ⊆ K.faces, σ j = ⋃ t ∈ S, convexHull ℝ (t : Set ((Fin s → ℝ) × (Fin c → ℝ)))) ∧
      ∀ t ∈ K.faces, ∃ t' ∈ L.faces, Prod.snd '' (t : Set ((Fin s → ℝ) × (Fin c → ℝ))) = t'

/-- **PL annulus theorem, parametrized** (RS Ch. 3): an injective PL map of the cube into
the open cube extends, after rescaling by `2` on the half cube, to a homeomorphism of the cube that
preserves the boundary. -/
def AnnulusStmt : Prop :=
  ∀ (n : ℕ) (ψ : (Fin n → ℝ) → Fin n → ℝ), TauCeti.IsPiecewiseAffineOn ψ (Cube n) →
    InjOn ψ (Cube n) → MapsTo ψ (Cube n) (ball 0 1) →
    ∃ A A' : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn A (Cube n) ∧ ContinuousOn A' (Cube n) ∧
      MapsTo A (Cube n) (Cube n) ∧ MapsTo A' (Cube n) (Cube n) ∧
      LeftInvOn A' A (Cube n) ∧ LeftInvOn A A' (Cube n) ∧
      (∀ x ∈ Cube n, A x ∈ CubeBd n ↔ x ∈ CubeBd n) ∧
      ∀ x ∈ closedBall (0 : Fin n → ℝ) (1 / 2), A x = ψ ((2 : ℝ) • x)

/-- **Lemma X**: the slice of a PL manifold that is vertical over the open cube
`ball b δ` is a PL manifold of codimension `c`, and its interior points are those interior in
`σ`. (The manifold is not assumed compact: a compact manifold `σ ∩ (closedBall 0 1 ×ˢ ball b δ)`
would force the slice to be empty when `c ≥ 1`.) -/
def SliceManifoldStmt : Prop :=
  ∀ (s c n : ℕ) (σ : Set ((Fin s → ℝ) × (Fin c → ℝ))) (b : Fin c → ℝ) (δ : ℝ), 0 < δ →
    IsPLManifold n σ →
    (∀ x, ∀ u ∈ ball b δ, ((x, u) ∈ σ ↔ (x, b) ∈ σ)) →
    IsPLManifold (n - c) {x : Fin s → ℝ | (x, b) ∈ σ} ∧
      ∀ x, (x, b) ∈ σ →
        (IsPLInteriorPoint (n - c) {x : Fin s → ℝ | (x, b) ∈ σ} x ↔ IsPLInteriorPoint n σ (x, b))

/-- **Images of embedded cones collapse to the image of the apex** (set-level collapses: the
simplicial `PolyCollapsible` form is false, a `κ`-adapted triangulation of a cone need not have a
conical subdivision): the image of a PL embedding of a cone `coneSet a L` on a nonempty compact
polyhedron `L`, seen injectively from the apex `a`, collapses (`TopComb.Collapses`, polyhedral
elementary collapses) onto the image of the apex. Used by `coneBuildStmt_of` for the cones `Cᵢ` of
cone-building. -/
def ConeImageCollapsesStmt : Prop :=
  ∀ (N m : ℕ) (a : Fin N → ℝ) (L : Set (Fin N → ℝ)), IsCompactPolyhedron L → L.Nonempty →
    IsConeInjective a L →
  ∀ κ : (Fin N → ℝ) → Fin m → ℝ, TauCeti.IsPiecewiseAffineOn κ (coneSet a L) →
    InjOn κ (coneSet a L) → Collapses (κ '' coneSet a L) {κ a}

/-- **General position of a family rel `∂`** (vertex perturbation rel `∂`, reusing
`VerticalGP`/`VertexMove`): a proper family of PL embeddings of cubes can
be changed rel `∂`, keeping it proper, PL and injective, so that inside the open cube every
multiple-point set `⋂_{i ∈ I} σᵢ` has dimension `≤ ∑_{i ∈ I} nᵢ - (|I| - 1) d`. -/
def GenPosFamStmt : Prop :=
  ∀ (r d : ℕ) (n : Fin r → ℕ) (F : CubeFamily r d n), IsProperFamily F →
    (∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) → (∀ i, InjOn (F i) (Cube (n i))) →
    ∃ F' : CubeFamily r d n, IsProperFamily F' ∧
      (∀ i, TauCeti.IsPiecewiseAffineOn (F' i) (Cube (n i))) ∧ (∀ i, InjOn (F' i) (Cube (n i))) ∧
      (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧
      ∀ I : Finset (Fin r), I.Nonempty →
        DimLE ((⋂ i ∈ I, F' i '' Cube (n i)) ∩ ball 0 1)
          (∑ i ∈ I, (n i : ℤ) - ((I.card : ℤ) - 1) * d)

/-! ### C5 Product desuspension, injective form (LD) -/

/-- The product configuration in `I^s × I^c = I^{s+c}`: the moving sheets
`(t, u) ↦ (gᵢ t, u)` and the fixed last sheet `v ↦ (v, 0)`. Its `(q+1)`-point map. -/
def prodPt {q s c : ℕ} {m : Fin q → ℕ} (g : CubeFamily q s m)
    (z : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin s → ℝ)) : Fin (q + 1) → Fin (s + c) → ℝ :=
  Fin.lastCases (append z.2 0) (fun i => append (g i (z.1.1 i)) (z.1.2 i))

/-- **PDr, injective form**: product desuspension plus Freudenthal injectivity. If the
`(q+1)`-point map of the product configuration extends over the product cube off the diagonal,
so does the `q`-point map of `g`. Range: `w + 3 ≤ (q - 1) s`, `3 ≤ c`. -/
def PDrInjStmt : Prop :=
  ∀ (q s c : ℕ) (m : Fin q → ℕ) (g : CubeFamily q s m), 2 ≤ q → 3 ≤ c → 3 ≤ (q - 1) * s →
    ∑ i, m i + 3 ≤ 2 * ((q - 1) * s) →
    IsProperFamily g → MapsTo (tup g) (CubeProdBd m) (OffDiag q s (Cube s)) →
    (∃ G : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin s → ℝ) → Fin (q + 1) → Fin (s + c) → ℝ,
      ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) (OffDiag (q + 1) (s + c) (Cube (s + c))) ∧
      EqOn G (prodPt g) (sphere 0 1)) →
    ∃ G' : CubeSp m → Fin q → Fin s → ℝ, ContinuousOn G' (CubeProd m) ∧
      MapsTo G' (CubeProd m) (OffDiag q s (Cube s)) ∧ EqOn G' (tup g) (CubeProdBd m)

/-! ### C9 The linear model and its realization (LR) -/

/-- A coordinate-plane configuration in `ℝ^d`: coordinate `j` belongs to block `blk j` (`none`:
the common plane `Y`); the fixed sheet `i` is the coordinate plane killing block `i`. -/
structure LinModel (q d : ℕ) (n : Fin q → ℕ) where
  blk : Fin d → Option (Fin q)
  emb : ∀ i, Fin (n i) ≃ {j : Fin d // blk j ≠ some i}

/-- The fixed sheet `i`: the coordinate plane `{x | x_j = 0 for blk j = i}`. -/
def LinModel.ι {q d : ℕ} {n : Fin q → ℕ} (L : LinModel q d n) (i : Fin q) (x : Fin (n i) → ℝ) :
    Fin d → ℝ :=
  fun j => if h : L.blk j = some i then 0 else x ((L.emb i).symm ⟨j, h⟩)

/-- The projection to `Y^⊥` (the block coordinates). -/
def LinModel.perp {q d : ℕ} {n : Fin q → ℕ} (L : LinModel q d n) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if L.blk j = none then 0 else y j

/-- The `(q+1)`-point map of the moving sheet `K` (index `0`) and the fixed planes, placed in the
small cube `D = closedBall z₀ ρ` of the ambient cube: the fixed sheet `i` is `z₀ + ρ • L.ι i`. -/
def LinModel.rpt {q d nm : ℕ} {n : Fin q → ℕ} (L : LinModel q d n) (z₀ : Fin d → ℝ) (ρ : ℝ)
    (K : (Fin nm → ℝ) → Fin d → ℝ) (x : (Fin nm → ℝ) × CubeSp n) : Fin (q + 1) → Fin d → ℝ :=
  Fin.cons (K x.1) (fun i => z₀ + ρ • L.ι i (x.2 i))

/-- **Linear-model realization** (the shear with `q` fixed coordinate planes in a small cube
`D = closedBall z₀ ρ ⊆ I^d`, plus Freudenthal surjectivity): every extension `Θ` (into the
off-diagonal of the *ambient* cube) of the boundary `(q+1)`-point map agrees, along the straight
line, with the configuration of some `K₁ = K₀` on `∂` missing `Y = z₀ + {perp = 0}`. Range: `c_L` =
number of block coordinates, `3 ≤ c_L`, `nm + 3 ≤ 2 c_L`. -/
def FrOntoLinStmt : Prop :=
  ∀ (q d nm : ℕ) (n : Fin q → ℕ) (L : LinModel q d n) (z₀ : Fin d → ℝ) (ρ : ℝ), 0 < ρ →
    closedBall z₀ ρ ⊆ Cube d →
    3 ≤ (Finset.univ.filter fun j => L.blk j ≠ none).card →
    nm + 3 ≤ 2 * (Finset.univ.filter fun j => L.blk j ≠ none).card →
  ∀ K₀ : (Fin nm → ℝ) → Fin d → ℝ, ContinuousOn K₀ (Cube nm) →
    MapsTo K₀ (Cube nm) (closedBall z₀ ρ) →
    (∀ s ∈ Cube nm, K₀ s ∈ sphere z₀ ρ → s ∈ CubeBd nm) →
    (∀ s ∈ Cube nm, L.perp (K₀ s - z₀) ≠ 0) →
  ∀ Θ : (Fin nm → ℝ) × CubeSp n → Fin (q + 1) → Fin d → ℝ, ContinuousOn Θ (closedBall 0 1) →
    MapsTo Θ (closedBall 0 1) (OffDiag (q + 1) d (Cube d)) →
    EqOn Θ (L.rpt z₀ ρ K₀) (sphere 0 1) →
    ∃ K₁ : (Fin nm → ℝ) → Fin d → ℝ, ContinuousOn K₁ (Cube nm) ∧
      MapsTo K₁ (Cube nm) (closedBall z₀ ρ) ∧
      (∀ s ∈ Cube nm, K₁ s ∈ sphere z₀ ρ → s ∈ CubeBd nm) ∧ EqOn K₁ K₀ (CubeBd nm) ∧
      (∀ s ∈ Cube nm, L.perp (K₁ s - z₀) ≠ 0) ∧
      AgreeAlong (OffDiag (q + 1) d (Cube d)) Θ (L.rpt z₀ ρ K₁)
        (fun t => L.rpt z₀ ρ (fun s => (1 - t) • K₀ s + t • K₁ s))

/-- **Fingers into the linear model** (by 2612.02152's `Finger*`/`Tube` pattern): a proper PL
`r`-fold-free family can be changed rel `∂`, inside small sub-cubes `cⱼ` of the domains, to a proper
PL `r`-fold-free family whose only part in a small cube `D` is the linear model: the fixed planes
for `j ≠ 0` and an affine piece `K₀` missing `Y` for `j = 0`. -/
def FingerStmt : Prop :=
  ∀ (q d : ℕ) (n : Fin (q + 1) → ℕ) (F : CubeFamily (q + 1) d n),
    IsProperFamily F → (∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) → RFoldFree F →
    (∀ i, n i + 2 ≤ d) →
  ∀ L : LinModel q d (fun i => n i.succ),
    ∃ (F' : CubeFamily (q + 1) d n) (z₀ : Fin d → ℝ) (ρ : ℝ) (zc : ∀ i, Fin (n i) → ℝ) (ρc : ℝ)
      (K₀ : (Fin (n 0) → ℝ) → Fin d → ℝ),
      0 < ρ ∧ closedBall z₀ ρ ⊆ ball 0 1 ∧ 0 < ρc ∧ (∀ i, closedBall (zc i) ρc ⊆ ball 0 1) ∧
      IsProperFamily F' ∧ (∀ i, TauCeti.IsPiecewiseAffineOn (F' i) (Cube (n i))) ∧
      RFoldFree F' ∧ (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧
      -- `F'⁻¹(D)` is exactly the sub-cube, where `F'` is the model
      (∀ i, ∀ x ∈ Cube (n i), F' i x ∈ closedBall z₀ ρ ↔ x ∈ closedBall (zc i) ρc) ∧
      (∀ i : Fin q, ∀ x ∈ closedBall (0 : Fin (n i.succ) → ℝ) 1,
        F' i.succ (zc i.succ + ρc • x) = z₀ + ρ • L.ι i x) ∧
      (∀ x ∈ closedBall (0 : Fin (n 0) → ℝ) 1, F' 0 (zc 0 + ρc • x) = K₀ x) ∧
      (∀ s ∈ Cube (n 0), K₀ s ∈ sphere z₀ ρ → s ∈ CubeBd (n 0)) ∧
      (∀ s ∈ Cube (n 0), L.perp (K₀ s - z₀) ≠ 0)

/-! ### C10 Relative PL approximation -/

/-- **Relative PL approximation**: a continuous map of a cube that is PL
on a compact polyhedron `A ⊆ I^n` and maps the rest of the cube into the open cube is uniformly
approximated by PL maps equal to it on `A` that still map the rest into the open cube. (Simplicial
interpolation on a fine triangulation in which `A` is a full subcomplex.) Used with `A` the
boundary sphere: the PL output of local disjunction (the last step of the fan). -/
def RelPLApproxStmt : Prop :=
  ∀ (n d : ℕ) (A : Set (Fin n → ℝ)), IsCompactPolyhedron A → A ⊆ Cube n →
  ∀ f : (Fin n → ℝ) → Fin d → ℝ, ContinuousOn f (Cube n) →
    TauCeti.IsPiecewiseAffineOn f A → MapsTo f (Cube n \ A) (ball 0 1) →
    ∀ ε > (0 : ℝ), ∃ g : (Fin n → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn g (Cube n) ∧
      EqOn g f A ∧ MapsTo g (Cube n \ A) (ball 0 1) ∧ ∀ x ∈ Cube n, ‖g x - f x‖ < ε

/-! ### C3/C4 The sliced configuration, cone-building and the cut-down -/

/-- One fan level after the U1 chart and slicing, in straightened coordinates (the slicing
homeomorphism applied): `q` moving sheets `F i` and the fixed sheet `I^s × {b}` in
`I^s × I^c`; over `closedBall b δ` every moving sheet is an exact product. -/
structure SlicedConfig (q s c : ℕ) (n : Fin q → ℕ) where
  F : ∀ i, (Fin (n i) → ℝ) → (Fin s → ℝ) × (Fin c → ℝ)
  b : Fin c → ℝ
  δ : ℝ
  δ_pos : 0 < δ
  ball_sub : closedBall b δ ⊆ ball 0 1
  pl : ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))
  inj : ∀ i, InjOn (F i) (Cube (n i))
  proper : ∀ i, MapsTo (F i) (Cube (n i)) (closedBall 0 1) ∧
    ∀ x ∈ Cube (n i), (F i x ∈ sphere 0 1 ↔ x ∈ sphere 0 1)
  vert : ∀ i, ∀ x ∈ closedBall (0 : Fin s → ℝ) 1, ∀ u ∈ closedBall b δ,
    ((x, u) ∈ F i '' Cube (n i) ↔ (x, b) ∈ F i '' Cube (n i))

/-- The slice `Mᵢ = σᵢ ∩ (I^s × b)`, in `I^s`. -/
def SlicedConfig.M {q s c : ℕ} {n : Fin q → ℕ} (S : SlicedConfig q s c n) (i : Fin q) :
    Set (Fin s → ℝ) :=
  {x | (x, S.b) ∈ S.F i '' Cube (n i)}

/-- The `(q+1)`-fold set `Z = ⋂ Mᵢ`. -/
def SlicedConfig.Z {q s c : ℕ} {n : Fin q → ℕ} (S : SlicedConfig q s c n) : Set (Fin s → ℝ) :=
  ⋂ i, S.M i

/-- **General position of a sliced configuration**: inside the open cube, `Z = ⋂ Mᵢ` has dimension
`≤ w`, each `Mᵢ ∩ Mⱼ` (`i ≠ j`) dimension `≤ mᵢ + mⱼ - s` (`mᵢ = nᵢ - c`), and each sheet
intersection `σᵢ ∩ σⱼ` dimension `≤ nᵢ + nⱼ - d` (`d = s + c`; needed off the slab by `others_i`).
Supplied at each fan level by `GenPosFamStmt` and the slicing (`TopComb.MW.L4.genPos_of_sheets`). -/
def SlicedConfig.GenPos {q s c : ℕ} {n : Fin q → ℕ} (S : SlicedConfig q s c n) (w : ℕ) : Prop :=
  DimLE (S.Z ∩ ball 0 1) (w : ℤ) ∧
    (∀ i j, i ≠ j → DimLE (S.M i ∩ S.M j ∩ ball 0 1) ((n i : ℤ) + n j - 2 * c - s)) ∧
    ∀ i j, i ≠ j → DimLE (S.F i '' Cube (n i) ∩ S.F j '' Cube (n j) ∩ ball 0 1)
      ((n i : ℤ) + n j - (s + c))

/-- **Cone-building with surgery**: the moving sheets can be changed rel `∂`, keeping all pairwise
and higher intersections with the other sheets and `Z`, exact verticality over a smaller cube, so
that each slice `Mᵢ` contains a collapsible polyhedron `Cᵢ ⊇ Z` of dimension `≤ w + 1` meeting the
other slices only in `Z`. Hypotheses: the level hypothesis (H) with `w`, general position of the
slices (`SlicedConfig.GenPos`), `Z` nonempty (for `Z = ∅` the level is already `r`-fold free). -/
def ConeBuildStmt (w : ℕ) : Prop :=
  ∀ (q s c : ℕ) (n : Fin q → ℕ), 2 ≤ q → (∀ i, n i + w + 3 ≤ s + c) → w + 3 ≤ c →
    (∀ i, n i ≤ s) → ∑ i, n i + s = q * (s + c) + w →
  ∀ S : SlicedConfig q s c n, (∀ x ∈ S.Z, x ∈ ball 0 1) → S.Z.Nonempty → S.GenPos w →
    ∃ (S' : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ)),
      S'.b = S.b ∧ S'.δ ≤ S.δ ∧
      (∀ i, EqOn (S'.F i) (S.F i) (sphere 0 1)) ∧ S'.Z = S.Z ∧
      (∀ i j, i ≠ j → S'.F i '' Cube (n i) ∩ S'.F j '' Cube (n j) =
        S.F i '' Cube (n i) ∩ S.F j '' Cube (n j)) ∧
      ∀ i, (∃ x₀ ∈ C i, Collapses (C i) {x₀}) ∧ S.Z ⊆ C i ∧ C i ⊆ S'.M i ∧ C i ⊆ ball 0 1 ∧
        DimLE (C i) (w + 1) ∧ ∀ j, j ≠ i → C i ∩ S'.M j ⊆ S.Z

/-- **One surgery on a slice, in killing form** (from `LMLInput k`, `TopComb.MW.surgStepStmt_all`).
Given a sheet `i`, an obstacle `Ξ ⊆ Mᵢ ∩ int I^s` (a compact polyhedron of dimension `≤ w + 1`
meeting the other slices only in `Z`) and a PL embedded `k`-sphere `u` in `Ξ` (`k ≤ w`), the sheet
`σᵢ` can be changed rel `∂`, keeping the other sheets, all pairwise intersections, the level `b` and
verticality over a smaller cube, so that `u` bounds a PL embedded disc `D` in the new slice `M′ᵢ`,
meeting `Ξ` only in `u` and the other slices only in `Z`. -/
def SurgStepStmt (k : ℕ) : Prop :=
  ∀ (q s c w : ℕ) (n : Fin q → ℕ), 2 ≤ q → (∀ i, n i + w + 3 ≤ s + c) → w + 3 ≤ c →
    (∀ i, n i ≤ s) → ∑ i, n i + s = q * (s + c) + w → k ≤ w →
  ∀ (S : SlicedConfig q s c n), S.GenPos w → ∀ (i : Fin q) (Ξ : Set (Fin s → ℝ)),
    IsCompactPolyhedron Ξ → DimLE Ξ ((w : ℤ) + 1) → Ξ ⊆ S.M i → Ξ ⊆ ball 0 1 →
    (∀ j, j ≠ i → Ξ ∩ S.M j ⊆ S.Z) →
  ∀ u : (Fin (k + 1) → ℝ) → Fin s → ℝ, TauCeti.IsPiecewiseAffineOn u (CubeBd (k + 1)) →
    InjOn u (CubeBd (k + 1)) → MapsTo u (CubeBd (k + 1)) Ξ →
    ∃ (S' : SlicedConfig q s c n) (D : (Fin (k + 1) → ℝ) → Fin s → ℝ),
      S'.b = S.b ∧ S'.δ ≤ S.δ ∧ (∀ j, j ≠ i → S'.F j = S.F j) ∧
      EqOn (S'.F i) (S.F i) (sphere 0 1) ∧
      (∀ j, j ≠ i → S'.F i '' Cube (n i) ∩ S'.F j '' Cube (n j) =
        S.F i '' Cube (n i) ∩ S.F j '' Cube (n j)) ∧
      Ξ ⊆ S'.M i ∧
      TauCeti.IsPiecewiseAffineOn D (Cube (k + 1)) ∧ InjOn D (Cube (k + 1)) ∧
      EqOn D u (CubeBd (k + 1)) ∧ MapsTo D (Cube (k + 1)) (S'.M i ∩ ball 0 1) ∧
      D '' Cube (k + 1) ∩ Ξ = u '' CubeBd (k + 1) ∧
      ∀ j, j ≠ i → D '' Cube (k + 1) ∩ S'.M j ⊆ S.Z

/-- The product cut-down (regular-neighbourhood facts and their assembly): a PL ball `V ⊆ int I^s`
with a PL chart `φ : V ≅ I^s`, and proper PL balls `τᵢ = V ∩ Mᵢ` with cube charts, so that
`gᵢ = φ ∘ (chart of τᵢ)` is a proper injective PL family whose `q`-fold set is `φ(Z)`. -/
def CutDownStmt (w : ℕ) : Prop :=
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
      MapsTo (tup fun i => φ ∘ a i) (CubeProdBd m) (OffDiag q s (Cube s))

/-! ### DS / LML (stated in `TopComb.MW.LML.Statement`) -/

/-! ### The assembly signatures (C0) -/

/-- **Local disjunction for `r ≥ 3` from its parts.** -/
def LocalDisjunctionOfParts : Prop :=
  ZeemanU1PLStmt → SlicingStmt → (∀ w, ConeBuildStmt w) → (∀ w, CutDownStmt w) →
    AnnulusStmt → PDrInjStmt → RelPLApproxStmt → GenPosFamStmt →
    (∀ d, LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d)) →
    ∀ r d, 3 ≤ r → LocalDisjunctionStmt r d (FamilyClass.pl r d)

/-- **Local realization for `r ≥ 3` from its parts.** -/
def LocalRealizationOfParts : Prop :=
  FrOntoLinStmt → FingerStmt → ∀ r d, 3 ≤ r → LocalRealizationStmt r d (FamilyClass.pl r d)

end TopComb.MW.L4
