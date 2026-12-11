module

public import TopComb.Unknot.Lemma22
public import TopComb.Unknot.WedgeLemma
public import TopComb.Unknot.ConeStdBridge
public import TopComb.Unknot.Glue
public import TopComb.Unknot.ConeBoundary
public import TopComb.Unknot.ExpansionInv
public import TopComb.Unknot.Base
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.PairNbhd
public import TopComb.Unknot.Lemma20Contact

@[expose] public section

/-!
# C5 and Zeeman's unknotting induction

The theorem `TopComb.unknotBallStmt_all` proves `Pₙ` and `Sₙ` for every `n`, from four inputs,
which enter as explicit hypotheses (all four are proved: `TopComb.MW.unknotBallStmt_all'`):
* `TopComb.Lemma23Stmt`: Zeeman's Lemma 23, in the shape `TopComb.collapses_column` consumes;
* `TopComb.BaseStepColumnStmt`: the base step of Lemma 20 with its boundary contacts recorded
  (`TopComb.L20Contact.BaseStepStmt`); C3 on the column, `TopComb.CollapsesNbhdColumnStmt`, is proved
  (`TopComb.collapsesNbhdColumnStmt`, from `collapseNbhd_of_chain_mapsPair`);
* `TopComb.PairNbhdStmt` (C4): small neighbourhoods of the sub-ball of a proper ball pair
  are standard, given at each level `n + 1` from `Pₙ`, `Sₙ` and `BallComplementStmt`;
* `TopComb.BallComplementStmt`: the complement of a ball in a sphere.

## C5 (`Pₙ₊₁` from `Pₙ`, `Sₙ`)

Let `(B, D)` be a proper `(q, n+1)` ball pair, `q - n ≥ 4`.
1. **Into the column.** `(∂B, ∂D)` is a `(q-1, n)` sphere pair, standard by `Sₙ`. So is
   `(∂P, Σ)` for the column `P = Δ^{q-1} × [0, 1]` and a small standard `n`-sphere `Σ` in its
   open top facet. A PL homeomorphism `∂B ≅ ∂P` carrying `∂D` onto `Σ` extends over the balls
   (Alexander trick, A3). The image `D'` of `D` is proper, with `∂D' = Σ`.
2. **Lemma 22** moves the vertices of `D'` in a triangulation of `P`; the moved `X` satisfies
   (i)–(iii).
3. **Lemma 23** (input) makes `X` sunny collapsible, and **Lemma 20** with contacts
   (`TopComb.L20Contact.prismCollapseIn_chain_column`, given the base step) gives `P ↘ X` as a chain
   of `PrismCollapseIn P` steps.
4. **C4** (input, `PairNbhdStmt (n+1)`) makes `(N(X), X)` standard for a neighbourhood
   function `ψ`; **C3** (`collapsesNbhdColumnStmt`) gives `(P, X) ≅ (N(X), X)` for the same `ψ`.
-/

noncomputable section

open Set Module Filter Topology Geometry
open TopComb (DimLE)

namespace TopComb

/-! ### The inputs -/

/-- **Zeeman's Lemma 23**, in the contract of `TopComb.collapses_column`. Let `X = |K|` be a PL
`m`-ball in the column `conv e × [lo, top]`, `q = dim F + 1 ≥ m + 3`, with Lemma 22's (i)–(iii).
Then `X` has a linear sunny collapse sequence to a point through finite unions of non-vertical
simplices over `conv e`. -/
def Lemma23Stmt : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ}
    (e : Fin (k + 1) → F), AffineIndependent ℝ e → ∀ (lo top : ℝ) (m : ℕ)
    (K : SimplicialComplex ℝ (F × ℝ)), K.faces.Finite → m + 3 ≤ finrank ℝ F + 1 →
    IsPLBallE m K.space →
    K.space ⊆ interior (convexHull ℝ (range e)) ×ˢ Ioc lo top →
    plBoundary m K.space ⊆ interior (convexHull ℝ (range e)) ×ˢ {top} →
    IsNonverticalPoly (convexHull ℝ (range e)) K.space →
    DimLE (closure (doublePts K.space)) ((m : ℤ) - 2) →
    ∃ (N : ℕ) (Y : ℕ → Set (F × ℝ)) (dim : ℕ → ℕ) (c : ∀ j, Fin (dim j + 2) → F × ℝ)
      (pt : F × ℝ), IsSunnySeq N Y dim c ∧ Y 0 = K.space ∧ Y N = {pt} ∧
        ∀ j ≤ N, IsNonverticalPoly (convexHull ℝ (range e)) (Y j)

/-- **C3** for prism collapses: if a PL `q`-ball `P` in `q`-space collapses
onto `V`, then small neighbourhoods of `V` are PL homeomorphic to `P`, by maps carrying `V` onto
itself. -/
def CollapsesNbhdStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (P V : Set E),
    IsPLBallE (finrank ℝ E) P → IsCompactPolyhedron V → V ⊆ P → Collapses P V →
    ∀ ψ : E → ℝ, IsNbhdFn P V ψ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv P {x ∈ P | ψ x ≤ ε}, Φ.MapsPair V V

/-- **C4**, in a simple form: small neighbourhoods of a locally flat proper ball are standard (the
induction uses the form `PairNbhdStmt`). -/
def NbhdStdStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q n : ℕ)
    (P D : Set E), n + 3 ≤ q → IsProperBallPair q n P D → IsLocallyFlatPair q n P D →
    ∀ ψ : E → ℝ, IsNbhdFn P D ψ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair q n {x ∈ P | ψ x ≤ ε} D

/-- **C3 on the column** (with the annotated chain of `PrismCollapseIn` steps): over a cell
`Q ⊆ ℝ^k` with nonempty interior, if the column `P = Q × [lo, top]` collapses onto a compact
polyhedron `V` lying over `interior Q` strictly above `lo`, by a chain of prism collapses recording
their contacts with `∂P` (`PrismCollapseIn`) through compact polyhedra, then for every neighbourhood
function `ψ` of `V`, small sublevel sets of `ψ` are PL homeomorphic to the column by maps carrying
`V` onto itself. Proved: `collapsesNbhdColumnStmt` (`collapseNbhd_of_chain_mapsPair`). -/
def CollapsesNbhdColumnStmt : Prop :=
  ∀ (k : ℕ) (Q : Set (Fin k → ℝ)) (lo top : ℝ) (V : Set ((Fin k → ℝ) × ℝ)), IsConvexCell Q →
    (interior Q).Nonempty → lo < top → IsCompactPolyhedron V → V ⊆ interior Q ×ˢ Ioc lo top →
    Relation.ReflTransGen
      (fun X Y => PrismCollapseIn (Q ×ˢ Icc lo top) X Y ∧ IsCompactPolyhedron Y)
      (Q ×ˢ Icc lo top) V →
    ∀ ψ : (Fin k → ℝ) × ℝ → ℝ, IsNbhdFn (Q ×ˢ Icc lo top) V ψ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv (Q ×ˢ Icc lo top) {x ∈ Q ×ˢ Icc lo top | ψ x ≤ ε},
        Φ.MapsPair V V

/-- **The base step of Lemma 20 on every column** (interface): the base simplex of the
column `conv B × [0, 1]` over a full-dimensional simplex `conv B ⊆ ℝ^k` collapses onto any interior
point by steps recording their contacts with the column (`TopComb.L20Contact.BaseStepStmt`).
(The heights are fixed to `0, 1`, the only ones the induction uses; for `lo > top` the column is
empty and the base step is false.) -/
def BaseStepColumnStmt : Prop :=
  ∀ (k : ℕ) (B : AffineBasis (Fin (k + 1)) ℝ (Fin k → ℝ)), L20Contact.BaseStepStmt B 0 1

/-- **C4 on the column**, the form C5 uses: a locally flat proper `(k+1, n)` ball pair
`(Q × [lo, top], D)` of codimension `≥ 3`, with `D` over `interior Q` strictly above `lo` and `∂D`
in the open top facet, has a neighbourhood function `ψ` whose small sublevel sets are standard
neighbourhood pairs of `D`. Implied by `NbhdStdStmt` (`nbhdStdColumnStmt_of`). -/
def NbhdStdColumnStmt : Prop :=
  ∀ (k n : ℕ) (Q : Set (Fin k → ℝ)) (lo top : ℝ) (D : Set ((Fin k → ℝ) × ℝ)), IsConvexCell Q →
    (interior Q).Nonempty → lo < top → n + 3 ≤ k + 1 →
    IsProperBallPair (k + 1) n (Q ×ˢ Icc lo top) D →
    IsLocallyFlatPair (k + 1) n (Q ×ˢ Icc lo top) D →
    D ⊆ interior Q ×ˢ Ioc lo top → plBoundary n D ⊆ interior Q ×ˢ {top} →
    ∃ ψ : (Fin k → ℝ) × ℝ → ℝ, IsNbhdFn (Q ×ˢ Icc lo top) D ψ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair (k + 1) n {x ∈ Q ×ˢ Icc lo top | ψ x ≤ ε} D

/-- **C3 on the column, proved** (`collapseNbhd_of_chain_mapsPair`; the column is a compact
polyhedron). -/
theorem collapsesNbhdColumnStmt : CollapsesNbhdColumnStmt := by
  intro k Q lo top V hQ _ _ hV _ hch ψ hψ
  exact collapseNbhd_of_chain_mapsPair (hQ.prod_Icc lo top).isCompactPolyhedron hV hch ψ hψ

/-- An annotated chain is a collapse. -/
theorem collapses_of_prismCollapseIn_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P X Y : Set E}
    (h : Relation.ReflTransGen (fun X Y => PrismCollapseIn P X Y ∧ IsCompactPolyhedron Y) X Y) :
    Collapses X Y := by
  induction h with
  | refl => exact Collapses.refl _
  | tail _ hst ih =>
    obtain ⟨k, φ, a, b, hc, -⟩ := hst.1
    exact ih.trans (ElemCollapse.collapses ⟨k, φ, a, b, hc⟩)

/-- The general C3 implies the column form. -/
theorem collapsesNbhdColumnStmt_of (h : CollapsesNbhdStmt) : CollapsesNbhdColumnStmt := by
  intro k Q lo top V hQ hQi hlt hV hVsub hch ψ hψ
  obtain ⟨hPb, -, -⟩ := column_facts hQ hQi hlt
  refine h _ _ V ?_ hV (hVsub.trans fun x hx =>
    (⟨interior_subset hx.1, hx.2.1.le, hx.2.2⟩ : x ∈ Q ×ˢ Icc lo top))
    (collapses_of_prismCollapseIn_chain hch) ψ hψ
  rwa [show finrank ℝ ((Fin k → ℝ) × ℝ) = k + 1 by simp]

/-- The general C4 implies the column form. -/
theorem nbhdStdColumnStmt_of (h : NbhdStdStmt) : NbhdStdColumnStmt := by
  intro k n Q lo top D hQ hQi hlt hn hprop hlf _ _
  obtain ⟨ψ, hψ⟩ := exists_isNbhdFn (hQ.prod_Icc lo top).isCompactPolyhedron
    hprop.1.2.1.isCompactPolyhedron' hprop.1.2.2
  exact ⟨ψ, hψ, h _ (k + 1) n _ D hn hprop hlf ψ hψ⟩

/-! ### C5 -/

/-- **C5: `Pₙ₊₁` from `Sₙ`**, given Lemma 23, the base step of Lemma 20 and C4 at level `n + 1`
(which follows from `Pₙ`, `Sₙ`). C3 is proved (`collapsesNbhdColumnStmt`). -/
theorem unknotBallStmt_succ (h23 : Lemma23Stmt) (hBS : BaseStepColumnStmt) {n : ℕ}
    (hC4 : PairNbhdStmt (n + 1)) (hS : UnknotSphereStmt n) : UnknotBallStmt (n + 1) := by
  classical
  intro q hq E _ _ _ B D hBD
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : n + 3 ≤ k := by omega
  -- the column over a simplex
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (k + 1)) ℝ (Fin k → ℝ)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  set Q := convexHull ℝ (range b) with hQdef
  have hQcell : IsConvexCell Q := by
    have hs : ((Finset.univ.image b : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) = range b := by
      simp
    have := isCell_convexHull (s := Finset.univ.image b) (by rw [hs]; exact b.ind.range)
    rwa [hs] at this
  have hQi : (interior Q).Nonempty := ⟨_, b.centroid_mem_interior_convexHull⟩
  obtain ⟨D', hpair, hprop, hbd, hint⟩ := exists_column_pair hS hk hBD hQcell hQi
  set P := Q ×ˢ Icc (0 : ℝ) 1 with hPdef
  have hD'P : D' ⊆ P := hprop.1.2.2
  have hDball : IsPLBallE (n + 1) D' := hprop.1.2.1
  refine IsStdBallPair.of_pairPLHomeomorphic ?_ hBD.1.2.2 hpair.symm
  -- a triangulation of `P` with `D'` and `∂D'` subcomplexes
  have hPpoly : IsCompactPolyhedron P := (hQcell.prod_Icc 0 1).isCompactPolyhedron
  have hbdpoly : IsCompactPolyhedron (plBoundary (n + 1) D') := by
    obtain ⟨e⟩ := hDball.isPLSphere_plBoundary
    exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  have hbdD' : plBoundary (n + 1) D' ⊆ D' := plBoundary_subset _ _
  obtain ⟨K, hK, hsub, -⟩ := hPpoly.exists_triangulation (ι := Bool)
    (Y := fun i => if i then D' else plBoundary (n + 1) D')
    (fun i => by cases i <;> simp [hDball.isCompactPolyhedron', hbdpoly])
    (fun i => by cases i <;> simp [hD'P, hbdD'.trans hD'P])
    (M := Empty) (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  have hKD : (subcomplexIn K D').space = D' := by simpa using (hsub true).2
  have hKb : (subcomplexIn K (plBoundary (n + 1) D')).space = plBoundary (n + 1) D' := by
    simpa using (hsub false).2
  let SX := hK.1.toFinset.filter fun t : Finset ((Fin k → ℝ) × ℝ) => convexHull ℝ (t : Set ((Fin k → ℝ) × ℝ)) ⊆ D'
  let Sb := hK.1.toFinset.filter fun t : Finset ((Fin k → ℝ) × ℝ) => convexHull ℝ (t : Set ((Fin k → ℝ) × ℝ)) ⊆ plBoundary (n + 1) D'
  have hfu : ∀ Z : Set ((Fin k → ℝ) × ℝ),
      faceUnion (hK.1.toFinset.filter fun t : Finset ((Fin k → ℝ) × ℝ) => convexHull ℝ (t : Set ((Fin k → ℝ) × ℝ)) ⊆ Z) =
        (subcomplexIn K Z).space := by
    intro Z
    ext x
    simp [faceUnion, SimplicialComplex.mem_space_iff, mem_subcomplexIn_faces, and_assoc]
  have hSX : faceUnion SX = D' := (hfu D').trans hKD
  have hSb : faceUnion Sb = plBoundary (n + 1) D' := (hfu _).trans hKb
  have hmemSX : ∀ t ∈ SX, t ∈ K.faces ∧ convexHull ℝ (t : Set ((Fin k → ℝ) × ℝ)) ⊆ D' := fun t ht => by
    simpa [SX] using ht
  have hmemSb : ∀ t ∈ Sb, t ∈ K.faces ∧ convexHull ℝ (t : Set ((Fin k → ℝ) × ℝ)) ⊆ plBoundary (n + 1) D' :=
    fun t ht => by simpa [Sb] using ht
  have hvertD : ∀ y ∈ D', y.1 ∈ interior Q ∧ 0 < y.2 := by
    intro y hy
    by_cases hyb : y ∈ plBoundary (n + 1) D'
    · obtain ⟨h1, h2⟩ := hbd hyb
      rw [Set.mem_singleton_iff] at h2
      exact ⟨h1, by rw [h2]; norm_num⟩
    · obtain ⟨h1, h2, -⟩ := hint ⟨hy, hyb⟩
      exact ⟨h1, h2⟩
  -- Lemma 22
  obtain ⟨e, φ, he, hinj, haff, hi, hib, hii, hiii⟩ := exists_lemma22 hQcell.2.isClosed
    hQcell.1.convex hK (SX := SX) (Sb := Sb) (fun t ht => (hmemSX t ht).1)
    (fun t ht => by
      have := hmemSb t ht
      simpa [SX] using ⟨this.1, this.2.trans hbdD'⟩)
    (m := n + 1)
    (fun t ht => card_le_of_convexHull_subset hDball (K.indep (hmemSX t ht).1) (hmemSX t ht).2)
    (by simp; omega)
    (fun t ht y hy => hvertD y ((hmemSX t ht).2 (subset_convexHull ℝ _ hy)))
    (fun t ht y hy => by
      have := hbd ((hmemSb t ht).2 (subset_convexHull ℝ _ hy))
      exact this.2)
  rw [hSX] at hi hii hiii
  rw [hSb] at hib
  set X := φ '' D' with hXdef
  have hφP : ∀ x : P, φ x = (e.toHomeomorph x : (Fin k → ℝ) × ℝ) := fun x => (he x).symm
  have hXsub : X ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hφP ⟨x, hD'P hx⟩]
    exact (e.toHomeomorph _).2
  have hmaps : e.MapsPair D' X := fun x => by
    rw [he x]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have := hinj (hD'P hy) x.2 hxy
      rwa [← this]
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hpairX : PairPLHomeomorphic P D' P X := ⟨e, hmaps⟩
  have hpropX := hprop.of_pairPLHomeomorphic hXsub hpairX
  -- the moved complex and Lemma 23
  have hKsp : K.space = P := hK.2
  obtain ⟨L', hL'sp, -, hL'fin⟩ := exists_mapComplex (L := subcomplexIn K D')
    (subcomplexIn_le K D') (hKsp ▸ hinj) haff
  rw [hKD] at hL'sp
  have hXbd : plBoundary (n + 1) X ⊆ interior Q ×ˢ {1} := by
    let eD := e.restrictPair hD'P hXsub hmaps
    rw [eD.plBoundary_target hDball]
    rintro _ ⟨x, hx, rfl⟩
    rw [PLEquiv.restrictPair_apply, ← hφP]
    exact hib ⟨x, hx, rfl⟩
  have hfinL : (subcomplexIn K D').faces.Finite := finite_faces_subcomplexIn hK.1 _
  obtain ⟨N, Y, dim, c, pt, hseq, hY0, hYN, hpoly⟩ := h23 (Fin k → ℝ) b b.ind 0 1 (n + 1) L'
    (hL'fin hfinL) (by simp; omega) (hL'sp ▸ hpropX.1.2.1) (hL'sp ▸ hi) (hL'sp ▸ hXbd)
    (hL'sp ▸ hii) (hL'sp ▸ hiii)
  rw [hL'sp] at hY0
  -- Lemma 20, with the contacts recorded
  have hcol := L20Contact.prismCollapseIn_chain_column b (lo := 0) (top := 1) (hBS k b) (X := X)
    (fun q hq => (hi hq).1) (fun q hq => (hi hq).2.1) (fun q hq => (hi hq).2.2) hseq hY0 hYN hpoly
  -- C4, C3
  have hXpoly : IsCompactPolyhedron X := hpropX.1.2.1.isCompactPolyhedron'
  obtain ⟨ψ, hψ⟩ := exists_isNbhdFn hPpoly hXpoly hXsub
  have hstdε := hC4 (k + 1) hq _ P X ψ hpropX hψ
  obtain ⟨ε, ⟨Φ, hΦ⟩, hstd⟩ := ((collapsesNbhdColumnStmt k Q 0 1 X hQcell hQi zero_lt_one hXpoly hi hcol ψ hψ).and
    hstdε).exists
  have hstdPX : IsStdBallPair (k + 1) (n + 1) P X :=
    hstd.of_pairPLHomeomorphic hXsub ⟨Φ.symm, hΦ.symm⟩
  exact hstdPX.of_pairPLHomeomorphic hD'P hpairX.symm

/-! ### The induction -/

/-- **Zeeman's unknotting induction**: `Pₙ` and `Sₙ` for every `n`, from Lemma 23, the base
step of Lemma 20, C4 and the complement of a ball in a sphere. -/
theorem unknot_all (h23 : Lemma23Stmt) (hBS : BaseStepColumnStmt)
    (hC4 : ∀ n, UnknotBallStmt n → UnknotSphereStmt n → BallComplementStmt →
      PairNbhdStmt (n + 1))
    (hBC : BallComplementStmt) (n : ℕ) : UnknotBallStmt n ∧ UnknotSphereStmt n := by
  induction n with
  | zero => exact ⟨unknotBallStmt_zero, unknotSphereStmt_zero' hBC⟩
  | succ n ih =>
    have hP := unknotBallStmt_succ h23 hBS (hC4 n ih.1 ih.2 hBC) ih.2
    exact ⟨hP, unknotSphereStmt_of hP (locallyFlatSphereStmt ih.2) hBC⟩

/-- **`∀ p, Pₚ`** (Zeeman's unknotting theorem for balls), from the four inputs. -/
theorem unknotBallStmt_all (h23 : Lemma23Stmt) (hBS : BaseStepColumnStmt)
    (hC4 : ∀ n, UnknotBallStmt n → UnknotSphereStmt n → BallComplementStmt →
      PairNbhdStmt (n + 1))
    (hBC : BallComplementStmt) (p : ℕ) : UnknotBallStmt p :=
  (unknot_all h23 hBS hC4 hBC p).1

end TopComb
