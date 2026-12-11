module

public import TopComb.Unknot.LinkPair
public import TopComb.Unknot.ConeShrink

@[expose] public section

/-!
# B2 in use form, from the boundary statements

The use-form statements of B2 (`TopComb.LinkPairBallStmt`, `TopComb.LinkPairSphereStmt`,
`TopComb.SmallConeNbhdSphereStmt`) follow from `TopComb.exists_linkPair` and two generic facts about
boundaries of PL manifolds, stated here as `Prop`s:
* `TopComb.BoundaryStmt`: for a PL ball the cone-neighbourhood boundary `plManifoldBoundary`
  is the boundary `plBoundary`, and for a PL sphere it is empty;
* `TopComb.LinkBoundaryStmt` (B2 at boundary points): in a proper ball pair, a link pair at a
  boundary point is proper (`∂ lk(x, D) = lk(x, D) ∩ ∂ lk(x, B)`).
-/

noncomputable section

open Set Metric Topology

namespace TopComb

/-- **Boundaries of balls and spheres**: `plManifoldBoundary` is `plBoundary` for a PL ball
and empty for a PL sphere. -/
def BoundaryStmt : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ B : Set E, IsPLBallE (n + 1) B → plManifoldBoundary n B = plBoundary (n + 1) B) ∧
    (∀ S : Set E, IsPLSphere (n + 1) S → plManifoldBoundary n S = ∅)

/-- **Link pairs at boundary points are proper** (B2): in a proper `(q+1, n+1)` ball pair
`(B, D)`, at `x ∈ ∂D`, a cone neighbourhood `x * Lk` of `x` in `B` whose trace on `D` is
`x * (Lk ∩ D)`, with `Lk` and `Lk ∩ D` PL balls, has `∂(Lk ∩ D) = (Lk ∩ D) ∩ ∂Lk`. -/
def LinkBoundaryStmt : Prop :=
  ∀ (q n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B D : Set E), IsProperBallPair (q + 1) (n + 1) B D → ∀ x ∈ plBoundary (n + 1) D,
    ∀ Lk : Set E, IsConeNbhd B x Lk → coneSet x Lk ∩ D = coneSet x (Lk ∩ D) →
      IsPLBallE q Lk → IsPLBallE n (Lk ∩ D) → (Lk ∩ D) ∩ plBoundary q Lk = plBoundary n (Lk ∩ D)

theorem linkPairSphereStmt_of (hB : BoundaryStmt) : LinkPairSphereStmt := by
  intro q n E _ _ _ S T h x hx
  obtain ⟨Lk, hN, hcone, -, hS, -, hST, -⟩ := exists_linkPair h.1.isPLManifold h.2.1.isPLManifold
    h.2.2 hx
  refine ⟨Lk, hN, hcone, hS.2 ?_, hST.2 ?_, inter_subset_left⟩
  · rw [(hB q E).2 S h.1]; exact notMem_empty x
  · rw [(hB n E).2 T h.2.1]; exact notMem_empty x

theorem smallConeNbhdSphereStmt_of (hB : BoundaryStmt) : SmallConeNbhdSphereStmt := by
  intro q E _ _ _ S hS x hx ε hε
  obtain ⟨Lk, hN, -, -, hLk, -, -, -⟩ := exists_linkPair hS.isPLManifold hS.isPLManifold
    subset_rfl hx
  have hsph : IsPLSphere q Lk := hLk.2 (by rw [(hB q E).2 S hS]; exact notMem_empty x)
  obtain ⟨L', hN', ⟨e⟩, hsub⟩ := hN.exists_shrink hε
  exact ⟨L', hN', hsph.of_plEquiv e, hsub⟩

theorem linkPairBallStmt_of (hB : BoundaryStmt) (hLB : LinkBoundaryStmt) : LinkPairBallStmt := by
  intro q n E _ _ _ B D h x hx
  obtain ⟨Lk, hN, hcone, -, hS, hBl, hSD, hBD⟩ := exists_linkPair h.1.1.isPLManifold
    h.1.2.1.isPLManifold h.1.2.2 hx
  have hbB := (hB q E).1 B h.1.1
  have hbD := (hB n E).1 D h.1.2.1
  refine ⟨Lk, hN, hcone, fun hxb => ?_, fun hxb => ?_⟩
  · have hxB : x ∉ plBoundary (q + 1) B := fun hxB => hxb (h.2 ▸ ⟨hx, hxB⟩)
    exact ⟨hS.2 (hbB ▸ hxB), hSD.2 (hbD ▸ hxb), inter_subset_left⟩
  · have hxB : x ∈ plBoundary (q + 1) B := (h.2 ▸ hxb : x ∈ D ∩ plBoundary (q + 1) B).2
    have h1 : IsPLBallE q Lk := hBl.2 (hbB ▸ hxB)
    have h2 : IsPLBallE n (Lk ∩ D) := hBD.2 (hbD ▸ hxb)
    exact ⟨⟨h1, h2, inter_subset_left⟩, hLB q n E B D h x hxb Lk hN hcone h1 h2⟩

/-- **B3 for sphere pairs** from `S_{n−1}` and the boundary statement. -/
theorem locallyFlatSphereStmt_of_boundary (hB : BoundaryStmt) {n : ℕ}
    (hS : UnknotSphereStmt (n - 1)) : LocallyFlatSphereStmt n :=
  locallyFlatSphereStmt_of (linkPairSphereStmt_of hB) (smallConeNbhdSphereStmt_of hB) hS

/-- **B3 for proper ball pairs** from `P_{n−1}`, `S_{n−1}`, the boundary statements and A4 for
ball pairs. -/
theorem isLocallyFlatPair_of_boundary (hB : BoundaryStmt) (hLB : LinkBoundaryStmt)
    (hCB : ConeStdBallPairStmt) {n : ℕ} (hP : UnknotBallStmt (n - 1))
    (hS : UnknotSphereStmt (n - 1)) {q : ℕ} (hq : n + 3 ≤ q) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B D : Set E} (h : IsProperBallPair q n B D) :
    IsLocallyFlatPair q n B D :=
  isLocallyFlatPair_of_isProperBallPair (linkPairBallStmt_of hB hLB) hCB hP hS hq h

end TopComb
