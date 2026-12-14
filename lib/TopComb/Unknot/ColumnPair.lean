module

public import TopComb.Unknot.Standard
public import TopComb.Unknot.CubeBridge
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range

@[expose] public section

/-!
# Proper ball pairs: transport tools for C5

Generic tools used to move a proper ball pair into Zeeman's column (`TopComb.Unknot.UnknotInduction`).

## Main results

* `TopComb.plBoundary_eq_frontier_of_finrank`: in a space of dimension `m`, the boundary of a closed
  PL `m`-ball is its frontier (`plBoundary_eq_frontier`, transported by a linear
  equivalence with `ℝ^m`).
* `TopComb.IsProperBallPair.of_pairPLHomeomorphic`: properness is invariant under PL homeomorphisms
  of pairs.
* `TopComb.PLEquiv.exists_extend_plBoundary` (Alexander trick for PL balls): a PL homeomorphism
  between the boundaries of two PL `(m+1)`-balls extends to the balls (A3 in the cross-polytope
  model).
-/

noncomputable section

open Set Module TauCeti

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A PL ball is a compact polyhedron. -/
theorem IsPLBallE.isCompactPolyhedron' [FiniteDimensional ℝ E] {m : ℕ} {B : Set E} (hB : IsPLBallE m B) :
    IsCompactPolyhedron B := by
  obtain ⟨e⟩ := hB
  exact e.isCompactPolyhedron (isCell_unitCube m).isCompactPolyhedron

/-- **The boundary of a closed full-dimensional PL ball is its frontier.** -/
theorem plBoundary_eq_frontier_of_finrank [FiniteDimensional ℝ E] {m : ℕ}
    (hm : finrank ℝ E = m) {P : Set E} (hP : IsPLBallE m P) (hc : IsClosed P) :
    plBoundary m P = frontier P := by
  let L : E ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hm])
  let φ : PLEquiv P (L '' P) := PLEquiv.ofInjOn' hP.isCompactPolyhedron'
    (isPLOn_continuousAffineMap L.toContinuousLinearMap.toContinuousAffineMap P)
    L.injective.injOn rfl
  have hφ : ∀ x : P, (φ.toHomeomorph x : Fin m → ℝ) = L x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  have hP' : IsPLBallE m (L '' P) := hP.of_plEquiv φ
  have hc' : IsClosed (L '' P) := L.toHomeomorph.isClosedMap _ hc
  have h1 := plBoundary_eq_frontier hP' hc'
  have h2 := φ.plBoundary_target hP
  have h3 : L '' frontier P = frontier (L '' P) := L.toHomeomorph.image_frontier P
  ext x
  constructor
  · intro hx
    have hxP : x ∈ P := plBoundary_subset m P hx
    have : L x ∈ plBoundary m (L '' P) := by
      rw [h2]
      exact ⟨⟨x, hxP⟩, hx, (hφ ⟨x, hxP⟩).symm⟩
    rw [h1, ← h3] at this
    obtain ⟨y, hy, hyx⟩ := this
    rwa [← L.injective hyx]
  · intro hx
    have hxP : x ∈ P := hc.frontier_subset hx
    have : L x ∈ plBoundary m (L '' P) := by
      rw [h1, ← h3]
      exact ⟨x, hx, rfl⟩
    rw [h2] at this
    obtain ⟨y, hy, hyx⟩ := this
    rw [hφ] at hyx
    rwa [L.injective hyx]

/-- **Properness is invariant under PL homeomorphisms of pairs.** -/
theorem IsProperBallPair.of_pairPLHomeomorphic {q n : ℕ} {B D : Set E} {B' D' : Set F}
    (h : IsProperBallPair q n B D) (hD' : D' ⊆ B') (h' : PairPLHomeomorphic B D B' D') :
    IsProperBallPair q n B' D' := by
  obtain ⟨⟨hB, hD, hDB⟩, hbd⟩ := h
  obtain ⟨e, he⟩ := h'
  let eD := e.restrictPair hDB hD' he
  refine ⟨⟨hB.of_plEquiv e, hD.of_plEquiv eD, hD'⟩, ?_⟩
  rw [e.plBoundary_target hB, eD.plBoundary_target hD]
  ext y
  constructor
  · rintro ⟨hyD, x, hx, rfl⟩
    have hxD : (x : E) ∈ D := (he x).1 hyD
    have hx' : (x : E) ∈ plBoundary n D := hbd ▸ ⟨hxD, hx⟩
    refine ⟨⟨x, hxD⟩, hx', ?_⟩
    rw [PLEquiv.restrictPair_apply]
  · rintro ⟨x, hx, rfl⟩
    rw [PLEquiv.restrictPair_apply]
    have hx' : (x : E) ∈ D ∩ plBoundary q B := hbd ▸ hx
    exact ⟨(he _).2 x.2, ⟨x, hDB x.2⟩, hx'.2, rfl⟩

/-- The pair map onto the image. -/
theorem PLEquiv.mapsPair_image {X : Set E} {Y : Set F} (e : PLEquiv X Y) (A : Set E) :
    e.MapsPair A {y | ∃ x : X, (x : E) ∈ A ∧ y = (e.toHomeomorph x : F)} := by
  intro x
  constructor
  · rintro ⟨x', hx', h⟩
    have : x' = x := e.toHomeomorph.injective (Subtype.ext h.symm)
    rwa [← this]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem PLEquiv.image_subset {X : Set E} {Y : Set F} (e : PLEquiv X Y) (A : Set E) :
    {y | ∃ x : X, (x : E) ∈ A ∧ y = (e.toHomeomorph x : F)} ⊆ Y := by
  rintro _ ⟨x, -, rfl⟩
  exact (e.toHomeomorph x).2

/-- A PL `(m+1)`-ball is PL homeomorphic to the cross-polytope, carrying the sphere onto its
boundary. -/
theorem IsPLBallE.exists_crossBall {m : ℕ} {B : Set E} (hB : IsPLBallE (m + 1) B) :
    ∃ α : PLEquiv (crossBall (m + 1)) B, α.MapsPair (crossSphere (m + 1)) (plBoundary (m + 1) B) := by
  obtain ⟨e0⟩ := isPLBall_crossBall (m + 1)
  obtain ⟨e1⟩ := hB
  let α := e0.symm.trans e1
  refine ⟨α, fun x => ?_⟩
  rw [α.image_plBoundary (isPLBall_crossBall (m + 1)), plBoundary_crossBall]

theorem not_mem_coordSub_zero_of_mem_crossSphere {q : ℕ} {x : Fin q → ℝ}
    (hx : x ∈ crossSphere q) : x ∉ coordSub q 0 := by
  intro h0
  have : ∑ i, |x i| = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i (Nat.zero_le _), abs_zero]
  rw [crossSphere, Set.mem_ofPred_eq, this] at hx
  exact zero_ne_one hx

/-- **Alexander trick for PL balls.** A PL homeomorphism between the boundaries of two PL
`(m+1)`-balls extends to a PL homeomorphism of the balls. -/
theorem PLEquiv.exists_extend_plBoundary {m : ℕ} {B : Set E} {B' : Set F}
    (hB : IsPLBallE (m + 1) B) (hB' : IsPLBallE (m + 1) B')
    (h : PLEquiv (plBoundary (m + 1) B) (plBoundary (m + 1) B')) :
    ∃ Φ : PLEquiv B B', ∀ x (hx : x ∈ plBoundary (m + 1) B),
      (Φ.toHomeomorph ⟨x, plBoundary_subset _ _ hx⟩ : F) = h.toHomeomorph ⟨x, hx⟩ := by
  obtain ⟨α, hα⟩ := hB.exists_crossBall
  obtain ⟨β, hβ⟩ := hB'.exists_crossBall
  let αb := α.restrictPair crossSphere_subset_crossBall (plBoundary_subset _ _) hα
  let βb := β.restrictPair crossSphere_subset_crossBall (plBoundary_subset _ _) hβ
  let g := αb.trans (h.trans βb.symm)
  have hg : g.MapsPair (coordSub (m + 1) 0) (coordSub (m + 1) 0) := fun x =>
    ⟨fun hx => absurd hx (not_mem_coordSub_zero_of_mem_crossSphere (g.toHomeomorph x).2),
      fun hx => absurd hx (not_mem_coordSub_zero_of_mem_crossSphere x.2)⟩
  obtain ⟨G, -, hG⟩ := exists_extend_crossSphere (Nat.zero_le _) g hg
  refine ⟨α.symm.trans (G.trans β), fun x hx => ?_⟩
  -- the model point of `x`
  set y : crossSphere (m + 1) := αb.toHomeomorph.symm ⟨x, hx⟩ with hy
  have hαy : (α.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ : E) = x := by
    have := PLEquiv.restrictPair_apply α crossSphere_subset_crossBall (plBoundary_subset _ _) hα y
    rw [← this, hy, Homeomorph.apply_symm_apply]
  have hsymm : α.toHomeomorph.symm ⟨x, plBoundary_subset _ _ hx⟩ =
      ⟨y, crossSphere_subset_crossBall y.2⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext hαy.symm
  show (β.toHomeomorph (G.toHomeomorph (α.toHomeomorph.symm ⟨x, _⟩)) : F) = _
  rw [hsymm]
  have hGy : G.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ =
      ⟨g.toHomeomorph y, crossSphere_subset_crossBall (g.toHomeomorph y).2⟩ :=
    Subtype.ext (hG y y.2)
  rw [hGy]
  have hβg := PLEquiv.restrictPair_apply β crossSphere_subset_crossBall (plBoundary_subset _ _) hβ
    (g.toHomeomorph y)
  rw [← hβg]
  show ((βb.toHomeomorph (βb.toHomeomorph.symm (h.toHomeomorph (αb.toHomeomorph y)))) : F) = _
  rw [Homeomorph.apply_symm_apply, hy, Homeomorph.apply_symm_apply]

/-! ### The column `conv b × [0, 1]` -/

section Column

variable {k : ℕ}

theorem isConvexPolyhedron_Icc_real (a c : ℝ) : IsConvexPolyhedron (Icc a c) := by
  have h1 := isConvexPolyhedron_setOf_le
    ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ ℝ c)
  have h2 := isConvexPolyhedron_setOf_le
    (ContinuousAffineMap.const ℝ ℝ a - (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap)
  convert h1.inter h2 using 1
  ext x
  simp only [mem_Icc, mem_inter_iff, Set.mem_ofPred_eq]
  simp
  tauto

/-- The column over a cell is a cell. -/
theorem IsConvexCell.prod_Icc {Q : Set (Fin k → ℝ)} (hQ : IsConvexCell Q) (a c : ℝ) :
    IsConvexCell (Q ×ˢ Icc a c) := by
  refine ⟨?_, hQ.2.prod isCompact_Icc⟩
  have h1 := hQ.1.preimage (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).toContinuousAffineMap
  have h2 := (isConvexPolyhedron_Icc_real a c).preimage
    (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ).toContinuousAffineMap
  convert h1.inter h2 using 1
  ext x
  simp [mem_prod]

/-- The column over a cell with nonempty interior is a PL `(k+1)`-ball, whose boundary is its
frontier. -/
theorem column_facts {Q : Set (Fin k → ℝ)} (hQ : IsConvexCell Q) (hQi : (interior Q).Nonempty)
    {lo top : ℝ} (hlt : lo < top) :
    IsPLBallE (k + 1) (Q ×ˢ Icc lo top) ∧
      plBoundary (k + 1) (Q ×ˢ Icc lo top) = frontier (Q ×ˢ Icc lo top) ∧
      interior (Q ×ˢ Icc lo top) = interior Q ×ˢ Ioo lo top := by
  have hP := hQ.prod_Icc lo top
  have hint : interior (Q ×ˢ Icc lo top) = interior Q ×ˢ Ioo lo top := by
    rw [interior_prod_eq, interior_Icc]
  obtain ⟨x, hx⟩ := hQi
  have hne : (interior (Q ×ˢ Icc lo top)).Nonempty :=
    ⟨(x, (lo + top) / 2), by rw [hint]; exact ⟨hx, by linarith, by linarith⟩⟩
  have hspan : affineSpan ℝ (Q ×ˢ Icc lo top) = ⊤ :=
    ((hP.1.convex).interior_nonempty_iff_affineSpan_eq_top).1 hne
  have hdim : finrank ℝ (vectorSpan ℝ (Q ×ˢ Icc lo top)) = k + 1 := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top,
      finrank_prod, finrank_fin_fun, finrank_self]
  have hball : IsPLBallE (k + 1) (Q ×ˢ Icc lo top) := by
    have := isPLBall_of_isCell hP (hne.mono interior_subset)
    rwa [hdim] at this
  refine ⟨hball, plBoundary_eq_frontier_of_finrank (by simp) hball hP.2.isClosed, hint⟩

/-- The coordinate inclusion `ℝ^{n+1} → ℝ^k`. -/
def padL (n k : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x j => if h : (j : ℕ) ≤ n then x ⟨j, Nat.lt_succ_of_le h⟩ else 0
      map_add' := by
        intro x y
        funext j
        by_cases h : (j : ℕ) ≤ n <;> simp [h]
      map_smul' := by
        intro t x
        funext j
        by_cases h : (j : ℕ) ≤ n <;> simp [h] }

theorem padL_apply_le {n k : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin k) (h : (j : ℕ) ≤ n) :
    padL n k x j = x ⟨j, Nat.lt_succ_of_le h⟩ := by
  simp [padL, h]

theorem padL_apply_not_le {n k : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin k) (h : ¬ (j : ℕ) ≤ n) :
    padL n k x j = 0 := by
  simp [padL, h]

theorem padL_injective {n k : ℕ} (hnk : n + 1 ≤ k) : Function.Injective (padL n k) := by
  intro x y hxy
  funext i
  have := congrFun hxy ⟨i, by omega⟩
  have hi : ((⟨i, by omega⟩ : Fin k) : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
  rwa [padL_apply_le _ _ hi, padL_apply_le _ _ hi] at this

theorem norm_padL_le {n k : ℕ} (x : Fin (n + 1) → ℝ) : ‖padL n k x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => ?_
  by_cases h : (j : ℕ) ≤ n
  · rw [padL_apply_le _ _ h]
    exact norm_le_pi_norm x _
  · rw [padL_apply_not_le _ _ h, norm_zero]
    exact norm_nonneg x

/-- **Into the column.** Given `Sₙ`, a proper `(k+1, n+1)` ball pair `(B, D)`, `k ≥ n + 3`, is PL
homeomorphic to a proper pair `(P, D')` in the column `P = Q × [0, 1]` over a cell `Q ⊆ ℝ^k` with
nonempty interior, with `∂D'` in the open top facet and the rest of `D'` in the interior of `P`. -/
theorem exists_column_pair {n k : ℕ} (hS : UnknotSphereStmt n) (hk : n + 3 ≤ k) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B D : Set E}
    (hBD : IsProperBallPair (k + 1) (n + 1) B D) {Q : Set (Fin k → ℝ)} (hQ : IsConvexCell Q)
    (hQi : (interior Q).Nonempty) :
    ∃ D' : Set ((Fin k → ℝ) × ℝ), PairPLHomeomorphic B D (Q ×ˢ Icc 0 1) D' ∧
      IsProperBallPair (k + 1) (n + 1) (Q ×ˢ Icc 0 1) D' ∧
      plBoundary (n + 1) D' ⊆ interior Q ×ˢ {1} ∧
      D' \ plBoundary (n + 1) D' ⊆ interior Q ×ˢ Ioo 0 1 := by
  obtain ⟨hPb, hPbd, hPint⟩ := column_facts hQ hQi zero_lt_one
  have hPc : IsClosed (Q ×ˢ Icc (0 : ℝ) 1) := (hQ.prod_Icc 0 1).2.isClosed
  obtain ⟨c, hc⟩ := hQi
  obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  -- a small standard `n`-sphere in the open top facet
  let A : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin k → ℝ) × ℝ :=
    ((r / 2) • ((ContinuousLinearMap.inl ℝ (Fin k → ℝ) ℝ).comp (padL n k))).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ (c, (1 : ℝ))
  have hA : ∀ x, A x = ((r / 2) • padL n k x + c, 1) := fun x => by simp [A]
  have hAinj : Function.Injective A := by
    intro x y hxy
    rw [hA, hA] at hxy
    have h1 := congrArg Prod.fst hxy
    simp only [add_left_inj] at h1
    exact padL_injective (by omega) (smul_right_injective _ (by positivity) h1)
  set Sg := A '' crossSphere (n + 1) with hSg
  have hSgS : IsPLSphere n Sg := (isPLSphere_crossSphere n).of_plEquiv
    (PLEquiv.ofInjOn' (isCompactPolyhedron_crossSphere n) (isPLOn_continuousAffineMap A _)
      hAinj.injOn rfl)
  have hSgtop : Sg ⊆ interior Q ×ˢ {1} := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hA]
    refine ⟨hrQ ?_, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    have hx1 : ‖x‖ ≤ 1 := (norm_le_l1Norm x).trans (le_of_eq (mem_crossSphere.1 hx))
    calc r / 2 * ‖padL n k x‖ ≤ r / 2 * 1 := by
          gcongr
          exact (norm_padL_le x).trans hx1
      _ < r := by linarith
  have hSgP : Sg ⊆ plBoundary (k + 1) (Q ×ˢ Icc 0 1) := by
    rw [hPbd, hPc.frontier_eq, hPint]
    intro y hy
    obtain ⟨hy1, hy2⟩ := hSgtop hy
    rw [Set.mem_singleton_iff] at hy2
    refine ⟨⟨interior_subset hy1, by rw [hy2]; norm_num, by rw [hy2]⟩, fun h => ?_⟩
    have := h.2.2
    rw [hy2] at this
    exact lt_irrefl _ this
  -- the two boundary sphere pairs are standard
  have hB := hBD.1.1
  have hD := hBD.1.2.1
  have hDB : plBoundary (n + 1) D ⊆ plBoundary (k + 1) B := by
    rw [← hBD.2]
    exact inter_subset_right
  have h1 := hS k hk E _ _ ⟨hB.isPLSphere_plBoundary, hD.isPLSphere_plBoundary, hDB⟩
  have h2 := hS k hk ((Fin k → ℝ) × ℝ) _ _ ⟨hPb.isPLSphere_plBoundary, hSgS, hSgP⟩
  obtain ⟨h, hh⟩ := h1.2.2.symm.trans h2.2.2
  obtain ⟨Φ, hΦ⟩ := PLEquiv.exists_extend_plBoundary hB hPb h
  set D' := {y | ∃ x : B, (x : E) ∈ D ∧ y = (Φ.toHomeomorph x : (Fin k → ℝ) × ℝ)} with hD'
  have hpair : PairPLHomeomorphic B D (Q ×ˢ Icc 0 1) D' := ⟨Φ, Φ.mapsPair_image D⟩
  have hprop := hBD.of_pairPLHomeomorphic (Φ.image_subset D) hpair
  have hbdD' : plBoundary (n + 1) D' ⊆ Sg := by
    intro y hy
    have hy' : y ∈ D' ∩ plBoundary (k + 1) (Q ×ˢ Icc 0 1) := hprop.2 ▸ hy
    obtain ⟨⟨x, hxD, rfl⟩, hxb⟩ := hy'
    have hxB : (x : E) ∈ plBoundary (k + 1) B := (Φ.image_plBoundary hB x).1 hxb
    have hxD' : (x : E) ∈ plBoundary (n + 1) D := hBD.2 ▸ ⟨hxD, hxB⟩
    have := hΦ (x : E) hxB
    simp only [Subtype.coe_eta] at this
    rw [this]
    exact (hh ⟨x, hxB⟩).2 hxD'
  refine ⟨D', hpair, hprop, hbdD'.trans hSgtop, ?_⟩
  rintro y ⟨hyD', hyb⟩
  have hyP : y ∈ Q ×ˢ Icc (0 : ℝ) 1 := Φ.image_subset D hyD'
  have hynot : y ∉ frontier (Q ×ˢ Icc (0 : ℝ) 1) := fun hf =>
    hyb (hprop.2 ▸ ⟨hyD', hPbd ▸ hf⟩)
  rw [← hPint]
  rw [hPc.frontier_eq] at hynot
  by_contra hint
  exact hynot ⟨hyP, hint⟩

end Column

/-! ### Dimension of simplices in a PL ball -/

/-- **A simplex in a PL `m`-ball has at most `m + 1` vertices** (invariance of domain). -/
theorem card_le_of_convexHull_subset [FiniteDimensional ℝ E] {m : ℕ} {B : Set E}
    (hB : IsPLBallE m B) {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hsB : convexHull ℝ (s : Set E) ⊆ B) : s.card ≤ m + 1 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ : ∃ d, s.card = d + 1 := ⟨s.card - 1, by omega⟩
  have hmd : m < d := by omega
  -- the vertices, indexed by `Fin (d+1)`
  let v : Fin (d + 1) → E := fun j => (s.equivFin.symm (Fin.cast hd.symm j) : E)
  have hv : AffineIndependent ℝ v := by
    let emb : Fin (d + 1) ↪ s := ⟨fun j => s.equivFin.symm (Fin.cast hd.symm j), fun a b h =>
      Fin.cast_injective _ (s.equivFin.symm.injective h)⟩
    exact hs.comp_embedding emb
  have hvs : ∀ j, v j ∈ (s : Set E) := fun j => (s.equivFin.symm _).2
  -- barycentric weights near the centroid
  let w : (Fin d → ℝ) → Fin (d + 1) → ℝ := fun t =>
    Fin.cons (1 / (d + 1) - ∑ j, t j) fun j => 1 / (d + 1) + t j
  have hw1 : ∀ t, ∑ i, w t i = 1 := by
    intro t
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  let g : (Fin d → ℝ) → E := fun t => ∑ i, w t i • v i
  have hgc : Continuous g := by
    refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [w, Fin.cons_zero]
      fun_prop
    · simp only [w, Fin.cons_succ]
      fun_prop
  have hginj : Function.Injective g := by
    intro t t' h
    have hdep := (affineIndependent_iff.1 hv) Finset.univ (fun i => w t i - w t' i)
      (by simp [Finset.sum_sub_distrib, hw1]) (by simp [sub_smul, Finset.sum_sub_distrib, g] at h ⊢; exact sub_eq_zero.2 h)
    funext j
    have := hdep j.succ (Finset.mem_univ _)
    simp only [w, Fin.cons_succ] at this
    linarith
  set r : ℝ := 1 / ((d + 1) * (d + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hgB : ∀ t ∈ Metric.ball (0 : Fin d → ℝ) r, g t ∈ B := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have htj : ∀ j, |t j| < r := fun j => (norm_le_pi_norm t j).trans_lt ht
    refine hsB ((convex_convexHull ℝ _).sum_mem (fun i _ => ?_) (by simp [hw1])
      fun i _ => subset_convexHull ℝ _ (hvs i))
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [w, Fin.cons_zero]
      have : ∑ j, t j ≤ d * r := by
        calc ∑ j, t j ≤ ∑ _j : Fin d, r := Finset.sum_le_sum fun j _ => (le_abs_self _).trans (htj j).le
          _ = d * r := by simp
      have hdr : (d : ℝ) * r ≤ 1 / (d + 1) := by
        rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    · simp only [w, Fin.cons_succ]
      have h1 := neg_abs_le (t j)
      have h2 := htj j
      have h3 : r ≤ 1 / (d + 1) := by
        rw [hr]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  -- into `ℝ^m`, then padded into `ℝ^d`
  obtain ⟨e⟩ := hB
  let f : (Fin d → ℝ) → (Fin m → ℝ) := fun t =>
    if h : g t ∈ B then (e.toHomeomorph.symm ⟨g t, h⟩ : Fin m → ℝ) else 0
  let ι : (Fin m → ℝ) → Fin d → ℝ := fun y j => if h : (j : ℕ) < m then y ⟨j, h⟩ else 0
  have hιc : Continuous ι := by
    refine continuous_pi fun j => ?_
    by_cases h : (j : ℕ) < m
    · simp only [ι, h, dite_true]
      exact continuous_apply _
    · simp only [ι, h, dite_false]
      exact continuous_const
  have hιinj : Function.Injective ι := by
    intro y y' h
    funext i
    have := congrFun h ⟨i, by omega⟩
    simpa [ι, i.2] using this
  set U := Metric.ball (0 : Fin d → ℝ) r
  have hfc : ContinuousOn f U := by
    have hcont : Continuous fun t : U => (e.toHomeomorph.symm ⟨g t, hgB t t.2⟩ : Fin m → ℝ) :=
      continuous_subtype_val.comp (e.toHomeomorph.symm.continuous.comp
        ((hgc.comp continuous_subtype_val).subtype_mk _))
    rw [continuousOn_iff_continuous_domRestrict]
    convert hcont using 1
    funext t
    simp [f, Set.domRestrict, hgB t t.2]
  have hfinj : InjOn f U := by
    intro t ht t' ht' h
    simp only [f, hgB t ht, hgB t' ht', dite_true] at h
    exact hginj (congrArg Subtype.val (e.toHomeomorph.symm.injective (Subtype.ext h)))
  have hopen := IsOpen.image_of_continuousOn_of_injOn (E := Fin d → ℝ) (F := Fin d → ℝ)
    Metric.isOpen_ball
    (hιc.comp_continuousOn hfc) (hιinj.injOn.comp hfinj (mapsTo_univ _ _)) rfl
  -- an open nonempty set inside the hyperplane `{y_m = 0}`
  have hmem : ι (f 0) ∈ (ι ∘ f) '' U := ⟨0, Metric.mem_ball_self hr0, rfl⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hopen _ hmem
  let j₀ : Fin d := ⟨m, hmd⟩
  have hz : ∀ y ∈ (ι ∘ f) '' U, y j₀ = 0 := by
    rintro _ ⟨t, -, rfl⟩
    simp [ι, j₀]
  have hin : ι (f 0) + (ε / 2) • Pi.single j₀ 1 ∈ (ι ∘ f) '' U := by
    refine hεU ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    have : ‖(Pi.single j₀ (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
    nlinarith
  have := hz _ hin
  rw [Pi.add_apply, hz _ hmem, zero_add, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at this
  linarith

end TopComb
