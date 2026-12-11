module

public import TopComb.Unknot.PairNbhd
public import TopComb.Unknot.ConeStdBridge
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# C4: local tools (cone neighbourhood pairs, and one standard neighbourhood suffices)

Two reductions for C4 (`TopComb.PairNbhdStmt`), independent of the `Bᵢ` induction.

## Main results

* `TopComb.IsProperBallPair.isStdBallPair_coneNbhd` (**CN**): in a proper `(q, n)` ball pair
  `(P, D)` of codimension `≥ 3`, `n ≥ 1`, *every* cone neighbourhood `x * L` of a point `x ∈ D`
  whose trace on `D` is the subcone `x * (L ∩ D)` is a standard ball pair, given `P_{n−1}` and
  `S_{n−1}`. Route: the link pair (`linkPairBallStmt_of`) is standard by `P_{n−1}`/`S_{n−1}`;
  the uniqueness of cone neighbourhoods relative to `D` (`IsConeNbhd.exists_plEquiv_rel`)
  transfers it to `(L, L ∩ D)`; then A4 (cone on a standard sphere or ball pair).
* `TopComb.eventually_isStdBallPair_sublevel` (**S5**): if `D` has one standard neighbourhood pair
  `(U, D)` in `P` (`U` a neighbourhood of `D` in `P`), then `({ψ ≤ ε}, D)` is standard for every
  neighbourhood function `ψ` and all small `ε`. Route: for small `ε` the sublevel set lies in `U`;
  transport to the model by the chart of `U`; the sublevel comparison compares with the model
  function `∑_{i ≥ n} |yᵢ|`, whose sublevel set in the cross-polytope is a gauge body.

So C4 reduces to the existence of one standard neighbourhood pair of `D` (the `Bᵢ` induction).
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### CN: cone neighbourhood pairs are standard -/

/-- **CN.** In a proper `(q+1, n+1)` ball pair of codimension `≥ 3`, every cone neighbourhood
pair `(x * L, x * (L ∩ D))` of a point `x ∈ D` is standard, given `Pₙ` and `Sₙ`. -/
theorem IsProperBallPair.isStdBallPair_coneNbhd {q n : ℕ} (hP : UnknotBallStmt n)
    (hS : UnknotSphereStmt n) (hq : n + 3 ≤ q) {P D : Set E}
    (h : IsProperBallPair (q + 1) (n + 1) P D) {x : E} (hx : x ∈ D) {L : Set E}
    (hN : IsConeNbhd P x L) (hcone : coneSet x L ∩ D = coneSet x (L ∩ D)) :
    IsStdBallPair (q + 1) (n + 1) (coneSet x L) (coneSet x (L ∩ D)) := by
  obtain ⟨L₀, hN₀, hcone₀, hint, hbd⟩ :=
    linkPairBallStmt_of boundaryStmt linkBoundaryStmt q n E P D h x hx
  have hpoly : ∀ {k : ℕ} {S : Set E}, IsPLBallE k S → IsCompactPolyhedron S := fun {k S} hS' => by
    obtain ⟨e⟩ := hS'
    exact e.isCompactPolyhedron (isCell_unitCube k).isCompactPolyhedron
  have hpolyS : ∀ {k : ℕ} {S : Set E}, IsPLSphere k S → IsCompactPolyhedron S := fun {k S} hS' => by
    obtain ⟨e⟩ := hS'
    exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  have hL₀D : IsCompactPolyhedron (L₀ ∩ D) := by
    by_cases hxb : x ∈ plBoundary (n + 1) D
    · exact hpoly (hbd hxb).1.2.1
    · exact hpolyS (hint hxb).2.1
  obtain ⟨e, he⟩ := hN.exists_plEquiv_rel hN₀ hcone hcone₀ hL₀D
  have hpair : PairPLHomeomorphic L₀ (L₀ ∩ D) L (L ∩ D) :=
    ⟨e, fun y => ⟨fun h' => ⟨y.2, (he y).1 h'.2⟩,
      fun h' => ⟨(e.toHomeomorph y).2, (he y).2 h'.2⟩⟩⟩
  by_cases hxb : x ∈ plBoundary (n + 1) D
  · have hstd := hP q hq E L₀ (L₀ ∩ D) (hbd hxb)
    exact (hstd.of_pairPLHomeomorphic inter_subset_left hpair).isStdBallPair_coneSet hN.2.2.1
  · have hstd := hS q hq E L₀ (L₀ ∩ D) (hint hxb)
    exact (hstd.of_pairPLHomeomorphic inter_subset_left hpair).isStdBallPair_coneSet hN.2.2.1

/-! ### S5: one standard neighbourhood gives all small sublevel sets -/

section Model

variable {q : ℕ}

/-- The projection killing the first `n` coordinates. -/
def tailProj (q n : ℕ) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun i => if n ≤ (i : ℕ) then ContinuousLinearMap.proj i else 0

theorem tailProj_apply (n : ℕ) (y : Fin q → ℝ) (i : Fin q) :
    tailProj q n y i = if n ≤ (i : ℕ) then y i else 0 := by
  simp only [tailProj, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- The model neighbourhood function `∑_{i ≥ n} |yᵢ|` of `coordSub q n`. -/
def tailNorm (n : ℕ) (y : Fin q → ℝ) : ℝ := l1Norm (tailProj q n y)

theorem isPLOn_tailNorm (n : ℕ) (s : Set (Fin q → ℝ)) : TauCeti.IsPLOn (tailNorm (q := q) n) s :=
  (isPLOn_l1Norm univ).comp (isPLOn_continuousAffineMap (tailProj q n).toContinuousAffineMap s)
    fun _ _ => mem_univ _

theorem tailNorm_nonneg (n : ℕ) (y : Fin q → ℝ) : 0 ≤ tailNorm n y := l1Norm_nonneg _

theorem tailNorm_eq_zero_iff (n : ℕ) (y : Fin q → ℝ) : tailNorm n y = 0 ↔ y ∈ coordSub q n := by
  rw [tailNorm, l1Norm_eq_zero_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [tailProj_apply]
  split_ifs with h <;> simp [h]

theorem tailNorm_smul (n : ℕ) (t : ℝ) (y : Fin q → ℝ) (ht : 0 ≤ t) :
    tailNorm n (t • y) = t * tailNorm n y := by
  rw [tailNorm, map_smul, l1Norm_smul, abs_of_nonneg ht, tailNorm]

/-- The model sublevel set `{y ∈ crossBall | ∑_{i ≥ n} |yᵢ| ≤ ε}` is a standard pair with
`coordSub`. -/
theorem exists_plEquiv_crossBall_tail (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PLEquiv (crossBall q) {y ∈ crossBall q | tailNorm n y ≤ ε},
      T.MapsPair (coordSub q n) (coordSub q n) := by
  set γ : (Fin q → ℝ) → ℝ := fun y => max (l1Norm y) (ε⁻¹ * tailNorm n y)
  have hγ : TauCeti.IsPLOn γ univ :=
    isPLOn_max (isPLOn_l1Norm univ) (isPLOn_const_mul (isPLOn_tailNorm n univ) _)
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', -, hTL⟩ := exists_plGaugeChart
    (isPLOn_l1Norm (q := q) univ) hγ
    (fun t x ht => by rw [l1Norm_smul, abs_of_nonneg ht])
    (fun t x ht => by
      simp only [γ, l1Norm_smul, abs_of_nonneg ht, tailNorm_smul n t x ht]
      rw [mul_left_comm, mul_max_of_nonneg _ _ ht])
    (fun x hx => lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (mt l1Norm_eq_zero_iff.1 hx)))
    (fun x hx => lt_of_lt_of_le (lt_of_le_of_ne (l1Norm_nonneg x)
      (Ne.symm (mt l1Norm_eq_zero_iff.1 hx))) (le_max_left _ _))
  have hset : {y : Fin q → ℝ | γ y ≤ 1} = {y ∈ crossBall q | tailNorm n y ≤ ε} := by
    ext y
    simp only [γ, mem_ofPred_eq, max_le_iff, mem_crossBall]
    rw [inv_mul_le_iff₀ hε, mul_one]
  let e := PLEquiv.ofInverse (X := crossBall q) (Y := {y | γ y ≤ 1})
    T T' hT hT' hTm hT'm hT'T hTT'
  refine ⟨e.cast rfl hset, fun y => ?_⟩
  rw [PLEquiv.cast_apply]
  exact hTL n y y.2

end Model

omit [FiniteDimensional ℝ E] in
/-- A compact set disjoint from the zero set of a neighbourhood function is far from it. -/
theorem IsNbhdFn.exists_pos_lt {P D U : Set E} {ψ : E → ℝ} (hP : IsClosed P)
    (hψ : IsNbhdFn P D ψ) (hU : ∀ x ∈ D, U ∈ 𝓝[P] x) (hPc : IsCompact P) :
    ∃ c > 0, ∀ x ∈ P, ψ x < c → x ∈ U := by
  set K := closure (P \ U)
  have hKP : K ⊆ P := closure_minimal sdiff_subset hP
  have hK : IsCompact K := hPc.of_isClosed_subset isClosed_closure hKP
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hxU
    have : x ∈ K := subset_closure ⟨hx, hxU⟩
    rw [hK0] at this
    exact this
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (hψ.1.continuousOn.mono hKP)
  have hx₀D : x₀ ∉ D := fun hD => by
    have hUx := hU x₀ hD
    rw [mem_nhdsWithin] at hUx
    obtain ⟨V, hV, hxV, hVU⟩ := hUx
    obtain ⟨y, hyV, hyPU⟩ := mem_closure_iff.1 hx₀ V hV hxV
    exact hyPU.2 (hVU ⟨hyV, hyPU.1⟩)
  have hpos : 0 < ψ x₀ := lt_of_le_of_ne (hψ.2.1 x₀ (hKP hx₀))
    (fun h => hx₀D ((hψ.2.2 x₀ (hKP hx₀)).1 h.symm))
  refine ⟨ψ x₀, hpos, fun x hx hlt => ?_⟩
  by_contra hxU
  exact absurd (hmin (subset_closure ⟨hx, hxU⟩)) (not_le.2 hlt)

/-- **S5.** If `(U, D)` is a standard `(q, n)` ball pair and `U ⊆ P` is a neighbourhood of `D` in
the compact polyhedron `P`, then for every neighbourhood function `ψ` of `D` in `P` the small
sublevel sets `{x ∈ P | ψ x ≤ ε}` form standard pairs with `D`. -/
theorem eventually_isStdBallPair_sublevel {q n : ℕ} {P D U : Set E} {ψ : E → ℝ}
    (hP : IsCompactPolyhedron P) (hψ : IsNbhdFn P D ψ) (hUP : U ⊆ P)
    (hU : ∀ x ∈ D, U ∈ 𝓝[P] x) (hstd : IsStdBallPair q n U D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair q n {x ∈ P | ψ x ≤ ε} D := by
  obtain ⟨hnq, hDU, e, he⟩ := hstd
  obtain ⟨c, hc, hcU⟩ := hψ.exists_pos_lt hP.isCompact.isClosed hU hP.isCompact
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  have hfP : ∀ y ∈ crossBall q, f y ∈ P := fun y hy => by
    rw [hfe ⟨y, hy⟩]; exact hUP (e.toHomeomorph ⟨y, hy⟩).2
  have hψf : TauCeti.IsPLOn (fun y => ψ (f y)) (crossBall q) := hψ.1.comp hf fun y hy => hfP y hy
  have hV : IsCompactPolyhedron (crossBall q ∩ coordSub q n) :=
    ((isCell_crossBall q).inter (isConvexPolyhedron_coordSub q n)).isCompactPolyhedron
  have hC1 := eventually_exists_sublevel_plEquiv_rel (isCompactPolyhedron_crossBall q)
    (isPLOn_tailNorm n _) hψf (fun y _ => tailNorm_nonneg n y)
    (fun y hy => hψ.2.1 _ (hfP y hy))
    (fun y hy => by
      rw [tailNorm_eq_zero_iff, hψ.2.2 _ (hfP y hy), hfe ⟨y, hy⟩]
      exact (he ⟨y, hy⟩).symm)
    (V := fun _ : Unit => crossBall q ∩ coordSub q n) (fun _ => hV) (fun _ => inter_subset_left)
  filter_upwards [hC1, Ioo_mem_nhdsGT hc] with ε ⟨Φ, hΦ⟩ ⟨hε0, hεc⟩
  -- the sublevel set lies in `U`
  have hNU : {x ∈ P | ψ x ≤ ε} = {x ∈ U | ψ x ≤ ε} := by
    ext x
    exact ⟨fun h => ⟨hcU x h.1 (lt_of_le_of_lt h.2 hεc), h.2⟩, fun h => ⟨hUP h.1, h.2⟩⟩
  -- the chart restricted to the sublevel sets
  have hres : e.MapsPair {y ∈ crossBall q | ψ (f y) ≤ ε} {x ∈ U | ψ x ≤ ε} := fun y => by
    show ((e.toHomeomorph y : E) ∈ U ∧ ψ (e.toHomeomorph y) ≤ ε) ↔
      ((y : Fin q → ℝ) ∈ crossBall q ∧ ψ (f y) ≤ ε)
    rw [hfe y]
    exact ⟨fun h => ⟨y.2, h.2⟩, fun h => ⟨(e.toHomeomorph y).2, h.2⟩⟩
  let eN := e.restrictPair (A := {y ∈ crossBall q | ψ (f y) ≤ ε}) (B := {x ∈ U | ψ x ≤ ε})
    (fun y hy => hy.1) (fun x hx => hx.1) hres
  have heN : ∀ y, (eN.toHomeomorph y : E) = e.toHomeomorph ⟨y, y.2.1⟩ := fun y =>
    PLEquiv.restrictPair_apply _ _ _ _ y
  obtain ⟨T, hT⟩ := exists_plEquiv_crossBall_tail (q := q) n hε0
  refine ⟨hnq, fun x hx => ⟨hUP (hDU hx), by rw [(hψ.2.2 x (hUP (hDU hx))).2 hx]; exact hε0.le⟩,
    ((T.trans (Φ.trans eN)).cast rfl hNU.symm), fun y => ?_⟩
  rw [PLEquiv.cast_apply]
  show (eN.toHomeomorph (Φ.toHomeomorph (T.toHomeomorph y)) : E) ∈ D ↔ _
  rw [heN, he, ← hT y]
  have h1 := hΦ () (T.toHomeomorph y)
  have hmem : ((Φ.toHomeomorph (T.toHomeomorph y)) : Fin q → ℝ) ∈ crossBall q :=
    (Φ.toHomeomorph (T.toHomeomorph y)).2.1
  have hmem' : ((T.toHomeomorph y) : Fin q → ℝ) ∈ crossBall q := (T.toHomeomorph y).2.1
  constructor
  · intro h'; exact (h1.1 ⟨hmem, h'⟩).2
  · intro h'; exact (h1.2 ⟨hmem', h'⟩).2

end TopComb
