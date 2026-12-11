module

public import TopComb.Unknot.Base
public import TopComb.Unknot.Standard
public import TopComb.PLMfd.LinkInvariance

@[expose] public section

/-!
# Local flatness from the induction hypothesis (B3)

Every proper `(q, n)` ball pair and every `(q, n)` sphere pair of codimension `≥ 3` is locally flat,
given `P_{n−1}` and `S_{n−1}` (`TopComb.isLocallyFlatPair_of_isProperBallPair`,
`TopComb.locallyFlatSphereStmt_of`).

## Proof

At a point `x` of the sub-ball, take a cone neighbourhood `x * L` of `x` in the ambient ball which
is also a cone neighbourhood of `x` in the sub-ball, `x * (L ∩ D)`. The link pair `(L, L ∩ D)` is
a `(q−1, n−1)` sphere pair at an interior point and a proper `(q−1, n−1)` ball pair at a boundary
point (B2). By `S_{n−1}`, resp. `P_{n−1}`, it is standard; its cone is a standard `(q, n)` ball
pair (A4), and it is a neighbourhood of `x`. For `n = 0` the pair itself is standard (`P₀`) for
ball pairs, and a small cone neighbourhood of `x` (A4 with sub-dimension `0`) for sphere pairs.

## Inputs (interface-first)

* `TopComb.LinkPairBallStmt`, `TopComb.LinkPairSphereStmt` (B2, use form): the cone neighbourhoods
  with their link pairs;
* `TopComb.SmallConeNbhdSphereStmt` (B2 at sub-dimension `0`): arbitrarily small cone
  neighbourhoods with sphere bases in a PL sphere;
* `TopComb.ConeStdBallPairStmt` (A4 for ball pairs): the cone on a standard ball pair.
-/

noncomputable section

open Set Metric Topology

namespace TopComb

/-! ### The inputs -/

/-- **B2 for proper ball pairs, use form.** At a point `x ∈ D` of a proper `(q+1, n+1)` ball pair
`(B, D)`, there is a cone neighbourhood `x * L` of `x` in `B` whose trace on `D` is the cone
`x * (L ∩ D)`, such that `(L, L ∩ D)` is a `(q, n)` sphere pair if `x ∉ ∂D` and a proper `(q, n)`
ball pair if `x ∈ ∂D`. -/
def LinkPairBallStmt : Prop :=
  ∀ (q n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B D : Set E), IsProperBallPair (q + 1) (n + 1) B D → ∀ x ∈ D,
    ∃ L : Set E, IsConeNbhd B x L ∧ coneSet x L ∩ D = coneSet x (L ∩ D) ∧
      (x ∉ plBoundary (n + 1) D → IsSpherePair q n L (L ∩ D)) ∧
      (x ∈ plBoundary (n + 1) D → IsProperBallPair q n L (L ∩ D))

/-- **B2 for sphere pairs, use form.** At a point `x ∈ T` of a `(q+1, n+1)` sphere pair `(S, T)`,
there is a cone neighbourhood `x * L` of `x` in `S` whose trace on `T` is `x * (L ∩ T)`, such
that `(L, L ∩ T)` is a `(q, n)` sphere pair. -/
def LinkPairSphereStmt : Prop :=
  ∀ (q n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S T : Set E), IsSpherePair (q + 1) (n + 1) S T → ∀ x ∈ T,
    ∃ L : Set E, IsConeNbhd S x L ∧ coneSet x L ∩ T = coneSet x (L ∩ T) ∧
      IsSpherePair q n L (L ∩ T)

/-- **Small cone neighbourhoods in a sphere.** Every point `x` of a PL `(q+1)`-sphere has
arbitrarily small cone neighbourhoods whose bases are PL `q`-spheres. -/
def SmallConeNbhdSphereStmt : Prop :=
  ∀ (q : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E), IsPLSphere (q + 1) S → ∀ x ∈ S, ∀ ε > (0 : ℝ),
    ∃ L : Set E, IsConeNbhd S x L ∧ IsPLSphere q L ∧ coneSet x L ⊆ ball x ε

/-- **A4 for ball pairs.** The cone on a standard `(q, n)` ball pair from a cone-injective apex is
a standard `(q+1, n+1)` ball pair. -/
def ConeStdBallPairStmt : Prop :=
  ∀ (q n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B D : Set E), IsStdBallPair q n B D → ∀ a : E, IsConeInjective a B →
      IsStdBallPair (q + 1) (n + 1) (coneSet a B) (coneSet a D)

/-! ### B3 -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The cone neighbourhood of a link pair is a local-flatness chart. -/
theorem exists_flatChart_of_link {q n : ℕ} {M L₀ : Set E} {x : E} {L : Set E}
    (hN : IsConeNbhd M x L) (hcone : coneSet x L ∩ L₀ = coneSet x (L ∩ L₀))
    (hstd : IsStdBallPair (q + 1) (n + 1) (coneSet x L) (coneSet x (L ∩ L₀))) :
    ∃ U ⊆ M, U ∈ 𝓝[M] x ∧ IsStdBallPair (q + 1) (n + 1) U (U ∩ L₀) :=
  ⟨coneSet x L, hN.2.2.2.1, hN.2.2.2.2, by rwa [hcone]⟩

/-- **B3 for proper ball pairs, `n ≥ 1`.** -/
theorem isLocallyFlatPair_succ (hLP : LinkPairBallStmt) (hCB : ConeStdBallPairStmt) {n : ℕ}
    (hP : UnknotBallStmt n) (hS : UnknotSphereStmt n) {q : ℕ} (hq : n + 3 ≤ q) {B D : Set E}
    (h : IsProperBallPair (q + 1) (n + 1) B D) : IsLocallyFlatPair (q + 1) (n + 1) B D := by
  intro x hx
  obtain ⟨L, hN, hcone, hint, hbd⟩ := hLP q n E B D h x hx
  refine exists_flatChart_of_link hN hcone ?_
  by_cases hxb : x ∈ plBoundary (n + 1) D
  · have hstd := hP q hq E L (L ∩ D) (hbd hxb)
    exact hCB q n E L (L ∩ D) hstd x hN.2.2.1
  · have hstd := hS q hq E L (L ∩ D) (hint hxb)
    exact hstd.isStdBallPair_coneSet hN.2.2.1

/-- **B3 for proper ball pairs** in the form of the induction: from `P_{n−1}` and `S_{n−1}`. -/
theorem isLocallyFlatPair_of_isProperBallPair (hLP : LinkPairBallStmt)
    (hCB : ConeStdBallPairStmt) {n : ℕ} (hP : UnknotBallStmt (n - 1))
    (hS : UnknotSphereStmt (n - 1)) {q : ℕ} (hq : n + 3 ≤ q) {B D : Set E}
    (h : IsProperBallPair q n B D) : IsLocallyFlatPair q n B D := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rcases n with _ | n
  · -- `n = 0`: the pair itself is standard
    intro x hx
    refine ⟨B, subset_rfl, self_mem_nhdsWithin, ?_⟩
    rw [inter_eq_right.2 h.1.2.2]
    exact unknotBallStmt_zero (q' + 1) (by omega) E B D h
  · exact isLocallyFlatPair_succ hLP hCB hP hS (by omega) h

/-- **B3 for sphere pairs, `n ≥ 1`.** -/
theorem isLocallyFlatPair_sphere_succ (hLP : LinkPairSphereStmt) {n : ℕ}
    (hS : UnknotSphereStmt n) {q : ℕ} (hq : n + 3 ≤ q) {S T : Set E}
    (h : IsSpherePair (q + 1) (n + 1) S T) : IsLocallyFlatPair (q + 1) (n + 1) S T := by
  intro x hx
  obtain ⟨L, hN, hcone, hpair⟩ := hLP q n E S T h x hx
  exact exists_flatChart_of_link hN hcone
    ((hS q hq E L (L ∩ T) hpair).isStdBallPair_coneSet hN.2.2.1)

/-- The frontier of `[0,1]^1` is finite (two points). -/
theorem finite_frontier_unitCube_one : (frontier (TopComb.unitCube 1)).Finite := by
  have hsub : frontier (TopComb.unitCube 1) ⊆
      {x : Fin 1 → ℝ | x 0 = 0} ∪ {x | x 0 = 1} := by
    intro x hx
    have hcl : IsClosed (TopComb.unitCube 1) := by
      rw [TopComb.unitCube]; exact isClosed_Icc
    have hxc : x ∈ TopComb.unitCube 1 := hcl.frontier_subset hx
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or] at hne
    have h0 : 0 < x 0 := lt_of_le_of_ne (hxc.1 0) (Ne.symm hne.1)
    have h1 : x 0 < 1 := lt_of_le_of_ne (hxc.2 0) hne.2
    have hopen : IsOpen {y : Fin 1 → ℝ | 0 < y 0 ∧ y 0 < 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    have hsubc : {y : Fin 1 → ℝ | 0 < y 0 ∧ y 0 < 1} ⊆ TopComb.unitCube 1 :=
      fun y hy => ⟨fun i => by fin_cases i; exact hy.1.le, fun i => by fin_cases i; exact hy.2.le⟩
    exact hx.2 (interior_maximal hsubc hopen ⟨h0, h1⟩)
  refine (Finite.union ?_ ?_).subset hsub
  · refine (finite_singleton (fun _ : Fin 1 => (0 : ℝ))).subset fun x hx => ?_
    funext i; fin_cases i; exact hx
  · refine (finite_singleton (fun _ : Fin 1 => (1 : ℝ))).subset fun x hx => ?_
    funext i; fin_cases i; exact hx

omit [FiniteDimensional ℝ E] in
/-- A PL `0`-sphere is finite. -/
theorem IsPLSphere.finite_zero {T : Set E} (hT : IsPLSphere 0 T) : T.Finite := by
  obtain ⟨e⟩ := hT
  have hfin : (univ : Set (frontier (TopComb.unitCube (0 + 1)))).Finite :=
    finite_univ_iff.2 finite_frontier_unitCube_one.to_subtype
  refine (hfin.image fun z => (e.toHomeomorph z : E)).subset fun y hy => ?_
  exact ⟨e.toHomeomorph.symm ⟨y, hy⟩, mem_univ _, by simp⟩

/-- **B3 for sphere pairs, `n = 0`.** -/
theorem isLocallyFlatPair_sphere_zero (hSC : SmallConeNbhdSphereStmt) {q : ℕ} {S T : Set E}
    (h : IsSpherePair (q + 1) 0 S T) : IsLocallyFlatPair (q + 1) 0 S T := by
  intro x hx
  -- `x` is isolated in the finite set `T`
  have hfin : (T \ {x}).Finite := (h.2.1.finite_zero).sdiff
  obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, ∀ y ∈ T, y ∈ ball x ε → y = x := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl x (by simp)
    refine ⟨ε, hε, fun y hy hyb => ?_⟩
    by_contra hne
    exact hb hyb ⟨hy, hne⟩
  obtain ⟨L, hN, hL, hLε⟩ := hSC q E S h.1 x (h.2.2 hx) ε hε
  obtain ⟨φ⟩ := hL
  obtain ⟨c⟩ := isPLSphere_crossSphere q
  obtain ⟨Φ, hΦ, -, -⟩ := exists_coneExtension_model_zero (c.symm.trans φ) hN.2.2.1
  have hxU : x ∈ coneSet x L := mem_of_mem_nhdsWithin (h.2.2 hx) hN.2.2.2.2
  have hUT : coneSet x L ∩ T = {x} := by
    ext y
    constructor
    · rintro ⟨hyU, hyT⟩
      exact hεT y hyT (hLε hyU)
    · rintro rfl
      exact ⟨hxU, hx⟩
  refine ⟨coneSet x L, hN.2.2.2.1, hN.2.2.2.2, Nat.zero_le _, inter_subset_left, Φ, fun z => ?_⟩
  rw [hUT]
  exact hΦ z

end

/-- **B3 for sphere pairs** (`LocallyFlatSphereStmt`) in the form of the induction: from
`S_{n−1}`. -/
theorem locallyFlatSphereStmt_of (hLP : LinkPairSphereStmt) (hSC : SmallConeNbhdSphereStmt)
    {n : ℕ} (hS : UnknotSphereStmt (n - 1)) : LocallyFlatSphereStmt n := by
  intro q hq E _ _ _ S T h
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rcases n with _ | n
  · exact isLocallyFlatPair_sphere_zero hSC h
  · exact isLocallyFlatPair_sphere_succ hLP hS (by omega) h

end TopComb
