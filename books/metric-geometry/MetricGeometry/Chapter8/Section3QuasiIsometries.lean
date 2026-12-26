module

public import TopComb.QuasiIsometries.Overview

/-!
# Chapter 8, Section 3: quasi-isometries

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.3, pp. 277–284.

A map with the inequality (8.1) is a `Metric.IsQuasiIsometricEmbedding`; it is a
`Metric.IsQuasiIsometry` if in addition its image is a net. Quasi-isometric spaces are
`Metric.IsQuasiIsometric X Y`. The Gromov–Hausdorff distance is `Metric.correspondenceEGHDist`, with
values in `[0, ∞]`, as in Section 7.3. A bi-Lipschitz homeomorphism is a bijection `e` with
`BiLipschitzWith K₁ K₂ e`.

The word metric of a set `S` of generators of a group is `Group.wordDist S`, and
`Group.WithWordDist S` is the group as a metric space. An orbit metric is written as
`dist (g • x) (h • x)`. The quotient of `X` by a group `G` is `MulAction.orbitRel.Quotient G X`. An
action is totally discontinuous (Definition 3.4.14) if every point `x` has a neighborhood `U` such
that `g • U` and `U` are disjoint whenever `g • x ≠ x`.
-/

@[expose] public section

open Set Metric Group Module MulAction Topology TauCeti TopComb TopComb.QuasiIsometries
open scoped ENNReal NNReal Pointwise

universe u v

namespace MetricGeometry

/-! ### Definitions and first examples -/

section Definitions

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- **Definition 8.3.1** (p. 277): `X` and `Y` are quasi-isometric if and only if there are metric
spaces `X'` and `Y'` at finite Gromov–Hausdorff distance from `X` and `Y` that are bi-Lipschitz
homeomorphic. -/
theorem definition_8_3_1 : IsQuasiIsometric X Y ↔
    ∃ (X' : Type u) (Y' : Type v) (_ : MetricSpace X') (_ : MetricSpace Y'),
      correspondenceEGHDist X X' ≠ ⊤ ∧ correspondenceEGHDist Y Y' ≠ ⊤ ∧
        ∃ (e : X' ≃ Y') (K₁ K₂ : ℝ≥0), BiLipschitzWith K₁ K₂ e :=
  isQuasiIsometric_iff_exists_biLipschitzWith

/-- **Definition 8.3.2** (p. 278), nets: a set is a net if and only if its Hausdorff distance from
the space is finite. -/
theorem definition_8_3_2 {S : Set X} : IsNet S ↔ hausdorffEDist S univ ≠ ⊤ :=
  isNet_iff_hausdorffEDist_ne_top

/-- **Definition 8.3.2** (p. 278), separated nets: a separated net is a net whose different points
have distance at least `ε`, for some `ε > 0`. -/
theorem definition_8_3_2_separated {S : Set X} :
    IsSeparatedNet S ↔ IsNet S ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y :=
  ⟨fun ⟨h, ε, hε, h'⟩ ↦ ⟨h, ε, hε, fun _ hx _ hy hxy ↦ h' hx hy hxy⟩,
    fun ⟨h, ε, hε, h'⟩ ↦ ⟨h, ε, hε, fun x hx y hy hxy ↦ h' x hx y hy hxy⟩⟩

/-- The remark after **Definition 8.3.2** (p. 278): every metric space contains an `ε`-separated
net, for every `ε > 0`. -/
theorem definition_8_3_2_exists (X : Type u) [MetricSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set X, IsSeparatedNet S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y :=
  let ⟨S, h, h'⟩ := exists_isSeparatedNet X hε
  ⟨S, h, fun _ hx _ hy hxy ↦ h' hx hy hxy⟩

/-- **Definition 8.3.3** (p. 278): a map `f` is a quasi-isometry if there are constants `C ≥ 0` and
`L ≥ 1` with `L⁻¹ * d (x, y) - C ≤ d (f x, f y) ≤ L * d (x, y) + C` for all `x` and `y`. -/
theorem definition_8_3_3 {f : X → Y} : (∃ L C : ℝ, IsQuasiIsometricEmbedding L C f) ↔
    ∃ L C : ℝ, 0 ≤ C ∧ 1 ≤ L ∧ ∀ x y, L⁻¹ * dist x y - C ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ L * dist x y + C :=
  ⟨fun ⟨L, C, h⟩ ↦ ⟨L, C, h.nonneg, h.one_le, fun x y ↦ ⟨h.le_dist x y, h.dist_le x y⟩⟩,
    fun ⟨L, C, hC, hL, h⟩ ↦ ⟨L, C, hL, hC, h⟩⟩

/-- **Proposition 8.3.4** (p. 279): `X` and `Y` are quasi-isometric if and only if there is a
quasi-isometry from `X` to `Y` whose image is a net, and if and only if `X` and `Y` contain
bi-Lipschitz homeomorphic separated nets. -/
theorem proposition_8_3_4 : List.TFAE [IsQuasiIsometric X Y,
    ∃ (L C : ℝ) (f : X → Y), IsQuasiIsometricEmbedding L C f ∧ IsNet (range f),
    ∃ (S : Set X) (T : Set Y), IsSeparatedNet S ∧ IsSeparatedNet T ∧
      ∃ (e : S ≃ T) (K₁ K₂ : ℝ≥0), BiLipschitzWith K₁ K₂ e] := by
  tfae_have 1 → 2 := fun ⟨L, C, f, hf⟩ ↦ ⟨L, C, f, hf.1, isNet_range_iff.2 ⟨C, hf.2⟩⟩
  tfae_have 2 → 1 := fun ⟨_, _, _, hf, hnet⟩ ↦
    let ⟨_, h⟩ := isNet_range_iff.1 hnet
    (hf.isQuasiIsometry h).isQuasiIsometric
  tfae_have 1 ↔ 3 := isQuasiIsometric_iff_exists_isSeparatedNet
  tfae_finish

/-- **Corollary 8.3.5** (p. 279): being quasi-isometric is an equivalence relation. -/
theorem corollary_8_3_5 {Z : Type*} [MetricSpace Z] : IsQuasiIsometric X X ∧
    (IsQuasiIsometric X Y → IsQuasiIsometric Y X) ∧
      (IsQuasiIsometric X Y → IsQuasiIsometric Y Z → IsQuasiIsometric X Z) :=
  ⟨.refl X, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

end Definitions

/-- **Example 8.3.6** (p. 279), the estimates for separated nets: let `S` be a separated net in
`ℝ ^ n`, and let `N(R)` be the number of points of `S` in the ball of radius `R` about the origin.
There are positive constants `c` and `C` with `c * R ^ n ≤ N(R) ≤ C * R ^ n` for all large `R`. -/
theorem example_8_3_6_net {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSeparatedNet S) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ R ≥ R₀, (S ∩ closedBall 0 R).Finite ∧
      c * R ^ n ≤ ((S ∩ closedBall 0 R).ncard : ℝ) ∧
        ((S ∩ closedBall 0 R).ncard : ℝ) ≤ C * R ^ n := by
  simpa using hS.exists_ncard_inter_closedBall_bounds

/-- **Example 8.3.6** (p. 279): the Euclidean spaces `ℝ ^ m` and `ℝ ^ n` are not quasi-isometric for
`m ≠ n`. -/
theorem example_8_3_6 {m n : ℕ} (h : m ≠ n) :
    ¬ IsQuasiIsometric (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) := fun h' ↦
  h (by simpa using finrank_eq_of_isQuasiIsometric_normedSpace h')

/-- **Example 8.3.6** (p. 279), hyperbolic spaces: a Euclidean space is not quasi-isometric to the
hyperbolic space of dimension `n ≥ 2`. -/
theorem example_8_3_6_hyperbolicSpace (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsQuasiIsometric (EuclideanSpace ℝ (Fin m)) (HyperbolicSpace (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦
    let ⟨_, _, f, hf⟩ := h.symm
    not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace_of_two_le (by simpa using hn) f hf.1

/-- **Exercise 8.3.7** (p. 279): the hyperbolic spaces of dimensions `m` and `n` are not
quasi-isometric for `m ≠ n`. -/
theorem exercise_8_3_7 {m n : ℕ} (h : m ≠ n) : ¬ IsQuasiIsometric
    (HyperbolicSpace (EuclideanSpace ℝ (Fin m))) (HyperbolicSpace (EuclideanSpace ℝ (Fin n))) :=
  fun h' ↦ h (by simpa using finrank_eq_of_isQuasiIsometric_hyperbolicSpace h')

/-! ### Groups and orbits -/

section Orbits

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **Exercise 8.3.8** (p. 280): the orbit of a point is a net if and only if the action is
co-bounded. -/
theorem exercise_8_3_8 (x : X) : IsNet (orbit G x) ↔ BoundedSpace (orbitRel.Quotient G X) :=
  isNet_orbit_iff_boundedSpace x

/-- **Exercise 8.3.9** (p. 281): the difference of the orbit metrics of two points is bounded. -/
theorem exercise_8_3_9 (x₁ x₂ : X) :
    ∃ B : ℝ, ∀ g h : G, |dist (g • x₁) (h • x₁) - dist (g • x₂) (h • x₂)| ≤ B :=
  ⟨2 * dist x₁ x₂, abs_dist_smul_sub_dist_smul_le x₁ x₂⟩

omit [IsIsometricSMul G X] in
/-- For a totally discontinuous action, every point has a positive distance from the other points of
its orbit. -/
theorem exists_pos_le_dist_smul_of_totallyDiscontinuous
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U) (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : G, g • x ≠ x → r ≤ dist x (g • x) := by
  obtain ⟨U, hU, h⟩ := hG x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun g hg ↦ le_of_not_gt fun hlt ↦ ?_⟩
  exact disjoint_left.1 (h g hg) (smul_mem_smul_set (mem_of_mem_nhds hU))
    (hrU (mem_ball'.2 hlt))

/-- **Exercise 8.3.10** (p. 281): the orbits of a totally discontinuous co-compact action are
separated nets. -/
theorem exercise_8_3_10 [CompactSpace (orbitRel.Quotient G X)]
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U) (x : X) :
    IsSeparatedNet (orbit G x) :=
  isSeparatedNet_orbit (exists_pos_le_dist_smul_of_totallyDiscontinuous hG x)

end Orbits

/-- **Example 8.3.11** (p. 281): the word metric of a set `S` of generators is the orbit metric of
the identity for the action of the group on its Cayley graph by left multiplication. The Cayley
graph is given by its vertices, with the graph distance. -/
theorem example_8_3_11 {G : Type*} [Group G] {S : Set G} (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordDist S g h = (SimpleGraph.mulCayley S).dist (g • (1 : G)) (h • 1) ∧
      ∀ a : G, (SimpleGraph.mulCayley S).dist (a • g) (a • h) =
        (SimpleGraph.mulCayley S).dist g h :=
  ⟨wordDist_eq_realDist_mulCayley hS g h, fun a ↦ dist_mulCayley_smul hS a g h⟩

section FundamentalGroup

variable {Y : Type*} [MetricSpace Y]

/-- **Definition 8.3.12** (p. 281), the length: the length of an element of the fundamental group is
the infimum of the lengths of the loops that represent it. -/
theorem definition_8_3_12 {y : Y} (g : FundamentalGroup Y y) : loopLength g =
    ⨅ (γ : Path y y) (_ : FundamentalGroup.fromPath (.mk γ) = g), eVariationOn γ univ :=
  rfl

/-- **Definition 8.3.12** (p. 281), the metric: let `Y` be a length space in which every point has a
neighborhood `U` such that paths in `U` with the same endpoints are homotopic in `Y`. Then the
lengths are finite, and the length of `g₁⁻¹ * g₂` defines a left-invariant metric on the fundamental
group. -/
theorem definition_8_3_12_metricSpace [IsLengthSpace Y]
    (hY : ∀ z : Y, ∃ U ∈ 𝓝 z, IsPathHomotopyTrivial U) (y : Y) :
    ∃ m : MetricSpace (FundamentalGroup Y y),
      (∀ g₁ g₂, ENNReal.ofReal (m.dist g₁ g₂) = loopLength (g₁⁻¹ * g₂)) ∧
        ∀ a g₁ g₂, m.dist (a * g₁) (a * g₂) = m.dist g₁ g₂ :=
  ⟨loopMetricSpace hY y, fun _ _ ↦ ENNReal.ofReal_toReal (loopLength_ne_top hY _),
    loopMetricSpace_dist_mul_left hY⟩

end FundamentalGroup

/-! ### Finitely generated groups -/

/-- **Example 8.3.15** (p. 282): the free groups with two and three generators, with word metrics,
are quasi-isometric. -/
theorem example_8_3_15 {S : Set (FreeGroup (Fin 2))} {T : Set (FreeGroup (Fin 3))} (hS : S.Finite)
    (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)] :
    IsQuasiIsometric (WithWordDist S) (WithWordDist T) :=
  isQuasiIsometric_freeGroup le_rfl (by norm_num) hS hT

/-- The remark in **Example 8.3.15** (p. 282): `ℤ ^ m` and `ℤ ^ n` are not quasi-isometric for
`m ≠ n`. -/
theorem example_8_3_15_int {m n : ℕ} (h : m ≠ n) {S : Set (Multiplicative (Fin m → ℤ))}
    {T : Set (Multiplicative (Fin n → ℤ))} (hS : S.Finite) (hT : T.Finite)
    [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)] :
    ¬ IsQuasiIsometric (WithWordDist S) (WithWordDist T) := fun h' ↦
  h ((isQuasiIsometric_int_pi_iff hS hT).1 h')

/-- **Exercise 8.3.16** (p. 282): the map `freeGroupTwoToThree` from the free group with two
generators to the free group with three generators, given by a machine with two states, is a
quasi-isometry and is onto. -/
theorem exercise_8_3_16 {S : Set (FreeGroup (Fin 2))} {T : Set (FreeGroup (Fin 3))} (hS : S.Finite)
    (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)] :
    Function.Surjective freeGroupTwoToThree ∧ ∃ L C : ℝ, IsQuasiIsometricEmbedding L C
      (fun g : WithWordDist S ↦ WithWordDist.ofGroup (A := T) (freeGroupTwoToThree g.toGroup)) :=
  let ⟨L, C, h⟩ := exists_isQuasiIsometry_freeGroupTwoToThree hS hT
  ⟨freeGroupTwoToThree_surjective, L, C, h.1⟩

/-- **Exercise 8.3.17** (p. 282): the free groups with `m` and `n` generators are quasi-isometric
for `m, n ≥ 2`. -/
theorem exercise_8_3_17 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {S : Set (FreeGroup (Fin m))}
    {T : Set (FreeGroup (Fin n))} (hS : S.Finite) (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)]
    [Fact (Subgroup.closure T = ⊤)] : IsQuasiIsometric (WithWordDist S) (WithWordDist T) :=
  isQuasiIsometric_freeGroup hm hn hS hT

/-- The bound in **Exercise 8.3.17** (p. 282) is needed: the free group with one generator is not
quasi-isometric to the free groups with `n ≥ 2` generators. -/
theorem exercise_8_3_17_one {n : ℕ} (hn : 2 ≤ n) {S : Set (FreeGroup (Fin 1))}
    {T : Set (FreeGroup (Fin n))} (hS : S.Finite) (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)]
    [Fact (Subgroup.closure T = ⊤)] : ¬ IsQuasiIsometric (WithWordDist S) (WithWordDist T) := by
  intro h
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  let e : FreeGroup (Fin 1) ≃* Multiplicative (Fin 1 → ℤ) := FreeGroup.mulEquivIntOfUnique.trans
    (AddEquiv.toMultiplicative (AddEquiv.funUnique (Fin 1) ℤ).symm)
  have hR : Subgroup.closure (e '' S) = ⊤ := by
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, (Fact.out : Subgroup.closure S = ⊤),
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 e.surjective]
  have := Fact.mk hR
  exact not_isQuasiIsometric_freeGroup_int_pi hT (hS.image e)
    (h.symm.trans (isQuasiIsometric_mulEquiv e hS (hS.image e)))

/-- **Proposition 8.3.18** (p. 283): the word metrics of a finitely generated group are bi-Lipschitz
equivalent to one another. -/
theorem proposition_8_3_18 {G : Type*} [Group G] {S₁ S₂ : Set G} (hS₁ : S₁.Finite) (hS₂ : S₂.Finite)
    (h₁ : Subgroup.closure S₁ = ⊤) (h₂ : Subgroup.closure S₂ = ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ g h : G, wordDist S₁ g h ≤ K * wordDist S₂ g h ∧
      wordDist S₂ g h ≤ K * wordDist S₁ g h := by
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_wordLength_le_mul_wordLength h₂ hS₂ h₁
  obtain ⟨K₂, -, hK₂'⟩ := exists_wordLength_le_mul_wordLength h₁ hS₁ h₂
  refine ⟨max K₁ K₂, lt_max_of_lt_left (by exact_mod_cast hK₁), fun g h ↦ ?_⟩
  have h3 : (wordLength S₁ (g⁻¹ * h) : ℝ) ≤ K₁ * wordLength S₂ (g⁻¹ * h) := by
    exact_mod_cast hK₁' _
  have h4 : (wordLength S₂ (g⁻¹ * h) : ℝ) ≤ K₂ * wordLength S₁ (g⁻¹ * h) := by
    exact_mod_cast hK₂' _
  simp only [wordDist_def]
  exact ⟨h3.trans (by gcongr; exact le_max_left _ _), h4.trans (by gcongr; exact le_max_right _ _)⟩

section Cocompact

variable {G X Y : Type*} [Group G] [MetricSpace X] [IsLengthSpace X] [MulAction G X]
  [IsIsometricSMul G X] [CompactSpace (orbitRel.Quotient G X)] [MetricSpace Y] [IsLengthSpace Y]
  [MulAction G Y] [IsIsometricSMul G Y] [CompactSpace (orbitRel.Quotient G Y)]

private theorem finite_stabilizer_of_free {G X : Type*} [Group G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (x : X) : (stabilizer G x : Set G).Finite :=
  (finite_singleton 1).subset fun g hg ↦ hfree g x hg

/-- **Theorem 8.3.19** (p. 283): the orbit metric of a free totally discontinuous co-compact action
of `G` by isometries on a length space is bi-Lipschitz equivalent to every word metric. -/
theorem theorem_8_3_19 (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U) (x : X) {S : Set G}
    (hS : S.Finite) (hS' : Subgroup.closure S = ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ g h : G, wordDist S g h ≤ K * dist (g • x) (h • x) ∧
      dist (g • x) (h • x) ≤ K * wordDist S g h :=
  let ⟨K, hK, h⟩ := exists_wordDist_le_and_dist_smul_le_of_compactSpace_quotient
    (exists_pos_le_dist_smul_of_totallyDiscontinuous hG) (finite_stabilizer_of_free hfree) x
    (fun g ↦ hfree g x) hS hS'
  ⟨K, one_pos.trans_le hK, h⟩

/-- **Theorem 8.3.19** (p. 283), the second statement: all these orbit metrics on a finitely
generated group `G` are bi-Lipschitz equivalent to one another. -/
theorem theorem_8_3_19_orbit [hfg : Group.FG G] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U)
    (hfree' : ∀ (g : G) (y : Y), g • y = y → g = 1)
    (hG' : ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ g : G, g • y ≠ y → Disjoint (g • U) U) (x : X) (y : Y) :
    ∃ K : ℝ, 0 < K ∧ ∀ g h : G, dist (g • x) (h • x) ≤ K * dist (g • y) (h • y) ∧
      dist (g • y) (h • y) ≤ K * dist (g • x) (h • x) := by
  obtain ⟨S, hS, hS'⟩ := Group.fg_iff.1 hfg
  obtain ⟨K, hK, h⟩ := theorem_8_3_19 hfree hG x hS' hS
  obtain ⟨M, hM, h'⟩ := theorem_8_3_19 hfree' hG' y hS' hS
  refine ⟨K * M, by positivity, fun a b ↦ ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    exact (h a b).2.trans (mul_le_mul_of_nonneg_left (h' a b).1 hK.le)
  · rw [mul_comm K, mul_assoc]
    exact (h' a b).2.trans (mul_le_mul_of_nonneg_left (h a b).1 hM.le)

/-- **Remark 8.3.21** (p. 284): if the action is not free, but has finite stabilizers, then the
orbit map from the group with a word metric to `X` is still a quasi-isometry, and its image is a
net. -/
theorem remark_8_3_21 (hstab : ∀ x : X, (stabilizer G x : Set G).Finite)
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U) (x : X) {S : Set G}
    (hS : S.Finite) [Fact (Subgroup.closure S = ⊤)] :
    ∃ L C : ℝ, IsQuasiIsometry L C (fun g : WithWordDist S ↦ g.toGroup • x) :=
  exists_isQuasiIsometry_smul_of_compactSpace_quotient
    (exists_pos_le_dist_smul_of_totallyDiscontinuous hG) hstab x hS

/-- **Corollary 8.3.20** (p. 283), word metrics: a length space with a free totally discontinuous
co-compact action of `G` is quasi-isometric to `G` with any word metric. -/
theorem corollary_8_3_20_wordDist [Nonempty X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U) {S : Set G}
    (hS : S.Finite) [Fact (Subgroup.closure S = ⊤)] : IsQuasiIsometric (WithWordDist S) X :=
  let ⟨_, _, h⟩ := remark_8_3_21 (finite_stabilizer_of_free hfree) hG (Classical.arbitrary X) hS
  h.isQuasiIsometric

/-- **Corollary 8.3.20** (p. 283): two length spaces with free totally discontinuous co-compact
actions of the same group are quasi-isometric. -/
theorem corollary_8_3_20 [Nonempty X] [Nonempty Y]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hG : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint (g • U) U)
    (hfree' : ∀ (g : G) (y : Y), g • y = y → g = 1)
    (hG' : ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ g : G, g • y ≠ y → Disjoint (g • U) U) : IsQuasiIsometric X Y := by
  obtain ⟨S, hS, hS'⟩ := Group.fg_iff.1 (group_fg_of_compactSpace_quotient (G := G) (X := X)
    (exists_pos_le_dist_smul_of_totallyDiscontinuous hG) (finite_stabilizer_of_free hfree))
  have := Fact.mk hS
  exact (corollary_8_3_20_wordDist hfree hG hS').symm.trans
    (corollary_8_3_20_wordDist hfree' hG' hS')

end Cocompact

/-- **Exercise 8.3.22** (p. 284): let `d` be a left-invariant metric on a finitely generated group
`G` such that every ball is finite and, for a constant `C`, any two points `x` and `y` have a point
`z` with `d (x, z) < d (x, y) / 2 + C` and `d (y, z) < d (x, y) / 2 + C`. Then `d` is bi-Lipschitz
equivalent to every word metric. -/
theorem exercise_8_3_22 {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    (hball : ∀ (x : G) (r : ℝ), (ball x r).Finite) {C : ℝ}
    (hC : ∀ x y : G, ∃ z, dist x z < dist x y / 2 + C ∧ dist y z < dist x y / 2 + C) {S : Set G}
    (hS : S.Finite) (hS' : Subgroup.closure S = ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ g h : G, wordDist S g h ≤ K * dist g h ∧ dist g h ≤ K * wordDist S g h :=
  let ⟨K, hK, h⟩ := exists_wordDist_le_and_dist_le_of_exists_approx_midpoint (C := C)
    (fun r ↦ (hball 1 (r + 1)).subset (closedBall_subset_ball (by linarith)))
    (fun x y ↦ let ⟨z, h1, h2⟩ := hC x y; ⟨z, h1.le, by rw [dist_comm z]; exact h2.le⟩) hS hS'
  ⟨K, one_pos.trans_le hK, h⟩

end MetricGeometry
