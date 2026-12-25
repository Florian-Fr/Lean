module

public import TopComb.ConfigurationBundle.TowerMap
public import TopComb.StiefelWhitney.SphereBundle

/-!
# Restriction of Stiefel–Whitney classes to unions of two configurations

Let `ξ_{ℝ^d,n}` be the bundle over the space `F(ℝ^d, n)/𝔖_n` of unordered configurations.

* `sw_configurationBundle_top`: `w_n(ξ_{ℝ^d,n}) = 0` for `n ≥ 1`, since the vectors with equal
  coordinates form a trivial line bundle in `ξ_{ℝ^d,n}`;
* `pull_spherePairAt_sw`: for a unit vector `s` let `μ_s` be the map
  `F(ℝ^d, a)/𝔖_a × F(ℝ^d, b)/𝔖_b → F(ℝ^d, a + b)/𝔖_{a+b}` that places the two configurations in
  disjoint balls with centres `s` and `-s`. The pullback of `ξ_{ℝ^d,a+b}` along `μ_s` is the
  external sum `ξ_{ℝ^d,a} ⊞ ξ_{ℝ^d,b}`, so `μ_s^* w_i(ξ_{ℝ^d,a+b}) = 0` for `i ≥ a + b - 1`.

For `a = b = 2^{m-1}` this is a step in the proof of Theorem 4.1 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Examples TopComb.Height TopComb.RegularMaps TopComb.ProjectionBundle
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Configuration

namespace TopComb.ConfigurationRestriction

/-! ### The trivial line bundle -/

section TopClass

variable {d n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {g : Vec d → W} (hg : IsRegular n g)

/-- The vector with all coordinates equal to `1`. -/
def ones (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1

/-- The vector `∑ g(pᵢ)` of an ordered configuration. -/
def orderedSumVector : C(Conf d n, W) :=
  ⟨fun p ↦ regularOp hg p (ones n), (regularOp hg).continuous.clm_apply continuous_const⟩

theorem factorsThrough_sumVector :
    Function.FactorsThrough (orderedSumVector hg) (proj d n) := fun p q h ↦ by
  obtain ⟨σ, hσ⟩ := proj_eq_iff.1 h
  exact regularOp_perm hg hσ (ones n)

/-- The section `{p₁, …, p_n} ↦ ∑ g(pᵢ)` of the bundle with fibres `⟨g(p₁), …, g(p_n)⟩`. -/
def sumVector : C(UnorderedEuclidean d n, W) :=
  (isOpenQuotientMap_proj d n).isQuotientMap.lift (orderedSumVector hg)
    (factorsThrough_sumVector hg)

theorem sumVector_proj (p : Conf d n) : sumVector hg (proj d n p) = regularOp hg p (ones n) :=
  DFunLike.congr_fun ((isOpenQuotientMap_proj d n).isQuotientMap.lift_comp _
    (factorsThrough_sumVector hg)) p

theorem sumVector_ne_zero (hn : 1 ≤ n) (x : UnorderedEuclidean d n) : sumVector hg x ≠ 0 := by
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
  rw [sumVector_proj]
  intro h
  have h1 := (injective_iff_map_eq_zero _).1 (regularOp_injective hg p) _ h
  have h2 : (ones n) ⟨0, hn⟩ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h1
  exact one_ne_zero h2

/-- **The top class vanishes**: `w_n(ξ_{ℝ^d,n}) = 0` for `n ≥ 1`. -/
theorem sw_configurationBundle_top (d : ℕ) (hn : 1 ≤ n) :
    (hasRank_configurationBundle d n).sw n = 0 := by
  let v := sumVector (isRegular_monomialMap d n)
  have hv := sumVector_ne_zero (isRegular_monomialMap d n) hn
  let s : Fin 1 → C(UnorderedEuclidean d n, ConfigurationAmbient d n) := fun _ ↦
    ⟨fun x ↦ ‖v x‖⁻¹ • v x, (v.continuous.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hv x)).smul
      v.continuous⟩
  have hs (x) : Orthonormal ℝ fun i ↦ s i x :=
    ⟨fun _ ↦ norm_smul_inv_norm (hv x), fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hmem (x) (i) : s i x ∈ (configurationBundle d n).fiber x := by
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
    change sumVector _ _ ∈ _
    rw [sumVector_proj]
    exact (fiber_regularBundle (isRegular_monomialMap d n) p).symm ▸ LinearMap.mem_range_self _ _
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [← HasRank.sw_diff_span (hs := hs) hmem (hasRank_configurationBundle d (r + 1))]
  exact HasRank.sw_eq_zero _ (Nat.lt_succ_self r)

theorem sw_configurationBundle_eq_zero (d : ℕ) (hn : 1 ≤ n) {i : ℕ} (hi : n ≤ i) :
    (hasRank_configurationBundle d n).sw i = 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · exact sw_configurationBundle_top d hn
  · exact HasRank.sw_eq_zero _ hi

end TopClass

/-! ### Unions of two configurations -/

variable (k a b : ℕ) (s : Sphere k)

/-- The map `μ_s : ({pᵢ}, {qⱼ}) ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`. -/
def spherePairAt : C(UnorderedEuclidean (k + 1) a × UnorderedEuclidean (k + 1) b,
    UnorderedEuclidean (k + 1) (a + b)) :=
  (spherePairMap k a b).comp ⟨fun z ↦ (s, z), by fun_prop⟩

theorem spherePairAt_proj (p : Conf (k + 1) a) (q : Conf (k + 1) b) :
    spherePairAt k a b s (proj _ a p, proj _ b q) = proj _ (a + b) (appendConf (plusMap k)
      (minusMap k) plusMap_injective minusMap_injective plusMap_ne_minusMap (s, p, q)) :=
  pairMap_proj _ _ _ _ _ s p q

/-- The pullback of `ξ_{ℝ^d,a+b}` along `μ_s` is `ξ_{ℝ^d,a} ⊞ ξ_{ℝ^d,b}`. -/
def spherePairAtFiberMap : FiberMap (spherePairAt k a b s)
    ((configurationBundle (k + 1) a).prodSum (configurationBundle (k + 1) b))
    (configurationBundle (k + 1) (a + b)) :=
  let E := (configurationBundle (k + 1) a).prodSum (configurationBundle (k + 1) b)
  let i : C(UnorderedEuclidean (k + 1) a × UnorderedEuclidean (k + 1) b, Sphere k × _) :=
    ⟨fun z ↦ (s, z), by fun_prop⟩
  let φ : FiberMap i E (E.pullback .snd) := .ofPullback (E.pullback .snd) i
  (spherePairFiberMap k a b).comp φ

variable {a b}

/-- **Restriction of the classes of large degree**: `μ_s^* w_i(ξ_{ℝ^d,a+b}) = 0` for
`i ≥ a + b - 1` and `a, b ≥ 1`. -/
theorem pull_spherePairAt_sw (ha : 1 ≤ a) (hb : 1 ≤ b) {i : ℕ} (hi : a + b ≤ i + 1) :
    pull (spherePairAt k a b s) R i ((hasRank_configurationBundle (k + 1) (a + b)).sw i) = 0 := by
  have h1 := (hasRank_configurationBundle (k + 1) a).pullback
    (.fst : C(UnorderedEuclidean (k + 1) a × UnorderedEuclidean (k + 1) b, _))
  have h2 := (hasRank_configurationBundle (k + 1) b).pullback
    (.snd : C(UnorderedEuclidean (k + 1) a × UnorderedEuclidean (k + 1) b, _))
  rw [HasRank.pull_sw (h1.sum h2) _ (spherePairAtFiberMap k a b s), HasRank.sw_sum h1 h2]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h3 := Finset.mem_antidiagonal.1 p.2
  rcases le_or_gt a p.1.1 with h | h
  · have h4 : h1.sw p.1.1 = 0 := by
      rw [HasRank.sw_pullback (hasRank_configurationBundle (k + 1) a),
        sw_configurationBundle_eq_zero _ ha h, map_zero]
    rw [h4, map_zero, LinearMap.zero_apply]
  · have h4 : h2.sw p.1.2 = 0 := by
      rw [HasRank.sw_pullback (hasRank_configurationBundle (k + 1) b),
        sw_configurationBundle_eq_zero _ hb (by omega), map_zero]
    rw [h4, map_zero]

end TopComb.ConfigurationRestriction
