module

public import TauCeti.Geometry.Lie.Subgroup.Torus
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Exponential.Derivative.Log
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TopComb.CompactLie.LieBridge
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.MaximalTori
import TopComb.TransformationGroups.PrincipalOrbit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# A bound for the order of the Weyl group

Let `T` be a maximal torus of a compact Lie group `G` of dimension at most `d` with `c` components.
Then `|N(T)/T| ≤ c (3ᵈ)!` (`relIndex_normalizer_le`).

* `|Z(T)/T| ≤ c`, because `T` is its own centralizer in the identity component of `G`
  (`relIndex_centralizer_dvd`).
* An element `n` of `N(T)` that commutes with all `t ∈ T` with `t³ = 1` commutes with `T`
  (`mem_centralizer_of_forall_pow_three`). So `N(T)/Z(T)` acts faithfully on a set with at most `3ᵈ`
  elements (`card_torsion_le`).

The second fact is Minkowski's theorem that a finite group of integral matrices is mapped
injectively to the matrices modulo `3`. The proof here uses the lattice `Λ = ker (exp : 𝔱 → T)` and
an inner product on `𝔱` that is preserved by `A = Ad n` (`eq_self_of_third_mem`): the map
`D = (A - 1)/3` sends `Λ` to itself, and `|D x| ≤ (2/3) |x|`. Since `Λ` is discrete, the vectors
`Dᵏ x` are eventually `0`. For an isometry `A`, `(A - 1)² x = 0` implies `(A - 1) x = 0`. So
`A x = x` for `x ∈ Λ`, and `Λ` spans `𝔱`.
-/

@[expose] public section

open Filter Module Set TauCeti TauCeti.Lie Topology
open scoped ContDiff Manifold

namespace TopComb

/-! ### Isometries that are the identity modulo three -/

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

/-- A positive definite bilinear form on a finite-dimensional real vector space is bounded below by
a multiple of the square of the norm. -/
theorem exists_pos_forall_mul_norm_sq_le (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ B x x := by
  have hcont : Continuous fun x : V => B x x := by
    have h1 : Continuous fun p : V × V => B p.1 p.2 :=
      B.toContinuousBilinearMap.continuous₂
    exact h1.comp (continuous_id.prodMk continuous_id)
  have hS : IsCompact (Metric.sphere (0 : V) 1) :=
    have := FiniteDimensional.proper ℝ V
    isCompact_sphere 0 1
  rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      rw [he] at this
      exact this
    simp [hx]
  · obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    refine ⟨B y y, hpos y hy0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hn := norm_ne_zero_iff.2 hx
      have hm : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have h1 : B y y ≤ B (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := hmin hm
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      calc B y y * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * B x x) * ‖x‖ ^ 2 := by gcongr
        _ = B x x := by field_simp

/-- **Isometries that are the identity modulo three.** Let `A` be an isometry of an inner product
`B` on a finite-dimensional real vector space, and let `Λ` be a set in which `0` is isolated and
which contains `(A x - x)/3` for every `x ∈ Λ`. Then `A x = x` for all `x ∈ Λ`. -/
theorem eq_self_of_third_mem (hsymm : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    {A : V →ₗ[ℝ] V} (hA : ∀ x y, B (A x) (A y) = B x y) {L : Set V}
    (hdisc : ∀ᶠ x in 𝓝 (0 : V), x ∈ L → x = 0)
    (hL : ∀ x ∈ L, (1 / 3 : ℝ) • (A x - x) ∈ L) {x : V} (hx : x ∈ L) : A x = x := by
  let D : V → V := fun x => (1 / 3 : ℝ) • (A x - x)
  have hD : ∀ x, B (D x) (D x) ≤ 4 / 9 * B x x := fun x => by
    have h0 : 0 ≤ B (A x + x) (A x + x) := by
      rcases eq_or_ne (A x + x) 0 with h | h
      · simp [h]
      · exact (hpos _ h).le
    have hs : B x (A x) = B (A x) x := hsymm.eq _ _
    simp only [D, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hA, hs] at h0 ⊢
    linarith
  -- The iterates of `D` stay in `L` and tend to `0`.
  have hmem : ∀ k, D^[k] x ∈ L := fun k => by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hL _ ih
  have hle : ∀ k, B (D^[k] x) (D^[k] x) ≤ (4 / 9) ^ k * B x x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hD _).trans (by linarith)
  obtain ⟨c, hc, hcB⟩ := exists_pos_forall_mul_norm_sq_le hpos
  have hlim : Tendsto (fun k => D^[k] x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((4 / 9 : ℝ) ^ k * B x x) / c) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 9 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (B x x)).div_const c
      simpa using this
    have h2 : Tendsto (fun k => ‖D^[k] x‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k => by positivity) (fun k => by
        rw [le_div_iff₀ hc, mul_comm]
        exact (hcB _).trans (hle k)) h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := h2.sqrt
    simpa using h3
  obtain ⟨k, hk⟩ := (hlim.eventually hdisc).exists
  have hk0 := hk (hmem k)
  -- An isometry with `(A - 1)² y = 0` fixes `y`.
  have hdown : ∀ y, D (D y) = 0 → D y = 0 := fun y h => by
    have h1 : A (D y) = D y := by
      have := (smul_eq_zero.1 h).resolve_left (by norm_num)
      exact sub_eq_zero.1 this
    by_contra hne
    have h2 : B (D y) (D y) = 0 := by
      have h3 : B (A y) (D y) = B y (D y) := by
        conv_lhs => rw [← h1]
        exact hA _ _
      have h4 : B (D y) (D y) = 1 / 3 * (B (A y) (D y) - B y (D y)) := by
        conv_lhs => enter [1, 2]; change (1 / 3 : ℝ) • (A y - y)
        simp
      rw [h4, h3, sub_self, mul_zero]
    exact (hpos _ hne).ne' h2
  have hall : ∀ k, D^[k + 1] x = 0 → D x = 0 := fun k => by
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro h
      refine ih ?_
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      rw [Function.iterate_succ_apply']
      exact hdown _ h
  have h0 : D x = 0 := hall k (by
    rw [Function.iterate_succ_apply', hk0]
    simp [D])
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (by norm_num))

end Linear

/-! ### Torsion elements of a torus -/

/-- The circle has at most `e` elements `z` with `zᵉ = 1`. -/
theorem card_circle_torsion_le (e : ℕ) [NeZero e] :
    Finite {z : Circle // z ^ e = 1} ∧ Nat.card {z : Circle // z ^ e = 1} ≤ e := by
  let f : {z : Circle // z ^ e = 1} → rootsOfUnity e ℂ := fun z => ⟨Circle.toUnits z.1, by
    rw [mem_rootsOfUnity, ← map_pow, z.2, map_one]⟩
  have hf : Function.Injective f := fun z w h => by
    have h1 := congrArg (fun u : rootsOfUnity e ℂ => ((u : ℂˣ) : ℂ)) h
    exact Subtype.ext (Circle.ext (by simpa [f] using h1))
  exact ⟨Finite.of_injective f hf,
    (Nat.card_le_card_of_injective f hf).trans (card_rootsOfUnity (R := ℂ) (k := e))⟩

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

include I

/-- **Torsion elements of a torus.** A torus in a Lie group of dimension at most `d` has at most
`eᵈ` elements `t` with `tᵉ = 1`. -/
theorem card_torsion_le {T : Subgroup G} (hT : IsTorus T) (e : ℕ) [NeZero e] {d : ℕ}
    (hd : finrank ℝ E ≤ d) :
    Finite {t : G // t ∈ T ∧ t ^ e = 1} ∧ Nat.card {t : G // t ∈ T ∧ t ^ e = 1} ≤ e ^ d := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨φ⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := I)
  set r := finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)
  have hr : r ≤ d := by
    refine le_trans ?_ hd
    rw [← finrank_leftInvariantDerivation_eq_modelVectorSpace (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint]
    exact Submodule.finrank_le (lieSubalgebraOfSubgroup (I := I) T).toSubmodule
  obtain ⟨hfin, hcard⟩ := card_circle_torsion_le e
  let f : {t : G // t ∈ T ∧ t ^ e = 1} → (Fin r → {z : Circle // z ^ e = 1}) := fun t i =>
    ⟨φ ⟨t, t.2.1⟩ i, by
      have h : φ ⟨t, t.2.1⟩ ^ e = 1 := by
        rw [← map_pow, show (⟨t, t.2.1⟩ : T) ^ e = 1 from Subtype.ext t.2.2, map_one]
      exact congrFun h i⟩
  have hf : Function.Injective f := fun t s h => by
    have h1 : φ ⟨t, t.2.1⟩ = φ ⟨s, s.2.1⟩ := funext fun i => congrArg Subtype.val (congrFun h i)
    exact Subtype.ext (congrArg (fun x : T => (x : G)) (φ.injective h1))
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
  exact (Nat.pow_le_pow_left hcard r).trans (Nat.pow_le_pow_right (NeZero.pos e) hr)

/-! ### The Weyl group -/

/-- **Minkowski's argument.** Let `T` be a torus in a compact Lie group. An element of the
normalizer of `T` that commutes with all elements `t ∈ T` with `t³ = 1` commutes with `T`. -/
theorem mem_centralizer_of_forall_pow_three [CompactSpace G] {T : Subgroup G} (hT : IsTorus T)
    {n : G} (hn : n ∈ Subgroup.normalizer (T : Set G))
    (h : ∀ t ∈ T, t ^ 3 = 1 → n * t * n⁻¹ = t) : n ∈ Subgroup.centralizer (T : Set G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hcT := hT.isMulCommutative
  obtain ⟨B, hsymm, hpos, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hBAd : ∀ Y Z : LeftInvariantDerivation I G,
      B (Ad (I := I) n Y) (Ad (I := I) n Z) = B Y Z := fun Y Z => by
    rw [← continuousAdjointRepresentation_apply, ← continuousAdjointRepresentation_apply]
    exact hAd.apply n Y Z
  let L : Set (LeftInvariantDerivation I G) :=
    {X | X ∈ lieSubalgebraOfSubgroup (I := I) T ∧ lieExp (I := I) X = 1}
  have hdisc : ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G), X ∈ L → X = 0 := by
    filter_upwards [eventually_lieLog_lieExp (I := I) (G := G)] with X hX hXL
    rw [← hX, hXL.2, lieLog_one]
  have hthird : ∀ X ∈ L, (1 / 3 : ℝ) • (Ad (I := I) n X - X) ∈ L := fun X ⟨hX, hX1⟩ => by
    have hY : (1 / 3 : ℝ) • X ∈ lieSubalgebraOfSubgroup (I := I) T := Submodule.smul_mem _ _ hX
    have hnY := Ad_mem_lieSubalgebraOfSubgroup (I := I) hn hY
    have hexp : lieExp (I := I) ((1 / 3 : ℝ) • X) ^ 3 = 1 := by
      rw [← hX1]
      have h2 : ∀ Y ∈ lieSubalgebraOfSubgroup (I := I) T,
          lieExp (I := I) (Y + Y + Y) = lieExp (I := I) Y ^ 3 := fun Y hY => by
        rw [lieExp_add_of_lie_eq_zero (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup
          (add_mem hY hY) hY), lieExp_add_of_lie_eq_zero
          (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hY hY), pow_succ, pow_two]
      rw [← h2 _ hY]
      congr 1
      rw [← add_smul, ← add_smul]
      norm_num
    have hfix := h _ (lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isClosed hY) hexp
    refine ⟨Submodule.smul_mem _ _
      (sub_mem (Ad_mem_lieSubalgebraOfSubgroup (I := I) hn hX) hX), ?_⟩
    have h3 : (1 / 3 : ℝ) • (Ad (I := I) n X - X) =
        Ad (I := I) n ((1 / 3 : ℝ) • X) + -((1 / 3 : ℝ) • X) := by
      rw [map_smul, smul_sub, sub_eq_add_neg]
    rw [h3, lieExp_add_of_lie_eq_zero
      (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hnY (neg_mem hY)), lieExp_neg,
      ← conj_lieExp (I := I) n, hfix, mul_inv_cancel]
  have hLfix : ∀ X ∈ L, Ad (I := I) n X = X := fun X hX =>
    eq_self_of_third_mem hsymm hpos
      (A := (Ad (I := I) n).toLinearEquiv.toLinearMap) hBAd hdisc hthird hX
  refine (mem_centralizer_iff_forall_Ad_apply_eq_self (I := I) hT.isClosed
    hT.isConnected.isPreconnected n).2 fun X hX => ?_
  rw [← SetLike.mem_coe, ← LieSubalgebra.coe_toSubmodule, ← hT.span_setOf_lieExp_eq_one,
    SetLike.mem_coe] at hX
  induction hX using Submodule.span_induction with
  | mem Z hZ => exact hLfix Z hZ
  | zero => exact map_zero _
  | add Z W _ _ hZ hW => rw [map_add, hZ, hW]
  | smul c Z _ hZ => rw [map_smul, hZ]

/-- The centralizer of a torus `T` in a compact Lie group of dimension at most `d` has index at
most `(3ᵈ)!` in the normalizer. -/
theorem relIndex_centralizer_normalizer_le [CompactSpace G] {T : Subgroup G} (hT : IsTorus T)
    {d : ℕ} (hd : finrank ℝ E ≤ d) :
    (Subgroup.centralizer (T : Set G)).relIndex (Subgroup.normalizer (T : Set G)) ≤
      (3 ^ d).factorial := by
  classical
  obtain ⟨hfin, hcard⟩ := card_torsion_le I hT 3 hd
  let N := Subgroup.normalizer (T : Set G)
  let S := {t : G // t ∈ T ∧ t ^ 3 = 1}
  let _ : MulAction N S :=
    { smul := fun n t => ⟨n * t * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.1 n.2 t).1 t.2.1, by
        rw [conj_pow, t.2.2, mul_one, mul_inv_cancel]⟩
      one_smul := fun t => Subtype.ext (by change 1 * (t : G) * 1⁻¹ = t; simp)
      mul_smul := fun n m t => Subtype.ext (by
        change (n * m : G) * t * (n * m : G)⁻¹ = n * (m * t * (m : G)⁻¹) * (n : G)⁻¹
        group) }
  let φ : N →* Equiv.Perm S := MulAction.toPermHom N S
  have hker : φ.ker ≤ (Subgroup.centralizer (T : Set G)).subgroupOf N := fun n hn => by
    refine mem_centralizer_of_forall_pow_three I hT n.2 fun t ht ht3 => ?_
    have h1 : φ n ⟨t, ht, ht3⟩ = ⟨t, ht, ht3⟩ := by
      rw [MonoidHom.mem_ker.1 hn]
      rfl
    exact congrArg Subtype.val h1
  have hk : φ.ker.index ≤ (3 ^ d).factorial := by
    rw [Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ φ.range)))).trans ?_
    rw [Nat.card_perm]
    exact Nat.factorial_le hcard
  have hk0 : φ.ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Subgroup.index_dvd_of_le hker)).trans hk

omit [FiniteDimensional ℝ E] in
/-- An element of the identity component that commutes with a maximal torus `T` lies in `T`. -/
theorem mem_of_mem_centralizer_of_mem_connectedComponentOfOne [FiniteDimensional ℝ E]
    [CompactSpace G] [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsMaximalTorus T) {g : G} (hg : g ∈ Subgroup.centralizer (T : Set G))
    (hg₀ : g ∈ Subgroup.connectedComponentOfOne G) : g ∈ T := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let G₀ := Subgroup.connectedComponentOfOne G
  have hcl : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have hle : T ≤ G₀ := hT.isTorus.isConnected.isPreconnected.subset_connectedComponent T.one_mem
  obtain ⟨-, d, cs, hd⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed
    (isFiniteDimRealLieGroup_of_lieGroup I G) G₀ hcl
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G₀ := hd
  have : CompactSpace G₀ := isCompact_iff_compactSpace.mp hcl.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hT₀ := hT.subgroupOf hle
  obtain ⟨T', hT', hTT', hgT'⟩ := Lie.IsTorus.exists_isMaximalTorus_le_mem_of_commute (𝓡 d)
    hT₀.isTorus (g := (⟨g, hg₀⟩ : G₀)) fun t ht =>
      Subtype.ext (Subgroup.mem_centralizer_iff.1 hg t ht).symm
  rw [← hT₀.eq_of_le hT'.isTorus hTT'] at hgT'
  exact hgT'

/-- For a maximal torus `T` of a compact Lie group `G`, the index of `T` in its centralizer divides
the number of components of `G`. -/
theorem relIndex_centralizer_dvd [CompactSpace G] [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsMaximalTorus T) :
    T.relIndex (Subgroup.centralizer (T : Set G)) ∣ (Subgroup.connectedComponentOfOne G).index := by
  have := hT.isTorus.isMulCommutative
  have hTZ : T ≤ Subgroup.centralizer (T : Set G) := Subgroup.le_centralizer T
  have hle : T ≤ Subgroup.connectedComponentOfOne G :=
    hT.isTorus.isConnected.isPreconnected.subset_connectedComponent T.one_mem
  have h1 : (Subgroup.connectedComponentOfOne G).relIndex (Subgroup.centralizer (T : Set G)) =
      T.relIndex (Subgroup.centralizer (T : Set G)) := by
    rw [← Subgroup.inf_relIndex_right]
    congr 1
    exact le_antisymm (fun g hg =>
      mem_of_mem_centralizer_of_mem_connectedComponentOfOne I hT hg.2 hg.1) (le_inf hle hTZ)
  have : (Subgroup.connectedComponentOfOne G).Normal := inferInstance
  rw [← h1]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

/-- **The order of the Weyl group.** Let `T` be a maximal torus of a compact Lie group `G` of
dimension at most `d`. Then `|N(T)/T| ≤ c (3ᵈ)!`, where `c` is the number of components of `G`. -/
theorem relIndex_normalizer_le [CompactSpace G] [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsMaximalTorus T) (hc : (Subgroup.connectedComponentOfOne G).index ≠ 0) {d : ℕ}
    (hd : finrank ℝ E ≤ d) :
    T.relIndex (Subgroup.normalizer (T : Set G)) ≤
      (Subgroup.connectedComponentOfOne G).index * (3 ^ d).factorial := by
  have := hT.isTorus.isMulCommutative
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.le_centralizer T)
    (Subgroup.centralizer_le_normalizer (T : Set G))]
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) (relIndex_centralizer_dvd I hT))
    (relIndex_centralizer_normalizer_le I hT.isTorus hd)

end Lie

end TopComb
