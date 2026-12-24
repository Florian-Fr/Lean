module

public import TopComb.KTheory.UnitaryHomotopySuspension
public import TopComb.TransformationGroups.FixedPointRepresentationsDivisibility
public import TopComb.TransformationGroups.EquivariantJoinMapsCohomology
public import TopComb.Homotopy.Backport.SphereUnreducedSuspension
public import TauCeti.Topology.CWComplex.Classical.Sphere.CellularApproximation

@[expose] public section

/-!
# The tangent bundle over a skeleton and representations at two fixed points

Let `M` be a manifold with a CW-structure and with a smooth action of the cyclic group `G` of odd
order `p`, let `x` and `y` be fixed points and let `H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ k - 1`. If the
tangent bundle of `M` is stably divisible by `p` over the `k`-skeleton of `M`, then `Θ_x - Θ_y` is
divisible by `(1 - t)^{μ(k)}`, where `μ(k) = 2[k/4] + 2`.

For `k = 2n` an equivariant map `ψ : S S(n) → M` with the values `x` and `y` in the vertices defines
the element `ψ*(TM)` of `KO_G(S S(n))`, and `β(ψ*(TM)) = Θ_y - Θ_x`. Since `S S(n)` is a sphere of
dimension `k`, the map `ψ` is homotopic to a map into the `k`-skeleton, so that the underlying
bundle of `ψ*(TM)` is stably divisible by `p`.

* `TopComb.exists_homotopic_mapsTo_skeleton_suspension`: maps of `S S(n)` into a CW-complex;
* `TopComb.tangentBundleOf`: the tangent bundle as a vector bundle without an action;
* `TopComb.exists_suspension_class`: the element `ψ*(TM)`;
* `TopComb.one_sub_pow_dvd_of_isStablyDivisible`, `TopComb.prime_pow_dvd_of_isStablyDivisible`: the
  theorems.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Corollaries VI.11.4 and
VI.11.5 (p. 362).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function Metric
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### Maps of the suspension of a sphere into a CW-complex -/

section Cellular

/-- The suspension of the unit sphere of `ℂⁿ`, `n ≥ 1`, is a sphere of dimension `2n`. -/
theorem nonempty_suspension_cSphere_homeomorph {n : ℕ} (hn : n ≠ 0) :
    Nonempty (Suspension (CSphere n) ≃ₜ TopCat.diskBoundary.{0} (2 * n + 1)) := by
  have : NeZero n := ⟨hn⟩
  have : Nonempty (CSphere n) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨EuclideanSpace.single 0 1, 0, by simp⟩
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := .complexToReal
  have h : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (2 * n + 1)))) := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℂ (Fin n) × ℝ)).finrank_eq, Module.finrank_prod,
      ← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex]
    simp
  let L := (stdOrthonormalBasis ℝ (WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ))).equiv
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (2 * n + 1))))) (finCongr h)
  exact ⟨((Suspension.homeomorphUnreduced (CSphere n)).trans
    (TauCeti.sphereUnreducedSuspensionHomeomorph (EuclideanSpace ℂ (Fin n)))).trans
      ((L.toHomeomorph.subtype fun z => by simp).trans
        (TauCeti.diskBoundaryHomeomorph (2 * n + 1)).symm)⟩

variable {W : Type} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]

/-- **Maps of `S S(n)` into a CW-complex**: every map of the suspension of the unit sphere of `ℂⁿ`,
`n ≥ 1`, into a CW-complex is homotopic to a map into the `2n`-skeleton. -/
theorem exists_homotopic_mapsTo_skeleton_suspension {n : ℕ} (hn : n ≠ 0)
    (f : C(Suspension (CSphere n), W)) :
    ∃ g : C(Suspension (CSphere n), (CWComplex.skeleton (univ : Set W) (2 * n : ℕ) : Set W)),
      f.Homotopic (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ g) := by
  obtain ⟨e⟩ := nonempty_suspension_cSphere_homeomorph hn
  obtain ⟨g, hg, h⟩ :=
    (f.comp ⟨e.symm, e.symm.continuous⟩).exists_homotopic_mapsTo_skeletonLT_diskBoundary
  have h2 : ∀ z, g (e z) ∈ (CWComplex.skeleton (univ : Set W) (2 * n : ℕ) : Set W) := fun z => by
    exact_mod_cast h (e z)
  refine ⟨⟨fun z => ⟨g (e z), h2 z⟩, (g.continuous.comp e.continuous).subtype_mk _⟩, ?_⟩
  have h1 := hg.comp (ContinuousMap.Homotopic.refl ⟨e, e.continuous⟩)
  have h3 : (f.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨e, e.continuous⟩ = f :=
    ContinuousMap.ext fun z => congrArg f (e.symm_apply_apply z)
  rwa [h3] at h1

end Cellular

/-! ### The tangent bundle -/

section Tangent

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  (M : Type) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The tangent bundle of a manifold, as a vector bundle of the category `TopVectorBundle ℝ M`. -/
def tangentBundleOf : TopVectorBundle.{0, 0, 0} ℝ M :=
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  .ofVectorBundle ℝ EM (TangentSpace IM : M → Type)

variable {M} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- **The pull-back of the tangent bundle to a suspension**: an equivariant map `ψ : S X → M` with
the values `x` and `y` in the vertices defines an element of `KO_G(S X)`, whose underlying bundle is
`ψ*(TM)`, and whose image under `β` is `Θ_y - Θ_x` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 362). -/
theorem exists_suspension_class {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (F : C(X × I, M))
    (hF : ∀ (g : G) z s, F (g • z, s) = g • F (z, s)) (h0 : ∀ z, F (z, 0) = x)
    (h1 : ∀ z, F (z, 1) = y) :
    ∃ (a : KGroup.{0, 0, 0, 0} ℝ G (Suspension X)) (ψ : C(Suspension X, M)),
      forgetGroup ℝ G _ a = GrothendieckAddGroup.of ((tangentBundleOf IM M).pullback ψ).cls ∧
      suspensionBeta ℝ G X a = GrothendieckAddGroup.of (tangentRep J IM hy).cls -
        GrothendieckAddGroup.of (tangentRep J IM hx).cls := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  let ψ : C(Suspension X, M) := ⟨Suspension.lift x y (fun z s => F (z, s)) h0 h1,
    Suspension.continuous_iff.2 F.continuous⟩
  have hψ : ∀ (g : G) z, ψ (g • z) = g • ψ z := fun g z => by
    induction z using Suspension.ind with
    | h0 => exact (hx g).symm
    | h1 => exact (hy g).symm
    | h z s => exact hF g z s
  let E := (tangentVectorBundle J IM (G := G) (M := M)).pullback (.id G) continuous_id ψ hψ
  refine ⟨GrothendieckAddGroup.of E.cls, ψ, forgetGroup_of E, ?_⟩
  rw [suspensionBeta_apply, fixedPointPullback_of, fixedPointPullback_of]
  refine congrArg₂ (· - ·) (congrArg _ ?_) (congrArg _ ?_)
  · exact cls_eq_cls_iff.2 ⟨(constPullbackIso (X := PUnit) (tangentVectorBundle J IM) ψ hψ .top
      Suspension.smul_top hy).symm ≪≫ (tangentRep J IM hy).pointIso⟩
  · exact cls_eq_cls_iff.2 ⟨(constPullbackIso (X := PUnit) (tangentVectorBundle J IM) ψ hψ .bot
      Suspension.smul_bot hx).symm ≪≫ (tangentRep J IM hx).pointIso⟩

/-! ### Corollaries VI.11.4 and VI.11.5 -/

variable [Finite G] [SimplyConnectedSpace M]
  [ContinuousConstSMul G M] {χ : G →ₜ* Circle}

/-- **Corollary VI.11.4, spheres**: let the cyclic group `G` of odd order `p` act smoothly on the
simply connected manifold `M` with fixed points `x` and `y`, let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ 2n - 1`, and let the pull-back of the tangent bundle along every map `S S(n) → M` be stably
divisible by `p`. Then `Θ_x - Θ_y` is divisible by `(1 - t)^{2[n/2]+2}` (G. E. Bredon, *Introduction
to Compact Transformation Groups*, Corollary VI.11.4 (p. 362)). -/
theorem one_sub_pow_dvd_of_pullback_isStablyDivisible (hp : Odd (Nat.card G)) (hχ : Injective χ)
    {n : ℕ} (hn : n ≠ 0)
    (hM : ∀ i, i + 2 ≤ 2 * n - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ∀ ψ : C(Suspension (CSphere n), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyDivisible (Nat.card G)) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * (n / 2) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  let _ : MulAction G (CSphere n) := .compHom _ (unitCharacter χ)
  have : ContinuousSMul G (CSphere n) :=
    ⟨((continuous_unitCharacter χ).comp continuous_fst).smul continuous_snd⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  obtain ⟨F, hF, h0, h1⟩ := joinedOverSphere_of_cohomology (injective_unitCharacter hχ) hx hy k
    fun i hi => hM i (by omega)
  obtain ⟨a, ψ, ha, hb⟩ := exists_suspension_class IM J hx hy F hF h0 h1
  have h2 := one_sub_pow_dvd_suspensionBeta_sphere hp hχ (fun _ _ => rfl) hn a
    (by rw [ha]; exact (hT ψ).exists_of_eq)
  rw [hb, map_sub, complexGroup_of, complexGroup_of] at h2
  rw [← dvd_neg, ← map_neg, tangentDifference, neg_sub]
  exact h2

variable [FiniteDimensional ℝ EG] [J.Boundaryless]

/-- **Corollary VI.11.4, second half**: let the cyclic group `G` of odd order `p` act smoothly on
the simply connected manifold `M` with fixed points `x` and `y`, and let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ k - 1`. If the tangent bundle of `M` is stably divisible by `p` over the `k`-skeleton of a
CW-structure of `M`, then `Θ_x - Θ_y` is divisible by `(1 - t)^{μ(k)}`, where `μ(k) = 2[k/4] + 2`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Corollary VI.11.4 (p. 362)). -/
theorem one_sub_pow_dvd_of_isStablyDivisible [T2Space M] [CWComplex (univ : Set M)]
    (hp : Odd (Nat.card G)) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ((tangentBundleOf IM M).pullback (Y := (CWComplex.skeleton (univ : Set M) k : Set M))
      ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible (Nat.card G)) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * (k / 4) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  by_cases hk : k ≠ 0 ∧ k % 4 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
    have h := one_sub_pow_dvd_of_pullback_isStablyDivisible IM J hx hy hp hχ (n := n) (by omega) hM
      fun ψ => by
        obtain ⟨g, hg⟩ := exists_homotopic_mapsTo_skeleton_suspension (by omega) ψ
        obtain ⟨i⟩ := (tangentBundleOf IM M).nonempty_pullback_iso_of_homotopic hg
        exact (hT.pullback g).of_iso (TopVectorBundle.pullbackPullbackIso _ _ _ ≪≫ i.symm)
    refine (pow_dvd_pow _ ?_).trans h
    omega
  · refine (pow_dvd_pow _ ?_).trans (one_sub_pow_dvd_of_odd J IM hx hy hp hχ k hM)
    omega

/-- **Corollary VI.11.5, second half**: in the situation of Corollary VI.11.4 let `p` be an odd
prime number. If the tangent bundle of `M` is stably divisible by `p` over the `k`-skeleton of a
CW-structure of `M`, then `Θ_x - Θ_y` is divisible by `p^{λ(k)}`, where `λ(k) = [k/(2p - 2)]`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Corollary VI.11.5 (p. 362)). -/
theorem prime_pow_dvd_of_isStablyDivisible [T2Space M] [CWComplex (univ : Set M)]
    (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ((tangentBundleOf IM M).pullback (Y := (CWComplex.skeleton (univ : Set M) k : Set M))
      ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible (Nat.card G)) :
    (Nat.card G : CyclicRepRing (Nat.card G)) ^ (k / (2 * Nat.card G - 2)) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  refine (pow_dvd_pow _ ?_).trans (prime_pow_dvd_of_one_sub_pow_dvd (CyclicRepRing.gen_pow _)
    (one_sub_pow_dvd_of_isStablyDivisible IM J hx hy hodd hχ k hM hT))
  obtain ⟨m, hm⟩ := hodd
  have h2 := hp.two_le
  rw [hm, show 2 * (2 * m + 1) - 2 = 4 * m by omega, show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * (k / 4) + 2 - 1 = 2 * (k / 4) + 1 by omega, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by omega)

end Tangent

end TopComb
