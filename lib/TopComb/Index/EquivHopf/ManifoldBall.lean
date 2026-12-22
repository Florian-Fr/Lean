module

public import TopComb.Index.EquivHopf.ManifoldApprox
public import TopComb.Index.EquivHopf.ManifoldPerturb
import TopComb.Basic.AverageGroup
import TopComb.Homotopy.Freudenthal.Product
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Equivariant extension into a ball with regular zeros

For Corollaries 1.4 and 1.5 of Kushkuley and Balanov, extend a map on a closed
invariant set by averaging, then perturb on a compact free sublevel. A cutoff that
depends only on the norm of the original extension preserves the prescribed map,
even when its values are in the interior of the ball. Near every zero the result
agrees with the smooth regular approximation.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Module Topology TauCeti
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {G : Type*} [Group G] [Finite G] {M E V : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Tietze extension followed by averaging preserves an equivariant map on a
closed invariant subset of a compact Hausdorff space. -/
theorem exists_equivariant_vector_extension
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, Continuous (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) {K : Set M} (hc : IsClosed K)
    (hK : ∀ g x, x ∈ K → τ g x ∈ K) (f : C(K, V))
    (he : ∀ g (x : K), f ⟨τ g x, hK g x x.2⟩ = ρ g (f x)) :
    ∃ F : C(M, V), (∀ g x, F (τ g x) = ρ g (F x)) ∧ ∀ x : K, F x = f x := by
  let := Fintype.ofFinite G
  let a (g : G) := (ρ g).toContinuousLinearMap.toLinearMap
  have ha : IsLinearGroupAct a :=
    ⟨fun v => by unfold a; rw [map_one]; rfl, fun g h v => by unfold a; rw [map_mul]; rfl⟩
  have ht : IsGroupAct (fun g x => τ g x) :=
    ⟨fun x => by rw [map_one]; rfl, fun g h x => by rw [map_mul]; rfl⟩
  obtain ⟨S, hS⟩ := f.exists_restrict_eq hc
  have hs (x : K) : S x = f x := DFunLike.congr_fun hS x
  refine ⟨⟨groupAverage (fun g x => τ g x) a S,
    continuous_groupAverage hτ (fun g => (ρ g).continuous) S.continuous⟩,
    groupAverage_equivariant ht ha S, fun x => ?_⟩
  refine (groupAverage_eq_of_equivariant ha (fun g => ?_)).trans (hs x)
  change S (τ g x) = ρ g (S x)
  rw [hs ⟨τ g x, hK g x x.2⟩, he, hs]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  {K : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
  (hf : ∀ x ∉ K, ∀ g, τ g x = x → g = 1)
  (f : C(K, V)) (he : ∀ g (x : K), f ⟨τ g x, hK g x x.2⟩ = ρ g (f x))

include hτ hρ hc hf he in
/-- An equivariant map to a punctured closed unit ball extends into that ball,
smooth near the zero fibre and regular at every zero. The action on the source
is smooth and free off the prescribed closed invariant set. -/
theorem exists_equivariant_ball_extension_regular
    (hb : ∀ x, ‖f x‖ ≤ 1) (hn : ∀ x, f x ≠ 0) :
    ∃ F : C(M, V), (∀ g x, F (τ g x) = ρ g (F x)) ∧ (∀ x : K, F x = f x) ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, V) F 0 ∧
      ∀ x, F x = 0 → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F x := by
  let := Fintype.ofFinite G
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  obtain ⟨A, hA, ha⟩ := exists_equivariant_vector_extension τ (fun g => (hτ g).continuous)
    ρ hc hK f he
  let R := (fun x => ‖A x‖) '' K
  have hR : IsClosed R := (hc.isCompact.image A.continuous.norm).isClosed
  have h0 : (0 : ℝ) ∈ Rᶜ := by
    rintro ⟨x, hx, hx0⟩
    exact hn ⟨x, hx⟩ ((ha ⟨x, hx⟩).symm.trans (norm_eq_zero.mp hx0))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hR.isOpen_compl _ h0
  have hdis : Disjoint R (Iic (r / 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx'
    refine hsub (mem_ball_zero_iff.mpr ?_) ⟨x, hx, rfl⟩
    rw [norm_norm]
    exact lt_of_le_of_lt hx' (half_lt_self hr)
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hR isClosed_Iic hdis
  let C := {x | ‖A x‖ ≤ r / 2}
  have hC : IsCompact C := (isClosed_le A.continuous.norm continuous_const).isCompact
  have hfree (x : M) (hx : x ∈ C) : ∀ g, τ g x = x → g = 1 :=
    hf x fun h => Set.disjoint_left.mp hdis ⟨x, h, rfl⟩ hx
  obtain ⟨S, hS, hs, hsd⟩ := exists_contMDiff_equivariant_approx τ hτ ρ hρ A.continuous
    hA (half_pos (half_pos hr))
  obtain ⟨H, hH, hh, hhd, hreg⟩ := exists_manifold_regular_approx τ hτ ρ hρ hS hs hC hfree
    (half_pos (half_pos hr))
  have hdist (x : M) : ‖H x - A x‖ < r / 2 :=
    (norm_sub_le_norm_sub_add_norm_sub (H x) (S x) (A x)).trans_lt
      ((add_lt_add (hhd x) (hsd x)).trans_eq (add_halves _))
  let B (x : M) := A x + u ‖A x‖ • (H x - A x)
  have hB : Continuous B := by
    have := hH.continuous
    unfold B
    fun_prop
  let F : C(M, V) := ⟨fun x => FrProd.ballRetract (B x), FrProd.continuous_ballRetract.comp hB⟩
  have hzero (x : M) (hz : F x = 0) :
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V) F x ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F x := by
    have hBx : B x = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < max 1 ‖B x‖ := one_pos.trans_le (le_max_left _ _)
      exact smul_ne_zero (inv_ne_zero hpos.ne') hne hz
    have hlt : ‖A x‖ < r / 2 := by
      have h := eq_neg_of_add_eq_zero_left
        (show A x + u ‖A x‖ • (H x - A x) = 0 from hBx)
      calc
        ‖A x‖ = ‖-(u ‖A x‖ • (H x - A x))‖ := congrArg norm h
        _ ≤ ‖H x - A x‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (hu _).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hu _).2
        _ < r / 2 := hdist x
    have hb1 : ‖B x‖ < 1 := by simp [hBx]
    have heq : F =ᶠ[𝓝 x] H := by
      filter_upwards [A.continuous.norm.continuousAt.eventually (Iio_mem_nhds hlt),
        hB.norm.continuousAt.eventually (Iio_mem_nhds hb1)] with y hy hy'
      change FrProd.ballRetract (B y) = H y
      rw [FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (le_of_lt hy'))]
      have hua : u ‖A y‖ = 1 := hu1 (le_of_lt hy)
      simp [B, hua]
    have hregular := hreg x hlt.le (heq.eq_of_nhds.symm.trans hz)
    rw [isRegularPoint_iff_surjective_mvfderiv, heq.mvfderiv_eq,
      ← isRegularPoint_iff_surjective_mvfderiv]
    exact ⟨hregular, (hH x).congr_of_eventuallyEq heq⟩
  refine ⟨F, ?_, ?_, fun x => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem _),
    (isRegularValue_iff.mpr fun x hx => (hzero x hx).1), fun x hx => (hzero x hx).2⟩
  · intro g x
    have heq : B (τ g x) = ρ g (B x) := by simp only [B, hA, hh, hρ, map_add, map_smul, map_sub]
    change FrProd.ballRetract (B (τ g x)) = ρ g (FrProd.ballRetract (B x))
    rw [heq, FrProd.ballRetract, FrProd.ballRetract, hρ, map_smul]
  · intro x
    have hx : u ‖A x‖ = 0 := hu0 ⟨x, x.2, rfl⟩
    change FrProd.ballRetract (B x) = f x
    rw [show B x = f x by unfold B; rw [hx, zero_smul, add_zero, ha]]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (hb x))

include hτ hρ hc hf he in
/-- In equal dimensions the compact regular zero set is finite. The extension
preserves every prescribed value and all zeros lie in the free part. -/
theorem exists_equivariant_ball_extension_finite (hdim : finrank ℝ E = finrank ℝ V)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hn : ∀ x, f x ≠ 0) :
    ∃ F : C(M, V), (∀ g x, F (τ g x) = ρ g (F x)) ∧ (∀ x : K, F x = f x) ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ (F ⁻¹' {0}).Finite ∧ ∀ x, F x = 0 → x ∉ K := by
  obtain ⟨F, hF, ha, hnorm, hreg, -⟩ :=
    exists_equivariant_ball_extension_regular τ hτ ρ hρ hc hK hf f he hb hn
  have hfin := finite_regular_zeros_on hdim F.continuous isCompact_univ
    (fun _ _ h => hreg.isRegularPoint h)
  exact ⟨F, hF, ha, hnorm, hfin.subset fun x hx => ⟨mem_univ x, hx⟩, fun x hx hk =>
    hn ⟨x, hk⟩ ((ha ⟨x, hk⟩).symm.trans hx)⟩

include hτ hρ hc hf he in
/-- When the target dimension exceeds the source dimension, a regular zero is
impossible. Normalizing the extension therefore gives a sphere-valued map. -/
theorem exists_equivariant_sphere_extension_of_finrank_lt (hdim : finrank ℝ E < finrank ℝ V)
    (hn : ∀ x, ‖f x‖ = 1) :
    ∃ F : C(M, V), (∀ g x, F (τ g x) = ρ g (F x)) ∧ (∀ x : K, F x = f x) ∧
      ∀ x, ‖F x‖ = 1 := by
  obtain ⟨F, hF, ha, -, hreg, -⟩ := exists_equivariant_ball_extension_regular τ hτ ρ hρ
    hc hK hf f he (fun x => (hn x).le) (fun x => norm_pos_iff.mp ((hn x).symm ▸ one_pos))
  have hne (x : M) : F x ≠ 0 := by
    intro h
    have := (hreg.isRegularPoint h).finrank_ker_mfderiv_add_finrank
    omega
  have hpos (x : M) := norm_pos_iff.mpr (hne x)
  let L : C(M, V) := ⟨fun x => ‖F x‖⁻¹ • F x,
    (F.continuous.norm.inv₀ fun x => (hpos x).ne').smul F.continuous⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · intro g x
    simp only [L, ContinuousMap.coe_mk, hF, hρ, map_smul]
  · intro x
    change ‖F x‖⁻¹ • F x = f x
    rw [ha x, hn, inv_one, one_smul]
  · intro x
    change ‖‖F x‖⁻¹ • F x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos x).ne']

end TopComb.EquivHopf
