module

public import TopComb.Index.EquivHopf.ManifoldBall
import TopComb.Homotopy.Freudenthal.Product
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Relative perturbations avoiding an invariant cone

For the relative form of Lemma B, an extension can meet the forbidden
cone only over a compact set of free points. There, the extension is a
positive multiple of an arbitrarily chosen sufficiently small equivariant
perturbation of a fixed smooth map. Radial retraction into the unit ball
preserves incidence with each linear subspace.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

/-- The distance to an invariant closed set is invariant. For the empty set
use the constant one, so that positivity off the set still holds. -/
private theorem exists_invariant_distance {G V : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (Z : Set V) (hZ : IsClosed Z) (hZg : ∀ g v, v ∈ Z → ρ g v ∈ Z) :
    ∃ d : V → ℝ, Continuous d ∧ (∀ g v, d (ρ g v) = d v) ∧
      (∀ v ∉ Z, 0 < d v) ∧ ∀ v, ∀ z ∈ Z, d v ≤ ‖z - v‖ := by
  rcases Z.eq_empty_or_nonempty with rfl | hn
  · exact ⟨fun _ => 1, continuous_const, fun _ _ => rfl, fun _ _ => one_pos,
      fun _ _ h => h.elim⟩
  refine ⟨fun v => infDist v Z, continuous_infDist_pt _, ?_,
    fun _ hv => (hZ.notMem_iff_infDist_pos hn).mp hv, ?_⟩
  · intro g v
    have him : ρ g '' Z = Z := by
      refine Subset.antisymm (image_subset_iff.mpr (hZg g)) ?_
      intro z hz
      refine ⟨ρ g⁻¹ z, hZg g⁻¹ z hz, ?_⟩
      change (ρ g * ρ g⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hi := AddMonoidHomClass.isometry_of_norm (ρ g) (hρ g)
    simpa only [him] using infDist_image (t := Z) (x := v) hi
  · intro v z hz
    rw [← dist_eq_norm, dist_comm]
    exact infDist_le_dist_of_mem hz

variable {G : Type*} [Group G] [Finite G] {M E V : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  {K : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
  (hf : ∀ x ∉ K, ∀ g, τ g x = x → g = 1)
  (f : C(K, V)) (he : ∀ g (x : K), f ⟨τ g x, hK g x x.2⟩ = ρ g (f x))

include hτ hρ hc hf he in
/-- Relative extension into the ball, with incidence with an invariant
closed cone controlled by perturbations on a compact free set. -/
theorem exists_equivariant_ball_extension_avoid
    (hb : ∀ x, ‖f x‖ ≤ 1) (Z : Set V) (hZ : IsClosed Z)
    (hZg : ∀ g v, v ∈ Z → ρ g v ∈ Z)
    (hZs : ∀ (a : ℝ), 0 < a → ∀ v ∈ Z, a • v ∈ Z) (hn : ∀ x, f x ∉ Z) :
    ∃ (C : Set M) (S : M → V) (δ : ℝ), IsCompact C ∧
      (∀ x ∈ C, ∀ g, τ g x = x → g = 1) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ S ∧
      (∀ g x, S (τ g x) = ρ g (S x)) ∧ 0 < δ ∧
      ∀ H : M → V, Continuous H → (∀ g x, H (τ g x) = ρ g (H x)) →
        (∀ x, ‖H x - S x‖ < δ) → ∃ F : C(M, V),
          (∀ g x, F (τ g x) = ρ g (F x)) ∧ (∀ x : K, F x = f x) ∧
          (∀ x, ‖F x‖ ≤ 1) ∧ ∀ x, (F x ∈ Z → x ∈ C) ∧
            (x ∈ C → ∃ a : ℝ, 0 < a ∧ F x = a • H x) := by
  let := Fintype.ofFinite G
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  obtain ⟨A, hA, ha⟩ := exists_equivariant_vector_extension τ (fun g => (hτ g).continuous)
    ρ hc hK f he
  obtain ⟨d, hd, hdg, hp, hle⟩ := exists_invariant_distance ρ hρ Z hZ hZg
  let R := (d ∘ A) '' K
  have hR : IsClosed R := (hc.isCompact.image (hd.comp A.continuous)).isClosed
  have hpos (x : M) (hx : x ∈ K) : 0 < d (A x) := by
    rw [ha ⟨x, hx⟩]
    exact hp _ (hn _)
  have h0 : (0 : ℝ) ∈ Rᶜ := by
    rintro ⟨x, hx, hx0⟩
    exact (hpos x hx).ne' hx0
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hR.isOpen_compl _ h0
  have hdis : Disjoint R (Iic (r / 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx'
    refine hsub (mem_ball_zero_iff.mpr ?_) ⟨x, hx, rfl⟩
    rw [Function.comp_apply, Real.norm_of_nonneg (hpos x hx).le]
    exact lt_of_le_of_lt hx' (half_lt_self hr)
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hR isClosed_Iic hdis
  let C := {x | d (A x) ≤ r / 2}
  have hC : IsCompact C := (isClosed_le (hd.comp A.continuous) continuous_const).isCompact
  have hfree (x : M) (hx : x ∈ C) : ∀ g, τ g x = x → g = 1 :=
    hf x fun h => Set.disjoint_left.mp hdis ⟨x, h, rfl⟩ hx
  obtain ⟨S, hS, hs, hsd⟩ := exists_contMDiff_equivariant_approx τ hτ ρ hρ A.continuous
    hA (half_pos (half_pos hr))
  refine ⟨C, S, _, hC, hfree, hS, hs, half_pos (half_pos hr), ?_⟩
  intro H hH hh hhd
  have hdist (x : M) : ‖H x - A x‖ < r / 2 :=
    (norm_sub_le_norm_sub_add_norm_sub (H x) (S x) (A x)).trans_lt
      ((add_lt_add (hhd x) (hsd x)).trans_eq (add_halves _))
  let B (x : M) := A x + u (d (A x)) • (H x - A x)
  have hB : Continuous B := by unfold B; fun_prop
  let F : C(M, V) := ⟨fun x => FrProd.ballRetract (B x), FrProd.continuous_ballRetract.comp hB⟩
  refine ⟨F, ?_, ?_, fun x => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem _), ?_⟩
  · intro g x
    have heq : B (τ g x) = ρ g (B x) := by simp only [B, hA, hh, hdg, map_add, map_smul, map_sub]
    change FrProd.ballRetract (B (τ g x)) = ρ g (FrProd.ballRetract (B x))
    rw [heq, FrProd.ballRetract, FrProd.ballRetract, hρ, map_smul]
  · intro x
    have hx : u (d (A x)) = 0 := hu0 ⟨x, x.2, rfl⟩
    change FrProd.ballRetract (B x) = f x
    rw [show B x = f x by unfold B; rw [hx, zero_smul, add_zero, ha]]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (hb x))
  · intro x
    have hmax : (0 : ℝ) < max 1 ‖B x‖ := one_pos.trans_le (le_max_left _ _)
    constructor
    · intro hFx
      have hBx : B x ∈ Z := by
        have h := hZs _ hmax _ hFx
        change max 1 ‖B x‖ • ((max 1 ‖B x‖)⁻¹ • B x) ∈ Z at h
        rwa [smul_inv_smul₀ hmax.ne'] at h
      calc
        d (A x) ≤ ‖B x - A x‖ := hle _ _ hBx
        _ ≤ ‖H x - A x‖ := by
          rw [show B x - A x = u (d (A x)) • (H x - A x) by simp [B],
            norm_smul, Real.norm_of_nonneg (hu _).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hu _).2
        _ ≤ r / 2 := (hdist x).le
    · intro hx
      refine ⟨_, inv_pos.mpr hmax, ?_⟩
      have heq : u (d (A x)) = 1 := hu1 hx
      have hBx : B x = H x := by simp [B, heq]
      change (max 1 ‖B x‖)⁻¹ • B x = _
      rw [hBx]

end TopComb.EquivHopf
