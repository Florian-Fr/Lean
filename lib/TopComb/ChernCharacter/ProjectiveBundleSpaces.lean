module

public import TopComb.ChernCharacter.OrthogonalSums
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Paths and cohomology of projective bundles

Let `E` be a complex vector bundle of positive rank over `X`, given by projections.

* `ComplexProjectionBundle.HasRank.pathConnectedSpace_sph`: the unit sphere bundle is path connected
  if `X` is path connected;
* `ComplexProjectionBundle.HasRank.finiteDimensional_projective`: the projective bundle has
  finite-dimensional cohomology with coefficients in a field if `X` has.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Topology Set unitInterval

namespace TopComb.ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : ComplexProjectionBundle X V} {r : ℕ}

section Paths

/-- The unit vectors of a fibre of positive dimension are joined by paths. -/
theorem HasRank.joined_of_pt_eq (hr : E.HasRank (r + 1)) {z w : E.Sph} (h : z.pt = w.pt) :
    Joined z w := by
  have h₁ : 1 < Module.rank ℝ (E.fiber z.pt) := by
    have hd : 0 < finrank ℂ (E.fiber z.pt) := by rw [hr z.pt]; exact r.succ_pos
    have : FiniteDimensional ℂ (E.fiber z.pt) := FiniteDimensional.of_finrank_pos hd
    have : FiniteDimensional ℝ (E.fiber z.pt) := FiniteDimensional.complexToReal _
    have h₂ := finrank_real_of_complex (E.fiber z.pt)
    rw [← finrank_eq_rank]
    exact_mod_cast (by omega : 1 < finrank ℝ (E.fiber z.pt))
  have h₂ := isPathConnected_sphere h₁ (0 : E.fiber z.pt) zero_le_one
  have : PathConnectedSpace (Metric.sphere (0 : E.fiber z.pt) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 h₂
  let s : C(Metric.sphere (0 : E.fiber z.pt) 1, E.Sph) := ⟨fun v ↦
    .of z.pt v.1.1 v.1.2 (mem_sphere_zero_iff_norm.1 v.2), Sph.continuous_iff.2
      ⟨continuous_const, continuous_subtype_val.comp continuous_subtype_val⟩⟩
  have h₃ := (PathConnectedSpace.joined
    (⟨⟨z.vec, z.vec_mem⟩, mem_sphere_zero_iff_norm.2 z.norm_vec⟩ :
    Metric.sphere (0 : E.fiber z.pt) 1) ⟨⟨w.vec, h ▸ w.vec_mem⟩,
      mem_sphere_zero_iff_norm.2 w.norm_vec⟩).map s.continuous
  exact (congrArg₂ Joined (show s _ = z from Sph.ext rfl rfl)
    (show s _ = w from Sph.ext h rfl)).mp h₃

/-- Unit vectors move along paths on which the projections are near to each other. -/
theorem exists_joined_of_path {x y : X} (γ : Path x y)
    (h : ∀ t, ‖E.pr (γ t) - E.pr x‖ < 1) (z : E.Sph) (hz : z.pt = x) :
    ∃ w : E.Sph, w.pt = y ∧ Joined z w := by
  subst hz
  have h₀ (t) : E.pr (γ t) z.vec ≠ 0 := fun h₀ ↦ by
    have h₁ := (E.pr (γ t) - E.pr z.pt).le_opNorm z.vec
    rw [sub_apply, h₀, E.mem_fiber.1 z.vec_mem, zero_sub, norm_neg, z.norm_vec, mul_one] at h₁
    exact absurd (h t) (not_lt.2 h₁)
  let s : C(I, E.Sph) := ⟨fun t ↦ .of (γ t)
    (((‖E.pr (γ t) z.vec‖⁻¹ : ℝ) : ℂ) • E.pr (γ t) z.vec)
      (Submodule.smul_mem _ _ (E.pr_mem _ _)) (by
        rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀
          (norm_ne_zero_iff.2 (h₀ t))]), Sph.continuous_iff.2 ⟨γ.continuous, by
      have h₁ : Continuous fun t ↦ E.pr (γ t) z.vec :=
        (E.pr.continuous.comp γ.continuous).clm_apply continuous_const
      exact (Complex.continuous_ofReal.comp (h₁.norm.inv₀ fun t ↦ norm_ne_zero_iff.2 (h₀ t))).smul
        h₁⟩⟩
  refine ⟨s 1, γ.target, ⟨⟨s, Sph.ext γ.source ?_, rfl⟩⟩⟩
  change ((‖E.pr (γ 0) z.vec‖⁻¹ : ℝ) : ℂ) • E.pr (γ 0) z.vec = z.vec
  rw [γ.source, E.mem_fiber.1 z.vec_mem, z.norm_vec, inv_one, Complex.ofReal_one, one_smul]

/-- Over a connected and locally path connected space unit vectors move to all fibres. -/
theorem exists_joined [ConnectedSpace X] [LocallyPathConnectedSpace X] (z : E.Sph) (y : X) :
    ∃ w : E.Sph, w.pt = y ∧ Joined z w := by
  refine PreconnectedSpace.induction₂' (fun x y ↦ ∀ z : E.Sph, z.pt = x → ∃ w : E.Sph, w.pt = y ∧
    Joined z w) (fun x ↦ ?_) ⟨fun a b c hab hbc z hz ↦ ?_⟩ z.pt y z rfl
  · have h : ∀ᶠ y in 𝓝 x, ‖E.pr y - E.pr x‖ < 1 / 2 := by
      have h₁ : Continuous fun y ↦ ‖E.pr y - E.pr x‖ :=
        (E.pr.continuous.sub continuous_const).norm
      have h₂ := h₁.tendsto x
      rw [sub_self, norm_zero] at h₂
      exact h₂.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨U, ⟨hU, hUp⟩, hU'⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.1 h
    filter_upwards [hU] with y hy
    have key {a b : X} (ha : a ∈ U) (hb : b ∈ U) (z : E.Sph) (hz : z.pt = a) :
        ∃ w : E.Sph, w.pt = b ∧ Joined z w := by
      obtain ⟨γ, hγ⟩ := hUp.joinedIn a ha b hb
      refine exists_joined_of_path γ (fun t ↦ ?_) z hz
      have h₁ : ‖E.pr (γ t) - E.pr x‖ < 1 / 2 := hU' (hγ t)
      have h₂ : ‖E.pr a - E.pr x‖ < 1 / 2 := hU' ha
      have h₃ := norm_sub_le (E.pr (γ t) - E.pr x) (E.pr a - E.pr x)
      rw [sub_sub_sub_cancel_right] at h₃
      linarith
    exact ⟨key (mem_of_mem_nhds hU) hy, key hy (mem_of_mem_nhds hU)⟩
  · obtain ⟨w, hw, h₁⟩ := hab z hz
    obtain ⟨w', hw', h₂⟩ := hbc w hw
    exact ⟨w', hw', h₁.trans h₂⟩

/-- **The unit sphere bundle** of a bundle of positive rank over a path connected space is path
connected. -/
theorem HasRank.pathConnectedSpace_sph (hr : E.HasRank (r + 1)) [PathConnectedSpace X] :
    PathConnectedSpace E.Sph := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨z₀, -⟩ := hr.pt_surjective x₀
  refine ⟨⟨z₀⟩, fun z w ↦ ?_⟩
  let γ : Path z.pt w.pt := (PathConnectedSpace.joined z.pt w.pt).somePath
  let F := E.pullback γ.toContinuousMap
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let q : C(F.Sph, E.Sph) := ⟨fun a ↦ .of (γ a.pt) a.vec a.vec_mem a.norm_vec,
    Sph.continuous_iff.2 ⟨γ.continuous.comp Sph.continuous_pt, Sph.continuous_vec⟩⟩
  let b₀ : F.Sph := .of 0 z.vec (by
    rw [fiber_pullback]
    exact γ.source.symm ▸ z.vec_mem) z.norm_vec
  obtain ⟨b, hb, h⟩ := exists_joined b₀ 1
  have h₁ : Joined z (q b) := by
    exact (congrArg (Joined · (q b)) (show q b₀ = z from Sph.ext γ.source rfl)).mp
      (h.map q.continuous)
  exact h₁.trans (hr.joined_of_pt_eq ((congrArg γ hb).trans γ.target))

end Paths

variable [FiniteDimensional ℂ V]

/-- **The cohomology of a projective bundle** is finite-dimensional if that of the base is. -/
theorem HasRank.finiteDimensional_projective (hr : E.HasRank r) (K : Type) [Field K]
    (h : ∀ q, FiniteDimensional K (CohomologyGroup K (TopCat.of X) q)) (q : ℕ) :
    FiniteDimensional K (CohomologyGroup K (TopCat.of E.Projective) q) := by
  let f (a : Fin r → CohomologyRing K (TopCat.of X)) : CohomologyRing K (TopCat.of E.Projective) :=
    ∑ i, cohomologyRingMap (TopCat.ofHom E.toBase) (a i) * cohomologyOf 2 (E.taut K) ^ i.1
  let g : (Fin r × Fin (q + 1) → CohomologyRing K (TopCat.of E.Projective)) →ₗ[K]
      CohomologyGroup K (TopCat.of E.Projective) q :=
    ∑ p, (DirectSum.component K ℕ _ q ∘ₗ
      LinearMap.mulRight K (cohomologyOf 2 (E.taut K) ^ p.1.1)) ∘ₗ LinearMap.proj p
  let e : (∀ p : Fin r × Fin (q + 1), CohomologyGroup K (TopCat.of X) p.2.1) →ₗ[K]
      (Fin r × Fin (q + 1) → CohomologyRing K (TopCat.of E.Projective)) :=
    LinearMap.pi fun p ↦ (cohomologyRingMap (TopCat.ofHom E.toBase)).toLinearMap ∘ₗ
      cohomologyOf p.2.1 ∘ₗ LinearMap.proj p
  refine Module.Finite.of_surjective (g ∘ₗ e) fun y ↦ ?_
  obtain ⟨a, ha⟩ := (hr.bijective_sum_taut K).2 (cohomologyOf q y)
  refine ⟨fun p ↦ a p.1 p.2.1, ?_⟩
  have key (i : ℕ) (b : CohomologyRing K (TopCat.of X)) :
      ∑ j : Fin (q + 1), (cohomologyRingMap (TopCat.ofHom E.toBase) (cohomologyOf j.1 (b j.1)) *
        cohomologyOf 2 (E.taut K) ^ i : CohomologyRing K (TopCat.of E.Projective)) q =
          (cohomologyRingMap (TopCat.ofHom E.toBase) b * cohomologyOf 2 (E.taut K) ^ i :
            CohomologyRing K (TopCat.of E.Projective)) q := by
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' =>
      rw [map_add, add_mul, DirectSum.add_apply, ← hb, ← hb', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [DirectSum.add_apply, map_add, map_add, add_mul, DirectSum.add_apply]
    | of m c =>
      by_cases hm : m < q + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · exact congrArg (fun c' ↦ (cohomologyRingMap (TopCat.ofHom E.toBase) (cohomologyOf m c') *
            cohomologyOf 2 (E.taut K) ^ i : CohomologyRing K (TopCat.of E.Projective)) q)
              (DirectSum.of_eq_same m c)
        · intro j _ hj
          have h₁ : (DirectSum.of (CohomologyGroup K (TopCat.of X)) m c) j.1 = 0 :=
            DirectSum.of_eq_of_ne _ _ _ fun h ↦ hj (Fin.ext h)
          rw [h₁, map_zero, map_zero, zero_mul, DirectSum.zero_apply]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · change _ = (cohomologyRingMap (TopCat.ofHom E.toBase) (cohomologyOf m c) * _ :
            CohomologyRing K (TopCat.of E.Projective)) q
          rw [cohomologyRingMap_of, ← cohomologyOf_degreePow, cohomologyOf_mul rfl,
            cohomologyOf_apply_of_ne (by omega)]
        · intro j _
          have h₁ : (DirectSum.of (CohomologyGroup K (TopCat.of X)) m c) j.1 = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (by omega)
          rw [h₁, map_zero, map_zero, zero_mul, DirectSum.zero_apply]
  have h₁ : (cohomologyOf q y) q = y := DirectSum.of_eq_same q y
  refine Eq.trans ?_ h₁
  rw [← ha, DFinsupp.finsetSum_apply, ← Finset.sum_congr rfl fun i _ ↦ key i.1 (a i)]
  refine (LinearMap.sum_apply _ _ _).trans ?_
  exact Fintype.sum_prod_type _

end TopComb.ComplexProjectionBundle
