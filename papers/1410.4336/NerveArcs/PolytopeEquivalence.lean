module

public import NerveArcs.CyclicBoundary
public import NerveArcs.CyclicPolytopes
public import NerveArcs.Models
public import TopComb.Nerve.MappingCylinder
public import TopComb.Polytope.BoundaryPoly
public import TopComb.Homotopy.SphereFactor

/-!
# The cyclic polytope generates the homotopy type of the circular nerve

`polytopeMap n d` is the simplex-wise affine map from the realization of the full simplex on
`ℤ/n` to `ℝ^{2d}` sending the vertex `i` to `γ̃_{2d}(i/n)`. For `k/n < d/(d+1)` it does not take
the value `0` on `N(n,k)` (`polytopeMap_ne_zero`, from Corollary 5.7).

Theorem 5.9 of arXiv:1410.4336 (`theorem_5_9`): for `l/(l+1) < k/n < (l+1)/(l+2)` the inclusion
`∂C_{2l+2}(n) ↪ N(n,k)` of Lemma 5.8 is a homotopy equivalence. The faces of `∂C_{2l+2}(n)` are
the faces of the boundary complex of the trigonometric cyclic polytope
(`mem_cyclicBoundary_iff_mem_boundaryCx`), so `polytopeMap` restricted to `∂C_{2l+2}(n)` is a
homotopy equivalence onto `ℝ^{2l+2} ∖ {0}` (`TopComb.Polytope.exists_homotopyEquiv_bary`); it
factors through the inclusion. Both polyhedra are homotopy equivalent to `S^{2l+1}` (the boundary
of a simplicial polytope, and Theorem 3.6), and a map between spheres with a homotopy left
inverse has degree `±1`, so it is a homotopy equivalence by the Hopf classification
(`TopComb.exists_homotopyEquiv_of_comp`). This replaces the appeal to Whitehead's theorem in the
paper.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex ContinuousMap Finset Real Fin.NatCast TopComb.Circle TopComb.Nerve
  TopComb.Nerve.Circular TopComb.Polytope

namespace NerveArcs

/-- The simplex-wise affine map `|Δ^{n-1}| → ℝ^{2d}` with `i ↦ γ̃_{2d}(i/n)`. -/
def polytopeMap (n d : ℕ) (x : Realization (⊤ : AbstractSimplicialComplex (Fin n))) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  ∑ v, x.1 v • trigMomentCurve d ((v : ℕ) / n)

theorem continuous_polytopeMap (n d : ℕ) : Continuous (polytopeMap n d) := by
  have h := continuous_realization_coe (⊤ : AbstractSimplicialComplex (Fin n))
  exact continuous_finsetSum _ fun v _ => ((continuous_apply v).comp h).smul continuous_const

/-- For `k/n < d/(d+1)` the map `polytopeMap n d` does not vanish on `N(n,k)`: the vertices of a
face lie in an arc `[i/n, (i+k)/n]` of length less than `d/(d+1)`, whose image under `γ̃_{2d}`
lies strictly on one side of a hyperplane through the origin (Corollary 5.7). -/
theorem polytopeMap_ne_zero {n k d : ℕ} [NeZero n] (hd : 1 ≤ d) (hk : k * (d + 1) < d * n)
    (x : TopComb.Nerve.Poly (nervePre n k)) : polytopeMap n d x.1 ≠ 0 := by
  classical
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hkn : k < n := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨hne, -, ⟨i, rfl⟩, hsub⟩ := x.2
  obtain ⟨z, -, hz⟩ := exists_homTrigPoly_pos_Icc hd (x := (i : ℕ) / n) (y := ((i : ℕ) + k) / n)
    (by
      rw [← sub_div, add_sub_cancel_left, div_lt_div_iff₀ hn (by positivity)]
      exact_mod_cast hk)
  have hpos : ∀ v ∈ (x.1.1).support, 0 < inner ℝ z (trigMomentCurve d ((v : ℕ) / n)) := by
    intro v hv
    have hv' := (mem_cyclicInterval_iff hkn).1 (hsub hv)
    rcases hv' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine hz _ ⟨div_le_div_of_nonneg_right ?_ hn.le, div_le_div_of_nonneg_right ?_ hn.le⟩ <;>
        exact_mod_cast (by omega)
    · have : ((v : ℕ) : ℝ) / n = ((v : ℕ) + n) / n - 1 := by field_simp; ring
      rw [this, ← trigMomentCurve_add_nat d 1, Nat.cast_one, sub_add_cancel]
      refine hz _ ⟨div_le_div_of_nonneg_right ?_ hn.le, div_le_div_of_nonneg_right ?_ hn.le⟩ <;>
        exact_mod_cast (by omega)
  intro h0
  have : 0 < inner ℝ z (polytopeMap n d x.1) := by
    rw [polytopeMap, inner_sum]
    refine sum_pos' (fun v _ => ?_) ?_
    · by_cases hv : v ∈ (x.1.1).support
      · rw [inner_smul_right]
        exact mul_nonneg (Realization.nonneg _ _ v) (hpos v hv).le
      · rw [Finsupp.notMem_support_iff.1 hv, zero_smul, inner_zero_right]
    · obtain ⟨v, hv⟩ := hne
      refine ⟨v, mem_univ _, ?_⟩
      rw [inner_smul_right]
      exact mul_pos (Realization.pos_of_mem_support _ _ hv) (hpos v hv)
  rw [h0, inner_zero_right] at this
  exact lt_irrefl _ this

/-- The faces of `∂C_{2d}(n)` are the faces of the boundary complex of the trigonometric cyclic
polytope with vertices `γ̃_{2d}(v/n)`. -/
theorem mem_cyclicBoundary_iff_mem_boundaryCx {N d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ N + 1)
    (σ : Finset (Fin (N + 1))) :
    σ ∈ cyclicBoundary (N + 1) d ↔ σ ∈ (boundaryCx (trigCyclicPts N d)).faces := by
  rw [mem_cyclicBoundary, mem_boundaryCx_trigCyclicPts_iff hn,
    mem_boundaryCx_cyclicPts_iff_evenBlock (strictMono_cotParam N) hd hn]

/-- `polytopeMap` on `N(n, k)` as a map to `ℝ^{2d} ∖ {0}`, for `k/n < d/(d+1)`. -/
def polytopeMapNZ {n k d : ℕ} [NeZero n] (hd : 1 ≤ d) (hk : k * (d + 1) < d * n) :
    C(TopComb.Nerve.Poly (nervePre n k), {y : EuclideanSpace ℝ (Fin (2 * d)) // y ≠ 0}) :=
  ⟨fun x => ⟨polytopeMap n d x.1, polytopeMap_ne_zero hd hk x⟩,
    ((continuous_polytopeMap _ _).comp continuous_subtype_val).subtype_mk _⟩

/-- The composite `|∂C_{2d}(n)| ↪ |N(n,k)| → ℝ^{2d} ∖ {0}` is a homotopy equivalence: it is the
realization of the boundary complex of the trigonometric cyclic polytope, a homeomorphism onto the
frontier of the polytope, followed by the inclusion of the frontier. -/
theorem exists_homotopyEquiv_polytopeMapNZ_comp {N k d : ℕ} (hd : 1 ≤ d)
    (hn : 2 * d + 1 ≤ N + 1) (hk : k * (d + 1) < d * (N + 1))
    (hle : cyclicBoundary (N + 1) d ≤ nervePre (N + 1) k) :
    ∃ e : TopComb.Nerve.Poly (cyclicBoundary (N + 1) d) ≃ₕ
        {y : EuclideanSpace ℝ (Fin (2 * d)) // y ≠ 0},
      ⇑e = polytopeMapNZ hd hk ∘ polyInclusion hle := by
  set p := trigCyclicPts N d
  have hsimp := isSimplicialConfig_trigCyclicPts hn
  have h0 := zero_mem_interior_hull_trigCyclicPts hn
  have hfaces := mem_cyclicBoundary_iff_mem_boundaryCx hd hn
  let hP := polyHomeomorphSpace (cyclicBoundary (N + 1) d) (boundaryCx p) hfaces
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_bary hsimp h0
  refine ⟨hP.toHomotopyEquiv.trans e₂, funext fun x => Subtype.ext ?_⟩
  simp only [ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    Function.comp_apply, he₂]
  change bary p (hP x : Fin (N + 1) → ℝ) = polytopeMap (N + 1) d x.1
  rw [bary, coe_polyHomeomorphSpace_apply, polytopeMap]
  refine sum_congr rfl fun v _ => ?_
  simp [p, trigCyclicPts]

/-- Theorem 5.9 of arXiv:1410.4336: for `l/(l+1) < k/n < (l+1)/(l+2)` the inclusion
`∂C_{2l+2}(n) ↪ N(n,k)` of Lemma 5.8 is a homotopy equivalence. -/
theorem theorem_5_9 {n k l : ℕ} [NeZero n] (h₁ : l * n < k * (l + 1))
    (h₂ : k * (l + 2) < (l + 1) * n) :
    InclusionHomotopyEquiv (cyclicBoundary n (l + 1)) (nervePre n k) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have hn : 2 * (l + 1) + 1 ≤ N + 1 := by nlinarith
  let E := EuclideanSpace ℝ (Fin (2 * (l + 1)))
  have hsimp := isSimplicialConfig_trigCyclicPts hn
  have h0 := zero_mem_interior_hull_trigCyclicPts hn
  let ι := polyInclusion (lemma_5_8 (n := N + 1) h₁)
  have hk : k * (l + 1 + 1) < (l + 1) * (N + 1) := by nlinarith
  obtain ⟨eS⟩ := nonempty_homeomorph_sphere hsimp ⟨0, h0⟩
  obtain ⟨eX⟩ := theorem_3_6_odd (n := N + 1) l h₁ h₂
  have hX : Nonempty (TopComb.Nerve.Poly (nervePre (N + 1) k) ≃ₕ Metric.sphere (0 : E) 1) :=
    ⟨((realizationHomeomorph _).symm.toHomotopyEquiv).trans eX⟩
  have hE : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  let hP := polyHomeomorphSpace (cyclicBoundary (N + 1) (l + 1)) (boundaryCx (trigCyclicPts N
    (l + 1))) (mem_cyclicBoundary_iff_mem_boundaryCx (by omega) hn)
  obtain ⟨e, he⟩ := TopComb.exists_homotopyEquiv_of_comp hE ι (polytopeMapNZ (by omega) hk)
    ⟨(hP.trans eS).toHomotopyEquiv⟩ hX
    (exists_homotopyEquiv_polytopeMapNZ_comp (by omega) hn hk (lemma_5_8 (n := N + 1) h₁))
  exact ⟨e, fun x => by rw [show e.toFun x = ι x from congrFun he x]; rfl⟩

end NerveArcs
