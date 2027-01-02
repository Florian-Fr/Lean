import SphericalRips.RipsCircleApprox
import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology

/-!
# The continuous Adamaszek–Adams theorem in homology (`prop:circle`(3))

Let `VR(S¹; r)` be the strict Vietoris–Rips complex of the circle with its geodesic metric of
circumference `2π` (`SphericalRips.RipsCircle.vrc r hr`), with the weak topology.

**Theorem** (`vrCircle_homology`, no cited input). For `l ≥ 0` and
`2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)`, `Hₖ(VR(S¹; r); ℤ) ≅ Hₖ(S^{2l+1}; ℤ)` for every `k`.

This is the homology form of Theorem 7.4 of M. Adamaszek, H. Adams, *The Vietoris–Rips complexes of
a circle*, Pacific J. Math. 290 (2017), arXiv:1503.03669, which states
`VR_<(S¹; r) ≃ S^{2l+1}` for `l/(2l+1) < r ≤ (l+1)/(2l+3)` on the circle of circumference one. In
the manuscript's notation `u_p = π(1 - 1/p)` it reads `VR(S¹; r)` has the homology of `S^p` for
`u_p < r ≤ u_{p+2}`, `p` odd (`vrCircle_homology_odd`); the manuscript uses it for
`u_p < r < u_{p+2}` in the proof of `prop:circle`(3).

The proof does not follow Adamaszek–Adams (cyclic graphs and winding fractions). It uses:
* compact supports and rounding to evenly spaced samples: every class comes from the clique
  complex `N̄(N, j)` of an evenly spaced sample in the odd regime (`exists_sample_preimage`), whose
  homotopy type `S^{2l+1}` is Theorem 8.2 of M. Adamaszek, *Clique complexes and graph powers*,
  arXiv:1410.4336 (formalized in the library, `TopComb.Nerve.Circular`);
* the moment map `F : VR(S¹; r) → S^{2l+1}` (`momentMap`), which is injective in degree `2l+1` on
  every such sample complex because it is odd (Borsuk's theorem, `sampleMoment_injective`).
Hence `F_*` is injective on `H_{2l+1}(VR(S¹; r))` with nonzero image in `H_{2l+1}(S^{2l+1}) ≅ ℤ`,
and every other reduced group vanishes.

**Consequence** (`fibre_homology_of_join`, the last step of the proof of `prop:circle`(3)). If
`VR(S¹; r) ≃ S¹ ∗ T` for a compact Hausdorff path-connected `T` (the manuscript's
`cor:rightplateau` with `T = T_p = C_N(u_p)`, proved for the circle as `CircLaw.vr_circle_join`
in `RipsCircRight`), then `T` has the integral
homology of `S^{p-2}`. The positive degrees (`fibre_homology_succ_of_join`) need only `T`
nonempty; they use the library's join homology shift
`TopComb.CriticalSphere.sphereJoinHomologySuccIso`.
-/

noncomputable section

open Set Real TopComb TopComb.Rips TopComb.Examples AbstractSimplicialComplex

namespace SphericalRips.RipsCircle

open scoped Classical

theorem sample_h₂ {N j : ℕ} (hN0 : 0 < N) : 2 * π * j / N < 2 * π * (j + 1) / N := by
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  gcongr
  linarith

instance (r : ℝ) (hr : 0 < r) : Nonempty (vrc r hr).Realization :=
  ⟨vertex (vrc r hr) (Classical.arbitrary (GeoSphere 1))⟩

/-- `Hₖ(VR(S¹; r); ℤ) = 0` for `k ≠ 0, 2l + 1`. -/
theorem subsingleton_Hz_vrCircle (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) {k : ℕ} (hk0 : k ≠ 0) (hk : k ≠ 2 * l + 1) :
    Subsingleton (Hz k (vrc r hr).Realization) := by
  have hzero : ∀ x : Hz k (vrc r hr).Realization, x = 0 := by
    intro x
    obtain ⟨N, j, hN, hN0, hl₁, hl₂, hr', h0', hrr, z, rfl⟩ :=
      exists_sample_preimage l hr h₁ hrl k x
    have : NeZero N := ⟨hN0.ne'⟩
    have := subsingleton_Hz_sampleVR l hN hl₁ hl₂ hr' h0' le_rfl (sample_h₂ hN0) hk0 hk
    rw [Subsingleton.elim z 0, map_zero]
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩

/-- `H_{2l+1}(VR(S¹; r); ℤ) ≅ ℤ`. The moment map is injective on it, with nonzero image. -/
theorem nonempty_Hz_vrCircle_top (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    Nonempty (Hz (2 * l + 1) (vrc r hr).Realization ≃ₗ[ℤ] ℤ) := by
  obtain ⟨eS⟩ := nonempty_Hz_sphere_top (2 * l)
  let F := momentMap l hr hrl
  have hinj : Function.Injective (hmap (2 * l + 1) F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨N, j, hN, hN0, hl₁, hl₂, hr', h0', hrr, z, rfl⟩ :=
      exists_sample_preimage l hr h₁ hrl (2 * l + 1) x
    have : NeZero N := ⟨hN0.ne'⟩
    have hz : hmap (2 * l + 1) (sampleMoment l N hN hr' h0' hr hrr hrl) z = 0 := by
      rw [sampleMoment, hmap_comp]
      exact hx
    have := sampleMoment_injective l hN hl₁ hl₂ hr' h0' le_rfl (sample_h₂ hN0) hr hrr hrl
    rw [← map_zero (hmap (2 * l + 1) (sampleMoment l N hN hr' h0' hr hrr hrl))] at hz
    rw [this hz, map_zero]
  have hne : ∃ x : Hz (2 * l + 1) (vrc r hr).Realization, x ≠ 0 := by
    obtain ⟨N, j, hN0, hN, -, hl₁, hl₂, hjr, -⟩ := exists_regime l h₁ hrl one_pos
    have : NeZero N := ⟨hN0.ne'⟩
    have hπ : 2 * π * (l + 1) / (2 * l + 3) < π := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [pi_pos]
    have hr' : 2 * π * j / N < π := hjr.trans_le (hrl.trans hπ.le)
    have h0' : 0 ≤ 2 * π * j / N := by positivity
    have hne := sampleMoment_hmap_ne_zero l hN hl₁ hl₂ hr' h0' le_rfl (sample_h₂ hN0) hr hjr hrl
    obtain ⟨z, hz⟩ : ∃ z, hmap (2 * l + 1) (sampleMoment l N hN hr' h0' hr hjr hrl) z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (LinearMap.ext hcon)
    refine ⟨hmap (2 * l + 1) (sampleJ N hN hr' h0' hr hjr) z, fun h0 => hz ?_⟩
    rw [sampleMoment, hmap_comp, h0, map_zero]
  exact nonempty_equiv_int_of_injective eS _ hinj hne

/-- `H₀(VR(S¹; r); ℤ) ≅ ℤ`. -/
theorem nonempty_Hz_vrCircle_zero (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) :
    Nonempty (Hz 0 (vrc r hr).Realization ≃ₗ[ℤ] ℤ) := by
  have hinj : Function.Injective (augZ (vrc r hr).Realization) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨N, j, hN, hN0, hl₁, hl₂, hr', h0', hrr, z, rfl⟩ :=
      exists_sample_preimage l hr h₁ hrl 0 x
    have : NeZero N := ⟨hN0.ne'⟩
    have := pathConnected_sampleVR l hN hl₁ hl₂ hr' h0' le_rfl (sample_h₂ hN0)
    rw [augZ_hmap] at hx
    have hz : z = 0 := (bijective_augZ _).1 (by rw [hx, map_zero])
    rw [hz, map_zero]
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, surjective_augZ _⟩⟩

/-- **The continuous Adamaszek–Adams theorem in homology** (no cited input). For
`2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)`, the strict Vietoris–Rips complex of the geodesic circle of
circumference `2π` has the integral homology of `S^{2l+1}` (Theorem 7.4 of arXiv:1503.03669). -/
theorem vrCircle_homology (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) (k : ℕ) :
    Nonempty (Hz k (vrc r hr).Realization ≃ₗ[ℤ] Hz k (Sphere (2 * l + 1))) := by
  have : PathConnectedSpace (Sphere (2 * l + 1)) := (ConnectedCover.sphere_connectivity (2 * l)).1
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨e⟩ := nonempty_Hz_vrCircle_zero l hr h₁ hrl
    obtain ⟨eS⟩ := nonempty_Hz_zero_of_pathConnected (Sphere (2 * l + 1))
    exact ⟨e.trans eS.symm⟩
  by_cases hk : k = 2 * l + 1
  · subst hk
    obtain ⟨e⟩ := nonempty_Hz_vrCircle_top l hr h₁ hrl
    obtain ⟨eS⟩ := nonempty_Hz_sphere_top (2 * l)
    exact ⟨e.trans eS.symm⟩
  have := subsingleton_Hz_vrCircle l hr h₁ hrl hk0 hk
  have := subsingleton_Hz_sphere (m := 2 * l + 1) hk0 hk
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- `vrCircle_homology` with the manuscript's scales `u_p = π(1 - 1/p)`: for odd `p` and
`u_p < r ≤ u_{p+2}`, `Hₖ(VR(S¹; r); ℤ) ≅ Hₖ(Sᵖ; ℤ)`. -/
theorem vrCircle_homology_odd {p : ℕ} (hp : Odd p) {r : ℝ} (hr : 0 < r)
    (h₁ : π * (1 - 1 / p) < r) (h₂ : r ≤ π * (1 - 1 / (p + 2))) (k : ℕ) :
    Nonempty (Hz k (vrc r hr).Realization ≃ₗ[ℤ] Hz k (Sphere p)) := by
  obtain ⟨l, rfl⟩ := hp
  have e1 : π * (1 - 1 / ((2 * l + 1 : ℕ) : ℝ)) = 2 * π * l / (2 * l + 1) := by
    push_cast; field_simp; ring
  have e2 : π * (1 - 1 / (((2 * l + 1 : ℕ) : ℝ) + 2)) = 2 * π * (l + 1) / (2 * l + 3) := by
    push_cast; field_simp; ring
  rw [e1] at h₁
  rw [e2] at h₂
  exact vrCircle_homology l hr h₁ h₂ k

/-! ### The fibre `T_p` -/

/-- Spheres: `H_{j+3}(S^{n+3}; ℤ) ≅ H_{j+1}(S^{n+1}; ℤ)`. -/
theorem nonempty_Hz_sphere_shift (n j : ℕ) :
    Nonempty (Hz (j + 3) (Sphere (n + 3)) ≃ₗ[ℤ] Hz (j + 1) (Sphere (n + 1))) := by
  by_cases hj : j = n
  · subst hj
    obtain ⟨e1⟩ := nonempty_Hz_sphere_top (j + 2)
    obtain ⟨e2⟩ := nonempty_Hz_sphere_top j
    exact ⟨e1.trans e2.symm⟩
  have := subsingleton_Hz_sphere (m := n + 3) (k := j + 3) (by omega) (by omega)
  have := subsingleton_Hz_sphere (m := n + 1) (k := j + 1) (by omega) (by omega)
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **The fibre has the homology of `S^{p-2}` in positive degrees.** Let `p = 2m + 3` and
`u_p < r ≤ u_{p+2}`. If `|VR(S¹; r)|` is homotopy equivalent to the join `S¹ ∗ T` of the circle
with a nonempty compact Hausdorff space `T`, then `H_{j+1}(T; ℤ) ≅ H_{j+1}(S^{2m+1}; ℤ)` for all
`j`. -/
theorem fibre_homology_succ_of_join (m : ℕ) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [Nonempty T]
    (e : ContinuousMap.HomotopyEquiv (vrc r hr).Realization (QuotientJoin (Sphere 1) T))
    (j : ℕ) : Nonempty (Hz (j + 1) T ≃ₗ[ℤ] Hz (j + 1) (Sphere (2 * m + 1))) := by
  have hjoin := CriticalSphere.sphereJoinHomologySuccIso (M := T) 1 j (Classical.arbitrary T)
  obtain ⟨eV⟩ := vrCircle_homology (m + 1) hr (by exact_mod_cast h₁) (by exact_mod_cast hrl)
    (j + 3)
  obtain ⟨eS⟩ := nonempty_Hz_sphere_shift (2 * m) j
  have e3 : Hz (j + 3) (Sphere (2 * (m + 1) + 1)) ≃ₗ[ℤ] Hz (j + 3) (Sphere (2 * m + 3)) :=
    LinearEquiv.refl _ _
  exact ⟨hjoin.symm.toLinearEquiv.trans ((hequiv (j + 3) e.symm).trans (eV.trans (e3.trans eS)))⟩

/-- **The fibre has the homology of `S^{p-2}`** (the consequence of the continuous
Adamaszek–Adams theorem used in `prop:circle`(3)). Let `p = 2m + 3` and `u_p < r ≤ u_{p+2}`. If
`|VR(S¹; r)| ≃ S¹ ∗ T` for a path-connected compact Hausdorff space `T` (for `T = T_p` this is the
manuscript's `cor:rightplateau`), then `Hₖ(T; ℤ) ≅ Hₖ(S^{p-2}; ℤ)` for every `k`. -/
theorem fibre_homology_of_join (m : ℕ) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 * π * (m + 1) / (2 * (m + 1) + 1) < r)
    (hrl : r ≤ 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3)) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [PathConnectedSpace T]
    (e : ContinuousMap.HomotopyEquiv (vrc r hr).Realization (QuotientJoin (Sphere 1) T))
    (k : ℕ) : Nonempty (Hz k T ≃ₗ[ℤ] Hz k (Sphere (2 * m + 1))) := by
  have : PathConnectedSpace (Sphere (2 * m + 1)) := (ConnectedCover.sphere_connectivity (2 * m)).1
  rcases k with _ | j
  · obtain ⟨e1⟩ := nonempty_Hz_zero_of_pathConnected T
    obtain ⟨e2⟩ := nonempty_Hz_zero_of_pathConnected (Sphere (2 * m + 1))
    exact ⟨e1.trans e2.symm⟩
  · exact fibre_homology_succ_of_join m hr h₁ hrl e j

end SphericalRips.RipsCircle
