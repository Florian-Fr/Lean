module

public import TopComb.MassPartition.SpineHomology
public import TopComb.MassPartition.FreeVanishing
public import TopComb.TopObstruction.Higher

@[expose] public section

/-!
# Equivariant maps on the free configuration space from cohomological dimension

For Theorem 6.1 of arXiv:1502.02975 we use the vanishing of the homology of `Z_{d,k}` above
`(d − 1)k + 1`. The realization of the spine is a retract, so its simplicial homology vanishes
in the same range. Taking coefficients in every prime field gives integral cohomology
vanishing, which passes to the orbit complex by Lemma 6.4. This treats all obstructions to
the map into `S(U_k^{⊕j})` when `(d − 1)k + 1 < (2^k − 1)j`.
-/

noncomputable section

open Finset TopComb.ComplementDual TopComb.Collapse TopComb.SphereDegree Classical Pointwise

namespace TopComb.MassPartition

variable {d k : ℕ}

/-- The spine of the free configuration space has vanishing integral cohomology above
`(d − 1)k + 1`, for the claim in Section 6 of arXiv:1502.02975. -/
theorem subsingleton_spine_cohomology_of_lt (hd : 2 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d + 1)
    {X : Set (Finset (Finset (Cell d k)))} (hXK : X ⊆ chainCx (freeS d k))
    (hXd : ∀ τ ∈ X, ∀ ρ : Finset (Finset (Cell d k)), ρ.Nonempty → ρ ⊆ τ → ρ ∈ X)
    {r : (Finset (Cell d k) → ℝ) → (Finset (Cell d k) → ℝ)}
    (hrc : Continuous r) (hrm : Set.MapsTo r (Realization (chainCx (freeS d k))) (Realization X))
    (hre : ∀ p ∈ Realization X, r p = p) [LinearOrder (Vert X)] :
    ∀ i, (d - 1) * k + 1 < i →
      Subsingleton (Smith.relCohomology (toCx hXd) ⊥ ℤ Smith.intCoeff.{0} i) := by
  have : NeZero k := ⟨by omega⟩
  refine Smith.subsingleton_cohomology_int_of_modP _ _ _ fun p _ i hi => ?_
  have := subsingleton_homology_of_retract (ZMod p) (spineIncl hXd hXK)
    (spineRetr hXd hrc hrm) (spineRetr_spineIncl hXd hXK hrc hrm hre) i
    (subsingleton_homology_freeOpens_ring_of_lt hd hk hkd (ZMod p) hi)
  exact (Smith.relHomologyBotEquivSingular (ZMod p) (toCx hXd) i).toEquiv.subsingleton

/-- The equivariant map of Theorem 6.1 of arXiv:1502.02975 under the dimension bound
`(d − 1)k + 1 < (2^k − 1)j`. -/
theorem exists_wkMap_of_cohdim_lt (hd : 2 ≤ d) (hk : 3 ≤ k) (hkd : k ≤ d + 1) {j : ℕ}
    (hw : (d - 1) * k + 1 < (2 ^ k - 1) * j) :
    ∃ f : (Fin k → Examples.Sphere d) → testSpace j k, ContinuousOn f (freeConfig d k) ∧
      Set.MapsTo f (freeConfig d k) (Metric.sphere 0 1) ∧
      ∀ (g : Wk k), ∀ x ∈ freeConfig d k, f (wkAct g x) = wkTest j k g (f x) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨X, hXK, hXd, hXi, -, r, hrc, hrm, hre, hreq⟩ :=
    exists_spine (d := d) (k := k) (by omega) (by omega)
  let _ := vertAction hXi
  have := isSimplicialAction_toCx hXd hXi
  have : Smith.IsRegularAction (toCx hXd) (Wk k) :=
    Smith.isRegularAction_of_edgeCondition (edgeCondition_toCx hXK hXd hXi)
  let o₁ : LinearOrder (Vert X) := Smith.orbitLinearOrder (Wk k) (Vert X)
  let o₂ := Smith.orbitQuotientLinearOrder (Wk k) (Vert X)
  have hfree : ∀ (g : Wk k) (v : Vert X), g • v = v → g = 1 := fun g v h =>
    eq_one_of_smul_eq ((hXK v.2).2 v.1 (mem_singleton_self _)) (congrArg Subtype.val h)
  have hQ := Smith.quotient_subsingleton_cohomology_int_gt (K := toCx hXd) (L := ⊥)
    (G := Wk k) (fun _ h => h.elim) ((d - 1) * k + 1)
    (subsingleton_spine_cohomology_of_lt hd (by omega) hkd hXK hXd hrc hrm hre)
  rw [Smith.preQuotient_bot] at hQ
  rw [← finrank_testSpace] at hw
  have hn : 0 < (d - 1) * k := Nat.mul_pos (by omega) (by omega)
  obtain ⟨F, hFc, hF0, hFe⟩ := TopObstruction.exists_equivariant_ne_zero_of_subsingleton_ge
    (toCx hXd) hfree (V := testSpace j k) (by omega) (wkTest j k)
    (fun _ g => by rw [det_wkTest hk]; exact one_pos) (fun i hi => hQ i (hw.trans_le hi))
  let Φ : (Fin k → Examples.Sphere d) → testSpace j k := fun x => F (res X (r (freeMap d k x)))
  have hmem : ∀ x ∈ freeConfig d k,
      res X (r (freeMap d k x)) ∈ Realization (TopObstruction.faceSet (toCx hXd)) :=
    fun x hx => res_mem hXd (hrm (freeMap_mem hx))
  have hΦc : ContinuousOn Φ (freeConfig d k) :=
    hFc.comp ((continuous_res.comp hrc).comp_continuousOn continuousOn_freeMap) hmem
  have hΦ0 : ∀ x ∈ freeConfig d k, ‖Φ x‖ ≠ 0 := fun x hx => norm_ne_zero_iff.2 (hF0 _ (hmem x hx))
  have hΦe : ∀ (g : Wk k), ∀ x ∈ freeConfig d k, Φ (wkAct g x) = wkTest j k g (Φ x) := by
    intro g x hx
    simp only [Φ]
    rw [freeMap_wkAct, hreq, res_pAct hXi]
    exact hFe g _ (hmem x hx)
  refine ⟨fun x => ‖Φ x‖⁻¹ • Φ x, (hΦc.norm.inv₀ hΦ0).smul hΦc, fun x hx => ?_,
    fun g x hx => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hΦ0 x hx)]
  · change ‖Φ (wkAct g x)‖⁻¹ • Φ (wkAct g x) = wkTest j k g (‖Φ x‖⁻¹ • Φ x)
    rw [hΦe g x hx, norm_wkTest, map_smul]

end TopComb.MassPartition
