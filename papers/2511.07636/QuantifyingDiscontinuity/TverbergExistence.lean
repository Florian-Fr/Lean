module

public import QuantifyingDiscontinuity.CriticalScale
public import TopComb.AKS.DeletedProduct

@[expose] public section

/-!
# Equivariant maps for `r` not a prime power

The existence direction of Proposition 4.7 and the last sentence of Lemma 4.8 of
arXiv:2511.07636, for `d ≥ 2`. If `r` is not a prime power, the deleted product of `Δ_N` admits
an `𝔖_r`-map to `(ℝ²)^r` minus the diagonal (`TopComb.AKS.exists_srMap_X_offDiag_of_not_isPrimePow`,
from the Avvakumov–Karasev–Skopenkov theorem); centering lands in `W_r^{⊕2} ∖ 0 ⊆ W_r^{⊕d} ∖ 0`,
and radial projection gives an `𝔖_r`-map to `S(W_r^{⊕d})`. Composed with Dirac masses, it is an
`𝔖_r`-map into the metric thickening at scale `0`.
-/

noncomputable section

open Set TopComb TopComb.Discontinuity

namespace QuantifyingDiscontinuity

/-- The sum-zero vector of an `𝔖_r`-map `f` to `W_r^{⊕d} ∖ 0` given in the library's
coordinates. -/
def sumZeroOfIsSrMap {r d N k : ℕ} {f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hf : IsSrMap tupAct tupAct (X r N k) (Wne r d) f) (x : X r N k) : SumZero r d :=
  ⟨(tupleCoords r d).symm (f x.1), mem_SumZero.mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact (hf.2.1 x.2).1)⟩

section SumZeroOfIsSrMap

variable {r d N k : ℕ} {f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
  (hf : IsSrMap tupAct tupAct (X r N k) (Wne r d) f)

theorem tupleCoords_sumZeroOfIsSrMap (x : X r N k) :
    tupleCoords r d (sumZeroOfIsSrMap hf x : EuclideanSpace ℝ (Fin r × Fin d)) = f x.1 :=
  LinearEquiv.apply_symm_apply _ _

theorem sumZeroOfIsSrMap_ne_zero (x : X r N k) : sumZeroOfIsSrMap hf x ≠ 0 := by
  intro h
  apply (hf.2.1 x.2).2
  rw [← tupleCoords_sumZeroOfIsSrMap hf x, h]
  exact map_zero _

theorem continuous_sumZeroOfIsSrMap : Continuous (sumZeroOfIsSrMap hf) :=
  ((continuous_tupleCoords_symm r d).comp
    (hf.1.comp_continuous continuous_subtype_val fun x => x.2)).subtype_mk _

theorem sumZeroOfIsSrMap_perm (π : Equiv.Perm (Fin r)) (x : X r N k) :
    sumZeroOfIsSrMap hf (deletedPerm π x) = SumZero.isometry π (sumZeroOfIsSrMap hf x) := by
  apply Subtype.ext
  apply (tupleCoords r d).injective
  rw [tupleCoords_sumZeroOfIsSrMap, SumZero.isometry_coe, tupleCoords_rowIsometry,
    tupleCoords_sumZeroOfIsSrMap, deletedPerm_val, hf.2.2 π x.1 x.2]

end SumZeroOfIsSrMap

/-- An `𝔖_r`-map from a deleted product to `W_r^{⊕d} ∖ 0`, in the library's coordinates, gives
an equivariant map to the angular unit sphere of the sum-zero representation. -/
theorem exists_equivariant_angular_of_isSrMap {r d N k : ℕ}
    {f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hf : IsSrMap tupAct tupAct (X r N k) (Wne r d) f) :
    ∃ g : C(X r N k, AngSphere (SumZero r d)),
      ∀ π x, (g (deletedPerm π x) : SumZero r d) = SumZero.isometry π (g x) := by
  have h1 : Continuous fun x : X r N k =>
      (⟨sumZeroOfIsSrMap hf x, sumZeroOfIsSrMap_ne_zero hf x⟩ : {v : SumZero r d // v ≠ 0}) :=
    (continuous_sumZeroOfIsSrMap hf).subtype_mk _
  have hc : Continuous fun x : X r N k =>
      AngSphere.normalize (sumZeroOfIsSrMap hf x) (sumZeroOfIsSrMap_ne_zero hf x) :=
    Continuous.comp (g := fun v : {v : SumZero r d // v ≠ 0} => AngSphere.normalize v.1 v.2)
      (f := fun x : X r N k =>
        (⟨sumZeroOfIsSrMap hf x, sumZeroOfIsSrMap_ne_zero hf x⟩ : {v : SumZero r d // v ≠ 0}))
      AngSphere.continuous_normalize h1
  refine ⟨⟨_, hc⟩, fun π x => ?_⟩
  change ‖sumZeroOfIsSrMap hf (deletedPerm π x)‖⁻¹ • sumZeroOfIsSrMap hf (deletedPerm π x) =
    SumZero.isometry π (‖sumZeroOfIsSrMap hf x‖⁻¹ • sumZeroOfIsSrMap hf x)
  rw [sumZeroOfIsSrMap_perm, (SumZero.isometry π).norm_map, (SumZero.isometry π).map_smul]

/-- Proposition 4.7 of arXiv:2511.07636, the existence direction for `d ≥ 2`: if `r ≥ 2` is not
a prime power, there is an `𝔖_r`-map `Conf_r^Δ(Δ_N) → S(W_r^{⊕d})` with `N = (r - 1)(d + 1)`. -/
theorem proposition_4_7_exists {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hnp : ¬ IsPrimePow r) :
    ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
        Metric.sphere (0 : SumZero r d) 1),
      ∀ π x, (g (deletedPerm π x) : SumZero r d) = SumZero.isometry π (g x) := by
  obtain ⟨f, hf⟩ := AKS.exists_srMap_X_Wne_of_not_isPrimePow hr hnp hd
    ((r - 1) * (d + 1)) ((r - 1) * (d + 1))
  obtain ⟨g, hg⟩ := exists_equivariant_angular_of_isSrMap hf
  exact ⟨⟨fun x => (g x).toSphere, AngSphere.homeomorph.continuous.comp g.continuous⟩, hg⟩

/-- Proposition 4.7 of arXiv:2511.07636 for `d ≥ 2`: with `N = (r - 1)(d + 1)`, there is an
`𝔖_r`-map `Conf_r^Δ(Δ_N) → S(W_r^{⊕d})` if and only if `r` is not a prime power. -/
theorem proposition_4_7_iff {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) :
    (∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
        Metric.sphere (0 : SumZero r d) 1),
      ∀ π x, (g (deletedPerm π x) : SumZero r d) = SumZero.isometry π (g x)) ↔
      ¬ IsPrimePow r :=
  ⟨fun h hpp => proposition_4_7 hpp (by omega) h, proposition_4_7_exists hr hd⟩

/-- Lemma 4.8 of arXiv:2511.07636, the last sentence, for `d ≥ 2`: if `r ≥ 2` is not a prime
power, the least scale `ρ ≥ 0` admitting an `𝔖_r`-map `Conf_r^Δ(Δ_N) → VR^m(S(W_r^{⊕d}); ρ)` is
`0`; the map at scale `0` is the composite of an `𝔖_r`-map to `S(W_r^{⊕d})` with Dirac masses. -/
theorem lemma_4_8_not_isPrimePow {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hnp : ¬ IsPrimePow r) :
    IsLeast {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
          MetricThickening (AngSphere (SumZero r d)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} 0 := by
  obtain ⟨f, hf⟩ := AKS.exists_srMap_X_Wne_of_not_isPrimePow hr hnp hd
    ((r - 1) * (d + 1)) ((r - 1) * (d + 1))
  obtain ⟨g, hg⟩ := exists_equivariant_angular_of_isSrMap hf
  refine ⟨⟨le_rfl, ⟨fun x => MetricThickening.dirac le_rfl (g x),
    (MetricThickening.isometry_dirac le_rfl).continuous.comp g.continuous⟩, fun π x => ?_⟩,
    fun _ hρ => hρ.1⟩
  have hgx : g (deletedPerm π x) =
      AngSphere.map (SumZero.isometry π).toLinearIsometry (g x) := by
    apply AngSphere.ext
    exact hg π x
  apply MetricThickening.ext
  simp only [ContinuousMap.coe_mk, thickeningPerm, MetricThickening.weights_map,
    MetricThickening.weights_dirac, Finsupp.mapDomain_single, hgx]

/-- Lemma 4.8 of arXiv:2511.07636, the last sentence, for `d ≥ 2`, in the form of
`lemma_4_8_two`: if `r ≥ 2` is not a prime power, the infimum of the scales is `0`. -/
theorem lemma_4_8_not_isPrimePow_sInf {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hnp : ¬ IsPrimePow r) :
    sInf {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
          MetricThickening (AngSphere (SumZero r d)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} = 0 :=
  (lemma_4_8_not_isPrimePow hr hd hnp).csInf_eq

end QuantifyingDiscontinuity
