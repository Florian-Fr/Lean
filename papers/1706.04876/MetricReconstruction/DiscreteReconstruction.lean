module

public import MetricReconstruction.Basic

@[expose] public section

/-!
# Reconstruction of uniformly separated metric spaces

At scales below the separation of the target, a small-distortion correspondence partitions
the approximating space into clusters. The Rips faces lie within those clusters, and each
cluster has diameter below the scale. Pushing forward along the cluster map and choosing
one representative per cluster gives a homotopy equivalence on metric thickenings.
This treats the uniformly separated case of the reconstruction in Corollary 6.8.
-/

noncomputable section

open Metric TopComb
open scoped ContinuousMap

namespace MetricReconstruction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A correspondence reconstructs the uniformly separated space `X` from a Rips
thickening of `Y` when its distortion is below the scale and the scale plus the
distortion bound is at most the separation of `X`. -/
theorem vietorisRips_thickening_homotopyEquiv_of_separation
    {a r ε : ℝ} (hsep : ∀ x x' : X, x ≠ x' → a ≤ dist x x')
    (hε : 0 < ε) (hεr : ε ≤ r) (hra : r + ε ≤ a)
    {S : Set (X × Y)} (hS : IsCorrespondence S) (hSε : edistortion S < ENNReal.ofReal ε)
    {K : PreAbstractSimplicialComplex Y}
    (hKlt : vietorisRipsLt Y r ≤ K) (hKle : K ≤ vietorisRipsLe Y r) :
    Nonempty (ComplexThickening K ≃ₕ X) := by
  classical
  have hb {x x' : X} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans_lt hSε
  choose f hf using hS.exists_right
  choose g hg using hS.exists_left
  have hcluster {x x' : X} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S)
      (hd : dist y y' ≤ r) : x = x' := by
    by_contra hne
    linarith [(abs_lt.mp (hb h₁ h₂)).2, hsep x x' hne]
  have hnear {x : X} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x, y') ∈ S) :
      dist y y' < r := by
    have h := (abs_lt.mp (hb h₁ h₂)).1
    rw [dist_self] at h
    linarith
  have hgf (x : X) : g (f x) = x :=
    hcluster (hg (f x)) (hf x) (by simpa using hε.le.trans hεr)
  have hglip : LipschitzWith 2 g := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    by_cases h : g y = g y'
    · simp [h]
    have hd : r < dist y y' := lt_of_not_ge fun hd => h (hcluster (hg y) (hg y') hd)
    change dist (g y) (g y') ≤ 2 * dist y y'
    linarith [(abs_lt.mp (hb (hg y) (hg y'))).2]
  have hflip : LipschitzWith 2 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    by_cases h : x = x'
    · simp [h]
    change dist (f x) (f x') ≤ 2 * dist x x'
    linarith [(abs_lt.mp (hb (hf x) (hf x'))).1, hsep x x' h]
  have hface : ∀ σ ∈ K, σ.image g ∈ vietorisRipsLe X 0 := by
    intro σ hσK
    have hσ : σ ∈ vietorisRipsLe Y r := hKle hσK
    refine ⟨hσ.1.image _, ?_⟩
    intro x hx x' hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hx'
    rw [hcluster (hg y) (hg y') (hσ.2 y hy y' hy'), dist_self]
  let e := vietorisRipsLeZeroIsometryEquiv (X := X)
  let p : C(ComplexThickening K, X) := ⟨e.symm ∘ ComplexThickening.map g hface,
    e.symm.isometry.continuous.comp (ComplexThickening.lipschitzWith_map hglip hface).continuous⟩
  have hsingle (y : Y) : ({y} : Finset Y) ∈ K :=
    hKlt (singleton_mem_vietorisRipsLt (hε.trans_le hεr) y)
  let i : C(X, ComplexThickening K) := ⟨ComplexThickening.diracMap hsingle ∘ f,
    (ComplexThickening.isometry_diracMap hsingle).continuous.comp hflip.continuous⟩
  have hpi : p.comp i = ContinuousMap.id X := by
    ext x
    apply e.injective
    rw [ContinuousMap.comp_apply, ContinuousMap.id_apply]
    change e (e.symm (ComplexThickening.map g hface (i x))) = e x
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change FiniteProbability.map g (FiniteProbability.dirac (f x)) = FiniteProbability.dirac x
    rw [FiniteProbability.map_dirac, hgf]
  have hpx (μ : ComplexThickening K) {y : Y} (hy : y ∈ μ.1.weights.support) : g y = p μ := by
    have he : e (p μ) = ComplexThickening.map g hface μ := e.apply_symm_apply _
    have hgy : g y ∈ (e (p μ)).1.weights.support := by
      rw [he]
      change g y ∈ (FiniteProbability.map g μ.1).weights.support
      rw [FiniteProbability.support_map]
      exact Finset.mem_image_of_mem _ hy
    change g y ∈ (FiniteProbability.dirac (p μ)).weights.support at hgy
    rwa [FiniteProbability.support_dirac, Finset.mem_singleton] at hgy
  have hmix (z : unitInterval × ComplexThickening K) :
      (FiniteProbability.mix z.1 z.2.1 (i (p z.2)).1).weights.support ∈ K := by
    have hsub : (FiniteProbability.mix z.1 z.2.1 (i (p z.2)).1).weights.support ⊆
        z.2.1.weights.support ∪ {f (p z.2)} := by
      intro y hy
      have h := FiniteProbability.support_mix_subset z.1 z.2.1 (i (p z.2)).1 hy
      change y ∈ (z.2.1.weights.support : Set Y) ∪
        ((FiniteProbability.dirac (f (p z.2))).weights.support : Set Y) at h
      simpa [FiniteProbability.support_dirac] using h
    refine hKlt ⟨(FiniteProbability.mix _ _ _).support_nonempty, fun y hy y' hy' => ?_⟩
    have hmem {w : Y} (hw : w ∈ z.2.1.weights.support ∪ {f (p z.2)}) : (p z.2, w) ∈ S := by
      rcases Finset.mem_union.mp hw with hw | hw
      · rw [← hpx z.2 hw]
        exact hg w
      · rw [Finset.mem_singleton.mp hw]
        exact hf _
    exact hnear (hmem (hsub hy)) (hmem (hsub hy'))
  let H : ContinuousMap.Homotopy (ContinuousMap.id _) (i.comp p) :=
    { toFun := fun z => ⟨FiniteProbability.mix z.1 z.2.1 (i (p z.2)).1, hmix z⟩
      continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
        continuous_snd ((i.continuous.comp p.continuous).comp continuous_snd) hmix
      map_zero_left := fun μ => Subtype.ext (FiniteProbability.mix_zero _ _)
      map_one_left := fun μ => Subtype.ext (FiniteProbability.mix_one _ _) }
  exact ⟨⟨p, i, ⟨H.symm⟩, by rw [hpi]⟩⟩

/-- At a scale strictly between zero and the separation of `X`, every metric space
sufficiently close to `X` has Rips thickenings homotopy equivalent to `X`. -/
theorem vietorisRips_thickening_homotopyEquiv_of_correspondenceEGHDist_lt
    {a r : ℝ} (hsep : ∀ x x' : X, x ≠ x' → a ≤ dist x x') (hr : 0 < r) (hra : r < a)
    (hGH : 2 * correspondenceEGHDist X Y < ENNReal.ofReal (min r (a - r)))
    {K : PreAbstractSimplicialComplex Y}
    (hKlt : vietorisRipsLt Y r ≤ K) (hKle : K ≤ vietorisRipsLe Y r) :
    Nonempty (ComplexThickening K ≃ₕ X) := by
  let ε := min r (a - r)
  have hinf : (⨅ (S : Set (X × Y)) (_ : IsCorrespondence S), edistortion S) <
      ENNReal.ofReal ε := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hGH
  obtain ⟨S, hS⟩ := iInf_lt_iff.mp hinf
  obtain ⟨hc, hd⟩ := iInf_lt_iff.mp hS
  exact vietorisRips_thickening_homotopyEquiv_of_separation hsep
    (lt_min hr (sub_pos.mpr hra)) (min_le_left _ _)
    (by linarith [min_le_right r (a - r)]) hc hd hKlt hKle

/-- The finite-target case of the homotopy reconstruction in Corollary 6.8. -/
theorem finiteTarget_vietorisRips_thickening_reconstruction [Finite X] :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → r < a →
      ∀ (Z : Type*) [MetricSpace Z],
        2 * correspondenceEGHDist X Z < ENNReal.ofReal (min r (a - r)) →
        Nonempty (ComplexThickening (vietorisRipsLt Z r) ≃ₕ X) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Z r) ≃ₕ X) := by
  classical
  let := Fintype.ofFinite X
  let pairs := (Finset.univ : Finset (X × X)).filter fun p => p.1 ≠ p.2
  let distances := insert (1 : ℝ) (pairs.image fun p => dist p.1 p.2)
  have hn : distances.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hpos : ∀ d ∈ distances, 0 < d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact zero_lt_one
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_filter.mp hp).2
  let a := distances.min' hn
  have ha (x x' : X) (hne : x ≠ x') : a ≤ dist x x' :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, x'), hne⟩)))
  refine ⟨a, hpos _ (Finset.min'_mem _ _), fun r hr hra Z _ hGH => ?_⟩
  have hle : vietorisRipsLt Z r ≤ vietorisRipsLe Z r :=
    fun _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).le⟩
  exact ⟨vietorisRips_thickening_homotopyEquiv_of_correspondenceEGHDist_lt ha hr hra hGH le_rfl hle,
    vietorisRips_thickening_homotopyEquiv_of_correspondenceEGHDist_lt ha hr hra hGH hle le_rfl⟩

end MetricReconstruction
