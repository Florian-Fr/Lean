module

public import GHSpheres.Main

@[expose] public section

/-! # The Gromov–Hausdorff lower bound for hemisphere embeddings -/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open Metric TopComb
open scoped ENNReal

/-- Height in the last Euclidean coordinate of the sphere. -/
def sphereHeight (k : ℕ) (x : GeoSphere k) : ℝ := x.toSphere.val (Fin.last k)

@[simp] theorem sphereHeight_neg (k : ℕ) (x : GeoSphere k) : sphereHeight k (-x) = -sphereHeight k x := rfl

/-- The closed upper hemisphere with the geodesic subspace metric. -/
abbrev UpperHemisphere (k : ℕ) := {x : GeoSphere k // 0 ≤ sphereHeight k x}

/-- Fold the sphere into its closed upper hemisphere by the antipodal map. -/
def foldHemisphere {k : ℕ} (x : GeoSphere k) : UpperHemisphere k := by
  classical
  exact if hx : 0 ≤ sphereHeight k x then ⟨x,hx⟩
    else ⟨-x,by rw [sphereHeight_neg]; exact neg_nonneg.mpr (le_of_not_ge hx)⟩

private theorem foldHemisphere_eq {k : ℕ} {x : GeoSphere k} (hx : 0 ≤ sphereHeight k x) :
    (foldHemisphere x).val = x := by simp [foldHemisphere,hx]

private def upperSection (k : ℕ) : Set (GeoSphere k) := upperFundamentalDomain Neg.neg (sphereHeight k)

private theorem upperSection_flip {k : ℕ} (x : GeoSphere k) : -x ∈ upperSection k ↔ x ∉ upperSection k :=
  flip_mem_upperFundamentalDomain neg_neg geo_neg_ne_self (sphereHeight_neg k) x

/-- Reflect an arbitrary map from a space containing the hemisphere. Its
distortion on the selected half is bounded by the original map's distortion. -/
theorem exists_odd_map_from_hemisphere {k : ℕ} {Y W : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace W]
    (j : UpperHemisphere k → Y) (hj : Isometry j) (σ : W → W) (hs : Function.Involutive σ)
    (hW : ∀ x y, dist x (σ y) = Real.pi - dist x y) (g : Y → W) :
    ∃ f : GeoSphere k → W, (∀ x, f (-x) = σ (f x)) ∧ mapEDistortion f ≤ mapEDistortion g := by
  let f₀ : GeoSphere k → W := g ∘ j ∘ foldHemisphere
  refine ⟨helmetOn Neg.neg σ (upperSection k) f₀, helmetOn_equivariant neg_neg hs upperSection_flip f₀, ?_⟩
  apply helmetOn_distortion_le upperSection_flip GeoSphere.dist_neg_right hW
  intro x hx y hy
  have hd : dist (j (foldHemisphere x)) (j (foldHemisphere y)) = dist x y := by
    rw [hj.dist_eq]
    change dist (foldHemisphere x).val (foldHemisphere y).val = _
    rw [foldHemisphere_eq (mem_upperFundamentalDomain_nonneg hx),
      foldHemisphere_eq (mem_upperFundamentalDomain_nonneg hy)]
  simpa only [hd, f₀, Function.comp_apply] using
    edist_dist_le_mapEDistortion g (j (foldHemisphere x)) (j (foldHemisphere y))

/-- The first inequality of Theorem 4.3 when the first space has a specified
antipodal action compatible with its spherical embedding. -/
theorem modelScale_le_two_corrDist_of_hemisphere {n k : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (M : Rips.Model n X) (hm : ∀ x y, Rips.θ (M.v x) (M.v y) = dist x y)
    (j : UpperHemisphere k → Y) (hj : Isometry j) :
    ENNReal.ofReal (criticalScale M k) ≤ 2 * correspondenceEGHDist X Y := by
  apply le_two_corrDist
  intro R hR
  classical
  let g : Y → X := fun y => (hR.exists_left y).choose
  have hg (y : Y) : (g y,y) ∈ R := (hR.exists_left y).choose_spec
  have hcom (x y : X) : dist x (M.s y) = Real.pi - dist x y := by
    rw [← hm x (M.s y), M.equiv, Rips.neg_right, hm]
  obtain ⟨f, hf, hb⟩ := exists_odd_map_from_hemisphere j hj M.s M.ss hcom g
  exact (criticalScale_le_mapEDistortion M hm f hf).trans
    (hb.trans (mapEDistortion_le_of_graph g hg))

/-- Both inequalities of Theorem 4.3, for a first space realized by an
antipodally invariant spherical model. -/
theorem thm43_of_antipodal_model {n k : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (M : Rips.Model n X) (hm : ∀ x y, Rips.θ (M.v x) (M.v y) = dist x y)
    (j : UpperHemisphere k → Y) (hj : Isometry j) :
    ENNReal.ofReal (cnk n k) ≤ ENNReal.ofReal (criticalScale M k) ∧
      ENNReal.ofReal (criticalScale M k) ≤ 2 * correspondenceEGHDist X Y := by
  refine ⟨ENNReal.ofReal_le_ofReal ?_, modelScale_le_two_corrDist_of_hemisphere M hm j hj⟩
  exact criticalScale_mono_model M (Rips.whole n) M.v M.equiv (fun _ _ => le_rfl) k

/-- The endpoint bound of Theorem 4.3 under its two printed embedding
hypotheses. The first space can be an arbitrary metric subspace of the sphere. -/
theorem thm43_endpoint {n k : ℕ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (i : X → GeoSphere n) (hi : Isometry i) (j : UpperHemisphere k → Y) (hj : Isometry j) :
    ENNReal.ofReal (cnk n k) ≤ 2 * correspondenceEGHDist X Y := by
  apply le_two_corrDist
  intro R hR
  classical
  let g : Y → X := fun y => (hR.exists_left y).choose
  have hg (y : Y) : (g y,y) ∈ R := (hR.exists_left y).choose_spec
  have hgi : mapEDistortion (i ∘ g) ≤ edistortion R := by
    apply mapEDistortion_le_iff.mpr
    intro y z
    rw [Function.comp_apply,Function.comp_apply, hi.dist_eq, edist_comm]
    exact edist_dist_le_edistortion (hg y) (hg z)
  obtain ⟨f, hf, hb⟩ := exists_odd_map_from_hemisphere j hj Neg.neg neg_neg GeoSphere.dist_neg_right (i ∘ g)
  exact (cnk_le_mapEDistortion f hf).trans (hb.trans hgi)

/-- The same endpoint with the real correspondence distance for bounded spaces. -/
theorem thm43_bounded {n k : ℕ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y]
    (i : X → GeoSphere n) (hi : Isometry i) (j : UpperHemisphere k → Y) (hj : Isometry j) :
    cnk n k ≤ 2 * (correspondenceEGHDist X Y).toReal := by
  have h := thm43_endpoint i hi j hj
  have hfin : 2 * correspondenceEGHDist X Y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top correspondenceEGHDist_ne_top
  have ht := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_ofReal (cnk_nonneg n k), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at ht
  exact ht

/-- On compact spaces the endpoint is stated directly in Mathlib's real
Gromov–Hausdorff distance. The correspondence formulation also applies to
the noncompact bounded spaces in the printed theorem. -/
theorem thm43_ghDist {n k : ℕ} {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (i : X → GeoSphere n) (hi : Isometry i) (j : UpperHemisphere k → Y) (hj : Isometry j) :
    cnk n k ≤ 2 * GromovHausdorff.ghDist X Y := by
  have h := thm43_endpoint i hi j hj
  rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (show 0 ≤ GromovHausdorff.ghDist X Y from dist_nonneg))).mp h

end GHSpheres
