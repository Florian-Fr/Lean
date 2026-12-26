module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Spheres that are cut by an equator

Let `S^j` be the unit sphere of `ℝ^{j+1}`. A subset `C` of a space is a sphere of dimension `j` if
it is homeomorphic to `S^j`. It is *cut* by a sign function `g` if the homeomorphism can be chosen
such that `g` corresponds to the sign of the last coordinate. The zeros of `g` in `C` are then a
subsphere that is embedded as the equator is embedded in `S^j`, and the sets `g ≥ 0` and `g ≤ 0` are
its two closed sides.

## Main declarations

* `TopComb.PseudosphereArrangements.IsTopSphere`, `TopComb.PseudosphereArrangements.IsCut`.
* `IsCut.eventually_eq`, `IsCut.frequently_eq`: the open sides are open, and every point of the
  equator is a limit of points of both sides.
* `IsCut.exists_isPreconnected`: near a point of the equator an open side is connected.
* `IsCut.isPreconnected_side`: the open sides are connected.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

/-- The unit sphere of `ℝ^{j+1}`. -/
abbrev UnitSphere (j : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1

variable {X : Type*} [TopologicalSpace X] {C : Set X} {j : ℕ} {g : X → SignType} {s : SignType}
  {x : X}

/-- The subset `C` is homeomorphic to the unit sphere of `ℝ^{j+1}`. -/
def IsTopSphere (j : ℕ) (C : Set X) : Prop := Nonempty (UnitSphere j ≃ₜ C)

/-- The subset `C` is homeomorphic to the unit sphere of `ℝ^{j+1}` such that `g` corresponds to the
sign of the last coordinate. -/
def IsCut (j : ℕ) (C : Set X) (g : X → SignType) : Prop :=
  ∃ f : UnitSphere j ≃ₜ C, ∀ x, g (f x) = SignType.sign (x.1 (Fin.last j))

theorem IsCut.isTopSphere (h : IsCut j C g) : IsTopSphere j C := ⟨h.choose⟩

theorem IsTopSphere.nonempty (h : IsTopSphere j C) : C.Nonempty := by
  obtain ⟨e⟩ := h
  obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (j + 1))))
    (r := 1)).2 zero_le_one |>.coe_sort
  exact ⟨e p, (e p).2⟩

theorem IsTopSphere.isCompact (h : IsTopSphere j C) : IsCompact C := by
  obtain ⟨e⟩ := h
  exact isCompact_iff_compactSpace.2 e.compactSpace

theorem IsCut.congr {g' : X → SignType} (h : IsCut j C g) (hg : ∀ x ∈ C, g x = g' x) :
    IsCut j C g' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x => (hg _ (f x).2).symm.trans (hf x)⟩

/-! ### The standard sphere -/

private theorem convex_side (hs : s ≠ 0) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin (j + 1)) | SignType.sign (v (Fin.last j)) = s} := by
  let l : EuclideanSpace ℝ (Fin (j + 1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j) : EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] ℝ)
  rcases s.trichotomy with rfl | rfl | rfl
  · simp only [sign_eq_neg_one_iff]
    exact convex_halfSpace_lt l.isLinear 0
  · exact absurd rfl hs
  · simp only [sign_eq_one_iff]
    exact convex_halfSpace_gt l.isLinear 0

private theorem ne_zero_of_side (hs : s ≠ 0) {v : EuclideanSpace ℝ (Fin (j + 1))}
    (hv : SignType.sign (v (Fin.last j)) = s) : v ≠ 0 := by
  rintro rfl
  exact hs (by simpa using hv.symm)

private theorem sign_normalize {v : EuclideanSpace ℝ (Fin (j + 1))} (hv : v ≠ 0) :
    SignType.sign ((‖v‖⁻¹ • v) (Fin.last j)) = SignType.sign (v (Fin.last j)) := by
  have h : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  rw [PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos h, one_mul]

private theorem isPreconnected_image {W : Set (EuclideanSpace ℝ (Fin (j + 1)))} (hW : Convex ℝ W)
    (hs : s ≠ 0) : IsPreconnected {x : UnitSphere j | ∃ v ∈ W, SignType.sign (v (Fin.last j)) = s ∧
      ‖v‖⁻¹ • v = x.1} := by
  have h1 := (hW.inter (convex_side (j := j) hs)).isPreconnected
  have h2 : ContinuousOn (fun v : EuclideanSpace ℝ (Fin (j + 1)) => ‖v‖⁻¹ • v)
      (W ∩ {v | SignType.sign (v (Fin.last j)) = s}) :=
    (continuousOn_id.norm.inv₀ fun v hv => norm_ne_zero_iff.2
      (ne_zero_of_side hs (mem_inter_iff _ _ _ |>.1 hv).2)).smul
      continuousOn_id
  have h3 := h1.image _ h2
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert h3 using 1
  ext y
  constructor
  · rintro ⟨x, ⟨v, hv, hvs, hvx⟩, rfl⟩
    exact ⟨v, ⟨hv, hvs⟩, hvx⟩
  · rintro ⟨v, ⟨hv, hvs⟩, rfl⟩
    refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, ⟨v, hv, hvs, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne_zero_of_side hs hvs))]

private theorem norm_coe (x : UnitSphere j) : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

private theorem isPreconnected_side_sphere (hs : s ≠ 0) :
    IsPreconnected {x : UnitSphere j | SignType.sign (x.1 (Fin.last j)) = s} := by
  convert isPreconnected_image (j := j) convex_univ hs using 1
  ext x
  constructor
  · exact fun hx => ⟨x.1, mem_univ _, hx, by rw [norm_coe, inv_one, one_smul]⟩
  · rintro ⟨v, -, hv, hvx⟩
    rw [mem_ofPred_eq, ← hvx, sign_normalize (ne_zero_of_side hs hv), hv]

private theorem exists_isPreconnected_sphere (hs : s ≠ 0) (x : UnitSphere j)
    {U : Set (UnitSphere j)} (hU : U ∈ 𝓝 x) : ∃ K ⊆ U, IsPreconnected K ∧
      (∀ y ∈ K, SignType.sign (y.1 (Fin.last j)) = s) ∧
      ∀ᶠ y in 𝓝 x, SignType.sign (y.1 (Fin.last j)) = s → y ∈ K := by
  obtain ⟨V, hV, hVU⟩ := mem_nhds_induced _ _ _ |>.1 hU
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_coe]; exact one_ne_zero)
  have hc : ContinuousAt (fun v : EuclideanSpace ℝ (Fin (j + 1)) => ‖v‖⁻¹ • v) x.1 :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx0)).smul continuousAt_id
  have h1 : (fun v : EuclideanSpace ℝ (Fin (j + 1)) => ‖v‖⁻¹ • v) ⁻¹' V ∈ 𝓝 x.1 := by
    refine hc ?_
    beta_reduce
    rwa [norm_coe, inv_one, one_smul]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨_, ?_, isPreconnected_image (convex_ball x.1 ε) hs, ?_, ?_⟩
  · rintro y ⟨v, hv, -, hvy⟩
    refine hVU ?_
    rw [mem_preimage, ← hvy]
    exact hball hv
  · rintro y ⟨v, -, hv, hvy⟩
    rw [← hvy, sign_normalize (ne_zero_of_side hs hv), hv]
  · filter_upwards [continuous_subtype_val.continuousAt (ball_mem_nhds x.1 hε)] with y hy hys
    exact ⟨y.1, hy, hys, by rw [norm_coe, inv_one, one_smul]⟩

private theorem frequently_sphere (hs : s ≠ 0) (x : UnitSphere j) (hx : x.1 (Fin.last j) = 0) :
    ∃ᶠ y in 𝓝 x, SignType.sign (y.1 (Fin.last j)) = s := by
  let a : ℝ := ((s : ℤ) : ℝ)
  have ha : SignType.sign a = s := by
    rcases s.trichotomy with rfl | rfl | rfl
    · simp [a]
    · exact absurd rfl hs
    · simp [a]
  let c : ℝ → EuclideanSpace ℝ (Fin (j + 1)) := fun t =>
    x.1 + (t * a) • EuclideanSpace.single (Fin.last j) (1 : ℝ)
  have hcl : ∀ t, c t (Fin.last j) = t * a := fun t => by simp [c, hx]
  have hc : ContinuousAt (fun t => ‖c t‖⁻¹ • c t) 0 := by
    have h0 : Continuous c := by fun_prop
    refine (h0.continuousAt.norm.inv₀ ?_).smul h0.continuousAt
    simp [c]
  have hc0 : ‖c 0‖⁻¹ • c 0 = x.1 := by simp [c]
  intro hcon
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced _ _ _).1 hcon
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖c t‖⁻¹ • c t ∈ V := hc (by simpa only [hc0] using hV)
  obtain ⟨t, htV, ht⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hts : SignType.sign (c t (Fin.last j)) = s := by
    rw [hcl, sign_mul, sign_pos ht, one_mul, ha]
  have hne := ne_zero_of_side hs hts
  refine hVU (a := ⟨‖c t‖⁻¹ • c t, ?_⟩) htV ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · exact (sign_normalize hne).trans hts

/-! ### Sets that are cut -/

private theorem map_nhds (f : UnitSphere j ≃ₜ C) (y : UnitSphere j) :
    map (fun z => (f z : X)) (𝓝 y) = 𝓝[C] (f y : X) := by
  rw [nhdsWithin_eq_map_subtype_coe (f y).2, ← f.map_nhds_eq y, Filter.map_map]
  rfl

/-- The open sides of a cut are open. -/
theorem IsCut.eventually_eq (h : IsCut j C g) (hx : x ∈ C) (hg : g x ≠ 0) :
    ∀ᶠ y in 𝓝[C] x, g y = g x := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
  obtain rfl : (f y : X) = x := congrArg Subtype.val hy
  rw [← map_nhds, eventually_map]
  simp only [hf] at hg ⊢
  have hc : Continuous fun z : UnitSphere j => z.1 (Fin.last j) := by fun_prop
  rcases lt_trichotomy (y.1 (Fin.last j)) 0 with h | h | h
  · filter_upwards [hc.continuousAt.eventually_lt_const h] with z hz
    rw [sign_neg hz, sign_neg h]
  · exact absurd (by rw [h, sign_zero]) hg
  · filter_upwards [hc.continuousAt.eventually_const_lt h] with z hz
    rw [sign_pos hz, sign_pos h]

/-- Every point of the equator is a limit of points of both open sides. -/
theorem IsCut.frequently_eq (h : IsCut j C g) (hx : x ∈ C) (hg : g x = 0) (hs : s ≠ 0) :
    ∃ᶠ y in 𝓝[C] x, g y = s := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
  obtain rfl : (f y : X) = x := congrArg Subtype.val hy
  rw [← map_nhds, frequently_map]
  simp only [hf] at hg ⊢
  exact frequently_sphere hs y (sign_eq_zero_iff.1 hg)

/-- Near a point of the equator an open side is connected. -/
theorem IsCut.exists_isPreconnected (h : IsCut j C g) (hx : x ∈ C) (hs : s ≠ 0) {U : Set X}
    (hU : U ∈ 𝓝[C] x) : ∃ K ⊆ U, IsPreconnected K ∧ (∀ y ∈ K, y ∈ C ∧ g y = s) ∧
      ∀ᶠ y in 𝓝[C] x, g y = s → y ∈ K := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
  obtain rfl : (f y : X) = x := congrArg Subtype.val hy
  rw [← map_nhds, mem_map] at hU
  obtain ⟨K, hKU, hK, hKs, hKN⟩ := exists_isPreconnected_sphere hs y hU
  have hc : Continuous fun z => (f z : X) := continuous_subtype_val.comp f.continuous
  refine ⟨(fun z => (f z : X)) '' K, image_subset_iff.2 hKU, hK.image _ hc.continuousOn, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(f z).2, (hf z).trans (hKs z hz)⟩
  · rw [← map_nhds, eventually_map]
    filter_upwards [hKN] with z hz hzs
    exact ⟨z, hz ((hf z).symm.trans hzs), rfl⟩

private theorem IsCut.image_eq (f : UnitSphere j ≃ₜ C)
    (hf : ∀ x, g (f x) = SignType.sign (x.1 (Fin.last j))) (s : SignType) :
    (fun z => (f z : X)) '' {z | SignType.sign (z.1 (Fin.last j)) = s} = {x ∈ C | g x = s} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(f z).2, (hf z).trans hz⟩
  · rintro ⟨hx, hxs⟩
    obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
    obtain rfl : (f y : X) = x := congrArg Subtype.val hy
    exact ⟨y, (hf y).symm.trans hxs, rfl⟩

/-- The open sides are connected. -/
theorem IsCut.isPreconnected_side (h : IsCut j C g) (hs : s ≠ 0) :
    IsPreconnected {x ∈ C | g x = s} := by
  obtain ⟨f, hf⟩ := h
  rw [← IsCut.image_eq f hf]
  exact (isPreconnected_side_sphere hs).image _
    (continuous_subtype_val.comp f.continuous).continuousOn

/-- Both open sides are nonempty. -/
theorem IsCut.exists_eq (h : IsCut j C g) (hs : s ≠ 0) : ∃ x ∈ C, g x = s := by
  obtain ⟨f, hf⟩ := h
  let a : ℝ := ((s : ℤ) : ℝ)
  have ha : SignType.sign a = s ∧ ‖a‖ = 1 := by
    rcases s.trichotomy with rfl | rfl | rfl
    · simp [a]
    · exact absurd rfl hs
    · simp [a]
  let p : UnitSphere j := ⟨EuclideanSpace.single (Fin.last j) a, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, ha.2]⟩
  exact ⟨f p, (f p).2, by rw [hf]; simp [p, ha.1]⟩

end TopComb.PseudosphereArrangements
