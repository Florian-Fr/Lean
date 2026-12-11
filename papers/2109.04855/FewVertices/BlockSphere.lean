module

public import FewVertices.Defs
public import FewVertices.BlockProjection
public import TopComb.PLApprox.Map
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-! # Spherical realization for disjoint forbidden blocks

Centering the coordinates on each forbidden block leaves a nonzero vector on the
realization. Every face has a convex image before radial projection. If the blocks
partition the vertex set, every direction has a representative and the realization
is homeomorphic to the whole unit sphere.
-/

noncomputable section

namespace FewVertices

open Function Set NormedSpace
open TopComb hiding normalize

variable {N ν : ℕ}

/-- The realization consists of probability vectors with a zero coordinate in every block. -/
theorem mem_block_space_iff (S : Fin ν → Finset (Fin (N + 1))) {x : Fin (N + 1) → ℝ} :
    x ∈ (sigmaF (range S)).space ↔ blockSafe S x ∧ ∑ v, x v = 1 := by
  constructor
  · intro hx
    refine ⟨⟨hx.1, fun i => ?_⟩, hx.2.1⟩
    obtain ⟨v, hv, hzero⟩ := Finset.not_subset.mp (hx.2.2.2 (S i) ⟨i, rfl⟩)
    exact ⟨v, hv, notMem_supp.mp hzero⟩
  · rintro ⟨hsafe, hsum⟩
    refine ⟨hsafe.1, hsum, supp_nonempty_of_mem_Simplex ⟨hsafe.1, hsum⟩, ?_⟩
    rintro _ ⟨i, rfl⟩ hsub
    obtain ⟨v, hv, hzero⟩ := hsafe.2 i
    exact mem_supp.mp (hsub hv) hzero

private theorem radialCombination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hc : Convex ℝ C) (hzero : (0 : E) ∉ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normalize ((1 - t) • normalize x + t • normalize y) ∈ NormedSpace.normalize '' C := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr (fun eq => hzero (eq ▸ hx))
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr (fun eq => hzero (eq ▸ hy))
  let a := (1 - t) * ‖x‖⁻¹
  let b := t * ‖y‖⁻¹
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr ht.2) (inv_nonneg.mpr hnx.le)
  have hb : 0 ≤ b := mul_nonneg ht.1 (inv_nonneg.mpr hny.le)
  have hsum : 0 < a + b := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simpa [a, b] using inv_pos.mpr hnx
    · exact add_pos_of_nonneg_of_pos ha (mul_pos h (inv_pos.mpr hny))
  have hinv := inv_pos.mpr hsum
  have weights : (a + b)⁻¹ * a + (a + b)⁻¹ * b = 1 := by
    rw [← mul_add, inv_mul_cancel₀ hsum.ne']
  refine ⟨_, hc hx hy (mul_nonneg hinv.le ha) (mul_nonneg hinv.le hb) weights, ?_⟩
  rw [mul_smul _ a x, mul_smul _ b y, ← smul_add, normalize_smul_of_pos hinv]
  simp only [NormedSpace.normalize, smul_smul, a, b]

private theorem radialGeodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hc : Convex ℝ C) (hzero : (0 : E) ∉ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    normalize x ≠ -normalize y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      normalize ((1 - t) • normalize x + t • normalize y) ∈ NormedSpace.normalize '' C := by
  refine ⟨?_, fun _ ht => radialCombination hc hzero hx hy ht⟩
  intro h
  have mid := radialCombination hc hzero hx hy (t := 1/2) (by constructor <;> norm_num)
  rw [h, show (1 : ℝ) - 1/2 = 1/2 by norm_num, smul_neg, neg_add_cancel, normalize_zero_eq_zero] at mid
  obtain ⟨z, hz, hz0⟩ := mid
  exact hzero ((normalize_eq_zero_iff z).mp hz0 ▸ hz)

/-- Radial projection of the block-centered coordinates into their exact dimension. -/
def blockSphereMap (S : Fin ν → Finset (Fin (N + 1))) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) (x : Fin (N + 1) → ℝ) : Point (N + 1 - ν) :=
  normalize (blockCoordinates S hne hdisj x)

/-- Normalized block coordinates remain injective and geodesic after any injective
linear map into a real normed space. -/
theorem blockSphere_properties (S : Fin ν → Finset (Fin (N + 1)))
    (hne : ∀ i, (S i).Nonempty) (hdisj : Pairwise (Disjoint on S))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Point (N + 1 - ν) →ₗ[ℝ] E)
    (he : Injective e) :
    let K := sigmaF (range S)
    let f := fun x => normalize (e (blockCoordinates S hne hdisj x))
    ContinuousOn f K.space ∧ MapsTo f K.space (Metric.sphere 0 1) ∧ InjOn f K.space ∧
    ∀ s ∈ K.faces, ∀ p ∈ f '' face s, ∀ q ∈ f '' face s,
      p ≠ -q ∧ ∀ t ∈ Icc (0 : ℝ) 1, normalize ((1 - t) • p + t • q) ∈ f '' face s := by
  let K := sigmaF (range S)
  let L := e.comp (blockCoordinates S hne hdisj)
  have nonzero {x} (hx : x ∈ K.space) : L x ≠ 0 := by
    intro h
    obtain ⟨safe, total⟩ := (mem_block_space_iff S).mp hx
    exact blockCoordinates_ne_zero S hne hdisj safe total (he (h.trans (map_zero e).symm))
  have cont := L.continuous_of_finiteDimensional.continuousOn (s := K.space)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (cont.norm.inv₀ fun _ hx => norm_ne_zero_iff.mpr (nonzero hx)).smul cont
  · intro x hx
    simpa only [Metric.mem_sphere, dist_zero_right, L, LinearMap.comp_apply] using
      norm_normalize (nonzero hx)
  · intro x hx y hy hxy
    obtain ⟨a, ha, h⟩ := ((sameRay_iff_normalize_eq_of_ne (nonzero hx) (nonzero hy)).mpr hxy).exists_pos_right
      (nonzero hx) (nonzero hy)
    have scale := blockCoordinates_ray S hne hdisj ((mem_block_space_iff S).mp hx).1
      ((mem_block_space_iff S).mp hy).1 ha (he (h.trans (map_smul e a _).symm))
    have one : (1 : ℝ) = a := calc
      1 = ∑ v, x v := hx.2.1.symm
      _ = ∑ v, (a • y) v := by rw [scale]
      _ = a := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hy.2.1, mul_one]
    simpa only [← one, one_smul] using scale
  · rintro s hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hzero : 0 ∉ L '' face s := by
      rintro ⟨z, hz, heq⟩
      exact nonzero (K.face_subset_space hs hz) heq
    have arc := radialGeodesic ((PLApprox.convex_face s).linear_image L) hzero
      (mem_image_of_mem L hx) (mem_image_of_mem L hy)
    simpa only [Set.image_image, L, LinearMap.comp_apply] using arc

/-- The complex avoiding disjoint nonempty blocks embeds geodesically whenever the
ambient Euclidean dimension is at least the rank of the block projection. -/
theorem embeds_blocks_of_le {D : ℕ} (S : Fin ν → Finset (Fin (N + 1)))
    (hne : ∀ i, (S i).Nonempty) (hdisj : Pairwise (Disjoint on S))
    (hd : N + 1 - ν ≤ D + 1) : EmbedsGeodesically (sigmaF (range S)) D := by
  have hr : Module.finrank ℝ (Point (N + 1 - ν)) ≤ Module.finrank ℝ (Point (D + 1)) := by
    simpa using hd
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hr
  exact ⟨_, blockSphere_properties S hne hdisj e he⟩

/-- **Lemma 8, spherical embedding for disjoint blocks.** With `ν` blocks among
`N+1` labels, the sphere dimension is `N+1−ν−1`. -/
theorem embeds_blocks (S : Fin ν → Finset (Fin (N + 1))) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) :
    EmbedsGeodesically (sigmaF (range S)) (N + 1 - ν - 1) :=
  embeds_blocks_of_le S hne hdisj (by omega)

/-- In a partition of the labels, shifting each block to minimum zero provides a
preimage for every sphere point. -/
theorem blockSphere_surjOn (S : Fin ν → Finset (Fin (N + 1))) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) (hcover : ∀ v, ∃ i, v ∈ S i) :
    SurjOn (blockSphereMap S hne hdisj) (sigmaF (range S)).space (Metric.sphere 0 1) := by
  intro y hy
  have norm_one : ‖y‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hy
  have nonzero : y ≠ 0 := fun he => by simp [he] at norm_one
  obtain ⟨x, safe, total, a, ha, hxy⟩ := blockCoordinates_covers S hne hdisj hcover y nonzero
  refine ⟨x, (mem_block_space_iff S).mpr ⟨safe, total⟩, ?_⟩
  rw [blockSphereMap, hxy, normalize_smul_of_pos ha, normalize_eq_self_of_norm_eq_one norm_one]

/-- The join of the boundaries of the block simplices is the entire sphere in the
centered subspace. This includes the empty sphere when every block is a singleton. -/
def blockSphereHomeomorph (S : Fin ν → Finset (Fin (N + 1))) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) (hcover : ∀ v, ∃ i, v ∈ S i) :
    (sigmaF (range S)).space ≃ₜ Metric.sphere (0 : Point (N + 1 - ν)) 1 := by
  let K := sigmaF (range S)
  let f := blockSphereMap S hne hdisj
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp (PLApprox.isCompact_space K)
  have props := blockSphere_properties S hne hdisj (LinearMap.id (R := ℝ)) injective_id
  have bij : BijOn f K.space (Metric.sphere 0 1) :=
    ⟨props.2.1, props.2.2.1, blockSphere_surjOn S hne hdisj hcover⟩
  let equiv := Equiv.ofBijective _ bij.bijective
  have cont : Continuous equiv := props.1.domRestrict.subtype_mk _
  exact cont.homeoOfEquivCompactToT2

/-- The boundary of the simplex on `d+2` vertices is the unit `d`-sphere. -/
def boundarySphereHomeomorph (d : ℕ) :
    (sigmaF ({Finset.univ} : Set (Finset (Fin (d + 2))))).space ≃ₜ
      Metric.sphere (0 : Point (d + 1)) 1 := by
  let S : Fin 1 → Finset (Fin (d + 2)) := fun _ => Finset.univ
  have disjoint : Pairwise (Disjoint on S) := fun i j h => (h (Subsingleton.elim i j)).elim
  have cover (v : Fin (d + 2)) : ∃ i, v ∈ S i := ⟨0, Finset.mem_univ v⟩
  have image : range S = {Finset.univ} := Set.range_const
  rw [← image]
  have sphere := blockSphereHomeomorph (N := d + 1) S (fun _ => Finset.univ_nonempty) disjoint cover
  rw [show d + 1 + 1 - 1 = d + 1 by omega] at sphere
  exact sphere

open InnerProductGeometry
open scoped NNReal

/-- On the round sphere, the normalized chord between nonantipodal endpoints is
exactly the set where the angular triangle inequality is an equality. -/
theorem mem_normalizedChord_iff_angle_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q z : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hn : p ≠ -q) :
    (∃ t ∈ Icc (0 : ℝ) 1, normalize ((1 - t) • p + t • q) = z) ↔
      angle p q = angle p z + angle z q := by
  have hz0 : z ≠ 0 := fun he => by simp [he] at hz
  have nonantipodal : angle p q ≠ Real.pi := by
    intro h
    obtain ⟨_, r, hr, heq⟩ := angle_eq_pi_iff.mp h
    have norm_eq := congrArg norm heq
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_neg hr, hp, mul_one] at norm_eq
    have hr1 : r = -1 := by linarith
    exact hn (by rw [heq, hr1, neg_one_smul, neg_neg])
  rw [angle_eq_angle_add_angle_iff hz0, or_iff_right nonantipodal]
  constructor
  · rintro ⟨t, ht, rfl⟩
    let u := (1 - t) • p + t • q
    have hu : u ∈ Submodule.span ℝ≥0 {p, q} :=
      Submodule.mem_span_pair.mpr ⟨⟨1 - t, sub_nonneg.mpr ht.2⟩, ⟨t, ht.1⟩, rfl⟩
    exact (Submodule.span ℝ≥0 {p, q}).smul_mem (⟨‖u‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩ : ℝ≥0) hu
  · intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
    change (a : ℝ) • p + (b : ℝ) • q = z at hab
    have total : 0 < (a : ℝ) + (b : ℝ) := by
      by_contra! h
      have a0 : (a : ℝ) = 0 := by linarith [a.coe_nonneg, b.coe_nonneg]
      have b0 : (b : ℝ) = 0 := by linarith [a.coe_nonneg, b.coe_nonneg]
      exact hz0 (by simpa [a0, b0] using hab.symm)
    refine ⟨(b : ℝ) / (a + b : ℝ), ⟨div_nonneg b.coe_nonneg total.le,
      (div_le_one total).mpr (by linarith [a.coe_nonneg])⟩, ?_⟩
    have weight : 1 - (b : ℝ) / (a + b : ℝ) = (a + b : ℝ)⁻¹ * a := by
      field_simp
      ring
    rw [weight, div_eq_inv_mul, mul_smul _ (a : ℝ) p, mul_smul _ (b : ℝ) q, ← smul_add,
      hab, normalize_smul_of_pos (inv_pos.mpr total), normalize_eq_self_of_norm_eq_one hz]


/-- A geodesic embedding contains every point on every shortest round-sphere path
between two points of a face, expressed by equality of angular distances. -/
theorem EmbedsGeodesically.round_geodesic {D : ℕ} {K : Cx N} (h : EmbedsGeodesically K D) :
    ∃ f : (Fin (N + 1) → ℝ) → Point (D + 1),
      ContinuousOn f K.space ∧ MapsTo f K.space (Metric.sphere 0 1) ∧ InjOn f K.space ∧
      ∀ s ∈ K.faces, ∀ p ∈ f '' face s, ∀ q ∈ f '' face s, ∀ z ∈ Metric.sphere 0 1,
        angle p q = angle p z + angle z q → z ∈ f '' face s := by
  obtain ⟨f, cont, maps, inj, geodesic⟩ := h
  refine ⟨f, cont, maps, inj, ?_⟩
  intro s hs p hp q hq z hz hangle
  have unit {r : Point (D + 1)} (hr : r ∈ f '' face s) : ‖r‖ = 1 := by
    obtain ⟨x, hx, rfl⟩ := hr
    simpa only [Metric.mem_sphere, dist_zero_right] using maps (K.face_subset_space hs hx)
  have unit_z : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  obtain ⟨hne, arcs⟩ := geodesic s hs p hp q hq
  obtain ⟨t, ht, rfl⟩ := (mem_normalizedChord_iff_angle_add (unit hp) (unit hq) unit_z hne).mpr hangle
  exact arcs t ht

end FewVertices
