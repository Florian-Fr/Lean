module

public import TopComb.Cuttings.GenericCuttings
public import TopComb.Cuttings.HyperplaneCuttings

@[expose] public section

/-!
# The cutting lemma

**For every `d` there is a constant `K`, such that every finite family of `n` hyperplanes in a space
of dimension `d` has for every `r ≥ 1` a `1/r`-cutting with at most `K r ^ d` members**, which have
disjoint interiors. There is no condition of general position, and hyperplanes may be repeated.

For a family in general position a cutting of a large simplex follows from the bottom-vertex
triangulations of random samples, see `TopComb.Cuttings.exists_generic_cutting`. An arbitrary family
is a limit of families in general position, and the simplices grow to the whole space. The
half-spaces of the members of the cuttings are given by forms of norm `1`, so a subsequence
converges, and the limits form a cutting.

* `TopComb.Cuttings.exists_isCutting`: **the cutting lemma**, for hyperplanes given by affine forms.
* `TopComb.Cuttings.exists_isCutting_affineSubspace`: the same for affine subspaces of codimension
  one.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 4.5.3 and Theorem 6.5.3.
* B. Chazelle, J. Friedman, *A deterministic view of random sampling and its use in geometry*,
  Combinatorica 10 (1990).
-/

noncomputable section

open Module Filter Topology

universe u v

namespace TopComb.Cuttings

open AffineArrangement

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine form with the linear part `p.1` and the constant term `p.2`. -/
def formOfPair (p : (E →L[ℝ] ℝ) × ℝ) : E →ᵃ[ℝ] ℝ :=
  p.1.toLinearMap.toAffineMap + AffineMap.const ℝ E p.2

theorem formOfPair_apply (p : (E →L[ℝ] ℝ) × ℝ) (x : E) : formOfPair p x = p.1 x + p.2 := rfl

theorem continuous_formOfPair (x : E) : Continuous fun p : (E →L[ℝ] ℝ) × ℝ => formOfPair p x := by
  simp only [formOfPair_apply]
  fun_prop

theorem exists_formOfPair_ne_zero {p : (E →L[ℝ] ℝ) × ℝ} (hp : p ≠ 0) :
    ∃ x, formOfPair p x ≠ 0 := by
  by_contra! h
  have h2 : p.2 = 0 := by simpa [formOfPair_apply] using h 0
  refine hp (Prod.ext (ContinuousLinearMap.ext fun x => ?_) h2)
  simpa [formOfPair_apply, h2] using h x

variable [FiniteDimensional ℝ E]

/-- A form that does not vanish everywhere is a positive multiple of a form of norm `1`. -/
theorem exists_norm_eq_one {g : E →ᵃ[ℝ] ℝ} (hg : ∃ x, g x ≠ 0) :
    ∃ p : (E →L[ℝ] ℝ) × ℝ, ‖p‖ = 1 ∧ ∃ c > 0, ∀ x, formOfPair p x = c * g x := by
  let p : (E →L[ℝ] ℝ) × ℝ := (LinearMap.toContinuousLinearMap g.linear, g 0)
  have hp : ∀ x, formOfPair p x = g x := fun x => by
    rw [formOfPair_apply]
    change g.linear x + g 0 = g x
    have h := linear_sub g x 0
    rw [sub_zero] at h
    linarith
  have hp0 : p ≠ 0 := by
    rintro h
    obtain ⟨x, hx⟩ := hg
    rw [← hp, h] at hx
    exact hx (by simp [formOfPair_apply])
  refine ⟨‖p‖⁻¹ • p, ?_, ‖p‖⁻¹, inv_pos.2 (norm_pos_iff.2 hp0), fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
  · rw [← hp, formOfPair_apply, formOfPair_apply]
    simp [mul_add]

/-- A finite family of at most `N` simplices with disjoint interiors, described by `N (d + 1)` forms
of norm `1`. -/
private theorem exists_forms (ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)) {N : ℕ}
    (hN : ℱ.card ≤ N) (hdis : (ℱ : Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
      fun f => interior (convexHull ℝ (Set.range f))) :
    ∃ q : Fin N → Fin (finrank ℝ E + 1) → (E →L[ℝ] ℝ) × ℝ, (∀ k i, ‖q k i‖ = 1) ∧
      (∀ f ∈ ℱ, ∃ k, convexHull ℝ (Set.range f) = {x | ∀ i, 0 ≤ formOfPair (q k i) x}) ∧
      (∀ k, {x | ∀ i, 0 < formOfPair (q k i) x} = ∅ ∨
        ∃ f ∈ ℱ, {x | ∀ i, 0 < formOfPair (q k i) x} = interior (convexHull ℝ (Set.range f))) ∧
      ∀ k l, k ≠ l → Disjoint {x | ∀ i, 0 < formOfPair (q k i) x}
        {x | ∀ i, 0 < formOfPair (q l i) x} := by
  classical
  obtain ⟨e⟩ : Nonempty (ℱ ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
  have hcoord : ∀ (f : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) i, ∃ x, f.coord i x ≠ 0 :=
    fun f i => ⟨f i, by simp⟩
  choose p hp1 c hc hp using fun (f : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) i =>
    exists_norm_eq_one (hcoord f i)
  let q : Fin N → Fin (finrank ℝ E + 1) → (E →L[ℝ] ℝ) × ℝ := fun k i =>
    if h : ∃ f, e f = k then p h.choose.1 i else (0, -1)
  have hq : ∀ f : ℱ, q (e f) = p f.1 := fun f => by
    have h : ∃ f', e f' = e f := ⟨f, rfl⟩
    funext i
    simp only [q, h, dite_true]
    rw [e.injective h.choose_spec]
  have hq' : ∀ k, (∀ f, e f ≠ k) → ∀ i, q k i = (0, -1) := fun k hk i => by
    simp [q, hk]
  have hint : ∀ f : ℱ, {x | ∀ i, 0 < formOfPair (q (e f) i) x} =
      interior (convexHull ℝ (Set.range f.1)) := fun f => by
    rw [f.1.interior_convexHull, hq]
    ext x
    refine forall_congr' fun i => ?_
    rw [hp]
    exact mul_pos_iff_of_pos_left (hc _ _)
  have hempty : ∀ k, (∀ f, e f ≠ k) → {x | ∀ i, 0 < formOfPair (q k i) x} = ∅ := fun k hk => by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := hx 0
    rw [hq' k hk, formOfPair_apply] at h1
    norm_num at h1
  refine ⟨q, fun k i => ?_, fun f hf => ⟨e ⟨f, hf⟩, ?_⟩, fun k => ?_, fun k l hkl => ?_⟩
  · by_cases h : ∃ f, e f = k
    · obtain ⟨f, rfl⟩ := h
      rw [hq]
      exact hp1 _ _
    · push Not at h
      rw [hq' k h]
      simp [Prod.norm_def]
  · rw [hq, f.convexHull_eq_nonneg_coord]
    ext x
    refine forall_congr' fun i => ?_
    rw [hp]
    exact (mul_nonneg_iff_of_pos_left (hc _ _)).symm
  · by_cases h : ∃ f, e f = k
    · obtain ⟨f, rfl⟩ := h
      exact Or.inr ⟨f.1, f.2, hint f⟩
    · push Not at h
      exact Or.inl (hempty k h)
  · by_cases h : ∃ f, e f = k
    · by_cases h' : ∃ f, e f = l
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        rw [hint, hint]
        exact hdis f.2 f'.2 fun h => hkl (by rw [Subtype.ext h])
      · push Not at h'
        rw [hempty l h']
        exact Set.disjoint_empty _
    · push Not at h
      rw [hempty k h]
      exact Set.empty_disjoint _

/-- **The cutting lemma** (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 6.5.3): there is a
constant `K` that depends only on `d`, such that every finite family of hyperplanes `h i = 0`,
`i ∈ V`, in a space of dimension `d` has for every `r ≥ 1` a `1/r`-cutting with at most `K r ^ d`
members, which have disjoint interiors. The hyperplanes may be repeated. -/
theorem exists_isCutting (d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = d → ∀ {ι : Type v} (h : ι → E →ᵃ[ℝ] ℝ) (V : Finset ι),
      (∀ i ∈ V, ∃ x, h i x ≠ 0) → ∀ r : ℝ, 1 ≤ r → ∃ 𝒞 : Finset (Set E),
        IsCutting (fun i => {x | h i x = 0}) V r 𝒞 ∧ (𝒞.card : ℝ) ≤ K * r ^ d ∧
          (𝒞 : Set (Set E)).PairwiseDisjoint interior := by
  classical
  obtain ⟨K, hK, H⟩ := exists_generic_cutting.{u, v} d
  refine ⟨K, hK, ?_⟩
  intro E _ _ _ hd ι h V hV r hr
  obtain ⟨g, W, hev⟩ := H hd fun a : V => h a
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hev)
  let s : ℕ → ℝ := fun n => ((n₀ + n : ℕ) : ℝ)
  have hs : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id)
  let N : ℕ := ⌊K * r ^ d⌋₊
  -- the cuttings of the simplices
  have h1 : ∀ n, ∃ q : Fin N → Fin (finrank ℝ E + 1) → (E →L[ℝ] ℝ) × ℝ, (∀ k i, ‖q k i‖ = 1) ∧
      (∀ x, (∀ j, 0 ≤ s n + W j x) → ∃ k, ∀ i, 0 ≤ formOfPair (q k i) x) ∧
      (∀ k l, k ≠ l → Disjoint {x | ∀ i, 0 < formOfPair (q k i) x}
        {x | ∀ i, 0 < formOfPair (q l i) x}) ∧
      ∀ k, ((Finset.univ.filter fun a : V => ∃ x, s n * h a x + g a x = 0 ∧
        ∀ i, 0 < formOfPair (q k i) x).card : ℝ) ≤ V.card / r := by
    intro n
    obtain ⟨ℱ, h2, h3, h4, h5⟩ := hn₀ (n₀ + n) (Nat.le_add_right _ _) r hr
    obtain ⟨q, h6, h7, h8, h9⟩ := exists_forms ℱ (Nat.le_floor h2) h5
    refine ⟨q, h6, fun x hx => ?_, h9, fun k => ?_⟩
    · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 (h3 hx)
      obtain ⟨k, hk⟩ := h7 f hf
      rw [hk] at hxf
      exact ⟨k, hxf⟩
    · rcases h8 k with h10 | ⟨f, hf, h10⟩
      · have h11 : (Finset.univ.filter fun a : V => ∃ x, s n * h a x + g a x = 0 ∧
            ∀ i, 0 < formOfPair (q k i) x) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun a _ => ?_
          rintro ⟨x, -, hx⟩
          exact (h10.subset hx : x ∈ (∅ : Set E))
        rw [h11, Finset.card_empty, Nat.cast_zero]
        positivity
      · have h11 := h4 f hf
        rw [Fintype.card_coe] at h11
        refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) h11
        obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter_univ a).1 ha
        exact mem_meetingInterior.2 ⟨Finset.mem_univ a, x, hx, h10.subset hx'⟩
  choose q hq1 hq2 hq3 hq4 using h1
  -- a convergent subsequence
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : Fin N => isCompact_univ_pi
    fun _ : Fin (finrank ℝ E + 1) => isCompact_sphere (0 : (E →L[ℝ] ℝ) × ℝ) 1).tendsto_subseq
    (x := q) fun n k _ i _ => mem_sphere_zero_iff_norm.2 (hq1 n k i)
  have hp0 : ∀ k i, p k i ≠ 0 := fun k i h0 => by
    have h2 := mem_sphere_zero_iff_norm.1 (hp k trivial i trivial)
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  have hval : ∀ k i x, Tendsto (fun n => formOfPair (q (φ n) k i) x) atTop
      (𝓝 (formOfPair (p k i) x)) := fun k i x =>
    ((continuous_formOfPair x).tendsto _).comp
      ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hlim) k)) i)
  have hsφ : Tendsto (s ∘ φ) atTop atTop := hs.comp hφ.tendsto_atTop
  let C : Fin N → Set E := fun k => {x | ∀ i, 0 ≤ formOfPair (p k i) x}
  have hC : ∀ k, interior (C k) = {x | ∀ i, 0 < formOfPair (p k i) x} := fun k =>
    interior_setOf_nonneg fun i => exists_formOfPair_ne_zero (hp0 k i)
  -- interior points of the limits are interior points of the simplices
  have hint : ∀ k x, x ∈ interior (C k) →
      ∀ᶠ n in atTop, ∀ i, 0 < formOfPair (q (φ n) k i) x := fun k x hx => by
    rw [hC] at hx
    exact eventually_all.2 fun i => (hval k i x).eventually_const_lt (hx i)
  -- the limits cover the space
  have hcov : ∀ x, ∃ k, x ∈ C k := by
    intro x
    have h2 : ∀ᶠ n in atTop, ∃ k, ∀ i, 0 ≤ formOfPair (q (φ n) k i) x := by
      have h3 : ∀ᶠ n in atTop, ∀ j, 0 ≤ s (φ n) + W j x := eventually_all.2 fun j =>
        (tendsto_atTop_add_const_right _ _ hsφ).eventually_ge_atTop 0
      exact h3.mono fun n hn => hq2 (φ n) x hn
    obtain ⟨k, hk⟩ := frequently_exists.1 h2.frequently
    exact ⟨k, fun i => ge_of_tendsto_of_frequently (hval k i x) (hk.mono fun n hn => hn i)⟩
  have hdis : ∀ k l, k ≠ l → Disjoint (interior (C k)) (interior (C l)) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨n, h2, h3⟩ := ((hint k x hx).and (hint l x hx')).exists
    exact Set.disjoint_left.1 (hq3 (φ n) k l hkl) h2 h3
  -- the hyperplanes that meet the interior of a limit
  have hcard : ∀ k, ((meetingInterior (fun i => {x | h i x = 0}) V (C k)).card : ℝ) ≤
      V.card / r := by
    intro k
    have h2 : ∀ᶠ n in atTop, ∀ a : V, ({x | h a x = 0} ∩ interior (C k)).Nonempty →
        ∃ x, s (φ n) * h a x + g a x = 0 ∧ ∀ i, 0 < formOfPair (q (φ n) k i) x := by
      refine eventually_all.2 fun a => ?_
      by_cases ha : ({x | h a x = 0} ∩ interior (C k)).Nonempty
      swap
      · exact .of_forall fun n hn => absurd hn ha
      obtain ⟨x, hx0, hx⟩ := ha
      have hx0 : h a x = 0 := hx0
      obtain ⟨u, hu⟩ := exists_linear_pos (hV a a.2) hx0
      -- points on both sides of the hyperplane
      have h3 : ∀ w : E, ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ interior (C k) := fun w => by
        have hc : Continuous fun t : ℝ => x + t • w := by fun_prop
        refine nhdsWithin_le_nhds (hc.tendsto 0 |>.eventually_mem ?_)
        simpa using isOpen_interior.mem_nhds hx
      obtain ⟨t, ⟨h4, h5⟩, ht⟩ := ((h3 u).and (h3 (-u)) |>.and self_mem_nhdsWithin).exists
      have ht : 0 < t := ht
      have h6 : 0 < h a (x + t • u) := by
        rw [map_add_smul, hx0, zero_add]
        exact mul_pos ht hu
      have h7 : h a (x + t • -u) < 0 := by
        rw [map_add_smul, hx0, zero_add, map_neg]
        nlinarith [mul_pos ht hu]
      have h8 : ∀ᶠ n in atTop, 0 < s (φ n) * h a (x + t • u) + g a (x + t • u) :=
        (tendsto_atTop_add_const_right _ _ (hsφ.atTop_mul_const h6)).eventually_gt_atTop 0
      have h9 : ∀ᶠ n in atTop, s (φ n) * h a (x + t • -u) + g a (x + t • -u) < 0 :=
        (tendsto_atBot_add_const_right _ _ (hsφ.atTop_mul_const_of_neg h7)).eventually_lt_atBot 0
      filter_upwards [h8, h9, hint k _ h4, hint k _ h5] with n h8 h9 h10 h11 _
      have h12 := convex_setOf_pos fun i => formOfPair (q (φ n) k i)
      have h13 : Continuous fun x => s (φ n) * h a x + g a x :=
        (continuous_const.mul (h a).continuous_of_finiteDimensional).add
          (g a).continuous_of_finiteDimensional
      obtain ⟨z, hz, hz0⟩ := h12.isPreconnected.intermediate_value h11 h10 h13.continuousOn
        ⟨h9.le, h8.le⟩
      exact ⟨z, hz0, hz⟩
    obtain ⟨n, hn⟩ := h2.exists
    refine le_trans (Nat.cast_le.2 ?_) (hq4 (φ n) k)
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V))]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨hiV, hi⟩ := mem_meetingInterior.1 hi
    exact Finset.mem_map.2 ⟨⟨i, hiV⟩, (Finset.mem_filter_univ _).2 (hn ⟨i, hiV⟩ hi), rfl⟩
  -- the limits with interior points
  refine ⟨(Finset.univ.filter fun k => (interior (C k)).Nonempty).image C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hΔ
    exact ⟨fun i => formOfPair (p k i), rfl⟩
  · intro Δ hΔ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hΔ
    exact (Finset.mem_filter_univ k).1 hk
  · intro x
    have h2 := subset_biUnion_of_interior_nonempty (X := (Set.univ : Set E)) (by simp)
      Finset.univ (F := C) (fun k _ => isClosed_setOf_nonneg _) fun x _ => by
        obtain ⟨k, hk⟩ := hcov x
        exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, hk⟩
    obtain ⟨k, ⟨-, hk⟩, hxk⟩ := Set.mem_iUnion₂.1 (h2 (Set.mem_univ x))
    exact ⟨C k, Finset.mem_image_of_mem C ((Finset.mem_filter_univ k).2 hk), hxk⟩
  · intro Δ hΔ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hΔ
    exact hcard k
  · have h2 : ((Finset.univ.filter fun k => (interior (C k)).Nonempty).image C).card ≤ N :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin N))
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
  · intro Δ hΔ Δ' hΔ' hne
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hΔ
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hΔ'
    exact hdis k l fun h => hne (by rw [h])

/-- An affine subspace of codimension one is the zero set of an affine form. -/
theorem exists_eq_setOf_eq_zero (H : AffineSubspace ℝ E) (hne : (H : Set E).Nonempty)
    (hH : finrank ℝ H.direction + 1 = finrank ℝ E) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∃ x, g x ≠ 0) ∧ (H : Set E) = {x | g x = 0} := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨φ, hφ, hker⟩ : ∃ φ : E →ₗ[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ = H.direction := by
    have h1 : H.direction < ⊤ := lt_top_iff_ne_top.2 fun h => by
      rw [h, finrank_top] at hH
      omega
    obtain ⟨φ, hφ, hle⟩ := H.direction.exists_le_ker_of_lt_top h1
    refine ⟨φ, hφ, (Submodule.eq_of_le_of_finrank_le hle ?_).symm⟩
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    have h3 : 0 < finrank ℝ (LinearMap.range φ) := by
      have : Nontrivial (LinearMap.range φ) := by
        rwa [Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]
      exact finrank_pos
    omega
  have hval : ∀ x, (φ.toAffineMap - AffineMap.const ℝ E (φ p)) x = φ (x - p) := fun x => by
    rw [map_sub]
    rfl
  refine ⟨φ.toAffineMap - AffineMap.const ℝ E (φ p), ?_, ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
      by_contra! h
      exact hφ (LinearMap.ext h)
    exact ⟨u + p, by rwa [hval, add_sub_cancel_right]⟩
  · ext x
    change x ∈ H ↔ _ = 0
    rw [hval, ← LinearMap.mem_ker, hker, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp,
      vsub_eq_sub]

/-- **The cutting lemma for affine subspaces of codimension one** (J. Matoušek, *Lectures on
Discrete Geometry*, Theorem 6.5.3). -/
theorem exists_isCutting_affineSubspace (d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = d → ∀ {ι : Type v} (H : ι → AffineSubspace ℝ E) (V : Finset ι),
      (∀ i ∈ V, (H i : Set E).Nonempty ∧ finrank ℝ (H i).direction + 1 = d) →
      ∀ r : ℝ, 1 ≤ r → ∃ 𝒞 : Finset (Set E), IsCutting (fun i => (H i : Set E)) V r 𝒞 ∧
        (𝒞.card : ℝ) ≤ K * r ^ d ∧ (𝒞 : Set (Set E)).PairwiseDisjoint interior := by
  classical
  obtain ⟨K, hK, h⟩ := exists_isCutting.{u, v} d
  refine ⟨K, hK, ?_⟩
  intro E _ _ _ hd ι H V hV r hr
  have h1 : ∀ i, ∃ g : E →ᵃ[ℝ] ℝ, i ∈ V → (∃ x, g x ≠ 0) ∧ (H i : Set E) = {x | g x = 0} := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨g, hg⟩ := exists_eq_setOf_eq_zero (H i) (hV i hi).1 ((hV i hi).2.trans hd.symm)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using h1
  obtain ⟨𝒞, h2, h3⟩ := h hd g V (fun i hi => (hg i hi).1) r hr
  refine ⟨𝒞, ⟨h2.1, h2.2, h2.3, fun Δ hΔ => ?_⟩, h3⟩
  have h4 : meetingInterior (fun i => (H i : Set E)) V Δ =
      meetingInterior (fun i => {x | g i x = 0}) V Δ := by
    ext i
    simp only [mem_meetingInterior]
    exact and_congr_right fun hi => by rw [(hg i hi).2]
  rw [h4]
  exact h2.4 Δ hΔ

end TopComb.Cuttings
