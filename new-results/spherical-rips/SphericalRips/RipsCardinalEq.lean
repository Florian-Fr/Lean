import SphericalRips.RipsGap
import SphericalRips.RipsArea

/-!
# The equality case of the cardinality theorem (Theorem `thm:cardinal`)

Manuscript, Theorem `thm:cardinal`: "Let `p ≥ 3` be odd. The stressed support of a
stationary configuration on `S²` of diameter at most `r_p` has at most `p + 1` points, and at
most `p` points if the diameter is less than `r_p`. It has `p + 1` points exactly when it is
congruent to the regular `p`-gon pyramid."

The module `RipsArea` proves the bound from purely arithmetic partition data
(`PolarAreaPartition`). Here the statements are about actual positively stressed sets
(`IsStressedSet`, e.g. the stressed support of any stationary configuration,
`isStressedSet_stressedSupport`), and the unformalized geometric step is isolated as the named
proposition `HasPolarPartition`: every positively stressed set on `S²` in the band
`1/3 ≤ a < 1/2` has a polar area partition (Katz's count of `2q - 2` tight pairs, the polar
face triangulation with its solid angles, and the separation estimate (MW4)).

* `card_le_of_stressedSet`: the bound of Theorem `thm:cardinal` for positively stressed sets.
* `partition_eq_of_card`: if `q = p + 1`, then `a = a_p` and every apex angle is `2π/p` or
  `π - π/p` (the first step of the equality case).
* `cardinal_eq_three`: `p = 3`, unconditionally: a positively stressed set of four points on
  `S²` in the band is the regular tetrahedron (the `3`-gon pyramid), at `a = 1/3`.
* `cardinal_eq_five`: `p = 5`: six points at `a ≤ a_5` form the regular pentagonal pyramid,
  given `HasPolarPartition` (for `a = a_5`) and the equality clause `PentagonEquality 1` of
  Theorem `thm:pent` (a theorem, `pentagonEquality`). The unconditional form is
  `cardinal_eq_five_s2` (`RipsFinal`), from `stressedSet_six_s2` (`RipsUniqueBridge`) and the
  regular simplex at `a = 1/3`.
* `pyramid_isStressedSet`: conversely the regular `p`-gon pyramid is a positively stressed set
  of `p + 1` points at `a_p`.

The case `p ≥ 7` of the equality is proved elsewhere: `cardinal_eq_of_tiling`
(`RipsSpecCardinal`) and, unconditionally, `cardinal_eq_pyramid_uncond` (`RipsKatzProofUncond`).
-/

noncomputable section

open Finset Module Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Rows of the stress and tight degrees -/

section Rows

variable {m : ℕ} {S : Finset (Eu m)} {α : ℝ}

/-- In the band, every point of a positively stressed set has at least `m = d` tight neighbours
(manuscript, end of §`subsec:critical`). -/
theorem IsStressedSet.tight_degree (hS : IsStressedSet S α) (hα : 0 < α)
    (hk : α * ((m : ℝ) - 1) < 1) {v : Eu m} (hv : v ∈ S) :
    m ≤ (S.filter (fun u => u ≠ v ∧ ⟪v, u⟫ = -α)).card := by
  classical
  obtain ⟨-, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  have hN : NoSmall id S := noSmall_of_pairBound hunit hα.le hk hpair
  have hd := hWdeg v hv
  set h := ∑ l ∈ S, W v l with hh
  set q : Eu m → ℝ := fun u => (W v u + if u = v then α * h else 0) / ((1 + α) * h) with hq
  have hD : 0 < (1 + α) * h := by positivity
  have hWout : ∀ u, u ∉ S → W v u = 0 := fun u hu => by
    by_contra h'; exact hu (hWt v u h').1
  have hWvv : W v v = 0 := by by_contra h'; exact (hWt v v h').2.1 rfl
  have hqbal : IsBal id S q := by
    refine ⟨fun u => div_nonneg (add_nonneg (hW0 v u) (by split_ifs <;> positivity)) hD.le,
      fun u hu => ?_, ?_, ?_⟩
    · have huv : u ≠ v := fun e => hu (e ▸ hv)
      simp [hq, hWout u hu, huv]
    · simp only [hq, ← sum_div, sum_add_distrib, sum_ite_eq', hv, ↓reduceIte]
      rw [div_eq_one_iff_eq hD.ne']; ring
    · simp only [hq, id, div_eq_inv_mul, ← smul_smul, ← smul_sum, add_smul, sum_add_distrib,
        ite_smul, zero_smul, sum_ite_eq', hv, ↓reduceIte, hWeq v hv]
      rw [← add_smul]; simp
  have hsub : spt S q ⊆ insert v (S.filter (fun u => u ≠ v ∧ ⟪v, u⟫ = -α)) := by
    intro u hu
    obtain ⟨huS, hq0⟩ := mem_spt.mp hu
    by_cases huv : u = v
    · rw [huv]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨huS, huv, ?_⟩)
      have : W v u ≠ 0 := by
        intro h0; apply hq0; simp [hq, h0, huv]
      exact (hWt v u this).2.2
  have h1 := hN q hqbal
  have h2 := card_le_card hsub
  have h3 := card_insert_le v (S.filter (fun u => u ≠ v ∧ ⟪v, u⟫ = -α))
  omega

/-- A positively stressed set of `m + 1` points in the band has all pairs tight. -/
theorem IsStressedSet.all_tight (hS : IsStressedSet S α) (hα : 0 < α)
    (hk : α * ((m : ℝ) - 1) < 1) (hcard : S.card = m + 1) :
    ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ⟪v, u⟫ = -α := by
  classical
  intro v hv u hu hvu
  have hdeg := hS.tight_degree hα hk hv
  have hsub : S.filter (fun u => u ≠ v ∧ ⟪v, u⟫ = -α) ⊆ S.erase v :=
    fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.1, (mem_filter.mp hw).1⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv, hcard]; omega)
  have : u ∈ S.filter (fun u => u ≠ v ∧ ⟪v, u⟫ = -α) := by
    rw [heq]; exact mem_erase.mpr ⟨Ne.symm hvu, hu⟩
  exact (mem_filter.mp this).2.2

/-- `m + 1` unit vectors with all pairs at `-α` carrying a balanced vector have `α m = 1`. -/
theorem alpha_mul_of_all_tight (hunit : ∀ v ∈ S, ‖v‖ = 1) (hcard : S.card = m + 1)
    (htight : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ⟪v, u⟫ = -α) {p : Eu m → ℝ}
    (hp : IsBal id S p) : α * m = 1 := by
  classical
  have hrow : ∀ i ∈ S, p i * (1 + α) = α := by
    intro i hi
    have h0 : ⟪i, ∑ j ∈ S, p j • j⟫ = 0 := by
      have := hp.2.2.2; simp only [id] at this; rw [this, inner_zero_right]
    rw [inner_sum, ← add_sum_erase S _ hi] at h0
    have e1 : ⟪i, p i • i⟫ = p i := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hunit i hi]; ring
    have e2 : ∑ j ∈ S.erase i, ⟪i, p j • j⟫ = ∑ j ∈ S.erase i, p j * (-α) :=
      sum_congr rfl fun j hj => by
        rw [real_inner_smul_right, htight i hi j (mem_of_mem_erase hj)
          (Ne.symm (ne_of_mem_erase hj))]
    rw [e1, e2, ← sum_mul] at h0
    have e3 : ∑ j ∈ S.erase i, p j = 1 - p i := by
      rw [← hp.2.2.1, ← add_sum_erase S _ hi]; ring
    rw [e3] at h0; linarith
  have : ∑ i ∈ S, p i * (1 + α) = (m + 1) * α := by
    rw [sum_congr rfl hrow, sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  rw [← sum_mul, hp.2.2.1] at this
  linarith

/-- A positively stressed set has a balanced vector. -/
theorem IsStressedSet.exists_bal (hS : IsStressedSet S α) (hα : 0 < α) :
    ∃ p, IsBal id S p := by
  classical
  obtain ⟨⟨v, hv⟩, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  have hd := hWdeg v hv
  set h := ∑ l ∈ S, W v l
  have hD : 0 < (1 + α) * h := by positivity
  have hWout : ∀ u, u ∉ S → W v u = 0 := fun u hu => by
    by_contra h'; exact hu (hWt v u h').1
  refine ⟨fun u => (W v u + if u = v then α * h else 0) / ((1 + α) * h),
    fun u => div_nonneg (add_nonneg (hW0 v u) (by split_ifs <;> positivity)) hD.le,
    fun u hu => ?_, ?_, ?_⟩
  · have huv : u ≠ v := fun e => hu (e ▸ hv)
    simp [hWout u hu, huv]
  · simp only [← sum_div, sum_add_distrib, sum_ite_eq', hv, ↓reduceIte]
    rw [div_eq_one_iff_eq hD.ne']; ring
  · simp only [id, div_eq_inv_mul, ← smul_smul, ← smul_sum, add_smul, sum_add_distrib,
      ite_smul, zero_smul, sum_ite_eq', hv, ↓reduceIte, hWeq v hv]
    rw [← add_smul]; simp

end Rows

/-! ## The pyramids as positively stressed sets -/

section Pyramids

variable {p : ℕ}

theorem stressedSupport_eq_image {m : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu m)
    (w : ι → ι → ℝ) (hdeg : ∀ i, 0 < ∑ j, w i j) :
    stressedSupport x w = univ.image x := by
  classical
  unfold stressedSupport
  congr 1
  ext i; simp [hdeg i]

/-- The regular `p`-gon pyramid, as a set of points. -/
def pyramidPts (p : ℕ) : Finset (Eu 3) := by
  classical exact univ.image (pyramid p)

theorem card_pyramidPts (hp3 : 2 < p) : (pyramidPts p).card = p + 1 := by
  classical
  unfold pyramidPts
  rw [card_image_of_injective _ (pyramid_injective hp3)]; simp

/-- **Theorem `thm:cardinal`, converse direction.** The regular `p`-gon pyramid is a positively
stressed set of `p + 1` points at the pair bound `-a_p`. -/
theorem pyramid_isStressedSet (hp : Odd p) (hp3 : 2 < p) :
    IsStressedSet (pyramidPts p) (aP p) ∧ (pyramidPts p).card = p + 1 := by
  classical
  obtain ⟨w, hw, hdeg⟩ := pyramid_posStressed hp hp3
  have : Nonempty (Option (Fin p)) := ⟨none⟩
  have h := isStressedSet_stressedSupport (pyramid p) (pyramid_unit hp3)
    (by have := aP_pos hp3; linarith) (pyramid_pairBound hp hp3) hw
    (posStressed_ne_zero hdeg)
  rw [stressedSupport_eq_image _ _ hdeg] at h
  refine ⟨?_, card_pyramidPts hp3⟩
  unfold pyramidPts
  convert h

end Pyramids

/-! ## The bound and the first equality step -/

/-- **Cited input** (manuscript, §`sec:s2stat`, "An area bound"): every positively
stressed set `X` of `q` points on `S²` at pair bound `-a`, `1/3 ≤ a < 1/2`, has the polar
area partition: Katz (*pointwise extremal sets*, Theorem 1) gives `2q - 2` tight pairs, the
faces `F_i = {z ∈ conv X : ⟪xᵢ, z⟫ = -a}` are all the facets of `conv X` (Euler's formula),
their triangulations from `-a xᵢ`, projected radially, are `4q - 4` spherical triangles tiling
`S²` with two legs `arccos a` and apex angle `Δ`, of area `triArea a Δ` (solid angle formula),
and the separation estimate (MW4, Mémoli–Wang Lemma 5.2) bounds `cos Δ`. A named proposition,
not assumed globally. -/
def HasPolarPartition : Prop :=
  ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 → IsStressedSet S a →
    Nonempty (PolarAreaPartition a S.card)

theorem IsStressedSet.two_le_card {m : ℕ} {S : Finset (Eu m)} {α : ℝ}
    (hS : IsStressedSet S α) : 2 ≤ S.card := by
  classical
  obtain ⟨⟨v, hv⟩, -, -, W, -, hWt, -, hWdeg, -⟩ := hS
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (hWdeg v hv).ne'
  obtain ⟨huS, hvu, -⟩ := hWt v u hu
  have : ({v, u} : Finset (Eu m)) ⊆ S := by
    intro z hz; rcases mem_insert.mp hz with rfl | hz
    · exact hv
    · rw [mem_singleton.mp hz]; exact huS
  have := card_le_card this
  rw [card_pair hvu] at this; exact this

/-- **Theorem `thm:cardinal`, bound**, for positively stressed sets on `S²`, conditional on
`HasPolarPartition`: at diameter at most `r_p` (`a ≤ a_p`) there are at most `p + 1` points,
and at most `p` points if the diameter is less than `r_p`. -/
theorem card_le_of_stressedSet (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) :
    S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) := by
  obtain ⟨P⟩ := hP S a h13 (ha.trans_lt (aP_lt_half hp3)) hS
  have h2 := hS.two_le_card
  obtain ⟨h1, h1'⟩ := card_le_of_partition hp3 (by linarith) ha (by omega) P
  exact ⟨h1, fun hlt => h1' hlt h2⟩

/-- **Theorem `thm:cardinal`, first step of the equality case**: a partition with
`q = p + 1` forces `a = a_p` and every apex angle to be `2π/p` or `π - π/p`. -/
theorem partition_eq_of_card {p : ℕ} (hp3 : 2 < p) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (P : PolarAreaPartition a (p + 1)) :
    a = aP p ∧ ∀ k, P.Δ k = 2 * π / p ∨ P.Δ k = π - π / p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have haeq : a = aP p := by
    by_contra hne
    have := (card_le_of_partition hp3 ha0 ha (by omega) P).2 (lt_of_le_of_ne ha hne)
      (by omega)
    omega
  refine ⟨haeq, fun k => ?_⟩
  have hbd := angle_bounds hp3 ha0 ha (P.Δ_nonneg k) (P.Δ_le_pi k) (P.sep_lo k) (P.sep_hi k)
  by_contra hne
  push Not at hne
  have hlt : π / p < triArea a (P.Δ k) :=
    triArea_gt_of_mem_Ioo hp3 ha0 ha (lt_of_le_of_ne hbd.1 (Ne.symm hne.1))
      (lt_of_le_of_ne hbd.2 hne.2)
  have hsum : ∑ l, π / p < ∑ l, triArea a (P.Δ l) :=
    sum_lt_sum (fun l _ => triArea_ge hp3 ha0 ha
      (angle_bounds hp3 ha0 ha (P.Δ_nonneg l) (P.Δ_le_pi l) (P.sep_lo l) (P.sep_hi l)).1
      (angle_bounds hp3 ha0 ha (P.Δ_nonneg l) (P.Δ_le_pi l) (P.sep_lo l) (P.sep_hi l)).2)
      ⟨k, mem_univ k, hlt⟩
  rw [P.area_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcast : ((4 * (p + 1) - 4 : ℕ) : ℝ) = 4 * p := by
    rw [show 4 * (p + 1) - 4 = 4 * p by omega]; push_cast; ring
  rw [hcast] at hsum
  have : 4 * (p : ℝ) * (π / p) = 4 * π := by field_simp
  linarith

/-- **Theorem `thm:cardinal`, equality case, first step** for positively stressed sets: if a
positively stressed set on `S²` at `a ≤ a_p` has `p + 1` points, then `a = a_p` and the apex
angles of its polar partition are `2π/p` or `π - π/p`. -/
theorem cardinal_eq_partition (hP : HasPolarPartition) {p : ℕ} (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a)
    (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ P : PolarAreaPartition a (p + 1), ∀ k, P.Δ k = 2 * π / p ∨ P.Δ k = π - π / p := by
  obtain ⟨P⟩ := hP S a h13 (ha.trans_lt (aP_lt_half hp3)) hS
  rw [hcard] at P
  exact ⟨(partition_eq_of_card hp3 (by linarith) ha P).1, P,
    (partition_eq_of_card hp3 (by linarith) ha P).2⟩

/-! ## `p = 3` and `p = 5` -/

/-- Two point sets of the same size whose distinct pairs all have the same inner product `c`
are congruent, along any bijection. -/
theorem congr_of_equal_inner {m : ℕ} {ι : Type*} [Fintype ι] (v : ι → Eu m)
    (hv : ∀ i, ‖v i‖ = 1) (S : Finset (Eu m))
    (hS : ∀ u ∈ S, ‖u‖ = 1) {c : ℝ} (hvc : ∀ i j, i ≠ j → ⟪v i, v j⟫ = c)
    (hSc : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → ⟪u, u'⟫ = c) (hcard : Fintype.card ι = S.card) :
    ∃ e : ι ≃ S, ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∀ i, L (v i) = e i := by
  obtain ⟨e⟩ : Nonempty (ι ≃ S) := by
    rw [← Fintype.card_eq, Fintype.card_coe, hcard]
  refine ⟨e, ?_⟩
  apply exists_linearIsometryEquiv_of_inner_eq
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv i, hS _ (e i).2]
  · rw [hvc i j hij, hSc _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h)))]

/-- **Theorem `thm:cardinal`, equality case, `p = 3`** (unconditional): a positively stressed
set of four points on `S²` in the band (`0 < a < 1/2`) has `a = 1/3 = a_3` and is the regular
tetrahedron, i.e. congruent to the regular `3`-gon pyramid. -/
theorem cardinal_eq_three {S : Finset (Eu 3)} {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2)
    (hS : IsStressedSet S a) (hcard : S.card = 4) :
    a = aP 3 ∧ ∃ e : Option (Fin 3) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 3 i) = e i := by
  classical
  have hk : a * ((3 : ℕ) - 1 : ℝ) < 1 := by push_cast; linarith
  have htight := hS.all_tight ha0 hk hcard
  obtain ⟨q, hq⟩ := hS.exists_bal ha0
  have hαm := alpha_mul_of_all_tight hS.2.1 hcard htight hq
  have ha3 : a = aP 3 := by rw [aP_three]; push_cast at hαm; linarith
  refine ⟨ha3, ?_⟩
  -- the pyramid has all pairs at `-1/3` as well
  have h3 : Odd 3 := by decide
  obtain ⟨hPS, hPc⟩ := pyramid_isStressedSet h3 (by norm_num)
  have hk3 : aP 3 * ((3 : ℕ) - 1 : ℝ) < 1 := by rw [aP_three]; norm_num
  have hPt := hPS.all_tight (aP_pos (by norm_num)) hk3 hPc
  have hvc : ∀ i j, i ≠ j → ⟪pyramid 3 i, pyramid 3 j⟫ = -aP 3 := by
    intro i j hij
    exact hPt _ (by unfold pyramidPts; exact mem_image_of_mem _ (mem_univ i)) _
      (by unfold pyramidPts; exact mem_image_of_mem _ (mem_univ j))
      (fun h => hij (pyramid_injective (by norm_num) h))
  exact congr_of_equal_inner (pyramid 3)
    (pyramid_unit (by norm_num)) S hS.2.1 hvc (fun u hu u' hu' h => by
      rw [htight u hu u' hu' h, ha3]) (by simp [hcard])

theorem alphaStar_two : alphaStar 2 = aP 5 := by
  rw [aP_five, alphaStar]; norm_num

/-- **Theorem `thm:cardinal`, equality case, `p = 5`**: a positively stressed set of six points
on `S²` at `1/3 ≤ a ≤ a_5` is the regular pentagonal pyramid, given `HasPolarPartition`
(which gives `a = a_5`) and `PentagonEquality 1` (a theorem, `pentagonEquality`; see
`cardinal_eq_five_polar` and the unconditional `cardinal_eq_five_s2` in `RipsFinal`). -/
theorem cardinal_eq_five (hP : HasPolarPartition) (hE : PentagonEquality 1)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP 5) (hS : IsStressedSet S a)
    (hcard : S.card = 6) :
    a = aP 5 ∧ ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i := by
  have ha5 := (cardinal_eq_partition hP (by norm_num) h13 ha hS hcard).1
  refine ⟨ha5, ?_⟩
  rw [ha5, ← alphaStar_two] at hS
  obtain ⟨e, L, hL⟩ := hS.congr_crit (k := 1) hE
  refine ⟨e, L, fun i => ?_⟩
  rw [← crit_one_eq_pyramid]; exact hL i

/-! ## The stationary diameters of `S²` up to `r_5` -/

/-- **Theorem `thm:s2spectrum`, the range `[ζ₂, r₅]`** (given the pentagon threshold for
`n = 2`; discharged in `s2_spectrum_upto_r5`, module `RipsFinal`): `r_3 = ζ_2` and
`r_5 = r*_2` are stationary diameters of `S²`, no diameter strictly between them is stationary,
and at `r_5` every stressed support is the regular pentagonal pyramid. (The stressed support at
`ζ_2`, the regular tetrahedron, is `stressedSupport_regular_of_zeta` with `k = 1`.) -/
theorem s2_stationary_upto_r5 (hP : PentagonBound 2) (hE : PentagonEquality 1) :
    (StationaryDiam 2 (rP 3) ∧ StationaryDiam 2 (rP 5)) ∧
      (∀ D, rP 3 < D → D < rP 5 → ¬ StationaryDiam 2 D) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 5) →
        ∀ w, IsStress x (aP 5) w → w ≠ 0 →
          ∃ e : Option (Fin 5) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 5 i) = e i := by
  refine ⟨⟨stationary_rP (by decide) (by norm_num), stationary_rP (by decide) (by norm_num)⟩,
    fun D h1 h2 => ?_, fun {ι} _ x hx hb w hw hw0 => ?_⟩
  · rw [rP_three] at h1; rw [rP_five] at h2
    exact not_stationaryDiam_of_lt_rStar (le_refl 2) hP h1 h2
  · rw [← alphaStar_two] at hb hw
    obtain ⟨e, L, hL⟩ := stressedSupport_congr_crit (k := 1) hE x hx hb hw hw0
    refine ⟨e, L, fun i => ?_⟩
    rw [← crit_one_eq_pyramid]; exact hL i

end SphericalRips
