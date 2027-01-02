import SphericalRips.RipsCircleMoment
import TauCeti.AlgebraicTopology.Singular.CompactSupport
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization

/-!
# Approximating `VR(S¹; r)` by evenly spaced samples

Every integral homology class of the strict complex `|VR(S¹; r)|` comes from the complex of some
evenly spaced sample in the odd regime (`exists_sample_preimage`):

* a singular homology class is carried by a compact subset (Hatcher, Proposition 3.33,
  `TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq`), which lies in the subcomplex
  spanned by finitely many vertices `V` (`exists_finset_support_subset_of_isCompact`);
* the faces on `V` have diameters at most `r - δ` for some `δ > 0`, because the complex is strict
  and `V` is finite;
* rounding every point of the circle to one of `N` evenly spaced points, with `6π/N ≤ δ`, is a
  simplicial map into the sample complex at the largest sample scale below `r`, and it is
  contiguous in `VR(S¹; r)` to the inclusion, hence homotopic to it
  (`PreAbstractSimplicialComplex.AreContiguous.homotopic_realizationMap`).

The number `N` can be chosen even and so large that the sample scale lies in the odd regime
`l/(2l+1) < j/N < (l+1)/(2l+3)` whenever `2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)` (`exists_regime`).
-/

noncomputable section

open Set Real TopComb TopComb.Rips TopComb.Examples AbstractSimplicialComplex
open PreAbstractSimplicialComplex

namespace SphericalRips.RipsCircle

open scoped Classical

/-! ### Rounding to evenly spaced points -/

theorem circlePoint_add_int_mul_two_pi (u : ℝ) (m : ℤ) :
    circlePoint (u + m * (2 * π)) = circlePoint u := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circlePoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Every point of the circle is within `2π/N` of one of `N` evenly spaced points. -/
theorem exists_sample_near (N : ℕ) (hN : 0 < N) (x : GeoSphere 1) :
    ∃ v : ↥(circleSample N), dist (GeoSphere.ofSphere v.val) x ≤ 2 * π / N := by
  obtain ⟨t, ht⟩ := circlePoint_surjective x.toSphere
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set s : ℤ := ⌊t * N / (2 * π)⌋ with hs
  have hs1 : (s : ℝ) ≤ t * N / (2 * π) := Int.floor_le _
  have hs2 : t * N / (2 * π) < s + 1 := Int.lt_floor_add_one _
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hmod0 : 0 ≤ s % (N : ℤ) := Int.emod_nonneg _ hNz.ne'
  have hmodN : s % (N : ℤ) < N := Int.emod_lt_of_pos _ hNz
  let i : Fin N := ⟨(s % (N : ℤ)).toNat, by omega⟩
  refine ⟨⟨samplePoint N i, samplePoint_mem_circleSample N i⟩, ?_⟩
  have hi : ((i.val : ℕ) : ℝ) = ((s % (N : ℤ) : ℤ) : ℝ) := by
    simp only [i]
    exact_mod_cast Int.toNat_of_nonneg hmod0
  have hdecomp : (s : ℝ) = (s % (N : ℤ) : ℤ) + (N : ℝ) * ((s / (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv s N).symm
  have hsp : samplePoint N i = circlePoint (2 * π * s / N) := by
    rw [samplePoint, hi, ← circlePoint_add_int_mul_two_pi _ (s / (N : ℤ))]
    congr 1
    rw [hdecomp]
    field_simp
  set a : ℝ := 2 * π * s / N with ha
  have hat : a ≤ t := by
    rw [ha, div_le_iff₀ hNr]
    rw [le_div_iff₀ (by positivity)] at hs1
    linarith
  have hta : t < a + 2 * π / N := by
    rw [ha, ← add_div, lt_div_iff₀ hNr]
    rw [div_lt_iff₀ (by positivity)] at hs2
    linarith
  change θ (samplePoint N i) x.toSphere ≤ 2 * π / N
  rw [hsp, ← ht]
  by_cases hπ : t - a ≤ π
  · rw [angle_circlePoint hat hπ]
    linarith
  · have := InnerProductGeometry.angle_le_pi (circlePoint a).val (circlePoint t).val
    change θ _ _ ≤ π at this
    push Not at hπ
    linarith

/-! ### The odd regime -/

/-- For `2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)` and `δ > 0` there are an even `N` with `6π/N ≤ δ` and
a `j` with `2πj/N < r ≤ 2π(j+1)/N` in the odd regime `l/(2l+1) < j/N < (l+1)/(2l+3)`. -/
theorem exists_regime (l : ℕ) {r δ : ℝ} (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) (hδ : 0 < δ) :
    ∃ N j : ℕ, 0 < N ∧ Even N ∧ 6 * π / N ≤ δ ∧ l * N < j * (2 * l + 1) ∧
      j * (2 * l + 3) < (l + 1) * N ∧ 2 * π * j / N < r ∧ r ≤ 2 * π * (j + 1) / N := by
  have hl1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hl3 : (0 : ℝ) < 2 * l + 3 := by positivity
  have hgap : 0 < r * (2 * l + 1) - 2 * π * l := by
    rw [div_lt_iff₀ hl1] at h₁
    linarith
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) h₁
  obtain ⟨M, hM⟩ := exists_nat_gt (max (6 * π / δ) (2 * π * (2 * l + 1) /
    (r * (2 * l + 1) - 2 * π * l)))
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hM
  set N := M + M with hNdef
  have hNr : (N : ℝ) = 2 * M := by rw [hNdef]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  have hMN : (M : ℝ) ≤ N := by rw [hNr]; linarith
  set c := ⌈r * N / (2 * π)⌉₊ with hc
  have hx0 : 0 < r * N / (2 * π) := by positivity
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [hc, Nat.ceil_eq_zero] at h0; linarith)
  have hcle : r * N / (2 * π) ≤ c := Nat.le_ceil _
  have hclt : (c : ℝ) < r * N / (2 * π) + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨N, c - 1, by exact_mod_cast hN0, ⟨M, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h6 : 6 * π / δ < N := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM) hMN
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at h6
    linarith
  · have hj : ((c - 1 : ℕ) : ℝ) = c - 1 := by rw [Nat.cast_sub hc1]; simp
    have h2 : 2 * π * (2 * l + 1) / (r * (2 * l + 1) - 2 * π * l) < N :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM) hMN
    rw [div_lt_iff₀ hgap] at h2
    set X := r * N / (2 * π) with hXdef
    have hX : r * N = 2 * π * X := by rw [hXdef]; field_simp
    have h3 : 2 * π * ((2 * l + 1) - X * (2 * l + 1) + l * N) < 0 := by
      have : N * (r * (2 * l + 1) - 2 * π * l) = 2 * π * X * (2 * l + 1) - 2 * π * l * N := by
        linear_combination (2 * (l : ℝ) + 1) * hX
      nlinarith
    have h4 : (2 * l + 1) - X * (2 * l + 1) + l * N < (0 : ℝ) := by
      by_contra hcon
      push Not at hcon
      nlinarith [pi_pos]
    have key : (l : ℝ) * N < ((c - 1 : ℕ) : ℝ) * (2 * l + 1) := by
      rw [hj]
      nlinarith
    exact_mod_cast key
  · have hj : ((c - 1 : ℕ) : ℝ) < r * N / (2 * π) := by
      rw [Nat.cast_sub hc1]; push_cast; linarith
    have hr' : r * N / (2 * π) ≤ (l + 1) * N / (2 * l + 3) := by
      rw [div_le_div_iff₀ (by positivity) hl3]
      rw [le_div_iff₀ hl3] at hrl
      nlinarith [pi_pos]
    have key : ((c - 1 : ℕ) : ℝ) * (2 * l + 3) < (l + 1) * N := by
      have := lt_of_lt_of_le hj hr'
      rwa [lt_div_iff₀ hl3] at this
    exact_mod_cast key
  · have hj : ((c - 1 : ℕ) : ℝ) < r * N / (2 * π) := by
      rw [Nat.cast_sub hc1]; push_cast; linarith
    rw [div_lt_iff₀ hN0]
    rw [lt_div_iff₀ (by positivity)] at hj
    linarith
  · have hj : ((c - 1 : ℕ) : ℝ) + 1 = c := by rw [Nat.cast_sub hc1]; simp
    rw [hj, le_div_iff₀ hN0]
    rw [div_le_iff₀ (by positivity)] at hcle
    linarith

/-! ### Subcomplexes on finitely many vertices -/

/-- The faces of `VR(S¹; r)` contained in `V`, together with all vertices. -/
def subVR {r : ℝ} (hr : 0 < r) (V : Finset (GeoSphere 1)) : AbstractSimplicialComplex (GeoSphere 1)
    where
  faces := {σ | σ ∈ vrc r hr ∧ (σ ⊆ V ∨ σ.card ≤ 1)}
  isRelLowerSet_faces := fun {_} ⟨hσ, hV⟩ =>
    ⟨(mem_vrc.1 hσ).1, fun τ hτσ hτ => ⟨mem_vrc.2 ⟨hτ, fun x hx y hy =>
      (mem_vrc.1 hσ).2 x (hτσ hx) y (hτσ hy)⟩,
      hV.imp (fun h => hτσ.trans h) (fun h => (Finset.card_le_card hτσ).trans h)⟩⟩
  singleton_mem v := ⟨(vrc r hr).singleton_mem v, Or.inr (by simp)⟩

theorem subVR_le {r : ℝ} (hr : 0 < r) (V : Finset (GeoSphere 1)) : subVR hr V ≤ vrc r hr :=
  fun _ hσ => hσ.1

/-- Strictness: the pairs of `V` at distance less than `r` are at distance at most `r - δ`. -/
theorem exists_slack {r : ℝ} (hr : 0 < r) (V : Finset (GeoSphere 1)) :
    ∃ δ > 0, δ ≤ r ∧ ∀ a ∈ V, ∀ b ∈ V, dist a b < r → dist a b + δ ≤ r := by
  let S := (V ×ˢ V).filter fun p => dist p.1 p.2 < r
  by_cases hS : S.Nonempty
  · let δ₀ := S.inf' hS fun p => r - dist p.1 p.2
    have hδ₀ : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have := (Finset.mem_filter.1 hp).2
      linarith
    refine ⟨min δ₀ r, lt_min hδ₀ hr, min_le_right _ _, fun a ha b hb hab => ?_⟩
    have hp : (a, b) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩
    have := Finset.inf'_le (fun p : GeoSphere 1 × GeoSphere 1 => r - dist p.1 p.2) hp
    have : min δ₀ r ≤ δ₀ := min_le_left _ _
    linarith
  · refine ⟨r, hr, le_rfl, fun a ha b hb hab => absurd ⟨(a, b), ?_⟩ hS⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩

/-! ### The approximation -/

/-- **Every class of `Hₖ(VR(S¹; r); ℤ)` comes from an evenly spaced sample in the odd regime.** -/
theorem exists_sample_preimage (l : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : 2 * π * l / (2 * l + 1) < r)
    (hrl : r ≤ 2 * π * (l + 1) / (2 * l + 3)) (k : ℕ) (x : Hz k (vrc r hr).Realization) :
    ∃ (N j : ℕ) (hN : Even N) (_ : 0 < N) (_ : l * N < j * (2 * l + 1))
      (_ : j * (2 * l + 3) < (l + 1) * N) (hr' : 2 * π * j / N < π) (h0' : 0 ≤ 2 * π * j / N)
      (hrr : 2 * π * j / N < r) (z : Hz k (sampleVR N hN hr' h0').Realization),
      hmap k (sampleJ N hN hr' h0' hr hrr) z = x := by
  obtain ⟨K, hK, y, hy⟩ :=
    TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq (ModuleCat.of ℤ ℤ) k x
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hK
  obtain ⟨δ, hδ, hδr, hδV⟩ := exists_slack hr V
  obtain ⟨N, j, hN0, hN, h6, hl₁, hl₂, hjr, hrj⟩ := exists_regime l h₁ hrl hδ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hπ : 2 * π * (l + 1) / (2 * l + 3) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hr' : 2 * π * j / N < π := hjr.trans_le (hrl.trans hπ.le)
  have h0' : 0 ≤ 2 * π * j / N := by positivity
  set r' := 2 * π * j / N with hr'def
  have hstep : r - 2 * π / N ≤ r' := by
    have : 2 * π * (j + 1) / N = r' + 2 * π / N := by rw [hr'def]; field_simp
    linarith
  have h2π : 2 * π / N ≤ δ / 3 := by
    have : 6 * π / N = 3 * (2 * π / N) := by field_simp; ring
    linarith
  -- the subcomplex on `V` and the lift of `K`
  let L := subVR hr V
  have hLK : L ≤ vrc r hr := subVR_le hr V
  have hKL : K ⊆ range (AbstractSimplicialComplex.realizationMap hLK) := by
    intro z hz
    rw [mem_range_realizationMap]
    exact ⟨support_mem _ z, Or.inl (hV z hz)⟩
  let ℓ : C(K, L.Realization) :=
    ⟨fun z => (AbstractSimplicialComplex.realizationRangeHomeomorph hLK).symm
      ⟨z.1, hKL z.2⟩, by fun_prop⟩
  have hℓ : ((SimplicialMap.inclusion hLK).realizationMap).comp ℓ = ContinuousMap.subtypeVal K :=
    by
    ext1 z
    change (SimplicialMap.inclusion hLK).realizationMap (ℓ z) = z.1
    rw [SimplicialMap.realizationMap_inclusion]
    have := AbstractSimplicialComplex.realizationRangeHomeomorph_apply_val hLK
      ((AbstractSimplicialComplex.realizationRangeHomeomorph hLK).symm ⟨z.1, hKL z.2⟩)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  -- rounding
  choose φ hφ using exists_sample_near N hN0
  have hφd : ∀ a b : GeoSphere 1, dist (GeoSphere.ofSphere (φ a).val)
      (GeoSphere.ofSphere (φ b).val) ≤ dist a b + 2 * (2 * π / N) := by
    intro a b
    have := dist_triangle4 (GeoSphere.ofSphere (φ a).val) a b (GeoSphere.ofSphere (φ b).val)
    rw [dist_comm b] at this
    linarith [hφ a, hφ b]
  have hface : ∀ σ ∈ L, ∀ a ∈ σ, ∀ b ∈ σ, dist a b + δ ≤ r ∨ a = b := by
    intro σ hσ a ha b hb
    rcases hσ.2 with hσV | hσ1
    · exact Or.inl (hδV a (hσV ha) b (hσV hb) ((mem_vrc.1 hσ.1).2 a ha b hb))
    · exact Or.inr (Finset.card_le_one.1 hσ1 a ha b hb)
  let φS : SimplicialMap L.toPreAbstractSimplicialComplex
      (sampleVR N hN hr' h0').toPreAbstractSimplicialComplex :=
    { toFun := φ
      map_face' := by
        intro σ hσ
        refine mem_sampleVR.2 ⟨(mem_vrc.1 (hLK hσ)).1.image _, ?_⟩
        intro u hu w hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
        rcases hface σ hσ a ha b hb with h | rfl
        · have := hφd a b
          change dist (GeoSphere.ofSphere (φ a).val) (GeoSphere.ofSphere (φ b).val) ≤ r'
          linarith
        · change dist (GeoSphere.ofSphere (φ a).val) (GeoSphere.ofSphere (φ a).val) ≤ r'
          rw [dist_self]
          exact h0' }
  have hcont : AreContiguous (SimplicialMap.inclusion hLK)
      ((sampleIncl N hN hr' h0' hr hjr).comp φS) := by
    intro σ hσ
    refine mem_vrc.2 ⟨Finset.Nonempty.inl ((mem_vrc.1 (hLK hσ)).1.image _), ?_⟩
    have hφ1 : ∀ a b, dist a (GeoSphere.ofSphere (φ b).val) ≤ dist a b + 2 * π / N := by
      intro a b
      have := dist_triangle a b (GeoSphere.ofSphere (φ b).val)
      rw [dist_comm b] at this
      linarith [hφ b]
    have hpos : 0 < 2 * π / N := by positivity
    intro u hu w hw
    simp only [Finset.mem_union, Finset.mem_image, SimplicialMap.coe_inclusion, id,
      SimplicialMap.coe_comp, Function.comp_apply] at hu hw
    rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hw with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (mem_vrc.1 (hLK hσ)).2 a ha b hb
    · change dist a (GeoSphere.ofSphere (φ b).val) < r
      rcases hface σ hσ a ha b hb with h | rfl
      · linarith [hφ1 a b]
      · have := hφ1 a a; rw [dist_self] at this; linarith
    · change dist (GeoSphere.ofSphere (φ a).val) b < r
      rw [dist_comm]
      rcases hface σ hσ b hb a ha with h | rfl
      · linarith [hφ1 b a]
      · have := hφ1 b b; rw [dist_self] at this; linarith
    · change dist (GeoSphere.ofSphere (φ a).val) (GeoSphere.ofSphere (φ b).val) < r
      rcases hface σ hσ a ha b hb with h | rfl
      · linarith [hφd a b]
      · rw [dist_self]; exact hr
  have hhom := hcont.homotopic_realizationMap
  rw [SimplicialMap.realizationMap_comp] at hhom
  let y' : Hz k K := y
  have hy' : hmap k (ContinuousMap.subtypeVal K) y' = x := hy
  refine ⟨N, j, hN, hN0, hl₁, hl₂, hr', h0', hjr, hmap k φS.realizationMap (hmap k ℓ y'), ?_⟩
  rw [← hy', ← hℓ, hmap_comp, hmap_eq_of_homotopic k hhom, hmap_comp]
  rfl

end SphericalRips.RipsCircle
