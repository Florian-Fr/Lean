module

public import ZeroMeanRoots.Theorem11
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-!
# Carathéodory's theorem for convex curves (Theorems 2.8 and 4.2)

A closed curve `γ : S¹ → ℝ^n` is convex of order `m` if every affine hyperplane contains `γ t`
for at most `m` parameters `t`. For a closed curve in `ℝ^{2d}` that meets every affine hyperplane
in at most `2d + 1` parameters, every point of the convex hull of the curve is a convex
combination of `d + 1` points of the curve (Theorem 2.8). The proof: at a point `z` of the convex
hull `C` that is not an interior point, a supporting hyperplane `H` meets the curve in a set `Z`
with `z ∈ conv γ(Z)`; the parallel hyperplanes slightly inside `C` meet the curve near each point of
`Z` twice, so `2|Z| ≤ 2d + 1`. Every point of `C` lies on a segment from a point of the curve to
such a `z`.
-/

noncomputable section

namespace ZeroMeanRoots

open Set Filter Topology

/-- A closed curve `γ : S¹ → ℝ^n` is *convex of order `m`* if every affine hyperplane
`{v | ⟪a, v⟫ = b}`, `a ≠ 0`, contains `γ t` for at most `m` parameters `t`. Section 4 of the
paper calls a closed curve in `ℝ^n` convex for `m = n`. -/
def IsConvexCurve {n : ℕ} (m : ℕ) (γ : S1 → V n) : Prop :=
  ∀ a : V n, a ≠ 0 → ∀ b : ℝ,
    {t : S1 | inner ℝ a (γ t) = b}.Finite ∧ {t : S1 | inner ℝ a (γ t) = b}.ncard ≤ m

theorem IsConvexCurve.mono {n m m' : ℕ} {γ : S1 → V n} (h : IsConvexCurve m γ) (hm : m ≤ m') :
    IsConvexCurve m' γ := fun a ha b => ⟨(h a ha b).1, (h a ha b).2.trans hm⟩

/-! ### The convex hull of a compact set in `ℝ^n` -/

/-- The convex hull of a compact set of `ℝ^n` is compact (Carathéodory's theorem). -/
theorem isCompact_convexHull_V {n : ℕ} {K : Set (V n)} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  set Φ : (Fin (n + 1) → V n) × (Fin (n + 1) → ℝ) → V n := fun p => ∑ j, p.2 j • p.1 j
  have hΦ : Continuous Φ := by fun_prop
  set Δ : Set (Fin (n + 1) → ℝ) :=
    (Set.pi univ fun _ => Icc (0 : ℝ) 1) ∩ {w | ∑ j, w j = 1}
  have hΔ : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hD : IsCompact ((Set.pi univ fun _ : Fin (n + 1) => K) ×ˢ Δ) :=
    (isCompact_univ_pi fun _ => hK).prod hΔ
  suffices h : convexHull ℝ K = Φ '' ((Set.pi univ fun _ : Fin (n + 1) => K) ×ˢ Δ) by
    rw [h]
    exact hD.image hΦ
  apply Subset.antisymm
  · intro y hy
    obtain ⟨ι, _, z, w, hzK, hai, hw0, hw1, hy⟩ := eq_pos_convex_span_of_mem_convexHull hy
    have hcard : Fintype.card ι ≤ n + 1 := by
      have h1 := hai.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
      rw [finrank_euclideanSpace_fin] at h2
      omega
    obtain ⟨e⟩ : Nonempty (ι ↪ Fin (n + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hcard)
    set x' : Fin (n + 1) → V n := Function.extend e z fun _ => z₀
    set w' : Fin (n + 1) → ℝ := Function.extend e w 0
    have hx'e : ∀ i, x' (e i) = z i := fun i => e.injective.extend_apply _ _ i
    have hw'e : ∀ i, w' (e i) = w i := fun i => e.injective.extend_apply _ _ i
    have hw'o : ∀ j, (¬ ∃ i, e i = j) → w' j = 0 := fun j hj => by
      simp [w', Function.extend_apply' _ _ _ hj]
    have hsum : ∀ f : ℝ → V n → V n, (∀ v, f 0 v = 0) →
        ∑ j, f (w' j) (x' j) = ∑ i, f (w i) (z i) := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
      · simp [hx'e, hw'e]
      · intro j _ hj
        have : ¬ ∃ i, e i = j := by
          rintro ⟨i, rfl⟩
          exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))
        rw [hw'o j this, hf]
    have hw'0 : ∀ j, 0 ≤ w' j := fun j => by
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hw'e]
        exact (hw0 i).le
      · rw [hw'o j hj]
    have h1 : ∑ j, w' j = 1 := by
      rw [← hw1]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
      · simp [hw'e]
      · intro j _ hj
        apply hw'o
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))
    refine ⟨(x', w'), ⟨fun j _ => ?_, ⟨fun j _ => ⟨hw'0 j, ?_⟩, h1⟩⟩, ?_⟩
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        show x' (e i) ∈ K
        rw [hx'e]
        exact hzK ⟨i, rfl⟩
      · simp [x', Function.extend_apply' _ _ _ hj, hz₀]
    · rw [← h1]
      exact Finset.single_le_sum (fun i _ => hw'0 i) (Finset.mem_univ j)

    · simp only [Φ]
      rw [hsum (fun c v => c • v) (by simp), hy]
  · rintro _ ⟨⟨x, w⟩, ⟨hx, hw0, hw1⟩, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun j _ => (hw0 j (mem_univ j)).1) hw1
      (fun j _ => subset_convexHull ℝ K (hx j (mem_univ j)))

/-! ### Supporting hyperplanes -/

/-- A point `z` of a convex set `C` of a finite-dimensional inner product space that is not an
interior point lies on a supporting hyperplane: `⟪a, x⟫ ≤ ⟪a, z⟫` on `C` for some `a ≠ 0`. -/
theorem exists_support_of_not_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) {z : E}
    (hz : z ∈ C) (hzi : z ∉ interior C) :
    ∃ a : E, a ≠ 0 ∧ ∀ x ∈ C, inner ℝ a x ≤ inner ℝ a z := by
  rcases (interior C).eq_empty_or_nonempty with hint | hint
  · have hspan : affineSpan ℝ C ≠ ⊤ := by
      rw [Ne, ← hC.interior_nonempty_iff_affineSpan_eq_top, hint]
      exact not_nonempty_empty
    have hdir : (affineSpan ℝ C).direction < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hspan ?_
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty (k := ℝ)).2 ⟨z, hz⟩)).1 h
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
    set a := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f)
    have ha : ∀ x, inner ℝ a x = f x := fun x => by
      simp [a, InnerProductSpace.toDual_symm_apply]
    refine ⟨a, fun h => hf0 ?_, fun x hx => ?_⟩
    · ext x
      rw [← ha, h, inner_zero_left]
      rfl
    · have hmem : x -ᵥ z ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hz)
      have h0 : f (x - z) = 0 := hfle hmem
      rw [map_sub, sub_eq_zero] at h0
      rw [ha, ha, h0]
  · obtain ⟨f, u, hf0, hfC, hfz⟩ := geometric_hahn_banach_of_nonempty_interior hC
      (convex_singleton z) (by simpa using hzi) hint (singleton_nonempty z)
    set a := (InnerProductSpace.toDual ℝ E).symm f
    have ha : ∀ x, inner ℝ a x = f x := fun x => by
      simp [a, InnerProductSpace.toDual_symm_apply]
    refine ⟨a, fun h => hf0 ?_, fun x hx => ?_⟩
    · ext x
      rw [← ha, h, inner_zero_left]
      rfl
    · rw [ha, ha]
      exact (hfC x hx).trans (hfz z rfl)

/-- A point of a compact convex set `C` other than `x₀ ∈ C` lies on a segment from `x₀` to a
point of `C` that is not an interior point. -/
theorem exists_mem_segment_not_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : IsCompact C) {x₀ y : E} (hy : y ∈ C)
    (hne : y ≠ x₀) : ∃ z ∈ C, z ∉ interior C ∧ y ∈ segment ℝ x₀ z := by
  set g : ℝ → E := fun s => x₀ + s • (y - x₀)
  have hg : Continuous g := by fun_prop
  set S := {s : ℝ | 0 ≤ s ∧ g s ∈ C}
  have hyx : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hS1 : (1 : ℝ) ∈ S := ⟨zero_le_one, by simpa [g] using hy⟩
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hbdd : BddAbove S := by
    refine ⟨(R + ‖x₀‖) / ‖y - x₀‖, fun s hs => ?_⟩
    rw [le_div_iff₀ hyx]
    have h1 := hR hs.2
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖s • (y - x₀)‖ ≤ ‖g s‖ + ‖x₀‖ := by
      have : s • (y - x₀) = g s - x₀ := by simp [g]
      rw [this]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hs.1] at h2
    linarith
  have hSc : IsClosed S := isClosed_Ici.inter (hC.isClosed.preimage hg)
  set T := sSup S
  have hT : T ∈ S := hSc.csSup_mem ⟨1, hS1⟩ hbdd
  have hT1 : 1 ≤ T := le_csSup hbdd hS1
  refine ⟨g T, hT.2, fun hint => ?_, ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
    set s := T + ε / (2 * ‖y - x₀‖)
    have hs : s ∈ S := by
      refine ⟨by positivity, interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have : g s - g T = (ε / (2 * ‖y - x₀‖)) • (y - x₀) := by
        simp only [g, s]
        rw [add_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      linarith
    have := le_csSup hbdd hs
    have : 0 < ε / (2 * ‖y - x₀‖) := by positivity
    linarith
  · have hT0 : 0 < T := by linarith
    refine ⟨1 - 1 / T, 1 / T, ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hT0]
      exact hT1
    · simp only [g]
      rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
      field_simp
      rw [sub_add_cancel, div_self hT0.ne', one_smul, one_smul]
      abel

/-! ### Moving a supporting hyperplane inwards -/

/-- On `S¹`, `‖(x : S¹)‖ = |x|` for `|x| ≤ 1/2`. -/
theorem norm_coe_S1 {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖(x : S1)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hx)

/-- If `f ≥ 0` on `S¹` has finitely many zeros, then a level set `{f = ε}` with `ε > 0` small has
at least twice as many points: near each zero `f` rises to `ε` on both sides. -/
theorem two_mul_ncard_zero_le {f : S1 → ℝ} (hf : Continuous f) (hpos : ∀ t, 0 ≤ f t)
    (hZ : {t | f t = 0}.Finite) {m : ℕ}
    (hlev : ∀ ε, 0 < ε → {t | f t = ε}.Finite ∧ {t | f t = ε}.ncard ≤ m) :
    2 * {t | f t = 0}.ncard ≤ m := by
  set Z := hZ.toFinset with hZdef
  have hmemZ : ∀ t, t ∈ Z ↔ f t = 0 := fun t => by simp [Z]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < 1 / 8 ∧ ∀ z ∈ Z, ∀ z' ∈ Z, z' ≠ z → 2 * δ < dist z z' := by
    refine Filter.Eventually.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (by norm_num))) ?_
    rw [eventually_all_finset]
    intro z _
    rw [eventually_all_finset]
    intro z' _
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    by_cases hzz : z' = z
    · exact Filter.Eventually.of_forall fun _ h => absurd hzz h
    · have hd : 0 < dist z z' := dist_pos.2 (Ne.symm hzz)
      have : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
      exact (this.eventually (gt_mem_nhds hd)).mono fun δ h _ => h
  obtain ⟨δ, ⟨hδ8, hδZ⟩, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  have hoff : ∀ z ∈ Z, ∀ s : ℝ, 0 < |s| → |s| ≤ δ → 0 < f (z + s) := by
    intro z hz s hs0 hsδ
    refine lt_of_le_of_ne (hpos _) fun h => ?_
    have hmem : z + (s : S1) ∈ Z := (hmemZ _).2 h.symm
    have hnorm : ‖(s : S1)‖ = |s| := norm_coe_S1 (by linarith)
    have hne : z + (s : S1) ≠ z := by
      intro h'
      have : (s : S1) = 0 := by simpa using h'
      rw [this, norm_zero] at hnorm
      exact hs0.ne' hnorm.symm
    have := hδZ z hz _ hmem hne
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm] at this
    linarith
  have hfδ : ∀ z ∈ Z, 0 < f (z + δ) ∧ 0 < f (z + (-δ : ℝ)) := fun z hz =>
    ⟨hoff z hz δ (by rw [abs_of_pos hδ0]; exact hδ0) (by rw [abs_of_pos hδ0]),
      hoff z hz (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ0) (by rw [abs_neg, abs_of_pos hδ0])⟩
  have hevε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, ε < f (z + δ) ∧ ε < f (z + (-δ : ℝ)) := by
    rw [eventually_all_finset]
    intro z hz
    exact eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds (hfδ z hz).1).and (eventually_lt_nhds (hfδ z hz).2))
  obtain ⟨ε, hεZ, hε0⟩ := (hevε.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hcont : ∀ z : S1, Continuous fun s : ℝ => f (z + s) := fun z => by fun_prop
  have hz0 : ∀ z ∈ Z, f (z + ((0 : ℝ) : S1)) = 0 := fun z hz => by
    simpa using (hmemZ z).1 hz
  have hright : ∀ z ∈ Z, ∃ s ∈ Ioo 0 δ, f (z + s) = ε := by
    intro z hz
    have := intermediate_value_Ioo hδ0.le (hcont z).continuousOn
      (show ε ∈ Ioo (f (z + ((0 : ℝ) : S1))) (f (z + δ)) by
        rw [hz0 z hz]; exact ⟨hε0, (hεZ z hz).1⟩)
    simpa using this
  have hleft : ∀ z ∈ Z, ∃ s ∈ Ioo (-δ) 0, f (z + s) = ε := by
    intro z hz
    have := intermediate_value_Ioo' (by linarith : -δ ≤ 0) (hcont z).continuousOn
      (show ε ∈ Ioo (f (z + ((0 : ℝ) : S1))) (f (z + (-δ : ℝ))) by
        rw [hz0 z hz]; exact ⟨hε0, (hεZ z hz).2⟩)
    simpa using this
  choose! sr hsr hfsr using hright
  choose! sl hsl hfsl using hleft
  set s : S1 → Bool → ℝ := fun z b => if b then sr z else sl z
  have hs : ∀ z ∈ Z, ∀ b, |s z b| < δ ∧ f (z + s z b) = ε := by
    intro z hz b
    cases b
    · simp only [s, Bool.false_eq_true, ↓reduceIte]
      exact ⟨abs_lt.2 ⟨(hsl z hz).1, by linarith [(hsl z hz).2]⟩, hfsl z hz⟩
    · simp only [s, ↓reduceIte]
      exact ⟨abs_lt.2 ⟨by linarith [(hsr z hz).1], (hsr z hz).2⟩, hfsr z hz⟩
  set Φ : S1 × Bool → S1 := fun p => p.1 + s p.1 p.2
  have hinj : Set.InjOn Φ ↑(Z ×ˢ (Finset.univ : Finset Bool)) := by
    rintro ⟨z, b⟩ hzb ⟨z', b'⟩ hzb' h
    simp only [Finset.coe_product, Finset.coe_univ, mem_prod, Finset.mem_coe, mem_univ,
      and_true] at hzb hzb'
    simp only [Φ] at h
    obtain ⟨h1, -⟩ := hs z hzb b
    obtain ⟨h2, -⟩ := hs z' hzb' b'
    have hsub : |s z' b' - s z b| ≤ 1 / 2 := by
      rw [abs_lt] at h1 h2; rw [abs_le]; constructor <;> linarith
    have hzz : z = z' := by
      by_contra hne
      have := hδZ z' hzb' z hzb hne
      rw [dist_eq_norm] at this
      have heq : z' - z = ((s z b - s z' b' : ℝ) : S1) := by
        rw [AddCircle.coe_sub, sub_eq_sub_iff_add_eq_add, add_comm _ z]
        exact h.symm
      rw [heq, norm_coe_S1 (by rw [abs_sub_comm]; exact hsub)] at this
      have : |s z b - s z' b'| < 2 * δ := by
        rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
      linarith
    subst hzz
    have heq : ((s z b' - s z b : ℝ) : S1) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (add_left_cancel h).symm
    have hss : s z b' = s z b := by
      have := congrArg norm heq
      rw [norm_zero, norm_coe_S1 hsub, abs_eq_zero, sub_eq_zero] at this
      exact this
    refine Prod.ext rfl ?_
    cases b <;> cases b'
    · rfl
    · simp only [s, Bool.false_eq_true, ↓reduceIte] at hss
      linarith [(hsr z hzb).1, (hsl z hzb).2]
    · simp only [s, Bool.false_eq_true, ↓reduceIte] at hss
      linarith [(hsr z hzb).1, (hsl z hzb).2]
    · rfl
  have himg : Φ '' ↑(Z ×ˢ (Finset.univ : Finset Bool)) ⊆ {t | f t = ε} := by
    rintro _ ⟨⟨z, b⟩, hzb, rfl⟩
    simp only [Finset.coe_product, Finset.coe_univ, mem_prod, Finset.mem_coe, mem_univ,
      and_true] at hzb
    exact (hs z hzb b).2
  obtain ⟨hfin, hcard⟩ := hlev ε hε0
  have := Set.ncard_le_ncard himg hfin
  rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_product,
    Finset.card_univ, Fintype.card_bool, ← Set.ncard_coe_finset, hZ.coe_toFinset] at this
  linarith

/-! ### Theorem 2.8 -/

/-- A point `z` of the convex hull of a convex curve of order `2d + 1` in `ℝ^{2d}` that is not an
interior point is a convex combination of at most `d` points of the curve. -/
theorem exists_finset_of_not_mem_interior {d : ℕ} {γ : C(S1, V (2 * d))}
    (hγ : IsConvexCurve (2 * d + 1) γ) {z : V (2 * d)} (hz : z ∈ convexHull ℝ (range γ))
    (hzi : z ∉ interior (convexHull ℝ (range γ))) :
    ∃ s : Finset S1, s.card ≤ d ∧ z ∈ convexHull ℝ (γ '' s) := by
  obtain ⟨a, ha0, ha⟩ := exists_support_of_not_mem_interior (convex_convexHull ℝ _) hz hzi
  set b := inner ℝ a z
  set Z := {t : S1 | inner ℝ a (γ t) = b}
  obtain ⟨hZfin, -⟩ := hγ a ha0 b
  have hle : ∀ t, inner ℝ a (γ t) ≤ b := fun t =>
    ha _ (subset_convexHull ℝ _ (mem_range_self t))
  set f : S1 → ℝ := fun t => b - inner ℝ a (γ t)
  have hcard : 2 * Z.ncard ≤ 2 * d + 1 := by
    have hZeq : Z = {t | f t = 0} := by
      ext t; simp only [f, Z, mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hZeq]
    refine two_mul_ncard_zero_le (by fun_prop) (fun t => sub_nonneg.2 (hle t))
      (hZeq ▸ hZfin) fun ε _ => ?_
    have heq : {t | f t = ε} = {t : S1 | inner ℝ a (γ t) = b - ε} := by
      ext t; simp only [f, mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [heq]
    exact hγ a ha0 _
  have hZd : Z.ncard ≤ d := by omega
  refine ⟨hZfin.toFinset, by rw [← Set.ncard_eq_toFinset_card _ hZfin]; exact hZd, ?_⟩
  rw [hZfin.coe_toFinset]
  obtain ⟨ι, _, w, x, hw0, hw1, hx, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hz
  have hterm : ∀ i, w i * (b - inner ℝ a (x i)) = 0 := by
    have hsum : ∑ i, w i * (b - inner ℝ a (x i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      simp only [b, inner_sum, inner_smul_right, sub_self]
    intro i
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).1 hsum i (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hx j
    rw [← ht]
    exact mul_nonneg (hw0 j) (sub_nonneg.2 (hle t))
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hx' : ∀ i, 0 < w i → x i ∈ γ '' Z := by
    intro i hi
    obtain ⟨t, ht⟩ := hx i
    refine ⟨t, ?_, ht⟩
    have := hterm i
    rw [mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hi.ne'
    · show inner ℝ a (γ t) = b
      rw [ht]; linarith
  set x' : ι → V (2 * d) := fun i => if 0 < w i then x i else x i₀
  have hsum : ∑ i, w i • x' i = ∑ i, w i • x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x']
    split_ifs with h
    · rfl
    · rw [le_antisymm (not_lt.1 h) (hw0 i), zero_smul, zero_smul]
  rw [← hsum]
  refine mem_convexHull_of_exists_fintype w x' hw0 hw1 (fun i => ?_) rfl
  simp only [x']
  split_ifs with h
  · exact hx' i h
  · exact hx' i₀ hi₀

/-- A nonempty finite set of at most `k` points of `S¹` is the range of a map `Fin k → S¹`. -/
theorem exists_fin_range_eq {k : ℕ} {s : Finset S1} (hs : s.Nonempty) (hk : s.card ≤ k) :
    ∃ x : Fin k → S1, range x = s := by
  obtain ⟨t₀, ht₀⟩ := hs
  refine ⟨fun i => if h : i.val < s.card then (s.equivFin.symm ⟨i.val, h⟩ : S1) else t₀, ?_⟩
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    simp only
    split_ifs
    · exact Finset.coe_mem _
    · exact ht₀
  · intro ht
    refine ⟨⟨(s.equivFin ⟨t, ht⟩).val, ((s.equivFin ⟨t, ht⟩).isLt).trans_le hk⟩, ?_⟩
    simp

/-- **Theorem 2.8** (Carathéodory's theorem for convex curves, cited from Barvinok). If
`γ : S¹ → ℝ^{2d}` is a closed curve that meets every affine hyperplane in at most `2d + 1`
parameters, every point of the convex hull of `γ(S¹)` is a convex combination of `d + 1` points of
the curve. (Section 4 of the paper calls `γ` convex if it meets every hyperplane in at most `2d`
parameters, Section 2.3 in at most `2d + 1`.) -/
theorem theorem_2_8 {d : ℕ} (γ : C(S1, V (2 * d))) (hγ : IsConvexCurve (2 * d + 1) γ)
    {y : V (2 * d)} (hy : y ∈ convexHull ℝ (range γ)) :
    ∃ x : Fin (d + 1) → S1, y ∈ convexHull ℝ (range (γ ∘ x)) := by
  set C := convexHull ℝ (range γ)
  have hC : IsCompact C := isCompact_convexHull_V (isCompact_range γ.continuous)
  have hx₀ : γ 0 ∈ C := subset_convexHull ℝ _ (mem_range_self 0)
  by_cases hyx : y = γ 0
  · refine ⟨fun _ => 0, subset_convexHull ℝ _ ⟨0, ?_⟩⟩
    simp [hyx]
  obtain ⟨z, hzC, hzi, hyz⟩ := exists_mem_segment_not_mem_interior hC hy hyx
  obtain ⟨s, hs, hzs⟩ := exists_finset_of_not_mem_interior hγ hzC hzi
  obtain ⟨x, hx⟩ := exists_fin_range_eq (k := d + 1) (Finset.insert_nonempty 0 s)
    ((Finset.card_insert_le 0 s).trans (by omega))
  refine ⟨x, ?_⟩
  have hrange : range (γ ∘ x) = γ '' ↑(insert 0 s) := by rw [range_comp, hx]
  rw [hrange]
  have hsub : segment ℝ (γ 0) z ⊆ convexHull ℝ (γ '' ↑(insert 0 s)) := by
    refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨0, by simp, rfl⟩) ?_
    exact convexHull_mono (image_mono (by simp)) hzs
  exact hsub hyz

/-- **Theorem 4.2.** If `γ : S¹ → ℝ^{2d}` is a convex closed curve (every affine hyperplane meets it
in at most `2d` parameters) with the origin in the interior of its convex hull, then `0` is a
convex combination of `d + 1` points of the curve. -/
theorem theorem_4_2 {d : ℕ} (γ : C(S1, V (2 * d))) (hγ : IsConvexCurve (2 * d) γ)
    (h0 : (0 : V (2 * d)) ∈ interior (convexHull ℝ (range γ))) :
    ∃ x : Fin (d + 1) → S1, (0 : V (2 * d)) ∈ convexHull ℝ (range (γ ∘ x)) :=
  theorem_2_8 γ (hγ.mono (Nat.le_succ _)) (interior_subset h0)

end ZeroMeanRoots
