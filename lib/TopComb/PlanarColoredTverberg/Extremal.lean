module

public import TopComb.PlanarColoredTverberg.Exchange
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Rainbow triangles with a common point: the extremal choice

`n` points of each of three colors in the plane are divided into `n` rainbow triples. Among all
divisions and all points `x` of the plane, the largest distance `δ` from `x` to the convex hulls of
the triples attains a minimum, and the number of triples at distance `δ` is made as small as
possible. If `δ > 0`, then the closest points of the triples at distance `δ` surround `x`, and the
exchange lemma, applied to two or three of these triples, gives a better division. So `δ = 0`.
-/

namespace TopComb.PlanarColoredTverberg

open scoped InnerProductSpace

/-- The convex hull of three points. -/
def hull (q : Fin 3 → Plane) : Set Plane := convexHull ℝ (Set.range q)

theorem isCompact_hull (q : Fin 3 → Plane) : IsCompact (hull q) :=
  (Set.finite_range q).isCompact_convexHull ℝ

theorem hull_nonempty (q : Fin 3 → Plane) : (hull q).Nonempty :=
  (Set.range_nonempty q).convexHull

theorem exists_weights {q : Fin 3 → Plane} {y : Plane} (h : y ∈ hull q) :
    ∃ w : Fin 3 → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ ∑ c, w c • q c = y := by
  classical
  rw [hull, convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, w, h1, h2, h3⟩ := h
  refine ⟨fun c => if c ∈ s then w c else 0, fun c => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with hc
    exacts [h1 c hc, le_rfl]
  · simpa using h2
  · rw [s.affineCombination_eq_linear_combination _ _ h2] at h3
    simpa using h3

/-- The closest point of a compact convex set, and the halfplane that it determines. -/
theorem exists_closest {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (x : Plane) : ∃ y ∈ K, Metric.infDist x K = ‖y - x‖ ∧
      ∀ p ∈ K, ‖y - x‖ ^ 2 ≤ ⟪p - x, y - x⟫_ℝ := by
  obtain ⟨y, hy, h⟩ := hK.exists_infDist_eq_dist hn x
  refine ⟨y, hy, by rw [h, dist_comm, dist_eq_norm], fun p hp => ?_⟩
  have h1 : ‖x - y‖ = ⨅ w : K, ‖x - w‖ := by
    rw [← dist_eq_norm, ← h, Metric.infDist_eq_iInf]
    simp only [dist_eq_norm]
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hc hy).1 h1 p hp
  have h3 : p - x = (p - y) + (y - x) := by abel
  rw [h3, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm]
  have h4 : ⟪x - y, p - y⟫_ℝ = -⟪y - x, p - y⟫_ℝ := by rw [← neg_sub y x, inner_neg_left]
  linarith

theorem exists_separating {q : Fin 3 → Plane} {x : Plane} {r : ℝ} (hr : 0 < r)
    (h : r ≤ Metric.infDist x (hull q)) : ∃ w : Plane, ‖w‖ = 1 ∧
      ∀ c, r⁻¹ * Metric.infDist x (hull q) ≤ ⟪r⁻¹ • (q c - x), w⟫_ℝ := by
  obtain ⟨y, -, h1, h2⟩ := exists_closest (isCompact_hull q) (convex_convexHull ℝ _)
    (hull_nonempty q) x
  rw [h1] at h ⊢
  have h3 : 0 < ‖y - x‖ := hr.trans_le h
  refine ⟨‖y - x‖⁻¹ • (y - x), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne'],
    fun c => ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
  rw [le_inv_mul_iff₀ h3, ← sq]
  exact h2 _ (subset_convexHull ℝ _ ⟨c, rfl⟩)

theorem Meets.infDist_le {q : Fin 3 → Plane} {x : Plane} {r : ℝ} (hr : 0 < r)
    (h : Meets fun c => r⁻¹ • (q c - x)) : Metric.infDist x (hull q) ≤ r := by
  by_contra! h1
  obtain ⟨w, hw, h2⟩ := exists_separating hr h1.le
  exact h ⟨w, hw, fun c => ((one_lt_inv_mul₀ hr).2 h1).trans_le (h2 c)⟩

theorem Strict.infDist_lt {q : Fin 3 → Plane} {x : Plane} {r : ℝ} (hr : 0 < r)
    (h : Strict fun c => r⁻¹ • (q c - x)) : Metric.infDist x (hull q) < r := by
  by_contra! h1
  obtain ⟨w, hw, h2⟩ := exists_separating hr h1
  exact h ⟨w, hw, fun c => ((one_le_inv_mul₀ hr).2 h1).trans (h2 c)⟩

/-- The exchange lemma for a finite set of points of contact: if the origin is in the convex hull
of the points of contact, then two or three of the triples can be improved. -/
theorem exists_improves {ι : Type*} {p : Fin 3 → ι → Plane} {u : ι → Plane} {A : Set ι}
    (hu : ∀ i ∈ A, ‖u i‖ = 1) (hp : ∀ i ∈ A, ∀ c, 1 ≤ ⟪p c i, u i⟫_ℝ)
    (hw : ∀ i ∈ A, ∃ w : Fin 3 → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ ∑ c, w c • p c i = u i)
    (h0 : (0 : Plane) ∈ convexHull ℝ (u '' A)) :
    ∃ (m : ℕ) (e : Fin m ↪ ι), (∀ j, e j ∈ A) ∧ Improves fun c j => p c (e j) := by
  obtain ⟨κ, _, z, w, hz, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull h0
  choose f hf hfz using fun j => hz ⟨j, rfl⟩
  have hzi : Function.Injective z := hai.injective
  have hcard : Fintype.card κ ≤ 3 := by
    rcases isEmpty_or_nonempty κ with _ | _
    · simp
    have h1 := hai.finrank_vectorSpan_add_one
    have h2 := (vectorSpan ℝ (Set.range z)).finrank_le
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
    omega
  -- number the points of contact
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m := ⟨_, rfl⟩
  let g : Fin m ≃ κ := (finCongr hm.symm).trans (Fintype.equivFin κ).symm
  have hfi : Function.Injective (f ∘ g) := by
    intro i j hij
    apply g.injective
    apply hzi
    rw [← hfz, ← hfz]
    exact congrArg u hij
  refine ⟨m, ⟨f ∘ g, hfi⟩, fun j => hf _, ?_⟩
  have hw1' : ∑ j, w (g j) = 1 := by rw [← hw1]; exact g.sum_comp w
  have hwz' : ∑ j, w (g j) • u (f (g j)) = 0 := by
    rw [← hwz]
    simp only [hfz]
    exact g.sum_comp fun j => w j • z j
  have hui : ∀ i j, u (f (g i)) = u (f (g j)) → i = j := fun i j h => by
    rw [hfz, hfz] at h; exact g.injective (hzi h)
  -- unit vectors that are multiples of each other
  have hpar : ∀ i j (a b : ℝ), 0 < a → a • u (f (g i)) = b • u (f (g j)) →
      u (f (g i)) = u (f (g j)) ∨ u (f (g i)) = -u (f (g j)) := by
    intro i j a b ha h
    have h1 := congrArg norm h
    rw [norm_smul, norm_smul, hu _ (hf _), hu _ (hf _), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, mul_one, mul_one] at h1
    rcases abs_choice b with h2 | h2
    · left
      rw [h2] at h1
      exact smul_right_injective _ ha.ne' (by simp only; rw [h, h1])
    · right
      rw [h2] at h1
      exact smul_right_injective _ ha.ne' (by simp only; rw [h, h1]; simp)
  rw [hm] at hcard
  interval_cases m
  · simp at hw1'
  · exfalso
    simp only [Finset.univ_unique, Finset.sum_singleton] at hwz'
    have h1 := congrArg norm hwz'
    rw [norm_smul, hu _ (hf _), norm_zero, mul_one, norm_eq_zero] at h1
    exact (hw0 _).ne' h1
  · rw [Fin.sum_univ_two] at hwz'
    refine improves_two (u := fun j => u (f (g j))) (hu _ (hf _)) ?_ (fun j => hp _ (hf _))
      fun j => hw _ (hf _)
    refine (hpar 1 0 _ (-w (g 0)) (hw0 (g 1)) ?_).resolve_left fun h => by simpa using hui _ _ h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hwz'
  · rw [Fin.sum_univ_three] at hwz'
    refine improves_three (u := fun j => u (f (g j))) (l := fun j => w (g j))
      ⟨fun j => hu _ (hf _), fun j => hw0 _, hwz', fun hd => ?_⟩ (fun j => hp _ (hf _))
      fun j => hw _ (hf _)
    -- all three points of contact would lie on a line through the origin
    have h1 : u (f (g 0)) = -u (f (g 1)) := by
      refine ((hpar 0 1 1 ⟪u (f (g 0)), u (f (g 1))⟫_ℝ one_pos ?_)).resolve_left
        fun h => by simpa using hui _ _ h
      have h2 : det (u (f (g 0))) (u (f (g 1))) = 0 := by
        have h3 : det (w (g 0) • u (f (g 0))) (w (g 1) • u (f (g 1))) =
            (w (g 0) * w (g 1)) * det (u (f (g 0))) (u (f (g 1))) := by simp [det]; ring
        rw [h3] at hd
        exact (mul_eq_zero.1 hd).resolve_left (mul_pos (hw0 _) (hw0 _)).ne'
      have h4 := real_inner_self_eq_norm_sq (u (f (g 1)))
      rw [hu _ (hf _), inner_eq] at h4
      simp only [det] at h2
      ext i
      fin_cases i <;> simp [inner_eq]
      · linear_combination (-(u (f (g 0)) 0)) * h4 + u (f (g 1)) 1 * h2
      · linear_combination (-(u (f (g 0)) 1)) * h4 - u (f (g 1)) 0 * h2
    rcases hpar 2 1 (w (g 2)) (w (g 0) - w (g 1)) (hw0 _) (by
      rw [h1, smul_neg] at hwz'
      rw [sub_smul, eq_comm, ← sub_eq_zero, ← neg_eq_zero, ← hwz']
      abel) with h2 | h2
    · simpa using hui _ _ h2
    · rw [← h1] at h2
      simpa using hui _ _ h2

/-- A finite set of unit vectors without the origin in its convex hull lies in an open
halfplane. -/
theorem exists_inner_pos {ι : Type*} [Finite ι] {u : ι → Plane} {A : Set ι}
    (h0 : (0 : Plane) ∉ convexHull ℝ (u '' A)) : ∃ w : Plane, ∀ i ∈ A, 0 < ⟪u i, w⟫_ℝ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy, -, h⟩ := exists_closest ((A.toFinite.image u).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) (hA.image u).convexHull 0
  refine ⟨y, fun i hi => ?_⟩
  have h1 := h _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  simp only [sub_zero] at h1
  have h2 : y ≠ 0 := by rintro rfl; exact h0 hy
  exact (by positivity : 0 < ‖y‖ ^ 2).trans_le h1

variable {n : ℕ} (P : Fin 3 → Fin n → Plane)

/-- The triple `i` of a division of the points into rainbow triples. -/
def triple (π : Fin 3 → Equiv.Perm (Fin n)) (i : Fin n) : Fin 3 → Plane := fun c => P c (π c i)

/-- The largest distance to the triples attains its minimum. -/
theorem exists_minimum (hn : 0 < n) : ∃ (δ : ℝ) (π : Fin 3 → Equiv.Perm (Fin n)) (x : Plane),
    (∀ i, Metric.infDist x (hull (triple P π i)) ≤ δ) ∧
      ∀ π' x', ∃ i, δ ≤ Metric.infDist x' (hull (triple P π' i)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let f : (Fin 3 → Equiv.Perm (Fin n)) → Plane → ℝ := fun π x =>
    Finset.univ.sup' hne fun i => Metric.infDist x (hull (triple P π i))
  have hf : ∀ π, ∃ x, ∀ x', f π x ≤ f π x' := by
    intro π
    refine (Continuous.finset_sup'_apply hne fun i _ =>
      Metric.continuous_infDist_pt _).exists_forall_le ?_
    obtain ⟨R, hR⟩ := (isCompact_hull (triple P π ⟨0, hn⟩)).isBounded.exists_norm_le
    refine Filter.tendsto_atTop_mono (f := fun x => ‖x‖ - R) (fun x => ?_)
      (Filter.tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cocompact_atTop))
    refine le_trans ?_ (Finset.le_sup' (fun i => Metric.infDist x (hull (triple P π i)))
      (Finset.mem_univ ⟨0, hn⟩))
    refine (Metric.le_infDist (hull_nonempty _)).2 fun y hy => ?_
    rw [dist_eq_norm]
    linarith [hR y hy, norm_sub_norm_le x y]
  choose x hx using hf
  obtain ⟨π, -, hπ⟩ := Finset.exists_min_image Finset.univ (fun π => f π (x π))
    ⟨1, Finset.mem_univ _⟩
  refine ⟨f π (x π), π, x π, fun i => Finset.le_sup' (fun i => Metric.infDist (x π)
    (hull (triple P π i))) (Finset.mem_univ i), fun π' x' => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne fun i =>
    Metric.infDist x' (hull (triple P π' i))
  exact ⟨i, hi ▸ (hπ π' (Finset.mem_univ _)).trans (hx π' x')⟩

/-- **Bárány and Larman, for labelled points**: `n` points of each of three colors in the plane can
be divided into `n` rainbow triples whose convex hulls have a common point. -/
theorem exists_common_point : ∃ (π : Fin 3 → Equiv.Perm (Fin n)) (x : Plane),
    ∀ i, x ∈ convexHull ℝ (Set.range fun c => P c (π c i)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, fun i => i.elim0⟩
  obtain ⟨δ, π₀, x₀, h₀, hmin⟩ := exists_minimum P hn
  rcases le_or_gt δ 0 with hδ | hδ
  · refine ⟨π₀, x₀, fun i => ?_⟩
    have h1 := (h₀ i).trans hδ
    exact ((isCompact_hull (triple P π₀ i)).isClosed.mem_iff_infDist_zero (hull_nonempty _)).2
      (le_antisymm h1 Metric.infDist_nonneg)
  exfalso
  -- the smallest number of triples at distance `δ`
  have hex : ∃ N : ℕ, ∃ (π : Fin 3 → Equiv.Perm (Fin n)) (x : Plane),
      (∀ i, Metric.infDist x (hull (triple P π i)) ≤ δ) ∧
        (Finset.univ.filter fun i => Metric.infDist x (hull (triple P π i)) = δ).card = N :=
    ⟨_, π₀, x₀, h₀, rfl⟩
  obtain ⟨π, x, h, hN⟩ := Nat.find_spec hex
  have hN' : ∀ (π' : Fin 3 → Equiv.Perm (Fin n)),
      (∀ i, Metric.infDist x (hull (triple P π' i)) ≤ δ) →
      ¬(Finset.univ.filter fun i => Metric.infDist x (hull (triple P π' i)) = δ).card <
        (Finset.univ.filter fun i => Metric.infDist x (hull (triple P π i)) = δ).card := by
    intro π' h' hlt
    rw [hN] at hlt
    exact Nat.find_min hex hlt ⟨π', x, h', rfl⟩
  clear hN
  let A : Set (Fin n) := {i | Metric.infDist x (hull (triple P π i)) = δ}
  choose y hy hyd hyi using fun i => exists_closest (isCompact_hull (triple P π i))
    (convex_convexHull ℝ _) (hull_nonempty _) x
  let u : Fin n → Plane := fun i => δ⁻¹ • (y i - x)
  let Q : Fin 3 → Fin n → Plane := fun c a => δ⁻¹ • (P c a - x)
  have hyA : ∀ i ∈ A, ‖y i - x‖ = δ := fun i hi => by rw [← hyd i]; exact hi
  by_cases h0 : (0 : Plane) ∈ convexHull ℝ (u '' A)
  · -- exchange points of two or three triples
    obtain ⟨m, e, heA, ρ, h1, j₀, h2⟩ := exists_improves (p := fun c i => Q c (π c i))
      (u := u) (A := A) (fun i hi => by
        rw [norm_smul, hyA i hi, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ),
          inv_mul_cancel₀ hδ.ne'])
      (fun i hi c => by
        have h3 := hyi i _ (subset_convexHull ℝ _ ⟨c, rfl⟩)
        rw [hyA i hi] at h3
        simp only [Q, u, real_inner_smul_left, real_inner_smul_right]
        rw [le_inv_mul_iff₀ hδ, le_inv_mul_iff₀ hδ]
        simpa [triple, sq] using h3)
      (fun i hi => by
        obtain ⟨w, h3, h4, h5⟩ := exists_weights (hy i)
        refine ⟨w, h3, h4, ?_⟩
        simp only [Q, u, ← h5, smul_comm _ δ⁻¹, ← Finset.smul_sum, smul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_smul, h4, one_smul]
        rfl) h0
    let π' : Fin 3 → Equiv.Perm (Fin n) := fun c =>
      ((ρ c).viaFintypeEmbedding e).trans (π c)
    have h3 : ∀ j, triple P π' (e j) = fun c => P c (π c (e (ρ c j))) := by
      intro j; funext c
      simp [triple, π', Equiv.Perm.viaFintypeEmbedding_apply_image]
    have h4 : ∀ i, i ∉ Set.range e → triple P π' i = triple P π i := by
      intro i hi; funext c
      simp [triple, π', Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi]
    have h5 : ∀ j, Metric.infDist x (hull (triple P π' (e j))) ≤ δ := fun j =>
      Meets.infDist_le hδ (by rw [h3]; exact h1 j)
    refine hN' π' (fun i => ?_) (Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩)
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact h5 j
      · rw [h4 i hi]
        exact h i
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hr : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hr
        exact heA j
      · rw [← h4 i hr]
        exact hi.2
    · have h6 := (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ (e j₀), heA j₀⟩))).2
      have h7 : Metric.infDist x (hull (triple P π' (e j₀))) < δ :=
        Strict.infDist_lt hδ (by rw [h3]; exact h2)
      exact h7.ne h6
  · -- move the point `x`
    obtain ⟨w, hw⟩ := exists_inner_pos h0
    have h1 : ∀ i, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Metric.infDist (x + ε • w) (hull (triple P π i)) < δ := by
      intro i
      by_cases hi : i ∈ A
      · have h2 : ∀ᶠ ε : ℝ in nhds 0, ε * ‖w‖ ^ 2 < 2 * ⟪y i - x, w⟫_ℝ := by
          have h3 : 0 < 2 * ⟪y i - x, w⟫_ℝ := by
            have h4 := hw i hi
            simp only [u, real_inner_smul_left] at h4
            have := pos_of_mul_pos_right h4 (inv_nonneg.2 hδ.le)
            positivity
          have h4 : Filter.Tendsto (fun ε : ℝ => ε * ‖w‖ ^ 2) (nhds 0) (nhds (0 * ‖w‖ ^ 2)) :=
            (continuous_id.mul continuous_const).tendsto 0
          rw [zero_mul] at h4
          exact h4.eventually_lt_const h3
        filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with ε h3 h4
        refine (Metric.infDist_le_dist_of_mem (hy i)).trans_lt ?_
        rw [dist_eq_norm, ← hyA i hi]
        refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        have h5 : x + ε • w - y i = ε • w - (y i - x) := by abel
        rw [h5, norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs,
          sq_abs, real_inner_comm]
        nlinarith [mul_pos (Set.mem_Ioi.1 h4) (sub_pos.2 h3)]
      · have h2 : Metric.infDist (x + (0 : ℝ) • w) (hull (triple P π i)) < δ := by
          rw [zero_smul, add_zero]
          exact lt_of_le_of_ne (h i) hi
        have h3 : Continuous fun ε : ℝ => Metric.infDist (x + ε • w) (hull (triple P π i)) :=
          (Metric.continuous_infDist_pt _).comp
            (continuous_const.add (continuous_id.smul continuous_const))
        exact nhdsWithin_le_nhds (h3.continuousAt.eventually_lt continuousAt_const h2)
    obtain ⟨ε, h2⟩ := (Filter.eventually_all.2 h1).exists
    obtain ⟨i, hi⟩ := hmin π (x + ε • w)
    exact (h2 i).not_ge hi

end TopComb.PlanarColoredTverberg
