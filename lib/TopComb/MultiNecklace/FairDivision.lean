module

public import TopComb.MultiNecklace.SlabRegions
public import TopComb.Volovikov.Ozaydin
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# Fair divisions of a cube by hyperplanes perpendicular to the axes

Let `S i` be a finite set of numbers in `(0, 1)`, for every coordinate direction `i`. The
hyperplanes `{x | x i = s}`, for `s ∈ S i`, cut the open cube `(0, 1)^ι` into boxes. An assignment
of the boxes to `k` persons is given by a function `c` from the space to `Fin k` with
`c x = c y` whenever `x` and `y` are on the same sides of all hyperplanes (`IsBoxColoring S c`).

* `HasFairDivisions ι n k`: for every finite measure `μ` that is concentrated on the open cube and
  vanishes on the hyperplanes perpendicular to the axes, for `n` integrable functions and for all
  numbers `m i ≥ 0` with sum `n (k - 1)` there is an assignment of the boxes with at most `m i`
  cuts in direction `i` for which every person gets the share `1 / k` of the integral of every
  function.
* `hasFairDivisions_of_isPrimePow`: this holds if `k` is a prime power. The divisions into
  successive slabs of `TopComb.MultiNecklace.SlabRegions` are parametrized by a deleted join, and
  the theorem of Özaydin and Volovikov gives a fair one.
* `HasFairDivisions.mul`: if it holds for `k₁` and `k₂`, then for `k₁ k₂` (Lemma 1 of
  arXiv:math/0610800).
* `hasFairDivisions`: this holds for all `k ≥ 1`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace TopComb.MultiNecklace

variable {ι : Type*}

/-- The function `c` is constant on the boxes into which the hyperplanes `{x | x i = s}`, for
`s ∈ S i`, cut the open cube. -/
def IsBoxColoring {κ : Type*} (S : ι → Finset ℝ) (c : (ι → ℝ) → κ) : Prop :=
  ∀ x ∈ openCube ι, ∀ y ∈ openCube ι, (∀ i, ∀ s ∈ S i, x i < s ↔ y i < s) → c x = c y

theorem IsBoxColoring.mono {κ : Type*} {S T : ι → Finset ℝ} {c : (ι → ℝ) → κ}
    (h : IsBoxColoring S c) (hST : ∀ i, S i ⊆ T i) : IsBoxColoring T c :=
  fun x hx y hy hxy => h x hx y hy fun i s hs => hxy i s (hST i hs)

variable (ι) in
/-- For every finite measure on the open cube that vanishes on the hyperplanes perpendicular to the
axes, for `n` integrable functions and numbers `m i` with sum `n (k - 1)`, the cube can be cut by at
most `m i` hyperplanes perpendicular to `e_i`, for all `i`, and the boxes can be distributed among
`k` persons such that every person gets the share `1 / k` of the integral of every function. -/
def HasFairDivisions [Fintype ι] (n k : ℕ) : Prop :=
  ∀ (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ], (∀ᵐ x ∂μ, x ∈ openCube ι) →
    (∀ i c, μ {x | x i = c} = 0) → ∀ f : Fin n → (ι → ℝ) → ℝ, (∀ l, Integrable (f l) μ) →
      ∀ m : ι → ℕ, ∑ i, m i = n * (k - 1) →
        ∃ S : ι → Finset ℝ, (∀ i, (S i).card ≤ m i) ∧ (∀ i, ∀ s ∈ S i, 0 < s ∧ s < 1) ∧
          ∃ c : (ι → ℝ) → Fin k, Measurable c ∧ IsBoxColoring S c ∧
            ∀ l j, ∫ x in c ⁻¹' {j}, f l x ∂μ = (∫ x, f l x ∂μ) / k

/-! ### Distributing the numbers of cuts -/

/-- The numbers `m i` are the numbers of elements in the fibers of a map from a finite set. -/
theorem exists_card_fiber_eq [Fintype ι] [DecidableEq ι] (m : ι → ℕ) {N : ℕ}
    (hN : ∑ i, m i = N) :
    ∃ d : Fin N → ι, ∀ i, (Finset.univ.filter fun v => d v = i).card = m i := by
  let e : (Σ i, Fin (m i)) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [hN])
  refine ⟨fun v => (e.symm v).1, fun i => ?_⟩
  rw [Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_sigma]
  simp

/-- If `∑ i, m i = ∑ j, a j`, then there is a matrix of natural numbers with these row and column
sums. -/
theorem exists_matrix_sum_eq [Fintype ι] {κ : Type*} [Fintype κ] (m : ι → ℕ) (a : κ → ℕ)
    (h : ∑ i, m i = ∑ j, a j) :
    ∃ M : κ → ι → ℕ, (∀ j, ∑ i, M j i = a j) ∧ ∀ i, ∑ j, M j i = m i := by
  classical
  obtain ⟨d, hd⟩ := exists_card_fiber_eq m h
  let e : (Σ j, Fin (a j)) ≃ Fin (∑ j, a j) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun j i => (Finset.univ.filter fun t : Fin (a j) => d (e ⟨j, t⟩) = i).card,
    fun j => ?_, fun i => ?_⟩
  · exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm.trans (by simp)
  · rw [← hd i]
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]

/-! ### Prime powers -/

section Slabs

variable [Fintype ι] {r N : ℕ}

omit [Fintype ι] in
/-- The parts of the persons in a division into slabs are unions of boxes: if in the direction `i`
there are `m i` slabs, not counting the last one, then at most `m i` cuts are needed. -/
theorem exists_boxColoring_slabRegion [DecidableEq ι] (hr : 0 < r) (dir : Fin (N + 1) → ι)
    {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) :
    ∃ S : ι → Finset ℝ,
      (∀ i, (S i).card ≤ (Finset.univ.filter fun v : Fin N => dir v.castSucc = i).card) ∧
      (∀ i, ∀ s ∈ S i, 0 < s ∧ s < 1) ∧
      ∃ c : (ι → ℝ) → Fin r, Measurable c ∧ IsBoxColoring S c ∧
        ∀ x ∈ openCube ι, x ∈ slabRegion dir z (c x) := by
  classical
  obtain ⟨w, hw, hmin⟩ := wellFounded_lt.has_min {v | slabCut dir z v = 1}
    (exists_slabCut_eq_one hz)
  let S (i : ι) : Finset ℝ := (Finset.univ.filter fun v : Fin N =>
    dir v.castSucc = i ∧ v.castSucc < w ∧ slabCut dir z v.castSucc ≠ 0).image
      fun v => slabCut dir z v.castSucc
  let c (x : ι → ℝ) : Fin r := if h : ∃ i, x ∈ slabRegion dir z i then h.choose else ⟨0, hr⟩
  have hc {x : ι → ℝ} {i : Fin r} (hx : x ∈ slabRegion dir z i) : c x = i := by
    have h : ∃ i, x ∈ slabRegion dir z i := ⟨i, hx⟩
    simp only [c, h, ↓reduceDIte]
    exact eq_of_mem_slabRegion hz h.choose_spec hx
  refine ⟨S, fun i => ?_, fun i s hs => ?_, c, ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · refine Finset.card_image_le.trans (Finset.card_le_card fun v hv => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.1
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨(slabCut_nonneg hz _).lt_of_ne' hv.2.2,
      (slabCut_le_one z _).lt_of_ne fun h => hmin _ h hv.2.1⟩
  · refine measurable_to_countable' fun j => ?_
    have h : c ⁻¹' {j} = slabRegion dir z j ∪
        ({_x : ι → ℝ | j = ⟨0, hr⟩} ∩ (⋃ i, slabRegion dir z i)ᶜ) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, mem_iUnion]
      by_cases h : ∃ i, x ∈ slabRegion dir z i
      · obtain ⟨i, hi⟩ := h
        rw [hc hi]
        constructor
        · rintro rfl
          exact Or.inl hi
        · rintro (hj | hj)
          · exact eq_of_mem_slabRegion hz hi hj
          · exact absurd ⟨i, hi⟩ hj.2
      · have h1 : c x = ⟨0, hr⟩ := dite_eq_right h
        rw [h1]
        constructor
        · intro hj
          exact Or.inr ⟨hj.symm, h⟩
        · rintro (hj | hj)
          · exact absurd ⟨j, hj⟩ h
          · exact hj.1.symm
    rw [h]
    exact (measurableSet_slabRegion z j).union ((MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun i => measurableSet_slabRegion z i).compl)
  · -- two points in the same box have the same first slab
    have hside : ∀ v ≤ w, x (dir v) < slabCut dir z v ↔ y (dir v) < slabCut dir z v := by
      intro v hv
      rcases hv.eq_or_lt with rfl | hv
      · rw [hw]
        exact iff_of_true (hx _).2 (hy _).2
      · by_cases h0 : slabCut dir z v = 0
        · rw [h0]
          exact iff_of_false (hx _).1.not_gt (hy _).1.not_gt
        · obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.2 (hv.trans_le (Fin.le_last w)).ne
          exact hxy _ _ (Finset.mem_image_of_mem _ (by simp [hv, h0]))
    obtain ⟨i, v, hv, hf⟩ := exists_mem_slabRegion (dir := dir) hz hx
    have hvw : v ≤ w := by
      by_contra! h
      exact absurd (hf.2 w h) (by rw [hw]; exact (hx _).2.not_ge)
    have h1 : x ∈ slabRegion dir z i := ⟨v, hv, hf⟩
    have h2 : y ∈ slabRegion dir z i := ⟨v, hv, (hside v hvw).1 hf.1, fun u hu =>
      not_lt.1 fun h => absurd ((hside u (hu.le.trans hvw)).2 h) (hf.2 u hu).not_gt⟩
    rw [hc h1, hc h2]
  · obtain ⟨i, hi⟩ := exists_mem_slabRegion (dir := dir) hz hx
    rwa [hc hi]

end Slabs

/-- **Fair divisions among a prime power of persons.** -/
theorem hasFairDivisions_of_isPrimePow [Fintype ι] (n : ℕ) {k : ℕ} (hk : IsPrimePow k) :
    HasFairDivisions ι n k := by
  classical
  intro μ _ hcube hμ f hf m hm
  have hk0 : 0 < k := hk.pos
  cases n with
  | zero =>
    exact ⟨fun _ => ∅, fun i => by simp, fun i s hs => by simp at hs, fun _ => ⟨0, hk0⟩,
      measurable_const, fun _ _ _ _ _ => rfl, fun l => l.elim0⟩
  | succ D =>
    rw [mul_comm] at hm
    obtain ⟨d, hd⟩ := exists_card_fiber_eq m hm
    have hNpos : 0 < (k - 1) * (D + 1) := by
      have := hk.two_le
      exact Nat.mul_pos (by omega) D.succ_pos
    let dir : Fin ((k - 1) * (D + 1) + 1) → ι := Fin.snoc (α := fun _ => ι) d (d ⟨0, hNpos⟩)
    let F (z : Fin k → Fin ((k - 1) * (D + 1) + 1) → ℝ) (i : Fin k) (l : Fin (D + 1)) : ℝ :=
      ∫ x in slabRegion dir z i, f l x ∂μ
    obtain ⟨z, hz, hzero⟩ : ∃ z ∈ J k ((k - 1) * (D + 1)), pr (F z) = 0 := by
      by_contra! h
      refine not_exists_srMap_of_isPrimePow k D hk (exists_srMap_SW_iff.2
        ⟨fun z => pr (F z), continuous_pr.comp_continuousOn ?_, fun z hz => ⟨pr_mem_W _, h z hz⟩,
          fun π z _ => ?_⟩)
      · exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun l =>
          continuousOn_setIntegral_slabRegion hcube hμ (hf l) i
      · have h1 : F (tupAct π z) = tupAct π (F z) := by
          funext i l
          simp only [F, slabRegion_tupAct]
          rfl
        change pr (F (tupAct π z)) = _
        rw [h1, pr_tupAct]
    obtain ⟨S, hS, hS', c, hc, hSc, hcz⟩ := exists_boxColoring_slabRegion hk0 dir hz
    refine ⟨S, fun i => (hS i).trans (le_of_eq ?_), hS', c, hc, hSc, fun l j => ?_⟩
    · rw [← hd i]
      simp only [dir, Fin.snoc_castSucc]
    · have h1 : ∫ x in c ⁻¹' {j}, f l x ∂μ = F z j l := by
        refine setIntegral_congr_set ?_
        filter_upwards [hcube] with x hx
        refine ⟨fun h => ?_, fun h => eq_of_mem_slabRegion hz (hcz x hx) h⟩
        have h2 := hcz x hx
        rwa [show c x = j from h] at h2
      have h2 : ∑ i, F z i l = ∫ x, f l x ∂μ := sum_setIntegral_slabRegion hcube hz (hf l)
      have h3 : ∀ i, F z i l = F z j l := fun i => congrFun (pr_eq_zero_iff.1 hzero i j) l
      have h4 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
      rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h2
      rw [h1, ← h2, mul_div_cancel_left₀ _ h4]

/-! ### Products -/

/-- **Fair divisions among a product of numbers of persons** (Lemma 1 of arXiv:math/0610800). The
cube is first divided among `k₁` groups, and then the part of every group is divided among its
`k₂` members. -/
theorem HasFairDivisions.mul [Fintype ι] {n k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : HasFairDivisions ι n k₁) (h₂ : HasFairDivisions ι n k₂) :
    HasFairDivisions ι n (k₁ * k₂) := by
  classical
  intro μ _ hcube hμ f hf m hm
  have hsum : ∑ i, m i = ∑ j : Option (Fin k₁), j.elim (n * (k₁ - 1)) fun _ => n * (k₂ - 1) := by
    rw [hm, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₁.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₂.ne'
    have h : a.succ * b.succ - 1 = a + a.succ * b := by
      rw [Nat.mul_succ]
      omega
    rw [h]
    simp only [Nat.succ_sub_one]
    ring
  obtain ⟨M, hM, hM'⟩ := exists_matrix_sum_eq m _ hsum
  obtain ⟨S₀, hS₀, hS₀', c₀, hc₀, hSc₀, h0⟩ := h₁ μ hcube hμ f hf (M none) (hM none)
  have hstep (j : Fin k₁) := h₂ (μ.restrict (c₀ ⁻¹' {j})) (ae_restrict_of_ae hcube)
    (fun i a => Measure.absolutelyContinuous_of_le Measure.restrict_le_self (hμ i a)) f
    (fun l => (hf l).integrableOn)
    (M (some j)) (hM (some j))
  choose S hS hS' c hc hSc h using hstep
  refine ⟨fun i => S₀ i ∪ Finset.univ.biUnion fun j => S j i, fun i => ?_, fun i s hs => ?_,
    fun x => finProdFinEquiv (c₀ x, c (c₀ x) x), ?_, fun x hx y hy hxy => ?_, fun l p => ?_⟩
  · rw [← hM' i, Fintype.sum_option]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hS₀ i)
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hS j i)))
  · rcases Finset.mem_union.1 hs with hs | hs
    · exact hS₀' i s hs
    · obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
      exact hS' j i s hs
  · have hcc : Measurable fun x => c (c₀ x) x :=
      (measurable_from_prod_countable_right (f := fun p : Fin k₁ × (ι → ℝ) => c p.1 p.2)
        fun j => hc j).comp (hc₀.prodMk measurable_id)
    exact (Measurable.of_discrete (f := finProdFinEquiv)).comp (hc₀.prodMk hcc)
  · have h1 : c₀ x = c₀ y := hSc₀ x hx y hy fun i s hs => hxy i s (Finset.mem_union_left _ hs)
    have h2 : c (c₀ x) x = c (c₀ x) y := hSc _ x hx y hy fun i s hs =>
      hxy i s (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hs⟩))
    simp only [h2]
    rw [h1]
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    have hset : (fun x => finProdFinEquiv (c₀ x, c (c₀ x) x)) ⁻¹' {finProdFinEquiv (j₁, j₂)} =
        c j₁ ⁻¹' {j₂} ∩ c₀ ⁻¹' {j₁} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        mem_inter_iff]
      constructor
      · rintro ⟨rfl, hx⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨rfl, hx⟩
    have h1 := h j₁ l j₂
    rw [Measure.restrict_restrict (hc j₁ (measurableSet_singleton j₂)), h0 l j₁] at h1
    rw [hset, h1, Nat.cast_mul, div_div]

/-- **Fair divisions of the cube** among any number `k ≥ 1` of persons. -/
theorem hasFairDivisions [Fintype ι] (n : ℕ) {k : ℕ} (hk : 0 < k) : HasFairDivisions ι n k := by
  induction k using induction_on_primes with
  | zero => exact absurd hk (lt_irrefl 0)
  | one =>
    intro μ _ hcube hμ f hf m hm
    refine ⟨fun _ => ∅, fun i => by simp, fun i s hs => by simp at hs, fun _ => 0,
      measurable_const, fun _ _ _ _ _ => rfl, fun l j => ?_⟩
    have h : (fun _ : ι → ℝ => (0 : Fin 1)) ⁻¹' {j} = univ :=
      eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [h, setIntegral_univ, Nat.cast_one, div_one]
  | prime_mul p a hp ih =>
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at hk
    exact (hasFairDivisions_of_isPrimePow n hp.isPrimePow).mul hp.pos ha (ih ha)

end TopComb.MultiNecklace
