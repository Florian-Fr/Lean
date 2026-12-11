module

public import TopComb.PLMfd.LinkInvariance
public import TopComb.PLMfd.Ball
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Link

@[expose] public section

/-!
# The link of a point in a simplex

This file provides the model cone neighbourhoods against which vertex links in PL manifolds are
compared.

Let `Δ = stdFace univ ⊆ ℝ^(n+2)` be the standard `(n+1)`-simplex, `p ∈ Δ`, and `P` the support
of `p`. Then `Δ` is the cone from `p` over the union of the faces of `Δ` not containing the face
spanned by `P`. Abstractly that union is `deletion (simplex univ) P` (`TopComb.linkModel p`).

## Main results

* `TopComb.isConeNbhd_linkModel`: `linkModel p` is the base of a cone neighbourhood of `p` in `Δ`
  (in fact `Δ = coneSet p (linkModel p)`).
* `TopComb.isPLSphere_linkModel`: if `p` is interior (`P = univ`), it is a PL `n`-sphere.
* `TopComb.isPLBall_linkModel`: if `p` is a boundary point (`P ≠ univ`), it is a PL `n`-ball (by
  TauCeti's `isCombinatorialBall_closedStar_inf_deletion`).
-/

noncomputable section

open Set Filter Topology TauCeti TopComb PreAbstractSimplicialComplex

namespace TopComb

variable {n : ℕ}

/-- The support of `p`. -/
def suppSet (p : Fin (n + 2) → ℝ) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun i => p i ≠ 0

/-- The union of the faces of the simplex that miss some vertex of the support of `p`. -/
def linkModel (p : Fin (n + 2) → ℝ) : Set (Fin (n + 2) → ℝ) :=
  realizedCoords (deletion (simplex Finset.univ) (suppSet p))

theorem mem_suppSet {p : Fin (n + 2) → ℝ} {i : Fin (n + 2)} : i ∈ suppSet p ↔ p i ≠ 0 := by
  simp [suppSet]

theorem mem_linkModel_iff {p y : Fin (n + 2) → ℝ} :
    y ∈ linkModel p ↔ y ∈ stdFace (Finset.univ : Finset (Fin (n + 2))) ∧
      ∃ i ∈ suppSet p, y i = 0 := by
  rw [linkModel, mem_realizedCoords_iff, mem_stdFace_iff, mem_deletion, mem_simplex]
  constructor
  · rintro ⟨h0, h1, -, hP⟩
    refine ⟨⟨h0, h1, by simp⟩, ?_⟩
    by_contra h
    push Not at h
    exact hP fun i hi => by simpa using h i hi
  · rintro ⟨⟨h0, h1, -⟩, i, hi, hyi⟩
    refine ⟨h0, h1, ⟨?_, Finset.subset_univ _⟩, fun hP => by simpa [hyi] using hP hi⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : ∑ i, y i = 0 := Finset.sum_eq_zero fun j _ => by simpa using hne (Finset.mem_univ j)
    rw [h1] at this
    exact one_ne_zero this

variable {p : Fin (n + 2) → ℝ} (hp : p ∈ stdFace (Finset.univ : Finset (Fin (n + 2))))
include hp

theorem suppSet_nonempty : (suppSet p).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, suppSet, Finset.filter_eq_empty_iff] at h
  have h1 := (mem_stdFace_iff.1 hp).2.1
  rw [Finset.sum_eq_zero fun j _ => by simpa using h (Finset.mem_univ j)] at h1
  exact zero_ne_one h1

theorem pos_of_mem_suppSet {i : Fin (n + 2)} (hi : i ∈ suppSet p) : 0 < p i :=
  ((mem_stdFace_iff.1 hp).1 i).lt_of_ne' (mem_suppSet.1 hi)

/-- The gauge `min_{i ∈ P} x i / p i`. -/
def gaugeMin (x : Fin (n + 2) → ℝ) : ℝ :=
  (suppSet p).inf' (suppSet_nonempty hp) fun i => x i / p i

theorem gaugeMin_le (x : Fin (n + 2) → ℝ) {i : Fin (n + 2)} (hi : i ∈ suppSet p) :
    gaugeMin hp x ≤ x i / p i :=
  Finset.inf'_le _ hi

theorem exists_gaugeMin_eq (x : Fin (n + 2) → ℝ) :
    ∃ i ∈ suppSet p, x i / p i = gaugeMin hp x := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (suppSet_nonempty hp) fun i => x i / p i
  exact ⟨i, hi, h.symm⟩

theorem gaugeMin_of_mem_linkModel {y : Fin (n + 2) → ℝ} (hy : y ∈ linkModel p) :
    gaugeMin hp y = 0 := by
  obtain ⟨hyΔ, i, hi, hyi⟩ := mem_linkModel_iff.1 hy
  refine le_antisymm ?_ ?_
  · calc gaugeMin hp y ≤ y i / p i := gaugeMin_le hp y hi
      _ = 0 := by rw [hyi, zero_div]
  · obtain ⟨j, hj, hjeq⟩ := exists_gaugeMin_eq hp y
    rw [← hjeq]
    exact div_nonneg ((mem_stdFace_iff.1 hyΔ).1 j) (pos_of_mem_suppSet hp hj).le

theorem gaugeMin_cone {y : Fin (n + 2) → ℝ} (hy : y ∈ linkModel p) {t : ℝ} (ht : 0 ≤ t) :
    gaugeMin hp (t • y + (1 - t) • p) = 1 - t := by
  have hval : ∀ i ∈ suppSet p, (t • y + (1 - t) • p) i / p i = t * (y i / p i) + (1 - t) :=
    fun i hi => by
      have := (pos_of_mem_suppSet hp hi).ne'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
  have h0 := gaugeMin_of_mem_linkModel hp hy
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj, hjeq⟩ := exists_gaugeMin_eq hp y
    calc gaugeMin hp (t • y + (1 - t) • p) ≤ (t • y + (1 - t) • p) j / p j := gaugeMin_le hp _ hj
      _ = t * (y j / p j) + (1 - t) := hval j hj
      _ = 1 - t := by rw [hjeq, h0, mul_zero, zero_add]
  · obtain ⟨j, hj, hjeq⟩ := exists_gaugeMin_eq hp (t • y + (1 - t) • p)
    rw [← hjeq, hval j hj]
    have := gaugeMin_le hp y hj
    rw [h0] at this
    nlinarith

omit hp in
theorem notMem_linkModel : p ∉ linkModel p := by
  intro h
  obtain ⟨-, i, hi, hpi⟩ := mem_linkModel_iff.1 h
  exact mem_suppSet.1 hi hpi

/-- The cone from `p` over its link model is injective. -/
theorem isConeInjective_linkModel : IsConeInjective p (linkModel p) := by
  intro y hy y' hy' t ht t' ht' hEq
  have h1 := gaugeMin_cone hp hy ht.1
  have h2 := gaugeMin_cone hp hy' ht'.1
  rw [hEq, h2] at h1
  have htt : t = t' := by linarith
  subst htt
  rcases eq_or_ne t 0 with h0 | h0
  · exact .inl ⟨h0, h0⟩
  · exact .inr ⟨rfl, smul_right_injective _ h0 (add_right_cancel hEq)⟩

/-- **The simplex is the cone from `p` over its link model.** -/
theorem coneSet_linkModel :
    coneSet p (linkModel p) = stdFace (Finset.univ : Finset (Fin (n + 2))) := by
  obtain ⟨hp0, hp1, -⟩ := mem_stdFace_iff.1 hp
  ext x
  constructor
  · rintro ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    obtain ⟨hy0, hy1, -⟩ := mem_stdFace_iff.1 (mem_linkModel_iff.1 hy).1
    refine mem_stdFace_iff.2 ⟨fun i => ?_, ?_, by simp⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hy0 i
      have := hp0 i
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hy1, hp1]
      ring
  · intro hx
    obtain ⟨hx0, hx1, -⟩ := mem_stdFace_iff.1 hx
    by_cases hxp : x = p
    · -- the apex: take any point of the link model
      subst hxp
      obtain ⟨i, hi⟩ := suppSet_nonempty hp
      set j : Fin (n + 2) := if i = 0 then 1 else 0
      have hji : j ≠ i := by
        simp only [j]
        split_ifs with h
        · rw [h]; exact Fin.zero_ne_one.symm
        · exact Ne.symm h
      refine ⟨Pi.single j 1, mem_linkModel_iff.2 ⟨mem_stdFace_iff.2 ⟨fun k => ?_, by simp,
        by simp⟩, i, hi, by simp [hji.symm]⟩, 0, ⟨le_rfl, zero_le_one⟩,
        by simp⟩
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · set m := gaugeMin hp x
      have hm0 : 0 ≤ m := by
        obtain ⟨j, hj, hjeq⟩ := exists_gaugeMin_eq hp x
        change 0 ≤ gaugeMin hp x
        rw [← hjeq]
        exact div_nonneg (hx0 j) (pos_of_mem_suppSet hp hj).le
      have hm1 : m < 1 := by
        by_contra hm
        push Not at hm
        apply hxp
        -- every coordinate of `x - p` is nonnegative and they sum to zero
        have hnn : ∀ i, 0 ≤ x i - p i := fun i => by
          by_cases hi : i ∈ suppSet p
          · have h := (hm.trans (gaugeMin_le hp x hi))
            rw [le_div_iff₀ (pos_of_mem_suppSet hp hi), one_mul] at h
            linarith
          · have : p i = 0 := by simpa [suppSet] using hi
            rw [this, sub_zero]
            exact hx0 i
        have hsum : ∑ i, (x i - p i) = 0 := by
          rw [Finset.sum_sub_distrib, hx1, hp1, sub_self]
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum i (Finset.mem_univ i)
        linarith
      set μ := 1 - m
      have hμ0 : 0 < μ := by simp only [μ]; linarith
      have hμ1 : μ ≤ 1 := by simp only [μ]; linarith
      set y : Fin (n + 2) → ℝ := μ⁻¹ • (x - p) + p
      have hxy : x = μ • y + (1 - μ) • p := by
        simp only [y, smul_add, smul_smul, mul_inv_cancel₀ hμ0.ne', one_smul]
        module
      refine ⟨y, mem_linkModel_iff.2 ⟨mem_stdFace_iff.2 ⟨fun i => ?_, ?_, by simp⟩, ?_⟩, μ,
        ⟨hμ0.le, hμ1⟩, hxy⟩
      · simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hi : i ∈ suppSet p
        · have hpi := pos_of_mem_suppSet hp hi
          have h := gaugeMin_le hp x hi
          rw [le_div_iff₀ hpi] at h
          -- `x i ≥ m * p i = (1 - μ) * p i`
          have : μ⁻¹ * (x i - p i) ≥ -p i := by
            rw [ge_iff_le, ← sub_nonneg]
            have : μ⁻¹ * (x i - p i) - -p i = μ⁻¹ * (x i - (1 - μ) * p i) := by
              field_simp
              ring
            rw [this]
            exact mul_nonneg (inv_nonneg.2 hμ0.le) (by simp only [μ]; nlinarith)
          linarith
        · have : p i = 0 := by simpa [suppSet] using hi
          rw [this, sub_zero, add_zero]
          exact mul_nonneg (inv_nonneg.2 hμ0.le) (hx0 i)
      · simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx1, hp1]
        ring
      · obtain ⟨j, hj, hjeq⟩ := exists_gaugeMin_eq hp x
        refine ⟨j, hj, ?_⟩
        have hpj := pos_of_mem_suppSet hp hj
        simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hxj : x j = m * p j := by
          change x j = gaugeMin hp x * p j
          rw [← hjeq]
          field_simp
        rw [hxj]
        simp only [μ]
        field_simp
        ring

/-- **The link model is the base of a cone neighbourhood of `p` in the simplex.** -/
theorem isConeNbhd_linkModel :
    IsConeNbhd (stdFace (Finset.univ : Finset (Fin (n + 2)))) p (linkModel p) := by
  refine ⟨isCompactPolyhedron_realizedCoords _, notMem_linkModel, isConeInjective_linkModel hp,
    (coneSet_linkModel hp).le, ?_⟩
  rw [coneSet_linkModel hp]
  exact self_mem_nhdsWithin

omit hp in
/-- At an interior point the link model is a PL `n`-sphere. -/
theorem isPLSphere_linkModel (hP : suppSet p = Finset.univ) : IsPLSphere n (linkModel p) := by
  rw [linkModel, hP, deletion_simplex_self]
  exact isPLSphere_realizedCoords_simplexBoundary (by simp)

/-- At a boundary point the link model is a PL `n`-ball. -/
theorem isPLBall_linkModel (hP : suppSet p ≠ Finset.univ) : IsPLBallE n (linkModel p) := by
  obtain ⟨k, hk⟩ : ∃ k, (suppSet p).card = k + 1 :=
    ⟨(suppSet p).card - 1, by have := (suppSet_nonempty hp).card_pos; omega⟩
  have hcard : (suppSet p).card ≤ n + 1 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hP)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hlink := isCombinatorialBall_link_simplex (V := (Finset.univ : Finset (Fin (n + 2))))
    (n := n + 1) (by simp) (Finset.subset_univ (suppSet p)) hcard
  have hball := isCombinatorialBall_closedStar_inf_deletion hk hlink
  rw [closedStar_simplex (Finset.subset_univ _), inf_eq_right.2 deletion_le,
    show k + (n + 1 - (suppSet p).card) = n by omega] at hball
  exact isPLBall_realizedCoords_of_isCombinatorialBall hball

end TopComb
