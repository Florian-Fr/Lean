module

public import TopComb.Unknot.PointCollapse
public import TopComb.Unknot.GraphPiece

@[expose] public section

/-!
# Zeeman's wedge below a simplex

In the proof of Zeeman's Lemma 20 (*Seminar on combinatorial topology*, Ch. IV), the step that
removes the shadow of a simplex `A = conv(c₀, …, c_{m+1})` from its free facet
`B = conv(c₁, …, c_{m+1})` first removes a thin **wedge** `W = conv(b, A)`. Its apex is
`b = B̂ − δ e`, with `B̂` the barycentre of `B` and `e` the vertical.

`mem_wedge_iff`: a point lies in the wedge iff it is `z − s δ e` for a point `z ∈ A` with
barycentric coordinates `α` and `0 ≤ s ≤ (m+1) αₗ` for every `l ≥ 1`. So the wedge hangs from `A`
with thickness `(m+1) δ minₗ αₗ`. It vanishes exactly over the facets of `A` through `c₀`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

/-- The barycentric weights of the barycentre of the facet opposite `c₀`. -/
def facetBary (m : ℕ) : Fin (m + 2) → ℝ :=
  Fin.cons 0 fun _ => (1 : ℝ) / (m + 1)

theorem facetBary_mem : facetBary m ∈ modelSimplex (m + 1) := by
  refine ⟨fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => simp [facetBary]
    | succ j => simp only [facetBary, Fin.cons_succ]; positivity
  · rw [Fin.sum_univ_succ]
    simp only [facetBary, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]
    push_cast
    field_simp

/-- The vertical unit vector of `F × ℝ`. -/
def vert : F × ℝ := (0, 1)

/-- The apex `b = B̂ − δ e` of the wedge. -/
def wedgeApex (c : Fin (m + 2) → F × ℝ) (δ : ℝ) : F × ℝ :=
  simplexBaryMap c (facetBary m) - δ • vert

/-- **Zeeman's wedge** `conv(b, A)`. -/
def wedge (c : Fin (m + 2) → F × ℝ) (δ : ℝ) : Set (F × ℝ) :=
  convexHull ℝ (insert (wedgeApex c δ) (range c))

theorem simplexBaryMap_sub_smul (c : Fin (m + 2) → F × ℝ) (u v : Fin (m + 2) → ℝ) (s : ℝ) :
    simplexBaryMap c (u - s • v) = simplexBaryMap c u - s • simplexBaryMap c v := by
  simp only [simplexBaryMap_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul,
    Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]

/-- **Parametrization of the wedge.** -/
theorem mem_wedge_iff (c : Fin (m + 2) → F × ℝ) (δ : ℝ) {q : F × ℝ} :
    q ∈ wedge c δ ↔ ∃ α ∈ modelSimplex (m + 1), ∃ s : ℝ, 0 ≤ s ∧
      (∀ l : Fin (m + 1), s ≤ (m + 1) * α l.succ) ∧ q = simplexBaryMap c α - (s * δ) • vert := by
  have hβ := facetBary_mem (m := m)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [wedge, convexHull_insert (range_nonempty c), mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, z, hz, s, l, hs, hl, hsl, rfl⟩
    rw [← simplexBaryMap_image_modelSimplex] at hz
    obtain ⟨α', hα', rfl⟩ := hz
    refine ⟨s • facetBary m + l • α', ⟨fun i => ?_, ?_⟩, s, hs, fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hβ.1 i)) (mul_nonneg hl (hα'.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hβ.2, hα'.2, mul_one, hsl]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, facetBary, Fin.cons_succ]
      have := mul_nonneg hl (hα'.1 j.succ)
      field_simp
      nlinarith
    · rw [wedgeApex, simplexBaryMap_add, simplexBaryMap_smul, simplexBaryMap_smul, smul_sub, smul_smul]
      abel_nf
  · rintro ⟨α, hα, s, hs, hsα, rfl⟩
    -- `s ≤ 1`
    have hs1 : s ≤ 1 := by
      have hsum : ∑ j : Fin (m + 1), α j.succ ≤ 1 := by
        have h := hα.2
        rw [Fin.sum_univ_succ] at h
        linarith [hα.1 0]
      have : (m + 1 : ℝ) * s ≤ (m + 1) * ∑ j : Fin (m + 1), α j.succ := by
        rw [Finset.mul_sum]
        calc (m + 1 : ℝ) * s = ∑ _j : Fin (m + 1), s := by simp
          _ ≤ ∑ j : Fin (m + 1), (m + 1) * α j.succ := Finset.sum_le_sum fun j _ => hsα j
      nlinarith
    rcases hs1.eq_or_lt with rfl | hs1
    · -- the apex itself
      refine ⟨wedgeApex c δ, rfl, simplexBaryMap c α, ?_, 1, 0, zero_le_one, le_rfl, by norm_num, ?_⟩
      · rw [← simplexBaryMap_image_modelSimplex]
        exact ⟨α, hα, rfl⟩
      · -- `α` is the facet barycentre
        have hαβ : α = facetBary m := by
          have hge : ∀ j : Fin (m + 1), (1 : ℝ) / (m + 1) ≤ α j.succ := fun j => by
            rw [div_le_iff₀ hm1]
            linarith [hsα j]
          have hsum : ∑ j : Fin (m + 1), α j.succ ≤ 1 := by
            have h := hα.2
            rw [Fin.sum_univ_succ] at h
            linarith [hα.1 0]
          have heq : ∀ j : Fin (m + 1), α j.succ = 1 / (m + 1) := by
            intro j
            by_contra hne
            have hlt : (1 : ℝ) / (m + 1) < α j.succ := lt_of_le_of_ne (hge j) (Ne.symm hne)
            have : ∑ _l : Fin (m + 1), (1 : ℝ) / (m + 1) < ∑ l : Fin (m + 1), α l.succ :=
              Finset.sum_lt_sum (fun l _ => hge l) ⟨j, Finset.mem_univ _, hlt⟩
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            push_cast at this
            rw [mul_one_div_cancel hm1.ne'] at this
            linarith
          have h0 : α 0 = 0 := by
            have := hα.2
            rw [Fin.sum_univ_succ] at this
            simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul] at this
            push_cast at this
            rw [mul_one_div_cancel hm1.ne'] at this
            linarith
          funext i
          cases i using Fin.cases with
          | zero => simp [facetBary, h0]
          | succ j => simp [facetBary, heq j]
        rw [hαβ, wedgeApex, one_mul, one_smul, zero_smul, add_zero]
    · set l := 1 - s with hl
      have hlpos : 0 < l := by linarith
      let α' := l⁻¹ • (α - s • facetBary m)
      have hα' : α' ∈ modelSimplex (m + 1) := by
        refine ⟨fun i => ?_, ?_⟩
        · simp only [α', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.2 hlpos.le) ?_
          cases i using Fin.cases with
          | zero => simp only [facetBary, Fin.cons_zero, mul_zero, sub_zero]; exact hα.1 0
          | succ j =>
            simp only [facetBary, Fin.cons_succ, sub_nonneg]
            have := hsα j
            rw [mul_one_div, div_le_iff₀ hm1]
            linarith
        · simp only [α', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, hα.2, hβ.2, mul_one]
          rw [hl]
          field_simp
      refine ⟨wedgeApex c δ, rfl, simplexBaryMap c α', ?_, s, l, hs, hlpos.le, by linarith, ?_⟩
      · rw [← simplexBaryMap_image_modelSimplex]
        exact ⟨α', hα', rfl⟩
      · have hαeq : α = s • facetBary m + l • α' := by
          funext i
          simp only [α', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp
          ring
        have hb : simplexBaryMap c α = s • simplexBaryMap c (facetBary m) + l • simplexBaryMap c α' := by
          rw [← simplexBaryMap_smul, ← simplexBaryMap_smul, ← simplexBaryMap_add, ← hαeq]
        rw [hb, wedgeApex, smul_sub, smul_smul]
        abel

end TopComb
