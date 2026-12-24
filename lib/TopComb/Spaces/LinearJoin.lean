module

public import TopComb.Spaces.Join
public import TopComb.Spaces.QuotientJoinTopology

/-!
# The join of two sets in linear cones is the join of spaces

Let `X ⊆ E₁` and `Y ⊆ E₂` be subsets of real vector spaces, and `ω₁`, `ω₂` homogeneous functions
with `ω₁ = 1` on `X` and `ω₂ = 1` on `Y`. The set
`Join ω₁ ω₂ X Y = {(A, B) ∈ Cone X × Cone Y | ω₁ A + ω₂ B = 1}` consists, for nonempty `X` and `Y`,
of the points `(t x, (1 - t) y)` with `x ∈ X`, `y ∈ Y`, `t ∈ [0, 1]`, and `[x, y, t]
↦ (t x, (1 - t) y)` is a continuous bijection from the join `QuotientJoin X Y` onto it
(`QuotientJoin.toLinearJoin`, `QuotientJoin.toLinearJoin_bijective`).

For compact `X` and `Y` in Hausdorff spaces it is a homeomorphism
(`QuotientJoin.linearJoinHomeomorph`). Without compactness the quotient topology can be strictly
finer than the topology of the subspace. If exactly one of `X` and `Y` is empty, then
`QuotientJoin X Y` is empty, whereas `Join ω₁ ω₂ X Y` is a copy of the other set.

The module also contains the description of equality in the join by coordinates,
`QuotientJoin.mk_eq_mk_iff_coords`.
-/

@[expose] public section

noncomputable section

open Set
open scoped unitInterval

namespace TopComb.QuotientJoin

/-- Two triples give the same point of the join `X ∗ Y` exactly when they have the same parameter
`t`, the same first coordinate unless `t = 0`, and the same second coordinate unless `t = 1`. -/
theorem mk_eq_mk_iff_coords {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p p' : X × Y × I} :
    mk p = mk p' ↔
      p.2.2 = p'.2.2 ∧ (p.2.2 ≠ 0 → p.1 = p'.1) ∧ (p.2.2 ≠ 1 → p.2.1 = p'.2.1) := by
  refine ⟨eq_of_mk_eq, ?_⟩
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  rintro ⟨ht, hx, hy⟩
  dsimp only at ht hx hy
  subst ht
  by_cases h0 : t = 0
  · rw [hy (h0 ▸ zero_ne_one)]
    exact mk_eq_of_eq_zero h0
  · rw [hx h0]
    by_cases h1 : t = 1
    · exact mk_eq_of_eq_one h1
    · rw [hy h1]

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [TopologicalSpace E₁] [TopologicalSpace E₂] [ContinuousSMul ℝ E₁] [ContinuousSMul ℝ E₂]
  {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ} {X : Set E₁} {Y : Set E₂}

/-- The continuous map `[x, y, t] ↦ (t x, (1 - t) y)` from the join of the spaces `X` and `Y` to
their join in linear cones. -/
def toLinearJoin (hω₁ : ∀ (c : ℝ) x, ω₁ (c • x) = c * ω₁ x)
    (hω₂ : ∀ (c : ℝ) y, ω₂ (c • y) = c * ω₂ y) (hX : ∀ x ∈ X, ω₁ x = 1) (hY : ∀ y ∈ Y, ω₂ y = 1) :
    C(QuotientJoin X Y, Join ω₁ ω₂ X Y) :=
  lift ⟨fun p => ⟨((p.2.2 : ℝ) • (p.1 : E₁), (1 - (p.2.2 : ℝ)) • (p.2.1 : E₂)), by
      have h := Join.mk_mem hω₁ hω₂ hX hY p.1.2 p.2.1.2 (sub_nonneg.2 p.2.2.2.2)
        (sub_le_self 1 p.2.2.2.1)
      rwa [sub_sub_cancel] at h⟩, by fun_prop⟩ fun p p' h => by
    obtain ⟨ht, hx, hy⟩ := eq_of_mk_eq h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (p.2.2 : ℝ) • (p.1 : E₁) = (p'.2.2 : ℝ) • (p'.1 : E₁)
      rw [← ht]
      by_cases h0 : p.2.2 = 0
      · simp [h0]
      · rw [hx h0]
    · change (1 - (p.2.2 : ℝ)) • (p.2.1 : E₂) = (1 - (p'.2.2 : ℝ)) • (p'.2.1 : E₂)
      rw [← ht]
      by_cases h1 : p.2.2 = 1
      · simp [h1]
      · rw [hy h1]

section Bijective

variable (hω₁ : ∀ (c : ℝ) x, ω₁ (c • x) = c * ω₁ x) (hω₂ : ∀ (c : ℝ) y, ω₂ (c • y) = c * ω₂ y)
  (hX : ∀ x ∈ X, ω₁ x = 1) (hY : ∀ y ∈ Y, ω₂ y = 1)

/-- The map to the join in linear cones on representatives: `[x, y, t] ↦ (t x, (1 - t) y)`. -/
@[simp]
theorem coe_toLinearJoin_mk (p : X × Y × I) :
    (toLinearJoin hω₁ hω₂ hX hY (mk p) : E₁ × E₂) =
      ((p.2.2 : ℝ) • (p.1 : E₁), (1 - (p.2.2 : ℝ)) • (p.2.1 : E₂)) := rfl

/-- A point `(t x, (1 - t) y)` determines `t`, determines `x` unless `t = 0`, and determines `y`
unless `t = 1`. -/
theorem toLinearJoin_injective : Function.Injective (toLinearJoin hω₁ hω₂ hX hY) := by
  intro z z' h
  obtain ⟨p, rfl⟩ := exists_mk z
  obtain ⟨p', rfl⟩ := exists_mk z'
  replace h := congrArg Subtype.val h
  rw [coe_toLinearJoin_mk, coe_toLinearJoin_mk, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  have ht : (p.2.2 : ℝ) = p'.2.2 := by
    have := congrArg ω₁ h₁
    rwa [hω₁, hω₁, hX _ p.1.2, hX _ p'.1.2, mul_one, mul_one] at this
  rw [← ht] at h₁ h₂
  refine mk_eq_mk_iff_coords.2 ⟨Subtype.ext ht, fun h0 => Subtype.ext ?_, fun h1 =>
    Subtype.ext ?_⟩
  · exact smul_right_injective _ (fun h => h0 (Subtype.ext h)) h₁
  · exact smul_right_injective _ (fun h => h1 (Subtype.ext (sub_eq_zero.1 h).symm)) h₂

/-- For nonempty `X` and `Y`, the map `[x, y, t] ↦ (t x, (1 - t) y)` from the join of the spaces to
the join in linear cones is a bijection. -/
theorem toLinearJoin_bijective [Nonempty X] [Nonempty Y] :
    Function.Bijective (toLinearJoin hω₁ hω₂ hX hY) := by
  refine ⟨toLinearJoin_injective hω₁ hω₂ hX hY, ?_⟩
  rintro ⟨⟨A, B⟩, hAB⟩
  obtain ⟨t0, t1, hA, hA1, hB, hB0⟩ := Join.coords hω₁ hω₂ hX hY hAB
  dsimp only at t0 t1 hA hA1 hB hB0
  obtain ⟨x, hx⟩ : ∃ x : X, A = (1 - ω₂ B) • (x : E₁) := by
    rcases t1.lt_or_eq with h | h
    · obtain ⟨x, hx, h⟩ := hA h
      exact ⟨⟨x, hx⟩, h⟩
    · exact ⟨Classical.arbitrary X, by rw [hA1 h, h, sub_self, zero_smul]⟩
  obtain ⟨y, hy⟩ : ∃ y : Y, B = ω₂ B • (y : E₂) := by
    rcases t0.lt_or_eq with h | h
    · obtain ⟨y, hy, h⟩ := hB h
      exact ⟨⟨y, hy⟩, h⟩
    · exact ⟨Classical.arbitrary Y, by rw [← h, zero_smul]; exact hB0 h.symm⟩
  refine ⟨mk (x, y, ⟨1 - ω₂ B, sub_nonneg.2 t1, sub_le_self 1 t0⟩), Subtype.ext ?_⟩
  rw [coe_toLinearJoin_mk]
  refine Prod.ext hx.symm ?_
  change (1 - (1 - ω₂ B)) • (y : E₂) = B
  rw [sub_sub_cancel]
  exact hy.symm

variable [T2Space E₁] [T2Space E₂]

/-- **The two joins agree for compact spaces**: for nonempty compact sets `X` and `Y` in Hausdorff
spaces, `[x, y, t] ↦ (t x, (1 - t) y)` is a homeomorphism from the join `QuotientJoin X Y` onto the
join `Join ω₁ ω₂ X Y` in linear cones. -/
def linearJoinHomeomorph [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y] :
    QuotientJoin X Y ≃ₜ Join ω₁ ω₂ X Y :=
  (toLinearJoin hω₁ hω₂ hX hY).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (toLinearJoin_bijective hω₁ hω₂ hX hY))

variable [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y]

/-- The function underlying the homeomorphism is `[x, y, t] ↦ (t x, (1 - t) y)`. -/
@[simp]
theorem coe_linearJoinHomeomorph :
    ⇑(linearJoinHomeomorph hω₁ hω₂ hX hY) = toLinearJoin hω₁ hω₂ hX hY := rfl

end Bijective

end TopComb.QuotientJoin
