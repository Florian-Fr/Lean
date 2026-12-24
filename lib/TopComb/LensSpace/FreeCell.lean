module

public import TopComb.GCW.CellAttachment
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Attaching one free cell for a finite group

Let a finite discrete group `G` act on a Hausdorff space `X`. The theorem
`TopComb.isGCellAttachment_of_freeCell` gives a convenient criterion for a subset `B` to arise from
a subset `A` by attaching one free cell `G × Dⁿ` (T. tom Dieck, *Transformation Groups*, II(1.3)).
The disk may be the closed unit ball of any real normed space of dimension `n`; it is mapped to the
cube `[-1, 1]ⁿ` by a norm-preserving radial map (`TopComb.exists_radial_bijection`). The topological
condition is automatic, since `G × Dⁿ` is compact.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module

namespace TopComb

/-- The closed unit balls of two real normed spaces of the same finite dimension are homeomorphic
by a norm-preserving map; we only state that there is a continuous bijection. -/
theorem exists_radial_bijection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n) :
    ∃ ρ : C(CubeDisk n, closedBall (0 : E) 1), Function.Bijective ρ ∧
      ∀ x, ‖(ρ x : E)‖ = ‖(x : Fin n → ℝ)‖ := by
  let L : (Fin n → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let q (x : Fin n → ℝ) : E := (‖x‖ / ‖L x‖) • L x
  have hq (x : Fin n → ℝ) : ‖q x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [q, hx]
    · have h : ‖L x‖ ≠ 0 := by simpa using hx
      simp only [q]
      rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]
  have hc : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : q 0 = 0 := by simp [q]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hq]
      simpa using (continuous_norm (E := Fin n → ℝ)).tendsto 0
    · have h : ‖L x‖ ≠ 0 := by simpa using hx
      have h1 : ContinuousAt (fun x ↦ ‖x‖ / ‖L x‖) x :=
        ContinuousAt.div (by fun_prop) (by fun_prop) h
      exact h1.smul (by fun_prop)
  let q' (y : E) : Fin n → ℝ := (‖y‖ / ‖L.symm y‖) • L.symm y
  have h1 (x : Fin n → ℝ) : q' (q x) = x := by
    by_cases hx : x = 0
    · simp [q, q', hx]
    · have h : ‖L x‖ ≠ 0 := by simpa using hx
      have h' : ‖x‖ ≠ 0 := by simpa using hx
      simp only [q']
      rw [hq]
      simp only [q]
      rw [map_smul, L.symm_apply_apply, norm_smul, smul_smul, norm_div, norm_norm, norm_norm]
      convert one_smul ℝ x using 2
      field_simp
  have h2 (y : E) : q (q' y) = y ∧ ‖q' y‖ = ‖y‖ := by
    by_cases hy : y = 0
    · simp [q, q', hy]
    · have h : ‖L.symm y‖ ≠ 0 := by simpa using hy
      have h' : ‖y‖ ≠ 0 := by simpa using hy
      have h3 : ‖q' y‖ = ‖y‖ := by
        simp only [q']
        rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]
      refine ⟨?_, h3⟩
      simp only [q]
      rw [h3]
      simp only [q']
      rw [map_smul, L.apply_symm_apply, norm_smul, smul_smul, norm_div, norm_norm, norm_norm]
      convert one_smul ℝ y using 2
      field_simp
  refine ⟨⟨fun x ↦ ⟨q x, mem_closedBall_zero_iff.2 ((hq x).trans_le x.norm_le_one)⟩, by fun_prop⟩,
    ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩, fun x ↦ hq x⟩
  · have h3 : q x = q y := congrArg Subtype.val h
    exact Subtype.ext (by rw [← h1 x, h3, h1 y])
  · exact ⟨⟨q' y, mem_closedBall_zero_iff.2 ((h2 y).2.trans_le (mem_closedBall_zero_iff.1 y.2))⟩,
      Subtype.ext (h2 y).1⟩

/-- **One free cell.** Let a finite group `G` act on a Hausdorff space `X`, let `A ⊆ B` be invariant
subsets and let `φ : D → X` be a map on the unit ball of an `n`-dimensional normed space. If `φ`
sends the unit sphere to `A` and `(g, x) ↦ g • φ x` is a bijection from `G × int D` to `B ∖ A`, then
`B` arises from `A` by attaching the free cell `G × Dⁿ`. -/
theorem isGCellAttachment_of_freeCell {G X : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n) {A B : Set X}
    (hAB : A ⊆ B) (hA : ∀ (g : G), ∀ a ∈ A, g • a ∈ A) (hB : ∀ (g : G), ∀ b ∈ B, g • b ∈ B)
    (φ : C(closedBall (0 : E) 1, X)) (hφB : ∀ x, φ x ∈ B)
    (hφA : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → φ x ∈ A)
    (hφ : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ < 1 → φ x ∉ A)
    (hinj : ∀ (g : G) (x x' : closedBall (0 : E) 1), ‖(x : E)‖ < 1 → ‖(x' : E)‖ < 1 →
      g • φ x = φ x' → g = 1 ∧ x = x')
    (hsurj : ∀ y ∈ B, y ∉ A → ∃ (g : G) (x : closedBall (0 : E) 1), ‖(x : E)‖ < 1 ∧ g • φ x = y) :
    IsGCellAttachment G A B n := by
  obtain ⟨ρ, hρ, hn⟩ := exists_radial_bijection E hE
  refine ⟨{
    ι := PUnit
    isotropy := fun _ ↦ ⊥
    isClosed_isotropy := fun _ ↦ isClosed_discrete _
    charMap := fun _ ↦ φ.comp ρ
    smul_charMap := fun _ h hh x ↦ by rw [Subgroup.mem_bot.1 hh, one_smul]
    subset := hAB
    smul_mem_base := hA
    smul_charMap_mem := fun _ g x ↦ hB g _ (hφB _)
    charMap_mem_base := fun _ x hx ↦ hφA _ ((hn x).trans hx)
    charMap_notMem_base := fun _ x hx ↦ hφ _ ((hn x).trans_lt hx)
    injective := ?_
    exists_eq := ?_
    isClosed_of := ?_ }⟩
  · intro _ _ g g' x x' hx hx' h
    obtain ⟨h1, h2⟩ := hinj (g'⁻¹ * g) (ρ x) (ρ x') ((hn x).trans_lt hx) ((hn x').trans_lt hx')
      (by rw [mul_smul]; exact inv_smul_eq_iff.2 h)
    refine ⟨rfl, hρ.1 h2, Subgroup.mem_bot.2 ?_⟩
    rw [inv_mul_eq_one.1 h1, inv_mul_cancel]
  · intro y hy hyA
    obtain ⟨g, x, hx, h⟩ := hsurj y hy hyA
    obtain ⟨x, rfl⟩ := hρ.2 x
    exact ⟨⟨⟩, g, x, (hn x).symm.trans_lt hx, h⟩
  · intro S hS hSA hSφ
    let T : Set (G × CubeDisk n) := {p | p.1 • φ (ρ p.2) ∈ S}
    have hT : IsClosed T := hSφ ⟨⟩
    have hc : Continuous fun p : G × CubeDisk n ↦ p.1 • φ (ρ p.2) := by fun_prop
    have h : S = S ∩ A ∪ (fun p : G × CubeDisk n ↦ p.1 • φ (ρ p.2)) '' T := by
      ext y
      constructor
      · intro hy
        by_cases hyA : y ∈ A
        · exact .inl ⟨hy, hyA⟩
        · obtain ⟨g, x, -, hx⟩ := hsurj y (hS hy) hyA
          obtain ⟨x, rfl⟩ := hρ.2 x
          exact .inr ⟨(g, x), show g • φ (ρ x) ∈ S from hx ▸ hy, hx⟩
      · rintro (hy | ⟨p, hp, rfl⟩)
        · exact hy.1
        · exact hp
    rw [h]
    exact hSA.union (hT.isCompact.image hc).isClosed

end TopComb
