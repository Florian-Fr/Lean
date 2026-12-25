module

public import TopComb.HyperplaneCut.Transfers
public import TopComb.Combinatorics.Binary
public import Mathlib.GroupTheory.Perm.DomMulAct

@[expose] public section

/-!
# The number of sheets of the covering by coloured configurations

The covering `(coloured c).Base W → (full ι).Base W` has `|ι|! / |colourGroup c|` sheets
(`card_fiber_forgetColour`). For the colouring of `Fin n` whose first `a` elements have one colour
and whose other elements have another one these are `n.choose a` sheets (`card_fiber_splitColour`).
If `n` is not a power of `2`, then this number is odd for some `0 < a < n`
(`exists_odd_choose`).
-/

noncomputable section

open Set Topology

namespace TopComb.HyperplaneCut

namespace Pattern

variable {ι : Type} [Fintype ι] (c : ι → ℕ) (W : Type) [TopologicalSpace W]

theorem card_fiber_forgetColour (b : (full ι).Base W) :
    Nat.card (forgetColour c W ⁻¹' {b}) * Nat.card (colourGroup c) =
      (Fintype.card ι).factorial := by
  classical
  obtain ⟨x, rfl⟩ := proj_surjective _ b
  let y (g : Equiv.Perm ι) : (coloured c).Conf (ContinuousMap.id W) :=
    ⟨fun i ↦ x (g i), fun i j h ↦ x.2 _ _ fun e ↦ h (g.injective e)⟩
  have hy (g : Equiv.Perm ι) : forgetColour c W ((coloured c).proj _ (y g)) =
      (full ι).proj _ x := proj_eq_iff.2 ⟨⟨g⁻¹, trivial⟩, Conf.ext fun i ↦ by
    change x (g⁻¹⁻¹ i) = x (g i)
    rw [inv_inv]⟩
  have hinj : Function.Injective (x : ι → W) := fun i j e ↦ by
    by_contra h
    exact x.2 i j h e
  have hrel (g h : Equiv.Perm ι) : (coloured c).proj _ (y g) = (coloured c).proj _ (y h) ↔
      g⁻¹ * h ∈ colourGroup c := by
    rw [proj_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h' : h * k.1⁻¹ = g := Equiv.ext fun i ↦
        hinj (show x (h (k⁻¹.1 i)) = x (g i) from congrArg (fun z ↦ z.1 i) hk)
      rw [← h', mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact k.2
    · intro hk
      refine ⟨⟨_, hk⟩, Conf.ext fun i ↦ ?_⟩
      change x (h ((g⁻¹ * h)⁻¹ i)) = x (g i)
      rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
      exact congrArg x (Equiv.apply_symm_apply h (g i))
  let f : Equiv.Perm ι ⧸ colourGroup c → ↥(forgetColour c W ⁻¹' {(full ι).proj _ x}) :=
    Quotient.lift (fun g ↦ ⟨(coloured c).proj _ (y g), hy g⟩) fun g h hgh ↦
      Subtype.ext ((hrel g h).2 (QuotientGroup.leftRel_apply.1 hgh))
  have hf : Function.Bijective f := by
    refine ⟨fun g h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · induction g using QuotientGroup.induction_on
      induction h using QuotientGroup.induction_on
      exact fun e ↦ QuotientGroup.eq.2 ((hrel _ _).1 (congrArg Subtype.val e))
    · obtain ⟨z, rfl⟩ := proj_surjective _ z
      obtain ⟨g, hg⟩ := proj_eq_iff.1 (show (full ι).proj _ _ = (full ι).proj _ x from hz)
      have e : y g.1⁻¹ = z := Conf.ext fun i ↦ congrArg (fun z ↦ z.1 i) hg
      exact ⟨QuotientGroup.mk g.1⁻¹, Subtype.ext (congrArg ((coloured c).proj _) e)⟩
  rw [← Nat.card_eq_of_bijective f hf, ← Subgroup.index_eq_card, Subgroup.index_mul_card,
    Nat.card_perm, Nat.card_eq_fintype_card]

/-- The colouring of `Fin n` in which the first `a` elements have the colour `0` and the others the
colour `1`. -/
def splitColour (n a : ℕ) (i : Fin n) : ℕ := if (i : ℕ) < a then 0 else 1

theorem exists_splitColour_ne {n a : ℕ} (h₀ : 0 < a) (h : a < n) :
    ∃ i j, splitColour n a i ≠ splitColour n a j :=
  ⟨⟨0, h₀.trans h⟩, ⟨a, h⟩, by simp [splitColour, h₀]⟩

theorem card_colourGroup_splitColour {n a : ℕ} (h₀ : 0 < a) (h : a < n) :
    Nat.card (colourGroup (splitColour n a)) = a.factorial * (n - a).factorial := by
  have h₁ : Nat.card (colourGroup (splitColour n a)) =
      Fintype.card {g : Equiv.Perm (Fin n) // splitColour n a ∘ g = splitColour n a} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ ⟨funext, congrFun⟩)
  have h₂ : Finset.univ.image (splitColour n a) = {0, 1} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rw [splitColour]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨0, h₀.trans h⟩, by simp [splitColour, h₀]⟩
      · exact ⟨⟨a, h⟩, by simp [splitColour]⟩
  have h₃ : Fintype.card {i // splitColour n a i = 0} = a := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun i : Fin n ↦ (i : ℕ) < a)
      fun i ↦ by simp [splitColour]), Fintype.card_subtype, Fin.card_filter_val_lt]
    omega
  have h₄ : Fintype.card {i // splitColour n a i = 1} = n - a := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun i : Fin n ↦ ¬ (i : ℕ) < a)
      fun i ↦ by simp [splitColour]), Fintype.card_subtype_compl, Fintype.card_subtype,
      Fin.card_filter_val_lt, Fintype.card_fin]
    omega
  rw [h₁, DomMulAct.stabilizer_card', h₂, Finset.prod_pair zero_ne_one, h₃, h₄]

/-- The covering by the configurations with `a` points of one colour and `n - a` points of
another one has `n.choose a` sheets. -/
theorem card_fiber_splitColour {n a : ℕ} (h₀ : 0 < a) (h : a < n) (b : (full (Fin n)).Base W) :
    Nat.card (forgetColour (splitColour n a) W ⁻¹' {b}) = n.choose a := by
  have h₁ := card_fiber_forgetColour (splitColour n a) W b
  rw [card_colourGroup_splitColour h₀ h, Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial
    h.le, mul_assoc] at h₁
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos a.factorial_pos (n - a).factorial_pos) h₁

end Pattern

/-- If `n` is not a power of `2`, then some binomial coefficient `n.choose a` with `0 < a < n` is
odd. -/
theorem exists_odd_choose {n : ℕ} (h₀ : n ≠ 0) (h : ∀ k, n ≠ 2 ^ k) :
    ∃ a, 0 < a ∧ a < n ∧ Odd (n.choose a) := by
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h₀
  obtain ⟨q, rfl⟩ := hm
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq ↦ h r (by simp [hq])
  have hr : 0 < 2 ^ r := by positivity
  have e : 2 ^ r * (2 * q + 1) = 2 ^ r + q * 2 ^ (r + 1) := by ring
  refine ⟨2 ^ r, hr, ?_, ?_⟩
  · rw [e]
    have : 0 < q * 2 ^ (r + 1) := by positivity
    omega
  · rw [e, odd_choose_iff_disjointBits]
    exact disjointBits_of_lt_pow_dvd (Nat.pow_lt_pow_succ one_lt_two) (dvd_mul_left _ _)

end TopComb.HyperplaneCut
