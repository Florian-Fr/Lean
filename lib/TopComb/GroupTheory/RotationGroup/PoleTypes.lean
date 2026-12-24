module

public import TopComb.GroupTheory.RotationGroup.Poles
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The types of finite rotation groups

For a finite subgroup `H ≠ 1` of `SO(3)` the class equation of the action on the poles has few
solutions. Either there are two orbits of poles, with stabilizers of order `|H|`, or there are three
orbits, and the orders of the stabilizers are `(2, 2, k)` with `|H| = 2k`, or `(2, 3, 3)`,
`(2, 3, 4)`, `(2, 3, 5)` with `|H| = 12`, `24`, `60`. This is `poleType_cases`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction

namespace TopComb.RotationGroup

/-- The solutions of the class equation in three natural numbers `2 ≤ a ≤ b ≤ c`. -/
lemma three_orbit_cases {N a b c : ℕ} (hN : 0 < N) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (1 - (a : ℚ)⁻¹) + (1 - (b : ℚ)⁻¹) + (1 - (c : ℚ)⁻¹) = 2 * (1 - (N : ℚ)⁻¹)) :
    a = 2 ∧ (b = 2 ∧ N = 2 * c ∨ b = 3 ∧ (c = 3 ∧ N = 12 ∨ c = 4 ∧ N = 24 ∨ c = 5 ∧ N = 60)) := by
  have hN' : (0 : ℚ) < (N : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN)
  have ha0 : (0 : ℚ) < a := by exact_mod_cast (by lia : 0 < a)
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (by lia : 0 < b)
  have hc0 : (0 : ℚ) < c := by exact_mod_cast (by lia : 0 < c)
  have hba : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := inv_anti₀ ha0 (by exact_mod_cast hab)
  have hcb : (c : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ := inv_anti₀ hb0 (by exact_mod_cast hbc)
  have ha2 : a = 2 := by
    by_contra hne
    have h3 : (a : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by lia : 3 ≤ a))
    linarith
  subst ha2
  refine ⟨rfl, ?_⟩
  have hb3 : b < 4 := by
    by_contra hne
    have h3 : (b : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by lia : 4 ≤ b))
    push_cast at h
    linarith
  have hNN : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rcases (by lia : b = 2 ∨ b = 3) with rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    have h1 : (c : ℚ)⁻¹ = 2 * (N : ℚ)⁻¹ := by
      push_cast at h
      linarith
    field_simp at h1
    rw [mul_comm]
    exact_mod_cast h1
  · refine Or.inr ⟨rfl, ?_⟩
    have h1 : (c : ℚ)⁻¹ = 6⁻¹ + 2 * (N : ℚ)⁻¹ := by
      push_cast at h
      linarith
    have hc6 : c < 6 := by
      by_contra hne
      have h3 : (c : ℚ)⁻¹ ≤ 6⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (by lia : 6 ≤ c))
      linarith
    field_simp at h1
    have h2 : 6 * N = c * (N + 6 * 2) := by exact_mod_cast h1
    interval_cases c
    · exact Or.inl ⟨rfl, by lia⟩
    · exact Or.inr (Or.inl ⟨rfl, by lia⟩)
    · exact Or.inr (Or.inr ⟨rfl, by lia⟩)

variable (H : Subgroup SO3)

/-- The group `H` has three orbits of poles, and the orders of the stabilizers of the poles in these
orbits are `a`, `b` and `c`. -/
def HasPoleType (a b c : ℕ) : Prop :=
  ∃ e : Fin 3 ≃ PoleOrbit H, ∀ i, poleOrder (e i) = ![a, b, c] i

variable {H}

/-- The possible types of a nontrivial finite group of rotations. -/
theorem poleType_cases [Finite H] (hH : H ≠ ⊥) :
    (∃ v : Pole H, stabilizer H v = ⊤) ∨
      (∃ k, 2 ≤ k ∧ Nat.card H = 2 * k ∧ HasPoleType H 2 2 k) ∨
      (Nat.card H = 12 ∧ HasPoleType H 2 3 3) ∨ (Nat.card H = 24 ∧ HasPoleType H 2 3 4) ∨
      (Nat.card H = 60 ∧ HasPoleType H 2 3 5) := by
  classical
  have := Fintype.ofFinite (PoleOrbit H)
  have h := sum_orbits_one_sub_inv (H := H)
  have hN1 : 1 < Nat.card H := by
    have := (Subgroup.nontrivial_iff_ne_bot H).mpr hH
    exact Finite.one_lt_card
  have hN : (0 : ℚ) < (Nat.card H : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by lia))
  have hN2 : (Nat.card H : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hN1)
  have hlo (o : PoleOrbit H) : (2⁻¹ : ℚ) ≤ 1 - (poleOrder o : ℚ)⁻¹ := by
    have : (poleOrder o : ℚ)⁻¹ ≤ 2⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast two_le_poleOrder o)
    linarith
  have hle (o : PoleOrbit H) : poleOrder o ≤ Nat.card H :=
    Nat.le_of_dvd Nat.card_pos (poleOrder_dvd o)
  have hhi (o : PoleOrbit H) : 1 - (poleOrder o : ℚ)⁻¹ ≤ 1 - (Nat.card H : ℚ)⁻¹ := by
    have h2 := two_le_poleOrder o
    have : (Nat.card H : ℚ)⁻¹ ≤ (poleOrder o : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by lia : 0 < poleOrder o)) (by exact_mod_cast hle o)
    linarith
  have hcard4 : Fintype.card (PoleOrbit H) < 4 := by
    have h1 := Finset.card_nsmul_le_sum Finset.univ (fun o : PoleOrbit H =>
      1 - (poleOrder o : ℚ)⁻¹) 2⁻¹ fun o _ => hlo o
    rw [h, nsmul_eq_mul, Finset.card_univ] at h1
    have h2 : (Fintype.card (PoleOrbit H) : ℚ) < 4 := by linarith
    exact_mod_cast h2
  have hcard1 : 1 < Fintype.card (PoleOrbit H) := by
    have h1 := Finset.sum_le_card_nsmul Finset.univ (fun o : PoleOrbit H =>
      1 - (poleOrder o : ℚ)⁻¹) (1 - (Nat.card H : ℚ)⁻¹) fun o _ => hhi o
    rw [h, nsmul_eq_mul, Finset.card_univ] at h1
    have h2 : (2 : ℚ) ≤ Fintype.card (PoleOrbit H) :=
      le_of_mul_le_mul_right h1 (by linarith)
    exact_mod_cast h2
  rcases (by lia : Fintype.card (PoleOrbit H) = 2 ∨ Fintype.card (PoleOrbit H) = 3) with h2 | h3
  · left
    let e := (Fintype.equivFinOfCardEq h2).symm
    rw [← e.sum_comp, Fin.sum_univ_two] at h
    have h0 : (poleOrder (e 0) : ℚ)⁻¹ = (Nat.card H : ℚ)⁻¹ := by
      linarith [hhi (e 0), hhi (e 1)]
    refine ⟨(e 0).out, Subgroup.eq_top_of_card_eq _ ?_⟩
    exact_mod_cast inv_injective h0
  · right
    let e₀ := (Fintype.equivFinOfCardEq h3).symm
    let e := (Tuple.sort (poleOrder ∘ e₀)).trans e₀
    have hm : Monotone (poleOrder ∘ e) := Tuple.monotone_sort (poleOrder ∘ e₀)
    rw [← e.sum_comp, Fin.sum_univ_three] at h
    obtain ⟨h1, h2⟩ := three_orbit_cases Nat.card_pos (two_le_poleOrder _)
      (hm (by decide : (0 : Fin 3) ≤ 1)) (hm (by decide : (1 : Fin 3) ≤ 2)) h
    have key {a b c : ℕ} (ha : poleOrder (e 0) = a) (hb : poleOrder (e 1) = b)
        (hc : poleOrder (e 2) = c) : HasPoleType H a b c :=
      ⟨e, fun i => by fin_cases i <;> assumption⟩
    rcases h2 with ⟨hb, h2⟩ | ⟨hb, ⟨hc, h2⟩ | ⟨hc, h2⟩ | ⟨hc, h2⟩⟩
    · exact Or.inl ⟨_, two_le_poleOrder _, h2, key h1 hb rfl⟩
    · exact Or.inr (Or.inl ⟨h2, key h1 hb hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, key h1 hb hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, key h1 hb hc⟩))

lemma HasPoleType.exists_pole {a b c : ℕ} (h : HasPoleType H a b c) (i : Fin 3) :
    ∃ v : Pole H, Nat.card (stabilizer H v) = ![a, b, c] i :=
  ⟨(h.choose i).out, h.choose_spec i⟩

/-- The order of the stabilizer of a pole is one of the entries of the type. -/
lemma HasPoleType.exists_index {a b c : ℕ} (h : HasPoleType H a b c) (v : Pole H) :
    ∃ i, Nat.card (stabilizer H v) = ![a, b, c] i := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm ⟦v⟧, by rw [← he, Equiv.apply_symm_apply, poleOrder_mk]⟩

/-- If only one orbit of poles has a given order of the stabilizers, then all poles with this order
of the stabilizer lie in one orbit. -/
theorem HasPoleType.exists_smul_eq {a b c : ℕ} (h : HasPoleType H a b c) (i : Fin 3)
    (hi : ∀ j, ![a, b, c] j = ![a, b, c] i → j = i) {v w : Pole H}
    (hv : Nat.card (stabilizer H v) = ![a, b, c] i)
    (hw : Nat.card (stabilizer H w) = ![a, b, c] i) : ∃ A : H, A • v = w := by
  obtain ⟨e, he⟩ := h
  have key {u : Pole H} (hu : Nat.card (stabilizer H u) = ![a, b, c] i) : e.symm ⟦u⟧ = i :=
    hi _ (by rw [← he, Equiv.apply_symm_apply, poleOrder_mk, hu])
  exact Quotient.exact (e.symm.injective ((key hw).trans (key hv).symm))

end TopComb.RotationGroup
