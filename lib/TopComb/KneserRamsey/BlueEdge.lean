module

public import TopComb.KneserRamsey.Neighborhood

/-!
# The common neighborhood of a blue edge

Section 3.1 of arXiv:2510.25734 uses three classes of vertices disjoint from both endpoints
of a blue edge. Their ordinary Ramsey numbers are compared separately for Theorems 8 and 9.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.KneserRamsey

variable {n r s t : ℕ}

/-- The target sizes in the three classes of the common neighborhood. -/
def edgeTargets (s t : ℕ) : Fin 3 → Bool → ℕ :=
  ![targets (s - 1) t, targets (s - 1) (t - 1), targets s (t - 2)]

/-- The ordinary Ramsey numbers in the three classes of the common neighborhood. -/
def edgeRamsey (s t : ℕ) : Fin 3 → ℕ :=
  ![ramsey (s - 1) t, ramsey (s - 1) (t - 1), ramsey s (t - 2)]

/-- The class of a vertex according to the colors of the edges to the two endpoints.
The classes are red at the first endpoint, blue then red, and blue at both. -/
def edgeClass (a b : Bool) : Fin 3 :=
  if a then 0 else if b then 1 else 2

/-- The common-neighborhood argument of Section 3.1 of arXiv:2510.25734. -/
theorem kneserRamsey_le_of_blue_edge (hr : 1 ≤ r) (hs : 3 ≤ s) (ht : 4 ≤ t)
    (i₀ : Fin 3) (hm : ∀ i, edgeRamsey s t i ≤ edgeRamsey s t i₀)
    (hn : edgeRamsey s t i₀ * r +
      ∑ i ∈ univ.erase i₀, (edgeRamsey s t i - 1) ≤ n - 2 * r) :
    kneserRamsey r s t ≤ n := by
  have hm₀ : 2 ≤ edgeRamsey s t i₀ := by
    have hm' := hm 0
    change ramsey (s - 1) t ≤ _ at hm'
    have := max_le_ramsey (s := s - 1) (t := t) (by omega) (by omega)
    omega
  have hsn : s * r ≤ n := by
    have hm' := hm 2
    change ramsey s (t - 2) ≤ _ at hm'
    have h := max_le_ramsey (s := s) (t := t - 2) (by omega) (by omega)
    have := Nat.mul_le_mul_right r (((le_max_left _ _).trans h).trans hm')
    omega
  apply Forces.multiKneserRamsey_le
  intro c hc
  by_cases hblue : ∃ u v, u.card = r ∧ v.card = r ∧ Disjoint u v ∧ c u v = false
  · obtain ⟨u, v, hu, hv, huv, he⟩ := hblue
    let f (x : Finset (Fin n)) := edgeClass (c u x) (c v x)
    have hR : ∀ i, CompleteForces (edgeRamsey s t i) (edgeTargets s t i) := by
      intro i
      fin_cases i
      · exact completeForces_ramsey (s - 1) t
      · exact completeForces_ramsey (s - 1) (t - 1)
      · exact completeForces_ramsey s (t - 2)
    obtain ⟨i, a, h⟩ := partition_ramsey hr hc (u ∪ v) f (edgeTargets s t)
      (edgeRamsey s t) i₀ hR hm hm₀ (by
        rw [card_union_of_disjoint huv, hu, hv, ← two_mul]
        exact hn)
    have hs' : s - 1 + 1 = s := by omega
    have ht' : t - 1 + 1 = t := by omega
    have ht'' : t - 2 + 1 + 1 = t := by omega
    refine ⟨a, ?_⟩
    fin_cases i
    · cases a
      · exact h.forget
      · change HasClique r c true (s - 1) (fun x => Disjoint (u ∪ v) x ∧ f x = 0) at h
        have h' := h.adjoin hc hu (by
          rintro x ⟨hd, hf⟩
          refine ⟨(disjoint_union_left.mp hd).1, ?_⟩
          unfold f at hf
          revert hf
          cases c u x <;> cases c v x <;> decide)
        rw [hs'] at h'
        exact h'.forget
    · have hclass (x : Finset (Fin n)) (hx : f x = 1) :
          c u x = false ∧ c v x = true := by
        unfold f at hx
        revert hx
        cases c u x <;> cases c v x <;> decide
      cases a
      · change HasClique r c false (t - 1) (fun x => Disjoint (u ∪ v) x ∧ f x = 1) at h
        have h' := h.adjoin hc hu fun _ hx =>
          ⟨(disjoint_union_left.mp hx.1).1, (hclass _ hx.2).1⟩
        rw [ht'] at h'
        exact h'.forget
      · change HasClique r c true (s - 1) (fun x => Disjoint (u ∪ v) x ∧ f x = 1) at h
        have h' := h.adjoin hc hv fun _ hx =>
          ⟨(disjoint_union_left.mp hx.1).2, (hclass _ hx.2).2⟩
        rw [hs'] at h'
        exact h'.forget
    · cases a
      · change HasClique r c false (t - 2) (fun x => Disjoint (u ∪ v) x ∧ f x = 2) at h
        have hclass (x : Finset (Fin n)) (hx : f x = 2) :
            c u x = false ∧ c v x = false := by
          unfold f at hx
          revert hx
          cases c u x <;> cases c v x <;> decide
        have h' := h.extend (Q := fun x => Disjoint u x ∧ c u x = false) hc hv
          (fun _ hx => ⟨(disjoint_union_left.mp hx.1).2, (hclass _ hx.2).2⟩)
          ⟨huv, he⟩ (fun _ hx => ⟨(disjoint_union_left.mp hx.1).1, (hclass _ hx.2).1⟩)
        have h'' := h'.adjoin hc hu (fun _ hx => hx)
        rw [ht''] at h''
        exact h''.forget
      · exact h.forget
  · obtain ⟨A, hA, hd⟩ := exists_blocks hsn
    refine ⟨true, A, hA, fun j k hj => ⟨hd _ _ hj, Bool.eq_true_of_not_eq_false ?_⟩⟩
    exact fun he => hblue ⟨_, _, hA j, hA k, hd _ _ hj, he⟩

/-- Theorem 8 of arXiv:2510.25734. For consecutive targets the largest Ramsey
number occurs in the class red at the first endpoint. -/
theorem kneserRamsey_pred_le (hr : 1 ≤ r) (hs : 4 ≤ s) :
    kneserRamsey r (s - 1) s ≤ r * ramsey (s - 2) s +
      2 * (ramsey (s - 2) (s - 1) - 1) + 2 * r := by
  have h : edgeRamsey (s - 1) s =
      ![ramsey (s - 2) s, ramsey (s - 2) (s - 1), ramsey (s - 2) (s - 1)] := by
    unfold edgeRamsey
    rw [Nat.sub_sub, ramsey_comm (s - 1) (s - 2)]
  have hm := ramsey_mono (s := s - 2) (m := s - 2) (n := s - 1) (t := s) le_rfl (by omega)
  apply kneserRamsey_le_of_blue_edge hr (by omega) hs 0
  · rw [h]
    intro i
    fin_cases i
    · exact le_rfl
    · exact hm
    · exact hm
  · rw [h, show univ.erase (0 : Fin 3) = {1, 2} by decide, sum_pair (by decide)]
    change ramsey (s - 2) s * r +
      ((ramsey (s - 2) (s - 1) - 1) + (ramsey (s - 2) (s - 1) - 1)) ≤ _
    rw [Nat.mul_comm (ramsey _ _)]
    omega

/-- Theorem 9 of arXiv:2510.25734. For a triangle against a clique of size at least
five the largest Ramsey number occurs in the class blue at both endpoints. -/
theorem kneserRamsey_three_le (hr : 1 ≤ r) (ht : 5 ≤ t) :
    kneserRamsey r 3 t ≤ r * ramsey 3 (t - 2) + 2 * r + 2 * t - 3 := by
  have h : edgeRamsey 3 t = ![t, t - 1, ramsey 3 (t - 2)] := by
    change ![ramsey 2 t, ramsey 2 (t - 1), ramsey 3 (t - 2)] = _
    rw [ramsey_two (by omega), ramsey_two (by omega)]
  have hm := two_mul_lt_ramsey_three (t - 3)
  rw [show t - 3 + 1 = t - 2 by omega] at hm
  apply kneserRamsey_le_of_blue_edge hr le_rfl (by omega) 2
  · rw [h]
    intro i
    fin_cases i
    · exact (show t ≤ ramsey 3 (t - 2) by omega)
    · exact (show t - 1 ≤ ramsey 3 (t - 2) by omega)
    · exact le_rfl
  · rw [h, show univ.erase (2 : Fin 3) = {0, 1} by decide, sum_pair (by decide)]
    change ramsey 3 (t - 2) * r + ((t - 1) + (t - 1 - 1)) ≤ _
    rw [Nat.mul_comm (ramsey _ _)]
    omega

end TopComb.KneserRamsey
