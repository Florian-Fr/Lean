module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# Following doors through rooms

Rooms and doors with an incidence relation `R door room` are given, such that every door that leads
into a room leads to exactly one other room, and every room has at most two doors. A room with
exactly one door is the entrance. Whoever starts there and always leaves a room through the door
that was not used to enter it visits no room twice, and after finitely many steps reaches a room
other than the entrance that has only one door (`TopComb.exists_isDoorPath`). The relation
`TopComb.IsDoorPath` records such a tour together with the statement that every step is forced.

This is the principle behind the constructive proofs of Sperner's lemma (D. I. A. Cohen, H. W. Kuhn,
H. Scarf) and of the lemma of Lemke and Howson.
-/

@[expose] public section

namespace TopComb

variable {A B : Type*}

/-- A tour of `M` steps through the rooms `room 0, …, room M` that starts at the entrance `a₀`,
leads from `room k` to `room (k + 1)` through `door k`, and is over in `room M`.
* No room is visited twice.
* Behind `door k` there are only the rooms `room k` and `room (k + 1)`.
* For `k < M` the room `room k` has no doors except `door k` and, for `k > 0`, the door
  `door (k - 1)` used to enter it.
* The last room has no door except the one used to enter it.

So every step is forced. -/
structure IsDoorPath (R : B → A → Prop) (a₀ : A) (M : ℕ) (room : ℕ → A) (door : ℕ → B) : Prop where
  start : room 0 = a₀
  injOn : ∀ j ≤ M, ∀ k ≤ M, room j = room k → j = k
  door_iff : ∀ k < M, ∀ a, R (door k) a ↔ a = room k ∨ a = room (k + 1)
  room_iff : ∀ k < M, ∀ b, R b (room k) ↔ b = door k ∨ (0 < k ∧ b = door (k - 1))
  last_iff : ∀ b, R b (room M) ↔ 0 < M ∧ b = door (M - 1)

/-- **Following doors.** Suppose that only finitely many rooms have doors, that every door of a
room leads to exactly one other room, that every room has at most two doors, and that the
entrance `a₀` has exactly one. Then the tour that starts at `a₀` and leaves every room through the
door not used to enter it ends after `M > 0` steps in a room with exactly one door, and no room is
visited twice. -/
theorem exists_isDoorPath {R : B → A → Prop} {a₀ : A} (hfin : {a | ∃ b, R b a}.Finite)
    (hdoor : ∀ b a, R b a → ∃ a', a' ≠ a ∧ ∀ x, R b x ↔ x = a ∨ x = a')
    (hroom : ∀ b a, R b a → ∃ b', ∀ x, R x a ↔ x = b ∨ x = b')
    (hstart : ∃ b, ∀ x, R x a₀ ↔ x = b) :
    ∃ (M : ℕ) (room : ℕ → A) (door : ℕ → B), 0 < M ∧ IsDoorPath R a₀ M room door := by
  classical
  -- tours that need not be over
  let P : ℕ → Prop := fun M => ∃ (room : ℕ → A) (door : ℕ → B), room 0 = a₀ ∧
    (∀ j ≤ M, ∀ k ≤ M, room j = room k → j = k) ∧
    (∀ k < M, ∀ a, R (door k) a ↔ a = room k ∨ a = room (k + 1)) ∧
    (∀ k < M, ∀ b, R b (room k) ↔ b = door k ∨ (0 < k ∧ b = door (k - 1)))
  obtain ⟨b₀, hb₀⟩ := hstart
  have hP0 : P 0 := ⟨fun _ => a₀, fun _ => b₀, rfl, fun j hj k hk _ => by omega,
    fun k hk => by omega, fun k hk => by omega⟩
  -- their length is bounded by the number of rooms
  have hbound : ∀ M, P M → M ≤ {a | ∃ b, R b a}.ncard := by
    rintro M ⟨room, door, -, hinj, hd, -⟩
    have hsub : room '' (Finset.range M : Set ℕ) ⊆ {a | ∃ b, R b a} := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨door k, (hd k (by simpa using hk) _).2 (Or.inl rfl)⟩
    have hcard : (room '' (Finset.range M : Set ℕ)).ncard = M := by
      rw [Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
      intro j hj k hk h
      exact hinj j (by simp at hj; omega) k (by simp at hk; omega) h
    exact hcard ▸ Set.ncard_le_ncard hsub hfin
  obtain ⟨M, hM, hmax⟩ : ∃ M, P M ∧ ∀ M', P M' → M' ≤ M :=
    ⟨Nat.findGreatest P {a | ∃ b, R b a}.ncard, Nat.findGreatest_spec (Nat.zero_le _) hP0,
      fun M' h => Nat.le_findGreatest (hbound M' h) h⟩
  obtain ⟨room, door, h0, hinj, hd, hr⟩ := hM
  -- a tour that is not over can be prolonged
  have hlast : ∀ b, R b (room M) → 0 < M ∧ b = door (M - 1) := by
    intro b hb
    by_contra hnew
    obtain ⟨a', ha', hba'⟩ := hdoor b _ hb
    have hfresh : ∀ j ≤ M, room j ≠ a' := by
      intro j hj hja
      have hjM : j < M := lt_of_le_of_ne hj fun h => ha' (by rw [← hja, h])
      have hbj : R b (room j) := (hba' _).2 (Or.inr hja)
      rcases (hr j hjM b).1 hbj with rfl | ⟨hj0, rfl⟩
      · rcases (hd j hjM _).1 hb with h | h
        · have := hinj M le_rfl j hj h
          omega
        · have := hinj M le_rfl (j + 1) hjM h
          exact hnew ⟨by omega, by rw [this, Nat.add_sub_cancel]⟩
      · rcases (hd (j - 1) (by omega) _).1 hb with h | h
        · have := hinj M le_rfl (j - 1) (by omega) h
          omega
        · have := hinj M le_rfl (j - 1 + 1) (by omega) h
          omega
    have hMroom : ∀ x, R x (room M) ↔ x = b ∨ (0 < M ∧ x = door (M - 1)) := by
      intro x
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · rw [h0] at hb ⊢
        rw [hb₀] at hb ⊢
        simp [hb]
      · have hprev : R (door (M - 1)) (room M) :=
          (hd (M - 1) (by omega) _).2 (Or.inr (by rw [Nat.sub_add_cancel hpos]))
        obtain ⟨b', hb'⟩ := hroom _ _ hprev
        have : b = b' := ((hb' b).1 hb).resolve_left fun h => hnew ⟨hpos, h⟩
        rw [hb', ← this]
        simp [hpos, or_comm]
    have hext : P (M + 1) := by
      refine ⟨Function.update room (M + 1) a', Function.update door M b, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), h0]
      · intro j hj k hk h
        rcases Nat.lt_or_ge j (M + 1) with hj' | hj' <;> rcases Nat.lt_or_ge k (M + 1) with hk' | hk'
        · rw [Function.update_of_ne hj'.ne, Function.update_of_ne hk'.ne] at h
          exact hinj j (by omega) k (by omega) h
        · obtain rfl : k = M + 1 := by omega
          rw [Function.update_of_ne hj'.ne, Function.update_self] at h
          exact absurd h (hfresh j (by omega))
        · obtain rfl : j = M + 1 := by omega
          rw [Function.update_of_ne hk'.ne, Function.update_self] at h
          exact absurd h.symm (hfresh k (by omega))
        · omega
      · intro k hk a
        rw [Function.update_of_ne (by omega : k ≠ M + 1)]
        rcases Nat.lt_or_ge k M with hk' | hk'
        · rw [Function.update_of_ne hk'.ne, Function.update_of_ne (by omega : k + 1 ≠ M + 1)]
          exact hd k hk' a
        · obtain rfl : k = M := by omega
          rw [Function.update_self, Function.update_self]
          exact hba' a
      · intro k hk x
        rw [Function.update_of_ne (by omega : k ≠ M + 1)]
        rcases Nat.lt_or_ge k M with hk' | hk'
        · rw [Function.update_of_ne hk'.ne, Function.update_of_ne (by omega : k - 1 ≠ M)]
          exact hr k hk' x
        · obtain rfl : k = M := by omega
          rw [Function.update_self, hMroom]
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp
          · rw [Function.update_of_ne (by omega : k - 1 ≠ k)]
    exact absurd (hmax _ hext) (by omega)
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · exact (hlast b₀ (by rw [h0]; exact (hb₀ b₀).2 rfl)).1
    · exact h
  refine ⟨M, room, door, hMpos, h0, hinj, hd, hr, fun b => ⟨hlast b, ?_⟩⟩
  rintro ⟨-, rfl⟩
  exact (hd (M - 1) (by omega) _).2 (Or.inr (by rw [Nat.sub_add_cancel hMpos]))

end TopComb
