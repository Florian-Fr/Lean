module

public import TopComb.Index.Connectivity
public import TopComb.Connectivity.Bridge
public import Mathlib.Algebra.Order.Ring.WithTop

@[expose] public section

/-!
# Connectivity with integer values

`ConnGE X k` (`conn X ≥ k`, for `k : ℤ`): `X` is `(m - 1)`-connected
(`TopologicalSpace.IsConnBelow m X`) for every `m ≤ k + 1`. Thus `ConnGE X (-1)` says that `X` is
nonempty, `ConnGE X 0` that `X` is path-connected, and `ConnGE X k` for `k ≤ -2` always holds.
`conn X : WithTop ℤ` is the largest such `k`, with the conventions of J. Matoušek's *Using the
Borsuk–Ulam Theorem*: `-2` for the empty space, `-1` for a nonempty space that is not
path-connected, `⊤` if every `k` qualifies (`le_conn_iff`).

Bridges to the three connectivity predicates in the library: `connGE_sub_one_iff`
(`IsConnBelow n X`), `connGE_natCast_iff` (`IsNConnected n X`), `ConnectedBelow.connGE` and
`ConnGE.connectedBelow` (`ConnectedCover.ConnectedBelow X d`, `Index/Connectivity.lean`), and
`connectedBelow_succ_iff_isNConnected` (`ConnectedBelow X (d + 1)` is `IsNConnected d X`). The
connectivity is invariant under homotopy equivalence (`connGE_congr`, `conn_congr`).
-/

noncomputable section
open TopologicalSpace
open scoped ContinuousMap
namespace TopComb

variable (X : Type*) [TopologicalSpace X]

/-- `conn X ≥ k`: `X` is `(m - 1)`-connected for every `m ≤ k + 1`, in the sense of
`TopologicalSpace.IsConnBelow`. -/
def ConnGE (k : ℤ) : Prop := ∀ m : ℕ, (m : ℤ) ≤ k + 1 → IsConnBelow m X

variable {X} {Y : Type*} [TopologicalSpace Y]

theorem ConnGE.mono {j k : ℤ} (h : ConnGE X k) (hjk : j ≤ k) : ConnGE X j :=
  fun m hm => h m (by omega)

theorem connGE_of_le_neg_two {k : ℤ} (hk : k ≤ -2) : ConnGE X k := fun m hm => by omega

/-- `conn X ≥ n - 1` is `IsConnBelow n X`. -/
theorem connGE_sub_one_iff {n : ℕ} : ConnGE X ((n : ℤ) - 1) ↔ IsConnBelow n X :=
  ⟨fun h => h n (by omega), fun h m hm => h.mono (by omega)⟩

/-- `conn X ≥ n` is `IsNConnected n X`. -/
theorem connGE_natCast_iff {n : ℕ} : ConnGE X n ↔ IsNConnected n X := by
  rw [← isConnBelow_succ_iff_isNConnected', ← connGE_sub_one_iff]
  push_cast
  simp

theorem connGE_neg_one_iff : ConnGE X (-1) ↔ Nonempty X := by
  rw [show (-1 : ℤ) = ((0 : ℕ) : ℤ) - 1 by simp, connGE_sub_one_iff, isConnBelow_zero]

theorem connGE_zero_iff : ConnGE X 0 ↔ PathConnectedSpace X := by
  rw [show (0 : ℤ) = ((1 : ℕ) : ℤ) - 1 by simp, connGE_sub_one_iff, isConnBelow_one_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.nonempty, h⟩⟩

theorem ConnGE.nonempty {k : ℤ} (h : ConnGE X k) (hk : -1 ≤ k) : Nonempty X :=
  connGE_neg_one_iff.mp (h.mono hk)

theorem ConnGE.pathConnectedSpace {k : ℤ} (h : ConnGE X k) (hk : 0 ≤ k) : PathConnectedSpace X :=
  connGE_zero_iff.mp (h.mono hk)

/-! ### `ConnectedCover.ConnectedBelow` -/

theorem isConnBelow_iff_connectedBelow {d : ℕ} (hd : 1 ≤ d) :
    IsConnBelow d X ↔ ConnectedCover.ConnectedBelow X d := by
  constructor
  · intro h
    exact ⟨((isConnBelow_one_iff X).mp (h.mono hd)).2, fun n _ hn x => h.2 x n hn⟩
  · rintro ⟨hpc, h⟩
    refine ⟨hpc.nonempty, fun x k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ((isConnBelow_one_iff X).mpr ⟨hpc.nonempty, hpc⟩).2 x 0 (by omega)
    · exact h k hk0 hk x

theorem ConnectedCover.ConnectedBelow.connGE {d : ℕ} (h : ConnectedCover.ConnectedBelow X d) :
    ConnGE X ((d : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact connGE_neg_one_iff.mpr h.1.nonempty |>.mono (by omega)
  · exact connGE_sub_one_iff.mpr ((isConnBelow_iff_connectedBelow hd).mpr h)

theorem ConnGE.connectedBelow {d : ℕ} (h : ConnGE X ((d : ℤ) - 1)) (hd : 1 ≤ d) :
    ConnectedCover.ConnectedBelow X d :=
  (isConnBelow_iff_connectedBelow hd).mp (connGE_sub_one_iff.mp h)

/-- Connectivity below `d + 1` is `d`-connectedness. -/
theorem connectedBelow_succ_iff_isNConnected {d : ℕ} :
    ConnectedCover.ConnectedBelow X (d + 1) ↔ IsNConnected d X := by
  rw [← isConnBelow_iff_connectedBelow (Nat.le_add_left 1 d), isConnBelow_succ_iff_isNConnected']

/-! ### Homotopy invariance -/

theorem connGE_congr (e : X ≃ₕ Y) {k : ℤ} : ConnGE X k ↔ ConnGE Y k :=
  forall_congr' fun m => imp_congr_right fun _ => IsConnBelow.homotopyEquiv_iff e m

theorem ConnGE.of_homotopyEquiv (e : X ≃ₕ Y) {k : ℤ} (h : ConnGE Y k) : ConnGE X k :=
  (connGE_congr e).mpr h

theorem ConnGE.of_homeomorph (e : X ≃ₜ Y) {k : ℤ} (h : ConnGE Y k) : ConnGE X k :=
  h.of_homotopyEquiv e.toHomotopyEquiv

/-! ### The number -/

open Classical in
/-- The connectivity: the largest `k` with `conn X ≥ k`; `-2` for the empty space, `-1` for a
nonempty space that is not path-connected, `⊤` if `X` is `k`-connected for every `k`. -/
def conn (X : Type*) [TopologicalSpace X] : WithTop ℤ :=
  if h : ∃ m, ¬ IsConnBelow m X then (((Nat.find h : ℕ) : ℤ) - 2 : ℤ) else ⊤

theorem le_conn_iff {k : ℤ} : (k : WithTop ℤ) ≤ conn X ↔ ConnGE X k := by
  classical
  unfold conn
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    have key (m : ℕ) : IsConnBelow m X ↔ m < Nat.find h :=
      ⟨fun hm => by
        by_contra hc
        exact Nat.find_spec h (hm.mono (by omega)),
      fun hm => not_not.mp (Nat.find_min h hm)⟩
    constructor
    · intro hk m hm
      exact (key m).2 (by omega)
    · intro hk
      by_contra hlt
      have := (key (Nat.find h)).1 (hk _ (by omega))
      omega
  · exact ⟨fun _ m _ => not_not.mp (not_exists.mp h m), fun _ => le_top⟩

theorem conn_lt_iff {k : ℤ} : conn X < k ↔ ¬ ConnGE X k := by
  rw [← le_conn_iff, not_le]

theorem conn_eq_top_iff : conn X = ⊤ ↔ ∀ k : ℤ, ConnGE X k := by
  refine ⟨fun h k => le_conn_iff.mp (h ▸ le_top), fun h => ?_⟩
  classical
  unfold conn
  split_ifs with h'
  · obtain ⟨m, hm⟩ := h'
    exact (hm (h m m (by omega))).elim
  · rfl

/-- The connectivity determines the predicates: `conn X = k` iff `conn X ≥ k` and not
`conn X ≥ k + 1`. -/
theorem conn_eq_iff {k : ℤ} : conn X = k ↔ ConnGE X k ∧ ¬ ConnGE X (k + 1) := by
  rw [← le_conn_iff, ← conn_lt_iff, le_antisymm_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₂, h₁.trans_lt ?_⟩
    exact_mod_cast lt_add_one k
  · rintro ⟨h₂, h₁⟩
    refine ⟨?_, h₂⟩
    induction hc : conn X with
    | top => rw [hc] at h₁; exact absurd h₁ (not_lt.mpr le_top)
    | coe c =>
      rw [hc] at h₁
      have : c < k + 1 := by exact_mod_cast h₁
      exact_mod_cast (show c ≤ k by omega)

theorem neg_two_le_conn : ((-2 : ℤ) : WithTop ℤ) ≤ conn X :=
  le_conn_iff.mpr (connGE_of_le_neg_two le_rfl)

theorem conn_eq_neg_two_iff : conn X = ((-2 : ℤ) : WithTop ℤ) ↔ IsEmpty X := by
  rw [conn_eq_iff, show (-2 : ℤ) + 1 = -1 by norm_num, connGE_neg_one_iff, not_nonempty_iff]
  exact ⟨fun h => h.2, fun h => ⟨connGE_of_le_neg_two le_rfl, h⟩⟩

theorem conn_congr (e : X ≃ₕ Y) : conn X = conn Y := by
  induction hY : conn Y with
  | top => exact conn_eq_top_iff.mpr fun k => (connGE_congr e).mpr (conn_eq_top_iff.mp hY k)
  | coe c =>
    rw [conn_eq_iff, connGE_congr e, connGE_congr e]
    exact conn_eq_iff.mp hY

end TopComb
