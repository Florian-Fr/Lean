module

public import TopComb.ChainOpt.Path

/-!
# Disjointness of reachable degrees

A pair of adjacent reachable degrees yields an adjustment reducing
homology in two degrees. Consequently, any positive excess in a prefix
of another feasible rank vector can only end at an isolated reachable
degree.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

variable {u v i : ℕ}

theorem Maximum.block (h : Maximum n a r) (hu : 0 < betti a r u)
    (hp : OpenPath r u i) (huv : u < v) (hvi : v ≤ i+1) (hvn : v ≤ n)
    (he : (v-u)%2 = 1) : betti a r v = 0 := by
  have hr : Reach a r (v-1) :=
    ⟨u,hu,by omega,by omega,fun j hj gj ej => hp.2.2 j hj (by omega) ej⟩
  have hs := h.stop (by omega : v-1 < n) hr
  rwa [show v-1+1 = v by omega] at hs

theorem Maximum.separated (h : Maximum n a r) (hi : i < n) (hx : Reach a r i)
    (hy : Reach a r (i+1)) : False := by
  obtain ⟨u,hu,hp⟩ := hx
  obtain ⟨v,hv,hq⟩ := hy
  have ⟨hx,ex,_⟩ := hp
  have ⟨hy,ey,_⟩ := hq
  by_cases hc : u < v
  · exact hv.ne' (h.block hu hp hc hy (by omega) (by omega))
  exact hu.ne' (h.block hv hq (by omega) (by omega) (by omega) (by omega))

/-- Signed excess of the sum of ranks through edge i. -/
def excess (r s : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (i+1), ((s j : ℤ) - r j)

theorem excess_zero (h : Feasible n a r) (g : Feasible n a s) : excess r s 0 = 0 := by
  simp [excess,h.1,g.1]

theorem excess_step (r s : ℕ → ℕ) (i : ℕ) :
    excess r s (i+1) = excess r s i + ((s (i+1) : ℤ) - r (i+1)) := by
  rw [excess,sum_range_succ]
  rfl

theorem Maximum.excess_reach (h : Maximum n a r) (g : Feasible n a s) (i : ℕ)
    (hi : i ≤ n) (he : 0 < excess r s (i+1)) : Reach a r i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hb : 0 < betti a r i
    · exact start hb
    have hu := h.1.split hi
    have hv := g.2.2 i hi
    rw [excess_step] at he
    have hz := excess_zero h.1 g
    cases i with
    | zero =>
      have := h.1.1
      omega
    | succ i =>
      rw [excess_step r s i] at he
      have hj : 0 < excess r s i := by omega
      cases i with
      | zero => omega
      | succ j =>
        have hr := ih j (by omega) (by omega) hj
        by_cases hh : 0 < r (j+2)
        · exact extend hr hh
        have hk : 0 < excess r s (j+1+1) := by
          rw [excess_step r s (j+1)]
          have hh' : r (j+1+1) = 0 := Nat.eq_zero_of_not_pos hh
          rw [hh']
          omega
        exact (h.separated (by omega) hr (ih (j+1) (by omega) (by omega) hk)).elim

end TopComb.ChainOpt
