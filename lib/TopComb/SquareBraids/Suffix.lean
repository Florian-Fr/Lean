module

public import TopComb.SquareBraids.Relations

/-!
# Suffix products in the reduced presentation

Ordinary commutators correspond to all differences past a threshold.
For the exceptional commutator, both generators commute with the same
shorter suffix, reducing the relation to a single conjugate.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

/-- The ordinary commutators, including the empty suffix. -/
def Ordinary (φ m : ℕ) (g : ℕ → A) :=
  ∀ i j, 1 ≤ i → i < j → j ≤ m → ¬Special φ i j → Commute (g i) ((g j)⁻¹ * g m)

theorem Raw.ordinary (hr : Raw φ m g) : Ordinary φ m g := by
  intro i j hi hij hj hs
  rcases hj.eq_or_lt with rfl|hlt
  · rw [inv_mul_cancel]
    exact Commute.one_right _
  simpa only [ite_eq_right hs] using hr i j hi hij hlt

theorem ordinary_delta (ho : Ordinary φ m g) (hi : 1 ≤ i) (hij : i < j) (hj : j < m)
    (hs : ¬Special φ i j) : Commute (g i) (delta g j) := by
  have ha := ho i j hi hij hj.le hs
  have hb := ho i (j+1) hi (by omega) hj (by unfold Special; omega)
  rw [delta,pre,ite_eq_left (by omega : 2 ≤ j)]
  apply (tail_iff hb).mp
  rwa [mul_assoc,mul_inv_cancel_left]

theorem special_iff (ho : Ordinary φ m g) (hi : 1 ≤ i) (hj : j < m)
    (hs : Special φ i j) :
    Commute (g i) (g m * (g j)⁻¹) ↔ Commute (g i) (decode φ g (j+1)) := by
  obtain ⟨rfl,hs⟩ := hs
  have ha := ho i (i+1+1) hi (by omega) hj (by unfold Special; omega)
  have hb := ho (i+1) (i+1+1) (by omega) (by omega) hj (by
    unfold Special SwapAt at *
    omega)
  have ht : g m * (g (i+1))⁻¹ =
      g (i+1+1) * (g (i+1))⁻¹ * ((g (i+1+1))⁻¹ * g m) := by
    rw [mul_assoc,hb.inv_left.eq]
    group
  have he : decode φ g (i+1+1) =
      (pre g i)⁻¹ * (g (i+1+1) * (g (i+1))⁻¹) * pre g i := by
    rw [swapped hs,Nat.add_sub_cancel,delta,delta,
      show pre g (i+1) = g (i+1) from ite_eq_left (by omega)]
    group
  rw [ht,tail_iff ha,he]
  simpa only [inv_inv] using (conj_iff (z := g (i+1+1) * (g (i+1))⁻¹)
    (pre_self (g := g) i).inv_right).symm

end TopComb.SquareBraids
