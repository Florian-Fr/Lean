module

public import TopComb.SquareBraids.Unified

/-!
# The unified relations and the right-angled presentation

The conjugate expansion of the unified generators satisfies (16)
precisely when the reduced family satisfies (27). Along with
generation this gives inverse changes on generator assignments.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

variable {p n r s t u v : ℕ}

theorem conjugate_eq {a x y : A} :
    x * y * x⁻¹ = a * y * a⁻¹ ↔ Commute y (x⁻¹ * a) := by
  rw [commute_iff_eq]
  constructor
  · intro h
    calc
      _ = x⁻¹ * (x * y * x⁻¹) * a := by group
      _ = _ := by rw [h]; group
  intro h
  calc
    _ = x * (y * (x⁻¹ * a)) * a⁻¹ := by group
    _ = _ := by rw [h]; group

theorem move_tail (a x : A) (d : ℤ) :
    (move a d x)⁻¹ * a = move a d (x⁻¹ * a) := by
  rw [move,move,mul_inv_rev,inv_inv,mul_inv_rev]
  simp only [mul_assoc]
  rw [((Commute.refl a).zpow_right d).inv_right.eq]

theorem translate (p n r s t j : ℕ) (g : ℕ → A) :
    expand p n g r j * expand p n g (r+s) t * (expand p n g r j)⁻¹ =
      expand p n g (r+s+1) t ↔ At (n-p) (n-1) g t j s := by
  simp only [expand]
  rw [show ((r+s+1:ℕ) : ℤ) - offset (n-p) t =
    1 + (((r+s:ℕ) : ℤ) - offset (n-p) t) by omega,← move_move]
  have he (a x : A) : move a 1 x = a * x * a⁻¹ := by rw [move,zpow_one]
  rw [he,conjugate_eq,move_tail,move_iff,move_move,at_iff]
  rw [show -(((r+s:ℕ) : ℤ) - offset (n-p) t) + ((r:ℤ) - offset (n-p) j) =
    offset (n-p) t - offset (n-p) j - s by omega]

theorem expanded_iff :
    Unified p n (expand p n g) ↔ Reduced p n g := by
  constructor
  · intro h r s t u v ha
    exact (at_factor _).mp ((translate _ _ _ _ _ _ _).mp
      (h r s t u v ⟨ha.1,ha.2.2⟩))
  intro h r s t u v ha
  apply (translate _ _ _ _ _ _ _).mpr
  by_cases hv : 1 ≤ r+v
  · exact (at_factor _).mpr (h r s t u v ⟨ha.1,hv,ha.2⟩)
  have he : s+t+u+1 = n-1 := by dsimp only [Valid] at ha; omega
  rw [he,At,inv_mul_cancel]
  exact Commute.one_right _

theorem unified_iff (hp : p ≤ n) (hn : n+5 ≤ 2*p) :
    Unified p n (expand p n (encode (n-p) h)) ↔ Distant (n-1) h h := by
  rw [expanded_iff,reduced_iff hp hn,proposition71]

theorem valid_indices (hp : p ≤ n) (hn : n+5 ≤ 2*p) (ha : Valid p n r s t u v) :
    Allowed p n r (s+t+u+1) v ∧ Allowed p n (r+s) t (u+v+1) ∧
    Allowed p n (r+s+1) t (u+v) := by
  dsimp only [Valid] at ha
  unfold Allowed
  constructor
  · omega
  constructor <;> omega

theorem unified_reduced {e : ℕ → ℕ → A} (hp : p ≤ n) (hn : n+5 ≤ 2*p)
    (he : Unified p n e) : Reduced p n (base p n e) := by
  apply expanded_iff.mp
  intro r s t u v ha
  have h := valid_indices hp hn ha
  rw [← generation he (by omega) h.1,← generation he (by omega) h.2.1,
    ← generation he (by omega) h.2.2]
  exact he _ _ _ _ _ ha

/-- Inverse change on all allowed unified letters and the corresponding
commutation equations on the right-angled generators. -/
theorem inverse {e : ℕ → ℕ → A} (hp : p ≤ n) (hn : n+5 ≤ 2*p)
    (he : Unified p n e) :
    let a := decode (n-p) (base p n e)
    Distant (n-1) a a ∧
      ∀ x y z, Allowed p n x y z → e x y = expand p n (encode (n-p) a) x y := by
  intro a
  have h := (reduced_iff hp hn).mp (unified_reduced hp hn he)
  refine ⟨h.distant.decode_first,?_⟩
  intro x y z ha
  unfold a
  rw [encode_decode]
  exact generation he (by omega) ha

end TopComb.SquareBraids
