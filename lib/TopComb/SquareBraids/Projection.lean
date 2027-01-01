module

public import TopComb.SquareBraids.Parameters
public import TopComb.SquareBraids.Change

/-!
# The projection to the reduced presentation

Conjugating the right-hand factor of (24) gives precisely the
relation at position s. The two families of relators have the same
normal closure in the free group on the reduced generators.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

variable {n p : ℕ}

/-- Right factor of the commutator in (24). -/
def factor (φ m : ℕ) (g : ℕ → A) (i j s : ℕ) :=
  (move (g m) (offset φ i - offset φ j - s) (g j))⁻¹ * g m

theorem at_factor (s : ℕ) : At φ m g i j s ↔ Commute (g i) (factor φ m g i j s) := by
  rw [at_iff,factor]
  have he (z : ℤ) (a b : A) : move a z (b⁻¹ * a) = (move a z b)⁻¹ * a := by
    rw [move,move,mul_inv_rev,inv_inv,mul_inv_rev]
    simp only [mul_assoc]
    rw [((Commute.refl a).zpow_right z).inv_right.eq]
  rw [he]

/-- Relations (23) and (24). -/
def Reduced (p n : ℕ) (g : ℕ → A) :=
  ∀ r s t u v, Admissible p n r s t u v →
    Commute (g t) (factor (n-p) (n-1) g t (s+t+u+1) s)

/-- The implication of Proposition 7.2 uses only the index inequalities. -/
theorem Raw.reduced (hr : Raw (n-p) (n-1) g) : Reduced p n g := by
  intro r s t u v h
  obtain ⟨ht,hij,hj⟩ := indices h
  exact (at_factor _).mp (hr.all ht hij hj s (by omega))

theorem reduced_iff (hp : p ≤ n) (hn : n+5 ≤ 2*p) :
    Reduced p n g ↔ Raw (n-p) (n-1) g := by
  refine ⟨?_,Raw.reduced⟩
  intro H i j hi hij hj
  obtain ⟨r,u,v,h,hj'⟩ := parameters hp hn hi hij hj
  have e := H _ _ _ _ _ h
  rw [hj'] at e
  exact (at_anchor hi hij).mp ((at_factor _).mpr e)

/-- Reduced relators as words of the free group on g₁ through gₙ₋₁. -/
def reducedWords (p n : ℕ) : Set (FreeGroup (Index (n-1))) :=
  {w | ∃ r s t u v, Admissible p n r s t u v ∧ w = rel (letter (n-1) t)
    (factor (n-p) (n-1) (letter (n-1)) t (s+t+u+1) s)}

variable (F : FreeGroup (Index (n-1)) →* A)

theorem reduced_words_iff :
    (∀ w ∈ reducedWords p n, F w = 1) ↔ Reduced p n (F ∘ letter (n-1)) := by
  have hf (i j s : ℕ) :
      F (factor (n-p) (n-1) (letter (n-1)) i j s) =
      factor (n-p) (n-1) (F ∘ letter (n-1)) i j s := by
    simp only [factor,move,map_mul,map_inv,map_zpow,Function.comp_apply]
  constructor
  · intro h r s t u v ha
    have he := h _ ⟨r,s,t,u,v,ha,rfl⟩
    rw [rel_iff,hf] at he
    exact he
  rintro h _ ⟨r,s,t,u,v,ha,rfl⟩
  rw [rel_iff,hf]
  exact h _ _ _ _ _ ha

theorem test (hp : p ≤ n) (hn : n+5 ≤ 2*p) :
    (∀ w ∈ reducedWords p n, F w = 1) ↔ (∀ w ∈ rawWords (n-p) (n-1), F w = 1) := by
  rw [reduced_words_iff,reduced_iff hp hn,raw_words_iff F
    (g := F ∘ letter (n-1)) (fun _ _ _ => rfl)]

end TopComb.SquareBraids
