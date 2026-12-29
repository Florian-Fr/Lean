module

public import TopComb.TernaryGraphs.Color

/-! # A shortest directed cycle in a cyclic orientation -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset

variable {V : Type*} {R : V → V → Prop} {G : SimpleGraph V}

/-- A closed directed walk of positive length. -/
def Loop (R : V → V → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∃ f : ℕ → V, f n = f 0 ∧ ∀ i < n, R (f i) (f (i + 1))

theorem loop_exists [Finite V] [Nonempty V] (h : ∀ v, ∃ w, R v w) :
    ∃ n, Loop R n := by
  choose g hg using h
  obtain ⟨v⟩ := ‹Nonempty V›
  let f := fun n => g^[n] v
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a, b, hlt, heq⟩ : ∃ a b, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_, _, h, he⟩
    · exact ⟨_, _, h, he.symm⟩
  refine ⟨b - a, by omega, fun t => f (a + t), by simp [Nat.add_sub_of_le hlt.le, heq], ?_⟩
  intro t _
  dsimp only
  rw [← add_assoc]
  unfold f
  rw [Function.iterate_succ_apply']
  exact hg _

/-- A shortest directed cycle is induced if every undirected edge has a direction. -/
theorem minimal_loop {n : ℕ} {f : ℕ → V} (hmin : ∀ m, Loop R m → n ≤ m)
    (hf : f n = f 0) (hs : ∀ i < n, R (f i) (f (i + 1)))
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    f i ≠ f j ∧ (R (f i) (f j) → i + 1 = j) ∧ (R (f j) (f i) → i = 0 ∧ j + 1 = n) := by
  have hm : ∀ m, 0 < m → m < n → ∀ g : ℕ → V, g m = g 0 →
      (∀ t < m, R (g t) (g (t+1))) → False :=
    fun m hp hl g he hs' => hl.not_ge (hmin _ ⟨hp, g, he, hs'⟩)
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · refine hm (j - i) (by omega) (by omega) (fun t => f (i + t))
      (by rw [Nat.add_sub_of_le hij.le, Nat.add_zero, he]) ?_
    intro t ht
    rw [← add_assoc]
    exact hs _ (by omega)
  · by_contra h
    refine hm (n - j + i + 1) (by omega) (by omega)
      (fun t => if t ≤ i then f t else f (t + j - i - 1)) ?_ ?_
    · simp [show ¬ n - j + i + 1 ≤ i by omega]
      rw [show n - j + i + 1 + j - i - 1 = n by omega, hf]
    · intro t ht
      split_ifs with h₁ h₂ h₃
      · exact hs t (by omega)
      · rwa [show t + 1 + j - i - 1 = j by omega, show t = i by omega]
      · omega
      · rw [show t + 1 + j - i - 1 = t + j - i - 1 + 1 by omega]
        exact hs _ (by omega)
  · by_contra h
    refine hm (j - i + 1) (by omega) (by omega)
      (fun t => if t ≤ j - i then f (i + t) else f i) (by simp) ?_
    intro t ht
    split_ifs with h₁ h₂
    · rw [← add_assoc]
      exact hs _ (by omega)
    · rwa [show i + t = j by omega]
    all_goals omega

/-- Traversing a shortest directed cycle increments the color by one modulo three. -/
theorem cycle_of_cyclic [Finite V] [Nonempty V] (h : Cyclic G) : HasCycle G := by
  classical
  obtain ⟨c, hc, hp, he⟩ := h
  let R := fun u v => G.Adj u v ∧ c v = (c u + 1) % 3
  have hex := loop_exists (R := R) he
  let n := Nat.find hex
  obtain ⟨hn, f, hf, hs⟩ := (show Loop R n from Nat.find_spec hex)
  have hcolor (i) (hi : i ≤ n) : c (f i) = (c (f 0) + i) % 3 := by
    induction i with
    | zero => simp [Nat.mod_eq_of_lt (hc _)]
    | succ i ih =>
      rw [(hs i hi).2, ih (by omega), Nat.mod_add_mod, add_assoc]
  have heq := hcolor n le_rfl
  rw [hf] at heq
  have hd : 3 ∣ n := by omega
  refine ⟨n, Nat.le_of_dvd hn hd, hd, f, fun i j hij hj => ?_⟩
  obtain ⟨hne, hfwd, hbwd⟩ := minimal_loop (fun _ hm => Nat.find_min' hex hm) hf hs hij hj
  refine ⟨hne, fun h => ?_, ?_⟩
  · have := hp h
    have := hc (f i)
    have := hc (f j)
    by_cases h' : c (f j) = (c (f i) + 1) % 3
    · exact .inl (hfwd ⟨h, h'⟩)
    · exact .inr (hbwd ⟨h.symm, by omega⟩)
  · rintro (rfl | ⟨rfl, h⟩)
    · exact (hs _ (by omega)).1
    · have := (hs j hj).1
      rw [h, hf] at this
      exact this.symm

/-- A nonempty graph carrying a minimal obstruction diagram has an induced
cycle of length divisible by three. -/
theorem Diagram.hasCycle [Fintype V] [Nonempty V] [DecidableEq V] (D : Diagram G) :
    HasCycle G := cycle_of_cyclic D.cyclic

end TopComb.TernaryGraphs
