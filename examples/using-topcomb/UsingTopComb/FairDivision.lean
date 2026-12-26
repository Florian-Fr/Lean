import TopComb.FairDivision.KKM

/-!
# Fair division with the colorful KKM theorem

Three people share a rent of `1` for three rooms. A division of the rent is `x : Fin 3 → ℝ` with
nonnegative entries and sum `1`, and `likes i j` is the set of divisions for which person `i` is
happy with room `j`.
-/

open TopComb.FairDivision

/-- If the preferences of each person form a KKM cover, some division of the rent makes everybody
happy with a different room. -/
example (likes : Fin 3 → Fin 3 → Set (Fin 3 → ℝ)) (h : ∀ i, IsKKMCover (likes i)) :
    ∃ x : Fin 3 → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
      ∃ room : Equiv.Perm (Fin 3), ∀ i, x ∈ likes i (room i) := by
  obtain ⟨x, hx, room, hroom⟩ := colorful_kkm likes h
  exact ⟨x, hx.1, hx.2, room, hroom⟩
