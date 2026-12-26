import TopComb.Necklace.Measures

/-!
# Necklace splitting and the Hobby–Rice theorem

A necklace with `d` kinds of pearls is described by `d` probability measures without atoms on
`[0, 1]`. By Alon's theorem (`TopComb.Necklace.necklace_unitInterval`) `q` thieves can divide it
fairly with `(q - 1) d` cuts `0 = t₀ ≤ t₁ ≤ ⋯ ≤ 1`: each receives some of the pieces
`[t_j, t_{j+1}]`, and of every kind the part `1 / q`. For two thieves this is the theorem of Hobby
and Rice (`TopComb.Necklace.hobby_rice_unitInterval`), with signs instead of thieves.
-/

open MeasureTheory TopComb.Necklace

/-- For two probability measures without atoms on `[0, 1]` there is an interval that contains
exactly one half of each. -/
example (μ ν : Measure unitInterval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    ∃ a b, a ≤ b ∧ μ.real (Set.Icc a b) = 1 / 2 ∧ ν.real (Set.Icc a b) = 1 / 2 := by
  have : ∀ i, IsProbabilityMeasure (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have : ∀ i, NullSingletonClass (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  -- two cuts, hence three pieces, given to the thieves `T 0`, `T 1`, `T 2`
  obtain ⟨t, ht, -, -, T, hT⟩ : ∃ t : Fin 4 → unitInterval, Monotone t ∧ t 0 = 0 ∧ t 3 = 1 ∧
      ∃ T : Fin 3 → Fin 2, ∀ i k, ∑ j with T j = k,
        (![μ, ν] i).real (Set.Icc (t j.castSucc) (t j.succ)) = 1 / 2 :=
    necklace_unitInterval (q := 2) one_le_two ![μ, ν]
  -- one of the thieves receives exactly one piece
  obtain ⟨k, j, hj⟩ : ∃ k j, ({i | T i = k} : Finset (Fin 3)) = {j} := by
    have key : ∀ T : Fin 3 → Fin 2, (∃ k j, ({i | T i = k} : Finset (Fin 3)) = {j}) ∨
        ∃ k, ({i | T i = k} : Finset (Fin 3)) = ∅ := by decide
    refine (key T).resolve_right fun ⟨k, hk⟩ => ?_
    have := hT 0 k
    rw [hk] at this
    norm_num at this
  refine ⟨t j.castSucc, t j.succ, ht j.castSucc_lt_succ.le, ?_, ?_⟩
  · simpa [hj] using hT 0 k
  · simpa [hj] using hT 1 k

/-- Three thieves divide a necklace with two kinds of pearls with four cuts. -/
example (μ : Fin 2 → Measure unitInterval) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] :
    ∃ t : Fin 6 → unitInterval, Monotone t ∧ t 0 = 0 ∧ t 5 = 1 ∧ ∃ thief : Fin 5 → Fin 3,
      ∀ i k, ∑ j with thief j = k, (μ i).real (Set.Icc (t j.castSucc) (t j.succ)) = 1 / 3 :=
  necklace_unitInterval (q := 3) (by norm_num) μ
