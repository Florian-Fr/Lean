module

public import TopComb.Necklace.Colored
public import TopComb.Loops.Splitting

/-!
# Necklace splittings with additional constraints

Theorem 4.1, Lemmas 4.3 and 4.4, and Corollary 4.5 of arXiv:1806.02484, and Question 4.6 as a
proposition. A coloring `C` of the `n + 1` intervals by `ℓ` colors represents the partition
`C_1, …, C_ℓ` of `[n + 1]`; the condition `|C_a ∩ T_i| ≤ 1` says that no class receives two
intervals of the same color.
-/

@[expose] public section

noncomputable section
open Set Finset TopComb TopComb.Necklace TopComb.Loops

namespace SplittingLoops

theorem card_color_class_le_one {N r ℓ : ℕ} {C : Fin N → Fin ℓ} {T : Fin N → Fin r}
    (h : ∀ v w, C v = C w → T v = T w → v = w) (a : Fin ℓ) (i : Fin r) :
    (univ.filter fun v ↦ C v = a ∧ T v = i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v hv w hw ↦ ?_
  simp only [mem_filter, Finset.mem_univ, true_and] at hv hw
  exact h v w (hv.1.trans hw.1.symm) (hv.2.trans hw.2.symm)

/--
Theorem 4.1 of arXiv:1806.02484: for a prime `r` and `n = (r − 1)m`, every partition of the
`n + 1` intervals into color classes of size at most `r − 1` admits a necklace splitting of `m`
continuous functions into `r` classes with `n` cuts in which every class receives at most one
interval of each color. Repeated cuts represent empty intervals.
-/
theorem theorem_4_1 (r m : ℕ) (hr : r.Prime) (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) (ℓ : ℕ) (C : Fin ((r - 1) * m + 1) → Fin ℓ)
    (hC : ∀ a, (univ.filter fun v ↦ C v = a).card ≤ r - 1) :
    ∃ t : Fin ((r - 1) * m + 2) → ℝ, IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * m + 1) → Fin r,
        (∀ a i, (univ.filter fun v ↦ C v = a ∧ T v = i).card ≤ 1) ∧
        ∀ k i i', classIncr (f k) t T i = classIncr (f k) t T i' := by
  obtain ⟨t, ht, T, hinj, heq⟩ := coloredSplits hr m f hf ℓ C hC
  exact ⟨t, ht, T, card_color_class_le_one hinj, heq⟩

/--
Lemma 4.3 of arXiv:1806.02484 for the symmetric group: for a prime `r` and `m = d + 1`, every
`𝔖_r`-equivariant map from the rainbow deleted join `(Δ_{r,r−1})^{*m} * [r]` of the coloring of
`[(r − 1)m + 1]` by `m` blocks of size `r − 1` and one singleton to `W_r^{⊕m}` has a zero.
-/
theorem lemma_4_3_symm (r d : ℕ) (hr : r.Prime)
    (g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ)
    (hg : IsSrMap tupAct tupAct (rainbowJoin r (bmzCol r d)) (W r (d + 1)) g) :
    ∃ z ∈ rainbowJoin r (bmzCol r d), g z = 0 :=
  exists_zero_of_isSrMap_bmzJoin hr d g hg

/--
Lemma 4.4 of arXiv:1806.02484: Theorem 4.1 follows from its case of `ℓ = m + 1` color classes,
the last one a singleton and the others of size `r − 1`.
-/
theorem lemma_4_4 (r : ℕ) (hr : 2 ≤ r) (h : StdColoredSplits r) : ColoredSplits r :=
  coloredSplits_of_std hr h

/--
Corollary 4.5 of arXiv:1806.02484: for a prime `r` and `n = (r − 1)(d + 1)`, every partition of
the `n + 1` pieces of a rectifiable loop in `ℝ^d` into color classes of size at most `r − 1` admits
a partition by `n` cuts into `r` classes of zero total displacement and equal total length in
which every class receives at most one piece of each color. Zero total displacement is the
condition for translations to concatenate the pieces of a class into a closed loop.
-/
theorem corollary_4_5 (d r : ℕ) (hr : r.Prime) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hbv : BoundedVariationOn γ (Icc 0 1))
    (ℓ : ℕ) (C : Fin ((r - 1) * (d + 1) + 1) → Fin ℓ)
    (hC : ∀ a, (univ.filter fun v ↦ C v = a).card ≤ r - 1) :
    ∃ t : Fin ((r - 1) * (d + 1) + 2) → ℝ, IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * (d + 1) + 1) → Fin r,
        (∀ a i, (univ.filter fun v ↦ C v = a ∧ T v = i).card ≤ 1) ∧
        (∀ i, ∑ j ∈ univ.filter (fun j ↦ T j = i), (γ (t j.succ) - γ (t j.castSucc)) = 0) ∧
        ∀ i i', ∑ j ∈ univ.filter (fun j ↦ T j = i), arcLen γ (t j.castSucc) (t j.succ) =
          ∑ j ∈ univ.filter (fun j ↦ T j = i'), arcLen γ (t j.castSucc) (t j.succ) := by
  obtain ⟨t, ht, T, hinj, hdisp, hlen⟩ :=
    equalLength_closed_colored_partition_of_coloredSplits d r hr.one_lt.le (coloredSplits hr)
      γ hc h01 hbv ℓ C hC
  exact ⟨t, ht, T, card_color_class_le_one hinj, hdisp, hlen⟩

/-- The conclusion of Theorem 4.1 of arXiv:1806.02484 for `r` classes. -/
def ColoredNecklaceSplitting (r : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → ℝ → ℝ), (∀ k, ContinuousOn (f k) (Icc 0 1)) →
    ∀ (ℓ : ℕ) (C : Fin ((r - 1) * m + 1) → Fin ℓ),
      (∀ a, (univ.filter fun v ↦ C v = a).card ≤ r - 1) →
        ∃ t : Fin ((r - 1) * m + 2) → ℝ, IsCutSeq t ∧
          ∃ T : Fin ((r - 1) * m + 1) → Fin r,
            (∀ a i, (univ.filter fun v ↦ C v = a ∧ T v = i).card ≤ 1) ∧
            ∀ k i i', classIncr (f k) t T i = classIncr (f k) t T i'

/-- The conclusion of Corollary 4.5 of arXiv:1806.02484 for `r` classes. -/
def ColoredLoopSplitting (r : ℕ) : Prop :=
  ∀ (d : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin d)), ContinuousOn γ (Icc 0 1) → γ 0 = γ 1 →
    BoundedVariationOn γ (Icc 0 1) →
    ∀ (ℓ : ℕ) (C : Fin ((r - 1) * (d + 1) + 1) → Fin ℓ),
      (∀ a, (univ.filter fun v ↦ C v = a).card ≤ r - 1) →
        ∃ t : Fin ((r - 1) * (d + 1) + 2) → ℝ, IsCutSeq t ∧
          ∃ T : Fin ((r - 1) * (d + 1) + 1) → Fin r,
            (∀ a i, (univ.filter fun v ↦ C v = a ∧ T v = i).card ≤ 1) ∧
            (∀ i, ∑ j ∈ univ.filter (fun j ↦ T j = i),
              (γ (t j.succ) - γ (t j.castSucc)) = 0) ∧
            ∀ i i', ∑ j ∈ univ.filter (fun j ↦ T j = i), arcLen γ (t j.castSucc) (t j.succ) =
              ∑ j ∈ univ.filter (fun j ↦ T j = i'), arcLen γ (t j.castSucc) (t j.succ)

/--
Question 4.6 of arXiv:1806.02484, as a proposition: do Theorem 4.1 and Corollary 4.5 hold for
every integer `r ≥ 2`? The question is open; `coloredSplitting_of_prime` proves the case of a
prime `r`.
-/
def Question_4_6 : Prop :=
  ∀ r, 2 ≤ r → ColoredNecklaceSplitting r ∧ ColoredLoopSplitting r

/-- The conclusions of Theorem 4.1 and Corollary 4.5 of arXiv:1806.02484 hold for every prime
`r`, the case of Question 4.6 settled in the paper. -/
theorem coloredSplitting_of_prime (r : ℕ) (hr : r.Prime) :
    ColoredNecklaceSplitting r ∧ ColoredLoopSplitting r :=
  ⟨fun m f hf ℓ C hC ↦ theorem_4_1 r m hr f hf ℓ C hC,
    fun d γ hc h01 hbv ℓ C hC ↦ corollary_4_5 d r hr γ hc h01 hbv ℓ C hC⟩

end SplittingLoops
