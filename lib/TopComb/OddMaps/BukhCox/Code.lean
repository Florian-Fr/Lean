module

public import TopComb.OddMaps.BlockSimplex

@[expose] public section

/-!
# Unit-vector codes with bounded coherence

`HasCode d m μ` records `m` unit vectors in `ℝ^d` whose distinct pairwise inner products have
absolute value at most `μ`. Increasing `μ` preserves the bound. Orthogonal unit vectors allow
the ambient dimension and the number of vectors to increase by the same amount. Such a code
gives the lower bound `arccos μ` for the corresponding projective packing distance.

These are the codes of Section 3 of Bukh–Cox, arXiv:1803.02949, and of the projective-code
formulation of Theorem 6 of arXiv:2106.14677; `HasCode.pad` proves the monotonicity of
`θ_ℝ(d, k)` in `d` that Section 3 of arXiv:1803.02949 uses.
-/

noncomputable section

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace TopComb.OddMaps.BukhCox

/-- A family of `m` unit vectors in `ℝ^d` with coherence at most `μ`, as in the real case
of the code construction in Section 3 of arXiv:1803.02949. -/
def HasCode (d m : ℕ) (μ : ℝ) : Prop :=
  ∃ v : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) ∧
    ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ μ

variable {d m : ℕ} {μ ν : ℝ}

/-- Reindex a finite family of unit vectors as a code. -/
theorem HasCode.of_family {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin d)) (hcard : Fintype.card ι = m)
    (hnorm : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ μ) : HasCode d m μ := by
  subst m
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i => v (e i), fun i => hnorm _, fun i j hij => hinner _ _ ?_⟩
  exact fun h => hij (e.injective h)

/-- Increasing the coherence bound preserves a code. -/
theorem HasCode.mono_coherence (h : HasCode d m μ) (hμν : μ ≤ ν) : HasCode d m ν := by
  obtain ⟨v, hn, hi⟩ := h
  exact ⟨v, hn, fun i j hij => (hi i j hij).trans hμν⟩

/-- Adjoin `t` orthogonal unit vectors in complementary coordinates. Both the ambient
dimension and the code size increase by `t`, preserving the coherence bound. This proves the
monotonicity of `θ_ℝ(d, k)` in `d` used in Section 3 of arXiv:1803.02949. -/
theorem HasCode.pad (h : HasCode d m μ) (hμ : 0 ≤ μ) (t : ℕ) :
    HasCode (d + t) (m + t) μ := by
  obtain ⟨v, hn, hi⟩ := h
  have hv : ∀ i, inner ℝ (v i) (v i) = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hn i, one_pow]
  let w : Fin t → EuclideanSpace ℝ (Fin t) := fun i => EuclideanSpace.single i 1
  have hw : ∀ i, inner ℝ (w i) (w i) = 1 := by
    intro i
    simp [w]
  have hwij : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| ≤ μ := by
    intro i j hij
    simpa [w, EuclideanSpace.inner_single_left, PiLp.single_apply, hij, hij.symm] using hμ
  obtain ⟨z, hz, hzz⟩ := exists_code_orthogonal_append hμ hv hi hw hwij
  refine ⟨z, fun i => ?_, hzz⟩
  have hzi := hz i
  rw [real_inner_self_eq_norm_sq] at hzi
  have hnz := norm_nonneg (z i)
  nlinarith

/-- Unit vectors with coherence at most `μ` give projective separation at least `arccos μ`,
in the projective-code formulation of Theorem 6 of arXiv:2106.14677. -/
theorem HasCode.arccos_le_projCode (h : HasCode d m μ) (hd : 0 < d) (hm : 2 ≤ m) :
    Real.arccos μ ≤ projCode (d - 1) m := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨v, hn, hi⟩ := h
  let u : Fin m → Rips.S n := fun i => ⟨v i, mem_sphere_zero_iff_norm.mpr (hn i)⟩
  simpa only [Nat.add_sub_cancel] using
    (le_projCode_of_lifted_code hm u fun i j hij => arccos_le_sep_of_abs_inner_le (hi i j hij))

end TopComb.OddMaps.BukhCox
