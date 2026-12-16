module

public import RandomInvolution.ZSingularHomology
public import RandomInvolution.LinkedConesRandom
public import RandomInvolution.Theorem26Weak

/-!
# Singular homology in high degrees

For the complexes of arXiv:2210.11316, this file transports the results of
`LinkedConesRandom.lean` and `Theorem26Weak.lean` to the singular homology of the realizations
`Ztilde G` and `Zpoints G`.

* `theorem_26_not_hZero_singular`: for `d ≥ 0` and
  `1/(d + 1) < α < (4d + 6)/(4d² + 8d + 5)`, the singular homology in degree `2d + 2` is
  nonzero with high probability, over every nonzero commutative ring;
* `theorem_26_weak_singular`: vanishing in degrees `k ≥ 3d + 3`, for
  `d ≥ 0` and `α > 1/(d + 1)`, with integer coefficients;
* `theorem_26_large_singular`: vanishing in degrees `k ≥ 2d + 2` in the
  range `d ≥ 1` and `α > max(1/d, 2/(d + 2))`, with integer coefficients.

The last two statements also hold with high probability. All degrees are positive, so the
comparison with the reduced simplicial homology used in those files applies directly.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open TopComb TopComb.RandomGraph

/-- **Nonzero singular homology in degree `2d + 2`.** For `d ≥ 0` and
`1/(d + 1) < α < (4d + 6)/(4d² + 8d + 5)`, with high probability the singular homology of
both `|Z̃(G)|` and `|Z(G)|` in degree `2d + 2` is nonzero over every nonzero commutative ring,
for `G ∼ G(n, n^{-α})`. This is the singular form of `theorem_26_not_hZero` for the complexes
of arXiv:2210.11316, §7. -/
theorem theorem_26_not_hZero_singular {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1))
    (hα : α * (4 * d ^ 2 + 8 * d + 5) < 4 * d + 6) :
    WHP (pw α) fun _ G => ∀ (R : Type) [CommRing R] [Nontrivial R],
      ¬ Subsingleton
          (((TauCeti.singularChains R).obj (TopCat.of (Ztilde G))).homology (2 * d + 2)) ∧
      ¬ Subsingleton
          (((TauCeti.singularChains R).obj (TopCat.of (Zpoints G))).homology (2 * d + 2)) :=
  (theorem_26_not_hZero hα1 hα).mono fun _ G h R _ _ =>
    ⟨fun hs => (h R).1
      (zt_eq_ztFaces G ▸ (subsingleton_homology_iff_hZero G R (2 * d + 1)).1 hs),
      fun hs => (h R).2
        ((subsingleton_homology_Z_iff_hZero_of_pos G R (by omega)).1 hs)⟩

/-- **Vanishing above `3d + 2` in singular homology.** For `d ≥ 0` and
`α > 1/(d + 1)`, with high probability the integral singular homology of both `|Z̃(G)|` and
`|Z(G)|` vanishes in every degree `k ≥ 3d + 3`, for `G ∼ G(n, n^{-α})`.
This is the singular form of `theorem_26_weak` for the complexes of arXiv:2210.11316, §7. -/
theorem theorem_26_weak_singular {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G => ∀ k, 3 * d + 3 ≤ k →
      Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of (Ztilde G))).homology k) ∧
      Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of (Zpoints G))).homology k) :=
  (theorem_26_weak hα1).mono fun _ G h k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨ht, hz⟩ := h (m + 1) hk
    refine ⟨(subsingleton_homology_iff_hZero G ℤ m).2 ?_,
      (subsingleton_homology_Z_iff_hZero G ℤ m).2 hz⟩
    rw [zt_eq_ztFaces]
    exact ht

/-- **Vanishing from degree `2d + 2` for large `α`.** For `d ≥ 1` and
`α > max(1/d, 2/(d + 2))`, with high probability the integral singular homology of both
`|Z̃(G)|` and `|Z(G)|` vanishes in every degree `k ≥ 2d + 2`, for `G ∼ G(n, n^{-α})`.
This is the singular form of `theorem_26_large` for the complexes of arXiv:2210.11316, §7. -/
theorem theorem_26_large_singular {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα1 : 1 < α * d)
    (hα2 : 2 < α * (d + 2)) :
    WHP (pw α) fun _ G => ∀ k, 2 * d + 2 ≤ k →
      Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of (Ztilde G))).homology k) ∧
      Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of (Zpoints G))).homology k) :=
  (theorem_26_large hd hα1 hα2).mono fun _ G h k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨ht, hz⟩ := h (m + 1) hk
    refine ⟨(subsingleton_homology_iff_hZero G ℤ m).2 ?_,
      (subsingleton_homology_Z_iff_hZero G ℤ m).2 hz⟩
    rw [zt_eq_ztFaces]
    exact ht

end RandomInvolution
