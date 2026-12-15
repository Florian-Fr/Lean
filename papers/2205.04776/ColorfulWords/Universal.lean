module

public import ColorfulWords.Tverberg
public import ColorfulWords.Propositions
public import TopComb.Por.TverbergUniversal

@[expose] public section

/-!
# Pór's universality theorem and weakly `d`-Tverberg complexes (arXiv:2205.04776)

Theorem 12, the direction "⇐" of Theorem 4, Corollaries 17 and 19, and the second sentence of
Proposition 20 of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg Complexes*.

* `theorem_12`: Pór's Theorem 1.7 for sequences in general position, for all numbers of parts at
  once, from the library (`TopComb.exists_subseq_isColorfulTuple_iff`).
* `theorem_4_backward`, `theorem_4`: `d`-colorfully representable complexes are weakly
  `d`-Tverberg (`1 ≤ d`), by Theorem 12 and Lemma 13.
* `corollary_17`, `corollary_19`: complexes with `m` facets are weakly `(m + 1)`-Tverberg, and
  cones with `m` facets are `(m + 1)`-Tverberg.
* `proposition_20_tverberg`: weakly `d`-Tverberg implies weakly `(d + 1)`-Tverberg (`1 ≤ d`).
-/

noncomputable section

namespace ColorfulWords

variable {α : Type*} [DecidableEq α]

/-- **Theorem 12 of arXiv:2205.04776** (Pór, arXiv:1805.07197, Theorem 1.7), for all numbers of
parts at once: every injective sequence of `N` points of `ℝ^d` in general position, `N` large,
has a subsequence of length `m` whose minimal Tverberg partitions are exactly the colorful
ones. -/
theorem theorem_12 (d m : ℕ) : ∃ N, ∀ p : Fin N → Fin d → ℝ, Function.Injective p →
    GeneralPosition d (Finset.univ.image p) → ∃ e : Fin m ↪o Fin N, MinimalColorful d (p ∘ e) := by
  classical
  obtain ⟨N, hN⟩ := TopComb.exists_subseq_isColorfulTuple_iff d m
  refine ⟨N, fun p hp hgp => ?_⟩
  refine hN p fun k hk s => ?_
  set Q : Finset (Fin d → ℝ) := Finset.univ.image (p ∘ s) with hQ
  have hQP : Q ⊆ Finset.univ.image p := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hinj : Function.Injective (p ∘ s) := hp.comp s.injective
  have hQcard : Q.card ≤ d + 1 := by
    rw [hQ, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hk
  have hai := hgp Q hQP hQcard
  set g : Fin k ↪ Q := ⟨fun i => ⟨p (s i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    fun i j h => hinj (congrArg Subtype.val h)⟩
  exact hai.comp_embedding g

/-- **Theorem 4 of arXiv:2205.04776**, direction "⇐": a `d`-colorfully representable complex is
weakly `d`-Tverberg, for `d ≥ 1`. -/
theorem theorem_4_backward {d : ℕ} (hd : 1 ≤ d) {Δ : Set (Finset α)}
    (h : ColorfullyRepresentable d Δ) : IsWeaklyTverberg d Δ := by
  classical
  obtain ⟨W, hW⟩ := h
  obtain ⟨N, hN⟩ := theorem_12 d W.length
  refine ⟨N, fun P hP hcard => ?_⟩
  set p : Fin N → Fin d → ℝ := fun i => (P.equivFin.symm (Fin.castLE hcard i) : Fin d → ℝ)
    with hpdef
  have hp : Function.Injective p := fun i j h =>
    Fin.castLE_injective hcard (P.equivFin.symm.injective (Subtype.ext h))
  have hpP : Finset.univ.image p ⊆ P := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact (P.equivFin.symm _).2
  have hgp : GeneralPosition d (Finset.univ.image p) := fun Q hQ hQcard =>
    hP Q (hQ.trans hpP) hQcard
  obtain ⟨e, he⟩ := hN p hp hgp
  have := (lemma_13 hd he Δ).2 ⟨W, rfl, hW⟩
  refine ⟨Finset.univ.image (p ∘ e), fun z hz => ?_, this⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  exact hpP (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- **Theorem 4 of arXiv:2205.04776**: a complex is weakly `d`-Tverberg if and only if it is
`d`-colorfully representable, for `d ≥ 1`. -/
theorem theorem_4 {d : ℕ} (hd : 1 ≤ d) {Δ : Set (Finset α)} :
    IsWeaklyTverberg d Δ ↔ ColorfullyRepresentable d Δ :=
  ⟨theorem_4_forward hd, theorem_4_backward hd⟩

/-- **Corollary 17 of arXiv:2205.04776**: every complex with `m` facets is weakly
`(m + 1)`-Tverberg. -/
theorem corollary_17 (facets : Finset (Finset α)) (Δ : Set (Finset α))
    (hΔ : ∀ σ : Finset α, σ.Nonempty → (σ ∈ Δ ↔ ∃ F ∈ facets, σ ⊆ F)) :
    IsWeaklyTverberg (facets.card + 1) Δ :=
  theorem_4_backward (by omega) (proposition_16 facets Δ hΔ)

/-- **Corollary 19 of arXiv:2205.04776**: every cone with `m` facets is `(m + 1)`-Tverberg. -/
theorem corollary_19 (facets : Finset (Finset α)) (Δ : Set (Finset α))
    (hΔ : ∀ σ : Finset α, σ.Nonempty → (σ ∈ Δ ↔ ∃ F ∈ facets, σ ⊆ F)) (hcone : IsCone Δ) :
    IsTverberg (facets.card + 1) Δ :=
  (proposition_18 hcone).2 (corollary_17 facets Δ hΔ)

/-- **Proposition 20 of arXiv:2205.04776**, second sentence: a weakly `d`-Tverberg complex is
weakly `(d + 1)`-Tverberg, for `d ≥ 1`. -/
theorem proposition_20_tverberg {d : ℕ} (hd : 1 ≤ d) {Δ : Set (Finset α)}
    (h : IsWeaklyTverberg d Δ) : IsWeaklyTverberg (d + 1) Δ :=
  theorem_4_backward (by omega) (proposition_20 (theorem_4_forward hd h))

end ColorfulWords
