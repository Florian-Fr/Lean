module

public import TopComb.Spaces.JoinLift
public import TopComb.Volovikov.Ozaydin
public import TopComb.Tverberg.AlmostEmbedding

@[expose] public section

/-!
# The topological Tverberg theorem and the `r`-fold van Kampen–Flores theorem for prime powers

* **Topological Tverberg theorem** (`TopComb.topological_tverberg`) [Bárány–Shlosman–Szűcs 1981 for
  primes; Özaydin 1987, Volovikov 1996 for prime powers; Sk16, Thm 1.3]: if `r` is a prime power,
  every continuous map `Δ_{(r−1)(d+1)} → ℝ^d` maps some `r` pairwise disjoint faces to sets with a
  common point. In the language of `TopComb.TopTverbergConjecture`: the conjecture holds for prime
  powers (`TopComb.topTverbergConjecture_of_isPrimePow`).
* **`r`-fold van Kampen–Flores theorem** (`TopComb.van_kampen_flores`) [Sarkaria 1991; Volovikov
  1996; AMSW, Thm 1.2; Sk16, Thm 1.6]: if `r` is a prime power, every continuous map
  `Δ_{(kr+2)(r−1)} → ℝ^{kr}` maps some `r` pairwise disjoint faces of dimension `≤ k(r−1)` to sets
  with a common point. For `r = 2` this is the classical van Kampen–Flores theorem; for `r = 2`,
  `k = 1` it says that `K₅` is not planar (`TopComb.k5_not_planar`).

## Route

* Tverberg: a map without Tverberg points gives, through the test map `testPi` and the deleted-join
  lift (2612.02152, `isSrMap_testPi_PiK`, `exists_srMap_SigmaK_of_PiK`), an `𝔖_r`-map from the
  deleted join `(Δ_{(r−1)(d+1)})^{*r}_Δ` to `S(W_r^{⊕(d+1)})`. Özaydin's theorem for prime powers,
  proved in 2612.02152 from Volovikov's theorem (`not_exists_srMap_of_isPrimePow`), rules it out.
* van Kampen–Flores: the constraint lemma (`TopComb.constraint_lemma'`) turns a counterexample into an
  almost `r`-embedding `Δ_{(kr+2)(r−1)} → ℝ^{kr+1}`, which Tverberg rules out.

All results here are unconditional.

## References

* [Sk16] A. Skopenkov, *A user's guide to the topological Tverberg conjecture*, arXiv:1605.05141.
* [AMSW] S. Avvakumov, I. Mabillard, A. Skopenkov, U. Wagner, *Eliminating higher-multiplicity
  intersections, III*, arXiv:1511.03501.
* A. Volovikov, *On a topological generalization of the Tverberg theorem*, Math. Notes 59 (1996).
* M. Özaydin, *Equivariant maps for the symmetric group*, preprint (1987).
-/

noncomputable section

open Finset TopComb

namespace TopComb

variable {r : ℕ}

/-- **The topological Tverberg conjecture** [Bajmóczy–Bárány 1979; Tverberg, Problem 84 in
Gruber–Schneider 1979]: for `r ≥ 2`, `d ≥ 1`, every continuous map `Δ_{(r−1)(d+1)} → ℝ^d` maps some
`r` pairwise disjoint faces to sets with a common point. It holds for prime powers
(`TopComb.topTverbergConjecture_of_isPrimePow`) and fails in general
(`TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL`). -/
def TopTverbergConjecture : Prop :=
  ∀ r d : ℕ, 2 ≤ r → 1 ≤ d → ∀ f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ,
    ContinuousOn f (Simplex ((r - 1) * (d + 1))) →
      ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ i, (σ i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ

/-- **The topological Tverberg theorem for prime powers** [BSS81; Özaydin 1987; Volovikov 1996]:
if `r` is a prime power, every continuous map `Δ_{(r−1)(d+1)} → ℝ^d` maps some `r` pairwise
disjoint faces to sets with a common point. -/
theorem topological_tverberg (hpp : IsPrimePow r) (d : ℕ)
    (f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((r - 1) * (d + 1)))) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  have hr : 2 ≤ r := hpp.two_le
  by_contra hcon
  push Not at hcon
  have hno : NoCoincidence (Cx.full ((r - 1) * (d + 1))) (fun _ : Fin r => (r - 1) * (d + 1)) f :=
    fun σ hσ _ => hcon σ (fun i => (hσ.1 i).1) hσ.2
  have hf' : ContinuousOn f (Cx.full ((r - 1) * (d + 1))).space := by rwa [TopComb.Cx.full_space]
  obtain ⟨L, hL⟩ := exists_srMap_SigmaK_of_PiK (by omega) (Cx.full ((r - 1) * (d + 1)))
    (TopComb.isSrMap_testPi_PiK hf' hno)
  rw [SigmaK_full] at hL
  have hJ : J r ((r - 1) * (d + 1)) ⊆
      SigmaSet r ((r - 1) * (d + 1)) (fun _ => (r - 1) * (d + 1)) := fun z hz =>
    ⟨hz, 1, fun i => by
      simp only [suppCard_apply]
      exact (card_le_univ _).trans (by simp)⟩
  exact TopComb.not_exists_srMap_of_isPrimePow r d hpp
    (exists_srMap_SW_iff.2 ⟨L, hL.mono hJ subset_rfl⟩)

/-- The topological Tverberg conjecture holds for every prime power `r`. -/
theorem topTverbergConjecture_of_isPrimePow (r : ℕ) (hpp : IsPrimePow r) (d : ℕ)
    (f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((r - 1) * (d + 1)))) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  topological_tverberg hpp d f hf

/-- The topological Tverberg theorem for any `N` with `N = (r−1)(d+1)`. -/
theorem topological_tverberg' (hpp : IsPrimePow r) {d N : ℕ} (hN : N = (r - 1) * (d + 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  subst hN
  exact topological_tverberg hpp d f hf

/-- No almost `r`-embedding `Δ_{(r−1)(d+1)} → ℝ^d` exists for a prime power `r`. -/
theorem not_isAlmostEmb_of_isPrimePow (hpp : IsPrimePow r) {d N : ℕ}
    (hN : N = (r - 1) * (d + 1)) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : ¬ IsAlmostEmb r f := by
  rintro ⟨hf, hno⟩
  obtain ⟨σ, hne, hdisj, hm⟩ := topological_tverberg' hpp hN f hf
  exact hno σ hne hdisj hm

/-- **The `r`-fold van Kampen–Flores theorem** [Sarkaria 1991; Volovikov 1996; AMSW, Thm 1.2]: if
`r` is a prime power, every continuous map `Δ_{(kr+2)(r−1)} → ℝ^{kr}` maps some `r` pairwise
disjoint faces of dimension `≤ k(r−1)` to sets with a common point. -/
theorem van_kampen_flores (hpp : IsPrimePow r) {k : ℕ}
    (f : (Fin ((k * r + 2) * (r - 1) + 1) → ℝ) → Fin (k * r) → ℝ)
    (hf : ContinuousOn f (Simplex ((k * r + 2) * (r - 1)))) :
    ∃ σ : Fin r → Finset (Fin ((k * r + 2) * (r - 1) + 1)),
      DisjFaces (fun _ => k * (r - 1)) σ ∧ ImagesMeet f σ := by
  have hr := hpp.two_le
  by_contra hc
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨F, hF⟩ := constraint_lemma' (r := r' + 1) (k := k * r') (d := k * (r' + 1))
    (N := (k * (r' + 1) + 2) * (r' + 1 - 1)) (by omega)
    (by rw [Nat.add_sub_cancel]; symm; apply Nat.sub_eq_of_eq_add; ring)
    (fun h => hc (by simpa using h f hf))
  exact not_isAlmostEmb_of_isPrimePow hpp (d := k * (r' + 1) + 1) (by simp; ring) F hF

/-- **`K₅` is not planar**: the `1`-skeleton of `Δ₄`, a geometric realization of the complete graph
`K₅`, admits no continuous injective map to `ℝ²` (the case `r = 2`, `k = 1` of the van
Kampen–Flores theorem). -/
theorem k5_not_planar : ¬ ∃ f : (Fin 5 → ℝ) → Fin 2 → ℝ,
    ContinuousOn f (TopComb.Cx.skel (Cx.full 4) 1).space ∧
      Set.InjOn f (TopComb.Cx.skel (Cx.full 4) 1).space := by
  rintro ⟨f, hf, hinj⟩
  obtain ⟨F, hFc, hFf⟩ := TopComb.exists_continuous_extension (TopComb.Cx.isClosed_space _) hf
  obtain ⟨σ, ⟨hσ, hdisj⟩, y, hy⟩ :=
    van_kampen_flores (r := 2) (k := 1) Nat.prime_two.isPrimePow F hFc.continuousOn
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  have hsk : ∀ i, x i ∈ (TopComb.Cx.skel (Cx.full 4) 1).space := fun i =>
    TopComb.Cx.face_subset_space (TopComb.Cx.skel (Cx.full 4) 1) (σ := σ i) ⟨(hσ i).1, (hσ i).2⟩
      (hx i)
  have heq : x 0 = x 1 := hinj (hsk 0) (hsk 1) (by
    rw [← hFf (hsk 0), ← hFf (hsk 1), hxy 0, hxy 1])
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex (hx 0).1
  exact disjoint_left.1 (hdisj 0 1 (by decide)) ((hx 0).2 hv) ((hx 1).2 (heq ▸ hv))

end TopComb
