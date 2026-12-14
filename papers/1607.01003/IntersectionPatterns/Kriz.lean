module

public import IntersectionPatterns.Core
public import TopComb.Kneser.KrizWidth
public import TopComb.Kneser.AlmostBounds
public import TopComb.LinAlg.StrongGenPosFaces
public import TopComb.Prescribable.Exact
public import TopComb.Tverberg.Number

/-!
# Kříž's theorem and its comparison with Corollary 4.7

Theorem 4.3 of arXiv:1607.01003 (Kříž) and the statements around it in Sections 3 and 4:

* `theorem_4_3`: `ω(G, r) ≤ (r - 1) χ([G, r])` for every `r ≥ 2`, with Kříž's width
  `TopComb.krizWidth` (the `r` sets need not be disjoint);
* `dolnikov`: the case `r = 2` in Mathlib's graph chromatic number (Dol'nikov's theorem, the
  remark at the end of Section 3), obtained from the prime-power constraint argument;
* `corollary_4_6_tverbergNumber`: Corollary 4.6 for every `r ≥ 2` when `N ≥ N(r, d + k)`
  (the remark after Corollary 4.6);
* `kriz_le_corollary_4_7`: the comparison after Corollary 4.7: an affine map in strong general
  position into `ℝ^{d₀}` has no `r`-fold coincidence on disjoint faces, and the resulting bound
  `⌊N / (r - 1)⌋ - d₀` of Corollary 4.7 is at least Kříž's bound when `r - 1` divides `N`;
* `example_4_8`: the example where Corollary 4.7 with `d = 1` is weaker than Kříž's bound;
* `conjecture_4_12_of_isPrimePow`: Conjecture 4.12 holds for prime powers (Corollary 4.7).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r d k N : ℕ}

/-- **Theorem 4.3 of arXiv:1607.01003** (Kříž): `χ([G, r]) ≥ ω(G, r) / (r - 1)` for every
`r ≥ 2` and every system `G` of nonempty subsets of `{1, …, N + 1}`. -/
theorem theorem_4_3 (hr : 2 ≤ r) (G : Set (Finset (Fin (N + 1))))
    (hG : ∀ σ ∈ G, σ.Nonempty) : krizWidth r G ≤ (r - 1) * familyChromatic r G :=
  krizWidth_le_familyChromatic hr fun h => (hG ∅ h).ne_empty rfl

/-- Theorem 4.3 of arXiv:1607.01003 in colorability form: `[G, r]` has no proper
`c`-coloring when `(r - 1) c < ω(G, r)`. -/
theorem theorem_4_3_colorable {c : ℕ} (hr : 2 ≤ r) (G : Set (Finset (Fin (N + 1))))
    (hG : ∀ σ ∈ G, σ.Nonempty) (hc : (r - 1) * c < krizWidth r G) :
    ¬ FamilyColorable r c G :=
  not_familyColorable_of_krizWidth hr (fun h => (hG ∅ h).ne_empty rfl) hc

/-- **Dol'nikov's theorem**, the remark at the end of Section 3 of arXiv:1607.01003: the
Kneser graph of a system `G` of nonempty sets has chromatic number at least `ω(G, 2)`, the
`2`-colorability defect. The proof is the constraint argument of the paper for `r = 2` (the
library's prime-power case of Kříž's bound, through a general-position map). -/
theorem dolnikov (G : Set (Finset (Fin (N + 1)))) (hG : ∀ σ ∈ G, σ.Nonempty) :
    (krizWidth 2 G : ℕ∞) ≤ (kneserGraph G).chromaticNumber := by
  have hne : ∅ ∉ G := fun h => (hG ∅ h).ne_empty rfl
  apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
  intro m hm
  have hcol : FamilyColorable 2 m G := (familyColorable_two_iff hne).mpr hm
  by_contra hlt
  apply not_familyColorable_of_colorabilityDefect_primePow Nat.prime_two.isPrimePow hne
    (c := m) _ hcol
  rw [← krizWidth_eq_colorabilityDefect]
  have hm : m < krizWidth 2 G := by exact_mod_cast (by simpa using hlt : (m : ℕ∞) < krizWidth 2 G)
  simpa using hm

/-- The remark after Corollary 4.6 of arXiv:1607.01003: Corollary 4.6 holds for every
`r ≥ 2` when `N ≥ N(r, d + k)`, the Tverberg number `tverbergNumber r (d + k)`. -/
theorem corollary_4_6_tverbergNumber (hr : 2 ≤ r) (hN : tverbergNumber r (d + k) ≤ N)
    (K : Cx N) (hc : KGColorable r k K (Cx.full N))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  theorem_4_5 hr K.faces_subset_full (tverbergCx_full_iff.mpr (tverbergNumber_le_iff.mp hN))
    hc f hf

/-- Pairwise disjoint faces of `K` (or empty sets) cover at most `N + 1 - ω(K, r)` vertices,
where `ω(K, r)` is Kříž's width of the minimal nonfaces. -/
theorem sum_card_le_of_faces (K : Cx N) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : ∀ i, σ i = ∅ ∨ σ i ∈ K.faces) (hd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ∑ i, #(σ i) ≤ N + 1 - krizWidth r (K.minNonfaces (Cx.full N)) := by
  rw [krizWidth_eq_colorabilityDefect]
  have h := sum_card_le_card_sub_colorabilityDefect (F := K.minNonfaces (Cx.full N)) hd ?_
  · simpa using h
  intro i τ hτ hsub
  have hτne := Cx.nonempty_of_mem_minNonfaces hτ
  rcases hσ i with h0 | hface
  · rw [h0, subset_empty] at hsub
    exact hτne.ne_empty hsub
  · exact (Cx.mem_minNonfaces.mp hτ).2.1 (K.down_closed _ hface τ hsub hτne)

/-- If `K` has a vertex, Kříž's width of its minimal nonfaces is at most `N`. -/
theorem krizWidth_minNonfaces_le (hr : 1 ≤ r) (K : Cx N) (hV : ∃ v, {v} ∈ K.faces) :
    krizWidth r (K.minNonfaces (Cx.full N)) ≤ N := by
  obtain ⟨v, hv⟩ := hV
  let i₀ : Fin r := ⟨0, hr⟩
  let σ : Fin r → Finset (Fin (N + 1)) := fun i => if i = i₀ then {v} else ∅
  have hσ : ∀ i, σ i = ∅ ∨ σ i ∈ K.faces := by
    intro i
    by_cases hi : i = i₀
    · right; simpa [σ, hi] using hv
    · left; simp [σ, hi]
  have hd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j) := by
    intro i j hij
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := fun hj => hij (hi.trans hj.symm)
      simp [σ, hj]
    · simp [σ, hi]
  have h := sum_card_le_of_faces K hσ hd
  have hsum : ∑ i, #(σ i) = 1 := by simp [σ, apply_ite]
  omega

/-- **The comparison with Kříž's bound** after Corollary 4.7 of arXiv:1607.01003. Let `s` be
the largest number of vertices of `r` pairwise disjoint faces of `K`, so that
`s = N + 1 - ω(K, r)`, and let `d₀ = ⌊(s - 1) / (r - 1)⌋ = ⌊(N - ω(K, r)) / (r - 1)⌋`, the
least `d` with `(r - 1) d > s - r`. Then an affine map in strong general position into
`ℝ^{d₀}` has no `r`-fold coincidence on pairwise disjoint faces of `K` (a codimension count),
Corollary 4.7 gives `χ ≥ ⌊N / (r - 1)⌋ - d₀`, and for `r - 1 ∣ N` this bound is at least
Kříž's bound `ω(K, r) / (r - 1)`. -/
theorem kriz_le_corollary_4_7 (hpp : IsPrimePow r) (hdiv : r - 1 ∣ N) (K : Cx N)
    (hV : ∃ v, {v} ∈ K.faces) {d₀ : ℕ}
    (hd₀ : d₀ = (N - krizWidth r (K.minNonfaces (Cx.full N))) / (r - 1))
    (hN : (r - 1) * (d₀ + 1) ≤ N) :
    (∃ p : Fin (N + 1) → Fin d₀ → ℝ, StrongGenPos p ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet (affMap p) σ) ∧
    N / (r - 1) - d₀ ≤ familyChromatic r (K.minNonfaces (Cx.full N)) ∧
    krizWidth r (K.minNonfaces (Cx.full N)) ≤ (r - 1) * (N / (r - 1) - d₀) := by
  have hr := hpp.two_le
  set ω := krizWidth r (K.minNonfaces (Cx.full N)) with hω
  have hωN : ω ≤ N := krizWidth_minNonfaces_le (by omega) K hV
  have hr1 : 0 < r - 1 := by omega
  have hlt : N - ω < (r - 1) * (d₀ + 1) := hd₀ ▸ Nat.lt_mul_div_succ (N - ω) hr1
  have hle : (r - 1) * d₀ ≤ N - ω := hd₀ ▸ Nat.mul_div_le (N - ω) (r - 1)
  obtain ⟨p, hp⟩ := exists_strongGenPos d₀ (N + 1)
  have hno : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet (affMap p) σ := by
    intro σ hσ hd
    apply hp.not_imagesMeet_affMap hd
    have hs := sum_card_le_of_faces (r := r) K (fun i => Or.inr (hσ i)) hd
    have hexp : (r - 1) * (d₀ + 1) = (r - 1) * d₀ + (r - 1) := by ring
    omega
  refine ⟨⟨p, hp, hno⟩, ?_, ?_⟩
  · exact corollary_4_7 hpp hN K (affMap p) (continuous_affMap p).continuousOn hno
  · rw [Nat.mul_sub, Nat.mul_div_cancel' hdiv]
    omega

/-- **Example 4.8 of arXiv:1607.01003**: for `r = 3`, `d = 1`, `N = 5` and `K = Δ₅^{(0)}`,
Kříž's width is `ω(K, 3) = 3`, so Theorem 4.3 gives `χ ≥ 3 / 2`, that is `χ ≥ 2`, while the
bound of Corollary 4.7 is `⌊5 / 2⌋ - 1 = 1`. -/
theorem example_4_8 :
    krizWidth 3 (((Cx.full 5).skel 0).minNonfaces (Cx.full 5)) = 3 ∧
      5 / (3 - 1) - 1 = 1 ∧
      2 ≤ familyChromatic 3 (((Cx.full 5).skel 0).minNonfaces (Cx.full 5)) := by
  have hmin : ((Cx.full 5).skel 0).minNonfaces (Cx.full 5) = kSets 6 2 := by
    rw [Cx.minNonfaces_skel]
    rfl
  have hω : krizWidth 3 (((Cx.full 5).skel 0).minNonfaces (Cx.full 5)) = 3 := by
    rw [hmin, krizWidth_eq_colorabilityDefect, colorabilityDefect_kSets 3 6 (by norm_num)]
  refine ⟨hω, by norm_num, ?_⟩
  have h := theorem_4_3 (r := 3) (N := 5) (by norm_num)
    (((Cx.full 5).skel 0).minNonfaces (Cx.full 5))
    (fun _ hσ => Cx.nonempty_of_mem_minNonfaces hσ)
  rw [hω] at h
  omega

/-- Example 4.8 of arXiv:1607.01003, the Corollary 4.7 side: vertices in general position on
the line have no three pairwise disjoint faces with a common image point, and Corollary 4.7
with `d = 1` gives the bound `⌊5 / 2⌋ - 1 = 1`. -/
theorem example_4_8_corollary_4_7 :
    ∃ p : Fin 6 → Fin 1 → ℝ, (∀ σ : Fin 3 → Finset (Fin 6),
        (∀ i, σ i ∈ ((Cx.full 5).skel 0).faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet (affMap p) σ) ∧
      5 / (3 - 1) - 1 ≤ familyChromatic 3 (((Cx.full 5).skel 0).minNonfaces (Cx.full 5)) := by
  obtain ⟨p, hp⟩ := exists_affMap_not_imagesMeet 5 1 3
  have hno : ∀ σ : Fin 3 → Finset (Fin 6), (∀ i, σ i ∈ ((Cx.full 5).skel 0).faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet (affMap p) σ := by
    intro σ hσ hd
    apply hp σ hd
    have : ∀ i, #(σ i) ≤ 1 := fun i => (hσ i).2
    calc ∑ i, #(σ i) ≤ ∑ _i : Fin 3, 1 := sum_le_sum fun i _ => this i
      _ < (3 - 1) * 1 + 3 := by simp
  exact ⟨p, hno, corollary_4_7 Nat.prime_three.isPrimePow (by norm_num) _ (affMap p)
    (continuous_affMap p).continuousOn hno⟩

/-- The chromatic number in Example 4.8 of arXiv:1607.01003 is `2`: the minimal nonfaces of
the vertex set of `Δ₅` are the `2`-subsets of a `6`-element set, and the Alon–Frankl–Lovász
value is `⌈(6 - 3) / 2⌉ = 2`. -/
theorem example_4_8_chromatic :
    familyChromatic 3 (((Cx.full 5).skel 0).minNonfaces (Cx.full 5)) = 2 := by
  have hmin : ((Cx.full 5).skel 0).minNonfaces (Cx.full 5) = kSets 6 2 := by
    rw [Cx.minNonfaces_skel]
    rfl
  rw [hmin, familyChromatic_kSets (by norm_num) (by norm_num) (by norm_num)]

/-- **Conjecture 4.12 of arXiv:1607.01003 for prime powers**: for `r` a prime power the
conjectured bound for affine maps is Corollary 4.7. -/
theorem conjecture_4_12_of_isPrimePow (hpp : IsPrimePow r) : Conjecture_4_12 r := by
  intro _ d N K f hN hno
  exact corollary_4_7 hpp hN K f f.continuous_of_finiteDimensional.continuousOn hno

end IntersectionPatterns
