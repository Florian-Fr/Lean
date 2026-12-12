module

public import TransversalEquipartitions.TopReduction
public import TransversalEquipartitions.Convex
public import TopComb.Tverberg.MultiRadonDihedral

/-!
# Two Radon pairs for `m = 2^s` and `m = 2^s + 1`: Sections 5 and 6 and their consequences

Theorems 5.1 and 6.1 of arXiv:2210.15423 are the cases `t = 1` and `t = 0` of Theorem 1.9. Both
follow from the library theorem `TopComb.exists_two_radonPairs_dihedral`, which applies the
`D₄`-equivariant zero theorem `TopComb.Dihedral.exists_zero` (for `Dihedral.Admissible m c`:
`m = 2^s`, `c = 3 · 2^{s-1}`, `s ≥ 1`, or `m = 2^s + 1`, `c = 3 · 2^{s-1} + 2`, `s ≥ 2`) to the
test map of Section 4. The case `s = 1` of Theorem 5.1 is Theorem 4.1, since `U(3, 2) = 5`.

* `theorem_5_1`, `theorem_6_1`: Theorems 5.1 and 6.1;
* `theorem_1_9_t_zero`, `theorem_1_9_t_one`, `theorem_1_9`: Theorem 1.9 for `t = 0`, `t = 1` and
  all `t ∈ {−1, 0, 1}`;
* `radonForm_dihedral`, `affinePiercing_dihedral`: statements (1) and (2) of Theorem 3.3 for
  `k = 2` and `Dihedral.Admissible m c`;
* `theorem_1_6_t_zero`, `theorem_1_6_t_one`, `theorem_1_6`: Theorem 1.6, and its versions for
  finite families of convex sets;
* `theorem_1_7`: Theorem 1.7, from Proposition 7.1 with Theorem 6.1 at `m = 2`, and its version
  for finite families of convex sets;
* `theorem_1_4_ii`, `theorem_1_4_iii`, `theorem_1_4_iv`: Theorem 1.4(ii)–(iv), with the upper
  bounds from Theorems 1.6 and 1.7 through Theorem 3.3 and the lower bounds of Avis and Ramos.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TransversalEquipartitions

/-! ### Theorems 5.1 and 6.1 -/

/-- The library theorem `TopComb.exists_two_radonPairs_dihedral` in the form of `theorem_4_1`:
for `Dihedral.Admissible m c`, `χ(KG^4(F)) ≤ m`, `n ≥ d + c + 1` and `f : Δ_n → ℝ^d` continuous,
there are two Radon pairs for `f` avoiding `F`. -/
theorem exists_two_radonPairs_of_admissible {m c d n : ℕ} (h : Dihedral.Admissible m c)
    (hn : d + c + 1 ≤ n) (F : Set (Finset (Fin (n + 1)))) (hF : FamilyColorable 4 m F)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin 2 → Finset (Fin (n + 1)), (∀ t, IsRadonPairFor f (σ t) (τ t)) ∧
      AvoidsFamily σ τ F :=
  exists_two_radonPairs_dihedral h hn F hF f hf

private theorem two_pow_eq_two_mul {s : ℕ} (hs : 1 ≤ s) : 2 ^ s = 2 * 2 ^ (s - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- Theorem 5.1 of arXiv:2210.15423 (the case `t = 1` of Theorem 1.9): let `m = 2^s + 1`,
`s ≥ 1`, `d ≥ 1`, and `n ≥ d + ⌈3m/2⌉ + 1`. For every family `F` of subsets of the vertex set
`[n + 1]` of `Δ_n` with `χ(KG^4(F)) ≤ m` and every continuous `f : Δ_n → ℝ^d` there are two Radon
pairs `(σ_1^+, σ_1^-)`, `(σ_2^+, σ_2^-)` for `f` such that no intersection `σ_1^± ∩ σ_2^±`
contains a member of `F`. -/
theorem theorem_5_1 {s m d n : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s + 1) (hd : 1 ≤ d)
    (hn : d + (3 * m + 1) / 2 + 1 ≤ n) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable 4 m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin 2 → Finset (Fin (n + 1)), (∀ t, IsRadonPairFor f (σ t) (τ t)) ∧
      AvoidsFamily σ τ F := by
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · obtain rfl : s = 1 := by omega
    subst hm
    exact theorem_4_1 (m := 3) (k := 2) (by norm_num) (by norm_num) hd
      (by rw [U_three]; omega) F (by simpa using hF) f hf
  · refine exists_two_radonPairs_of_admissible ⟨s, Or.inr ⟨hs2, hm, rfl⟩⟩ ?_ F hF f hf
    have h2 := two_pow_eq_two_mul hs
    omega

/-- Theorem 6.1 of arXiv:2210.15423 (the case `t = 0` of Theorem 1.9): let `m = 2^s`, `s ≥ 1`,
`d ≥ 1`, and `n ≥ d + 3 · 2^{s-1} + 1`. For every family `F` of subsets of the vertex set
`[n + 1]` of `Δ_n` with `χ(KG^4(F)) ≤ m` and every continuous `f : Δ_n → ℝ^d` there are two Radon
pairs `(σ_1^+, σ_1^-)`, `(σ_2^+, σ_2^-)` for `f` such that no intersection `σ_1^± ∩ σ_2^±`
contains a member of `F`. -/
theorem theorem_6_1 {s m d n : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s) (_hd : 1 ≤ d)
    (hn : d + 3 * 2 ^ (s - 1) + 1 ≤ n) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable 4 m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin 2 → Finset (Fin (n + 1)), (∀ t, IsRadonPairFor f (σ t) (τ t)) ∧
      AvoidsFamily σ τ F :=
  exists_two_radonPairs_of_admissible ⟨s, Or.inl ⟨hs, hm, rfl⟩⟩ hn F hF f hf

/-! ### Theorem 1.9 -/

/-- Theorem 1.9 of arXiv:2210.15423 for `t = 0`: let `m = 2^s`, `s ≥ 1`, `d ≥ 1`, and let
`n + 1 ≥ d + 3m/2 + 2` (the simplex `Δ_n` has the `n + 1` vertices `[n + 1]`). For every family
`F` of subsets of `[n + 1]` with `χ(KG^4(F)) ≤ m` and every continuous `f : Δ_n → ℝ^d` there are
two Radon pairs `(σ^+, σ^-)`, `(τ^+, τ^-)` for `f` none of whose four intersections contains a
member of `F`. -/
theorem theorem_1_9_t_zero {s m d n : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s) (hd : 1 ≤ d)
    (hn : 2 * d + 3 * m + 4 ≤ 2 * (n + 1)) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable 4 m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σp σm τp τm : Finset (Fin (n + 1)), IsRadonPairFor f σp σm ∧ IsRadonPairFor f τp τm ∧
      ∀ A ∈ F, ¬ A ⊆ σp ∩ τp ∧ ¬ A ⊆ σp ∩ τm ∧ ¬ A ⊆ σm ∩ τp ∧ ¬ A ⊆ σm ∩ τm := by
  have h2 := two_pow_eq_two_mul hs
  obtain ⟨σ, τ, hστ, hav⟩ := theorem_6_1 hs hm hd (by omega) F hF f hf
  exact ⟨σ 0, τ 0, σ 1, τ 1, hστ 0, hστ 1, avoidsFamily_two hav⟩

/-- Theorem 1.9 of arXiv:2210.15423 for `t = 1`: let `m = 2^s + 1`, `s ≥ 1`, `d ≥ 1`, and let
`n + 1 ≥ d + 3m/2 + 2` (the simplex `Δ_n` has the `n + 1` vertices `[n + 1]`). For every family
`F` of subsets of `[n + 1]` with `χ(KG^4(F)) ≤ m` and every continuous `f : Δ_n → ℝ^d` there are
two Radon pairs `(σ^+, σ^-)`, `(τ^+, τ^-)` for `f` none of whose four intersections contains a
member of `F` (for `s = 1` also `theorem_1_9_three`). -/
theorem theorem_1_9_t_one {s m d n : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s + 1) (hd : 1 ≤ d)
    (hn : 2 * d + 3 * m + 4 ≤ 2 * (n + 1)) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable 4 m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σp σm τp τm : Finset (Fin (n + 1)), IsRadonPairFor f σp σm ∧ IsRadonPairFor f τp τm ∧
      ∀ A ∈ F, ¬ A ⊆ σp ∩ τp ∧ ¬ A ⊆ σp ∩ τm ∧ ¬ A ⊆ σm ∩ τp ∧ ¬ A ⊆ σm ∩ τm := by
  have h2 := two_pow_eq_two_mul hs
  obtain ⟨σ, τ, hστ, hav⟩ := theorem_5_1 hs hm hd (by omega) F hF f hf
  exact ⟨σ 0, τ 0, σ 1, τ 1, hστ 0, hστ 1, avoidsFamily_two hav⟩

/-- `m = 2^s + t` with `t ∈ {−1, 0, 1}` is one of `2^s − 1`, `2^s`, `2^s + 1`. -/
private theorem eq_two_pow_add_cases {s m : ℕ} {t : ℤ} (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (hm : (m : ℤ) = 2 ^ s + t) : m = 2 ^ s - 1 ∨ m = 2 ^ s ∨ m = 2 ^ s + 1 := by
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hcast : ((2 ^ s : ℕ) : ℤ) = 2 ^ s := by push_cast; rfl
  rw [← hcast] at hm
  rcases ht with rfl | rfl | rfl <;> omega

/-- Theorem 1.9 of arXiv:2210.15423: let `m = 2^s + t`, `s ≥ 1`, `t ∈ {−1, 0, 1}`, `d ≥ 1`, and let
`n + 1 ≥ d + 3m/2 + 2` (the simplex `Δ_n` has the `n + 1` vertices `[n + 1]`). For every family
`F` of subsets of `[n + 1]` with `χ(KG^4(F)) ≤ m` and every continuous `f : Δ_n → ℝ^d` there are
two Radon pairs `(σ^+, σ^-)`, `(τ^+, τ^-)` for `f` none of whose four intersections contains a
member of `F`. -/
theorem theorem_1_9 {s m d n : ℕ} {t : ℤ} (hs : 1 ≤ s) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (hm : (m : ℤ) = 2 ^ s + t) (hd : 1 ≤ d) (hn : 2 * d + 3 * m + 4 ≤ 2 * (n + 1))
    (F : Set (Finset (Fin (n + 1)))) (hF : FamilyColorable 4 m F)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex n)) :
    ∃ σp σm τp τm : Finset (Fin (n + 1)), IsRadonPairFor f σp σm ∧ IsRadonPairFor f τp τm ∧
      ∀ A ∈ F, ¬ A ⊆ σp ∩ τp ∧ ¬ A ⊆ σp ∩ τm ∧ ¬ A ⊆ σm ∩ τp ∧ ¬ A ⊆ σm ∩ τm := by
  rcases eq_two_pow_add_cases ht hm with h | h | h
  · exact theorem_1_9_t_neg_one hs h hd hn F hF f hf
  · exact theorem_1_9_t_zero hs h hd hn F hF f hf
  · exact theorem_1_9_t_one hs h hd hn F hF f hf

/-! ### Statements (1) and (2) of Theorem 3.3 for two hyperplanes -/

private theorem one_le_of_admissible {m c : ℕ} (h : Dihedral.Admissible m c) : 1 ≤ c := by
  obtain ⟨s, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
  · have := Nat.one_le_two_pow (n := s - 1)
    omega
  · omega

/-- `exists_two_radonPairs_of_admissible` for linear maps, with the Radon pairs shrunk to
minimal ones: statement (1) of Theorem 3.3 of arXiv:2210.15423 for `k = 2` and
`Dihedral.Admissible m c`, for every `d`. -/
theorem radonForm_dihedral {m c : ℕ} (h : Dihedral.Admissible m c) (d : ℕ) :
    RadonForm c d 2 m := by
  intro n hn a F hF
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨σ, τ, hστ, hav⟩ := exists_two_radonPairs_of_admissible h (by omega) F
    (by simpa using hF) (linearMap a) (continuous_linearMap a).continuousOn
  have hmin (t : Fin 2) :=
    ((isRadonPairFor_linearMap_iff a _ _).mp (hστ t)).exists_minimal
  choose σ' hσ' τ' hτ' hmin using hmin
  exact ⟨σ', τ', hmin, AvoidsFamily.mono hav hσ' hτ'⟩

/-- Statement (2) of Theorem 3.3 of arXiv:2210.15423 for `k = 2` and `Dihedral.Admissible m c`:
every finite family of polytopes in `ℝ^c` with `χ(KG^4) ≤ m` is pierced by two affine
hyperplanes. -/
theorem affinePiercing_dihedral {m c : ℕ} (h : Dihedral.Admissible m c) : AffinePiercing c 2 m :=
  affinePiercing_of_linearPiercing (one_le_of_admissible h)
    (linearPiercing_of_radonForm fun d _ => radonForm_dihedral h d)

/-- The continuous form of `radonForm_dihedral`: the hypothesis of Proposition 7.1 of
arXiv:2210.15423 for `k = 2` and `Dihedral.Admissible m c`. -/
theorem topRadonForm_dihedral {m c : ℕ} (h : Dihedral.Admissible m c) (d : ℕ) :
    TopRadonForm c d 2 m := by
  intro n hn F hF f hf
  obtain ⟨σ, τ, hστ, hav⟩ := exists_two_radonPairs_of_admissible h hn F (by simpa using hF) f hf
  have hmin (t : Fin 2) := (hστ t).exists_minimal
  choose σ' hσ' τ' hτ' hmin using hmin
  exact ⟨σ', τ', hmin, AvoidsFamily.mono hav hσ' hτ'⟩

/-! ### Theorem 1.6 -/

/-- Theorem 1.6 of arXiv:2210.15423 for `t = 0`: for `m = 2^s`, `s ≥ 1`, and `d = ⌈3m/2⌉`,
every finite family of polytopes in `ℝ^d` with `χ(KG^4) ≤ m` is pierced by two affine
hyperplanes. -/
theorem theorem_1_6_t_zero {s m : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s) {ι : Type} [Finite ι]
    (P : ι → Finset (Pt ((3 * m + 1) / 2)))
    (hP : KGColorable 4 m fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2)))) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2))) := by
  have h2 := two_pow_eq_two_mul hs
  have hc : (3 * m + 1) / 2 = 3 * 2 ^ (s - 1) := by omega
  have h := affinePiercing_dihedral (m := m) ⟨s, Or.inl ⟨hs, hm, rfl⟩⟩
  rw [← hc] at h
  exact h ι P (by simpa using hP)

/-- Theorem 1.6 of arXiv:2210.15423 for `t = 1`: for `m = 2^s + 1`, `s ≥ 1`, and `d = ⌈3m/2⌉`,
every finite family of polytopes in `ℝ^d` with `χ(KG^4) ≤ m` is pierced by two affine
hyperplanes. -/
theorem theorem_1_6_t_one {s m : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s + 1) {ι : Type} [Finite ι]
    (P : ι → Finset (Pt ((3 * m + 1) / 2)))
    (hP : KGColorable 4 m fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2)))) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2))) := by
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · obtain rfl : s = 1 := by omega
    subst hm
    exact theorem_1_6_three P hP
  · have h2 := two_pow_eq_two_mul hs
    have hc : (3 * m + 1) / 2 = 3 * 2 ^ (s - 1) + 2 := by omega
    have h := affinePiercing_dihedral (m := m) ⟨s, Or.inr ⟨hs2, hm, rfl⟩⟩
    rw [← hc] at h
    exact h ι P (by simpa using hP)

/-- Theorem 1.6 of arXiv:2210.15423: let `m = 2^s + t`, `s ≥ 1`, `t ∈ {−1, 0, 1}`, and
`d = ⌈3m/2⌉`. Every finite family of polytopes in `ℝ^d` with `χ(KG^4) ≤ m` is pierced by two
affine hyperplanes. -/
theorem theorem_1_6 {s m : ℕ} {t : ℤ} (hs : 1 ≤ s) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (hm : (m : ℤ) = 2 ^ s + t) {ι : Type} [Finite ι] (P : ι → Finset (Pt ((3 * m + 1) / 2)))
    (hP : KGColorable 4 m fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2)))) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2))) := by
  rcases eq_two_pow_add_cases ht hm with h | h | h
  · exact theorem_1_6_t_neg_one hs h P hP
  · exact theorem_1_6_t_zero hs h P hP
  · exact theorem_1_6_t_one hs h P hP

/-- The case `t = 0` of Theorem 1.6 of arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_6_t_zero_convex {s m : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s) {ι : Type}
    [Finite ι] (K : ι → Set (Pt ((3 * m + 1) / 2))) (hconv : ∀ i, Convex ℝ (K i))
    (hK : KGColorable 4 m K) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (k := 2) (fun _ _ P hP => theorem_1_6_t_zero hs hm P hP) K hconv hK

/-- The case `t = 1` of Theorem 1.6 of arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_6_t_one_convex {s m : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s + 1) {ι : Type}
    [Finite ι] (K : ι → Set (Pt ((3 * m + 1) / 2))) (hconv : ∀ i, Convex ℝ (K i))
    (hK : KGColorable 4 m K) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (k := 2) (fun _ _ P hP => theorem_1_6_t_one hs hm P hP) K hconv hK

/-- Theorem 1.6 of arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_6_convex {s m : ℕ} {t : ℤ} (hs : 1 ≤ s) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (hm : (m : ℤ) = 2 ^ s + t) {ι : Type} [Finite ι] (K : ι → Set (Pt ((3 * m + 1) / 2)))
    (hconv : ∀ i, Convex ℝ (K i)) (hK : KGColorable 4 m K) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (k := 2) (fun _ _ P hP => theorem_1_6 hs ht hm P hP) K hconv hK

/-! ### Theorem 1.7 -/

/-- Proposition 7.1 of arXiv:2210.15423 with `k = 2`, `m = 1`, applied to Theorem 6.1 at `m = 2`
(`c = 3`): statement (1) of Theorem 3.3 for three hyperplanes, `c = 3` and `m = 1`. -/
theorem radonForm_three_three_one (d : ℕ) (hd : 1 ≤ d) : RadonForm 3 d 3 1 :=
  (proposition_7_1 (c := 3) (k := 2) (m := 1) (by norm_num) (by norm_num) le_rfl
    (fun d _ => topRadonForm_dihedral ⟨1, Or.inl ⟨le_rfl, by norm_num, by norm_num⟩⟩ d)
    d hd).radonForm

/-- Statement (2) of Theorem 3.3 of arXiv:2210.15423 for three hyperplanes, `c = 3` and `m = 1`.
-/
theorem affinePiercing_three_three_one : AffinePiercing 3 3 1 :=
  theorem_3_3_radon_piercing (by norm_num) (by norm_num) le_rfl radonForm_three_three_one

/-- Theorem 1.7 of arXiv:2210.15423: every finite family of polytopes in `ℝ^3` with
`χ(KG^8) ≤ 1` (no eight members pairwise disjoint) is pierced by three affine planes. -/
theorem theorem_1_7 {ι : Type} [Finite ι] (P : ι → Finset (Pt 3))
    (hP : KGColorable 8 1 fun i => convexHull ℝ (P i : Set (Pt 3))) :
    ∃ H : Fin 3 → Pt 3 × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt 3)) :=
  affinePiercing_three_three_one ι P (by simpa using hP)

/-- Theorem 1.7 of arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_7_convex {ι : Type} [Finite ι] (K : ι → Set (Pt 3))
    (hconv : ∀ i, Convex ℝ (K i)) (hK : KGColorable 8 1 K) :
    ∃ H : Fin 3 → Pt 3 × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (k := 3) (fun _ _ P hP => theorem_1_7 P hP) K hconv hK

/-! ### Theorem 1.4(ii)–(iv) -/

/-- Theorem 1.4(ii) of arXiv:2210.15423: `Δ(2^s + 1, 2) = 3 · 2^{s-1} + 2` for `s ≥ 2`. The
upper bound is Theorem 1.6 (through Theorem 3.3) and the lower bound is the bound of Avis and
Ramos. -/
theorem theorem_1_4_ii {s : ℕ} (hs : 2 ≤ s) : pointDelta (2 ^ s + 1) 2 = 3 * 2 ^ (s - 1) + 2 := by
  have hup : pointDelta (2 ^ s + 1) 2 ≤ 3 * 2 ^ (s - 1) + 2 :=
    Nat.sInf_le (theorem_3_3_piercing_equipart
      (affinePiercing_dihedral ⟨s, Or.inr ⟨hs, rfl, rfl⟩⟩))
  have hlow := avis_ramos_pointDelta (2 ^ s + 1) 2
  have h2 := two_pow_eq_two_mul (s := s) (by omega)
  norm_num at hlow
  omega

/-- Theorem 1.4(iii) of arXiv:2210.15423: `Δ(2^s, 2) = 3 · 2^{s-1}` for `s ≥ 1`. The upper bound
is Theorem 1.6 (through Theorem 3.3) and the lower bound is the bound of Avis and Ramos. -/
theorem theorem_1_4_iii {s : ℕ} (hs : 1 ≤ s) : pointDelta (2 ^ s) 2 = 3 * 2 ^ (s - 1) := by
  have hup : pointDelta (2 ^ s) 2 ≤ 3 * 2 ^ (s - 1) :=
    Nat.sInf_le (theorem_3_3_piercing_equipart
      (affinePiercing_dihedral ⟨s, Or.inl ⟨hs, rfl, rfl⟩⟩))
  have hlow := avis_ramos_pointDelta (2 ^ s) 2
  have h2 := two_pow_eq_two_mul hs
  norm_num at hlow
  omega

/-- Theorem 1.4(iv) of arXiv:2210.15423: `Δ(1, 3) = 3`. The upper bound is Theorem 1.7 (through
Theorem 3.3) and the lower bound is the bound of Avis and Ramos. -/
theorem theorem_1_4_iv : pointDelta 1 3 = 3 := by
  have hup : pointDelta 1 3 ≤ 3 :=
    Nat.sInf_le (theorem_3_3_piercing_equipart affinePiercing_three_three_one)
  have hlow := avis_ramos_pointDelta 1 3
  norm_num at hlow
  omega

end TransversalEquipartitions
