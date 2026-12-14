module

public import TopComb.Tverberg.Tverberg
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# Tverberg plus constraints: Section 3 and the first special cases

Part of the formalization of P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Tverberg plus
constraints*, Bull. London Math. Soc. 46 (2014), 953–967, arXiv:1401.0690, numbered as in the paper.
Theorems, lemmas and corollaries are numbered by section; definitions, remarks and examples have
global counters. The package proves every numbered theorem, lemma and corollary of Sections 3–9;
Theorems 9.2 and 9.3 use the optimal colored Tverberg theorem (Theorem 9.1), which the library
proves (`TopComb.optimal_colored_tverberg_simplex`, `TopComb.exists_colored_tverberg_partition`);
see the package README.

This module holds the statements that are short terms over the library:

* **Theorem 3.1** (topological Tverberg, cited; `theorem_3_1`): for `r` a prime power and
  `N ≥ (r−1)(d+1)`, every continuous `f : Δ_N → ℝ^d` maps some `r` pairwise disjoint faces to sets
  with a common point.
* **Lemma 3.2** (key lemma #1; `lemma_3_2`): for `N ≥ (r−1)(d+1+c)` and continuous
  `f : Δ_N → ℝ^d`, `g : Δ_N → ℝ^c`, there are points `xᵢ` in pairwise disjoint faces `σᵢ` with
  equal values of `f` and of `g`.
* **The remark after Lemma 4.2** (de Longueville's observation; `tverberg_of_tverberg_succ`): the
  topological Tverberg theorem for `Δ_{N+r−1} → ℝ^{d+1}` implies it for `Δ_N → ℝ^d`.
* **Theorem 6.1** (van Kampen–Flores, cited; `theorem_6_1`), for every even `d`.
* **Example 1**, the positive half (`example_1`): among any eleven points of `ℝ³` there are three
  pairwise disjoint triples whose convex hulls meet.

It also keeps the earlier special cases, which the general theorems of the other modules supersede:
`constraint_lemma` (Lemma 4.1 (iii) with Lemma 4.2, in the library's contrapositive form; the
general forms are `lemma_4_1_iii` and `lemma_4_2` in `Unavoidable.lean`), `theorem_6_2_of_two`
(Theorem 6.2 for `j = 2`, `d = kr`; in full, `theorem_6_2` in `JWise.lean`), `theorem_6_3_of_dvd`
and `theorem_6_3_of_le` (Theorem 6.3 for `r ∣ d`, or with `N ≥ (k+2)r − 2`; in full,
`theorem_6_3` in `Dimensions.lean`), and `theorem_6_6_of_even` (Theorem 6.6 for even `d`; for
every `d`, `theorem_6_6` in `Dimensions.lean`).

## Route

Each proof is a short term over the library. The only additions are restrictions along face
inclusions `Δ_M → Δ_N` (`TopComb.TopPrescribableAt.mono`, through `TopComb.pushVert`), which turn the
library's statements for `N = (r−1)(d+1)` (or `(k+2)r − 2`) into the paper's `N ≥ …`, the
monotonicity in the dimension bound, and padding (`TopComb.TopPrescribableAt.topPrescribableEqAt`)
for exact dimensions.

## References

* [BFZ14] P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Tverberg plus constraints*, Bull. London
  Math. Soc. 46 (2014), arXiv:1401.0690.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

variable {r : ℕ}

/-! ### Two monotonicity lemmas -/

/-- Prescribability is monotone in the dimension bounds. -/
theorem topPrescribableAt_mono_dim {d N : ℕ} {dd dd' : Fin r → ℕ} (h : TopPrescribableAt r d N dd)
    (hdd : ∀ i, dd i ≤ dd' i) : TopPrescribableAt r d N dd' := fun f hf => by
  obtain ⟨σ, ⟨hne, hdisj⟩, hm⟩ := h f hf
  exact ⟨σ, ⟨fun i => ⟨(hne i).1, (hne i).2.trans (by have := hdd i; omega)⟩, hdisj⟩, hm⟩

/-- The topological Tverberg theorem at `N = (r−1)(d+1)`, as prescribability with the trivial bound
`dim σᵢ ≤ N`. -/
theorem topPrescribableAt_tverberg (hpp : IsPrimePow r) (d : ℕ) :
    TopPrescribableAt r d ((r - 1) * (d + 1)) (fun _ => (r - 1) * (d + 1)) := fun f hf => by
  obtain ⟨σ, hne, hdisj, hm⟩ := topological_tverberg' hpp rfl f hf
  exact ⟨σ, ⟨fun i => ⟨hne i, (card_le_univ _).trans (by simp)⟩, hdisj⟩, hm⟩

/-! ### Section 3: the topological Tverberg theorem with a constraining function -/

/-- **Theorem 3.1** (topological Tverberg: Bárány–Shlosman–Szűcs, Özaydin; cited). Let `r` be a
prime power and `N ≥ (r−1)(d+1)`. Then every continuous map `f : Δ_N → ℝ^d` maps some `r` pairwise
disjoint faces of `Δ_N` to sets with a common point. -/
theorem theorem_3_1 (hpp : IsPrimePow r) {d N : ℕ} (hN : (r - 1) * (d + 1) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  obtain ⟨σ, ⟨hne, hdisj⟩, hm⟩ := (topPrescribableAt_tverberg hpp d).mono hN f hf
  exact ⟨σ, fun i => (hne i).1, hdisj, hm⟩

/-- **Lemma 3.2** (key lemma #1). Let `r` be a prime power, `c ≥ 0` and `N ≥ (r−1)(d+1+c)`, and let
`f : Δ_N → ℝ^d` and `g : Δ_N → ℝ^c` be continuous. Then there are points `xᵢ ∈ σᵢ` of `r` pairwise
disjoint faces `σ₁, …, σ_r` of `Δ_N` with `f(x₁) = ⋯ = f(x_r)` and `g(x₁) = ⋯ = g(x_r)`. -/
theorem lemma_3_2 (hpp : IsPrimePow r) {d c N : ℕ} (hN : (r - 1) * (d + 1 + c) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (g : (Fin (N + 1) → ℝ) → Fin c → ℝ)
    (hf : ContinuousOn f (Simplex N)) (hg : ContinuousOn g (Simplex N)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, x i ∈ face (σ i)) ∧ (∀ i j, f (x i) = f (x j)) ∧ (∀ i j, g (x i) = g (x j)) := by
  let F : (Fin (N + 1) → ℝ) → Fin (d + c) → ℝ := fun x => Fin.append (f x) (g x)
  have hF : ContinuousOn F (Simplex N) := continuousOn_pi.2 fun j => by
    induction j using Fin.addCases with
    | left j =>
      simp only [F, Fin.append_left]
      exact (continuous_apply j).comp_continuousOn hf
    | right j =>
      simp only [F, Fin.append_right]
      exact (continuous_apply j).comp_continuousOn hg
  obtain ⟨σ, hne, hdisj, y, hy⟩ :=
    theorem_3_1 hpp (d := d + c) (by rw [show d + c + 1 = d + 1 + c by ring]; exact hN) F hF
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  refine ⟨σ, x, hne, hdisj, hx, fun i j => funext fun k => ?_, fun i j => funext fun k => ?_⟩
  · have hi := congrFun (hxy i) (Fin.castAdd c k)
    have hj := congrFun (hxy j) (Fin.castAdd c k)
    simp only [F, Fin.append_left] at hi hj
    rw [hi, hj]
  · have hi := congrFun (hxy i) (Fin.natAdd d k)
    have hj := congrFun (hxy j) (Fin.natAdd d k)
    simp only [F, Fin.append_right] at hi hj
    rw [hi, hj]

/-! ### Section 4: Tverberg unavoidable subcomplexes -/

/-- **The remark after Lemma 4.2** (de Longueville, Prop. 2.5): the topological Tverberg theorem for
maps `Δ_{N+r−1} → ℝ^{d+1}` implies it for maps `Δ_N → ℝ^d`. The paper derives it from Lemma 4.1 (i)
and Lemma 4.2; the library proves the contrapositive, Lovász's join step
(`TopComb.exists_isAlmostEmb_succ`), for every `r ≥ 1`. -/
theorem tverberg_of_tverberg_succ (hr : 1 ≤ r) {N d : ℕ}
    (h : ∀ F : (Fin (N + (r - 1) + 1) → ℝ) → Fin (d + 1) → ℝ,
      ContinuousOn F (Simplex (N + (r - 1))) →
        ∃ σ : Fin r → Finset (Fin (N + (r - 1) + 1)), (∀ i, (σ i).Nonempty) ∧
          (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet F σ)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  by_contra hc
  obtain ⟨F, hFc, hF⟩ := exists_isAlmostEmb_succ (N' := N + (r - 1)) hr rfl
    (f := f) ⟨hf, fun σ hne hdisj hm => hc ⟨σ, hne, hdisj, hm⟩⟩
  obtain ⟨σ, hne, hdisj, hm⟩ := h F hFc
  exact hF σ hne hdisj hm

/-- **The constraint lemma, in the library's form** (`TopComb.constraint_lemma`; Lemma 4.1 (iii)
and Lemma 4.2 combined, contrapositive; Skopenkov's survey arXiv:1605.05141, Lemma 1.8). Let
`r ≥ 1` and `M = (k+2)r − 2`. If some continuous map `Δ_M → ℝ^d` maps no `r` pairwise disjoint
faces of dimension `≤ k` to sets with a common point, then there is an almost `r`-embedding
`Δ_M → ℝ^{d+1}`. -/
theorem constraint_lemma {k d : ℕ} (hr : 1 ≤ r)
    (h : ¬ TopPrescribableAt r d ((k + 2) * r - 2) (fun _ => k)) :
    ∃ F : (Fin ((k + 2) * r - 2 + 1) → ℝ) → Fin (d + 1) → ℝ, IsAlmostEmb r F :=
  TopComb.constraint_lemma hr h

/-! ### Section 6: prescribing dimensions for Tverberg simplices -/

/-- The `r`-fold van Kampen–Flores theorem of the library, as prescribability. -/
theorem topPrescribableAt_vanKampenFlores (hpp : IsPrimePow r) (k : ℕ) :
    TopPrescribableAt r (k * r) ((k * r + 2) * (r - 1)) (fun _ => k * (r - 1)) :=
  fun f hf => van_kampen_flores hpp f hf

/-- **Theorem 6.1** (van Kampen–Flores; cited). Let `d` be even. Then every continuous map
`f : Δ_{d+2} → ℝ^d` maps two disjoint faces of dimension at most `d/2` to sets with a common
point. (The paper assumes `d ≥ 2`; the case `d = 0` holds as well.) -/
theorem theorem_6_1 {d : ℕ} (hd : Even d) (f : (Fin (d + 2 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (d + 2))) :
    ∃ σ : Fin 2 → Finset (Fin (d + 2 + 1)), DisjFaces (fun _ => d / 2) σ ∧ ImagesMeet f σ := by
  obtain ⟨k, rfl⟩ := hd
  have h := topPrescribableAt_vanKampenFlores Nat.prime_two.isPrimePow k
  rw [show k * 2 = k + k by ring, show (k + k + 2) * (2 - 1) = k + k + 2 by simp,
    show k * (2 - 1) = (k + k) / 2 by omega] at h
  exact h f hf

/-- **Theorem 6.2** (generalized van Kampen–Flores: Sarkaria, Volovikov; cited), the case `j = 2`,
`d = kr`, `N = (kr+2)(r−1)` and dimension bound `k(r−1)`. For these values condition (2) of the
paper holds with `m = 0` (and only with `m = 0`). Let `r` be a prime power. Then every continuous
map `f : Δ_{(kr+2)(r−1)} → ℝ^{kr}` maps `r` pairwise disjoint faces of dimension at most `k(r−1)`
to sets with a common point. -/
theorem theorem_6_2_of_two (hpp : IsPrimePow r) {k : ℕ}
    (f : (Fin ((k * r + 2) * (r - 1) + 1) → ℝ) → Fin (k * r) → ℝ)
    (hf : ContinuousOn f (Simplex ((k * r + 2) * (r - 1)))) :
    ∃ σ : Fin r → Finset (Fin ((k * r + 2) * (r - 1) + 1)),
      DisjFaces (fun _ => k * (r - 1)) σ ∧ ImagesMeet f σ :=
  van_kampen_flores hpp f hf

/-- **Theorem 6.3**, with the bound `N ≥ (k+2)r − 2` in place of the paper's `N ≥ (r−1)(d+2)`.
Let `r` be a prime power and `(r−1)d ≤ rk` (that is, `k ≥ ⌈(r−1)d/r⌉`). Then for
`N ≥ (k+2)r − 2` every continuous map `Δ_N → ℝ^d` maps `r` pairwise disjoint faces of dimension
`≤ k` to sets with a common point. The two bounds agree when `rk = (r−1)d`
(`theorem_6_3_of_dvd`). -/
theorem theorem_6_3_of_le (hpp : IsPrimePow r) {d k N : ℕ} (hk : (r - 1) * d ≤ r * k)
    (hN : (k + 2) * r - 2 ≤ N) : TopPrescribableAt r d N (fun _ => k) := by
  have hr := hpp.two_le
  refine TopPrescribableAt.mono ?_ hN
  by_contra h
  obtain ⟨F, hFc, hF⟩ := constraint_lemma (by omega) h
  have hM : (r - 1) * (d + 1 + 1) ≤ (k + 2) * r - 2 := by
    have e1 : (r - 1) * (d + 1 + 1) = (r - 1) * d + 2 * (r - 1) := by ring
    have e2 : (k + 2) * r = r * k + 2 * r := by ring
    omega
  obtain ⟨σ, hne, hdisj, hm⟩ := theorem_3_1 hpp hM F hFc
  exact hF σ hne hdisj hm

/-- **Theorem 6.3** for `r ∣ d`. Let `r` be a prime power dividing `d`, `N ≥ (r−1)(d+2)` and
`k ≥ (r−1)d/r = ⌈(r−1)d/r⌉`. Then every continuous map `f : Δ_N → ℝ^d` maps `r` pairwise disjoint
faces of dimension at most `k` to sets with a common point. -/
theorem theorem_6_3_of_dvd (hpp : IsPrimePow r) {d k N : ℕ} (hdvd : r ∣ d)
    (hk : (r - 1) * d ≤ r * k) (hN : (r - 1) * (d + 2) ≤ N) :
    TopPrescribableAt r d N (fun _ => k) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hr := hpp.two_le
  have hk' : m * (r - 1) ≤ k := by
    have h1 : (r - 1) * (r * m) = r * (m * (r - 1)) := by ring
    rw [h1] at hk
    exact Nat.le_of_mul_le_mul_left hk (by omega)
  refine topPrescribableAt_mono_dim (dd := fun _ => m * (r - 1)) ?_ fun _ => hk'
  refine theorem_6_3_of_le hpp (by rw [show (r - 1) * (r * m) = r * (m * (r - 1)) by ring])
    (le_of_eq_of_le ?_ hN)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (m * s + 2) * (s + 1) = s * ((s + 1) * m + 2) + 2 := by ring
  omega

/-- **Example 1**, the positive half: among any eleven points `p₀, …, p₁₀` of `ℝ³` there are three
pairwise disjoint sets of three points whose convex hulls have a common point (Theorem 6.3 for
`d = r = 3`, `k = 2`, `N = 10`, for affine maps, with padding). The negative half ("ten points are
not sufficient") is `example_1_not_ten` in `TverbergConstraints/Sharpness.lean`. -/
theorem example_1 (p : Fin 11 → Fin 3 → ℝ) :
    ∃ X : Fin 3 → Finset (Fin 11), (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = 3) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin 11)))).Nonempty :=
  affPrescribableEqAt_iff_points.1
    ((theorem_6_3_of_dvd (r := 3) (d := 3) (k := 2) (N := 10) (Nat.prime_three.isPrimePow)
      dvd_rfl (by norm_num) (by norm_num)).topPrescribableEqAt (by simp)).affPrescribableEqAt p

/-- **Theorem 6.6** (van Kampen–Flores, sharpened), for even `d`. Let `d` be even. Then every
continuous map `f : Δ_{d+2} → ℝ^d` maps two disjoint faces `σ₁`, `σ₂` with
`dim σ₁ = ⌈d/2⌉` and `dim σ₂ = ⌊d/2⌋` to sets with a common point. (For even `d` both dimensions
are `d/2`.) The statement for every `d`, including the paper's new case of odd `d`, is
`theorem_6_6` in `TverbergConstraints/Dimensions.lean`. -/
theorem theorem_6_6_of_even {d : ℕ} (hd : Even d) (f : (Fin (d + 2 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (d + 2))) :
    ∃ σ : Fin 2 → Finset (Fin (d + 2 + 1)), #(σ 0) = (d + 1) / 2 + 1 ∧ #(σ 1) = d / 2 + 1 ∧
      Disjoint (σ 0) (σ 1) ∧ ImagesMeet f σ := by
  have h : TopPrescribableAt 2 d (d + 2) (fun _ => d / 2) := fun f hf => theorem_6_1 hd f hf
  obtain ⟨σ, ⟨hcard, hdisj⟩, hm⟩ := h.topPrescribableEqAt (by
    simp only [Fin.sum_univ_two]
    omega) f hf
  obtain ⟨k, rfl⟩ := hd
  have h0 : #(σ 0) = (k + k) / 2 + 1 := hcard 0
  exact ⟨σ, by omega, hcard 1, hdisj 0 1 (by decide), hm⟩

end TverbergConstraints
