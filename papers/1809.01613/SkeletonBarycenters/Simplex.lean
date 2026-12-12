module

public import SkeletonBarycenters.Defs

@[expose] public section

/-!
# Lemmas 2.4 and 3.2: barycenters in the simplex `Δ^d`

Each proof evaluates a linear functional `y ↦ ∑_{j ∈ S} y j`, which is nonnegative on `Δ^d` and
equal to `1` at the points of `Δ^d` supported in `S`.

* `lemma_2_4`: Lemma 2.4 of arXiv:1809.01613; `lemma_2_4_card`: its counting form for `d ≤ n`,
  at most `n − d` of the points are vertices;
* `le_card_supp_of_barycenter_ctr`: if `n` points of `Δ^d`, `d ≥ nk`, have the barycenter of
  `Δ^d` as their barycenter, then none of them lies in the `(k−1)`-skeleton (the argument of
  Proposition 2.3(a));
* `weight_mul_le_card_supp`: if `∑ wⱼ zⱼ` is the barycenter of `Δ^d` with `wⱼ ≥ 0`, then
  `wᵢ (d + 1) ≤ #(supp zᵢ)` (the argument of Lemma 3.2);
* `lemma_3_2`: Lemma 3.2.
-/

noncomputable section

open Finset TopComb TopComb.Polytope

namespace SkeletonBarycenters

/-- The coordinates of a barycenter. -/
theorem sum_apply_eq_of_barycenter {n m : ℕ} {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hn : n ≠ 0) (h : (n : ℝ)⁻¹ • ∑ i, x i = p) (j : Fin m) : ∑ i, x i j = n * p j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← h]
  simp [Finset.sum_apply, mul_inv_cancel_left₀ hn']

open scoped Classical in
/-- Lemma 2.4 of arXiv:1809.01613, counting form: if `x₁, …, xₙ ∈ Δ^d`, `d ≤ n`, have barycenter
`lemma24Point n d`, then at most `n − d` of them are vertices of `Δ^d`. -/
theorem lemma_2_4_card {n d : ℕ} (hd : d ≤ n) (x : Fin n → Fin (d + 1) → ℝ)
    (hx : ∀ i, x i ∈ Simplex d) (hbar : (n : ℝ)⁻¹ • ∑ i, x i = lemma24Point n d) :
    #{i | ∃ j, x i = Pi.single j 1} ≤ n - d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact (card_le_univ _).trans (by simp)
  have hn : n ≠ 0 := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  by_contra hcon
  push Not at hcon
  set V : Finset (Fin n) := {i | ∃ j, x i = Pi.single j 1} with hV
  have hsum := sum_apply_eq_of_barycenter hn hbar
  by_cases hall : ∀ i ∈ V, x i = Pi.single (Fin.last d) 1
  · -- All these vertices are the last one: the last coordinate is too large.
    have h1 := hsum (Fin.last d)
    have hge : (#V : ℝ) ≤ ∑ i, x i (Fin.last d) := by
      calc (#V : ℝ) = ∑ i ∈ V, x i (Fin.last d) := by
            rw [sum_congr rfl fun i hi => by rw [hall i hi]]
            simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hx i).1 _
    simp only [lemma24Point, ↓reduceIte] at h1
    rw [mul_div_cancel₀ _ hn'.ne'] at h1
    have hV' : ((n - d : ℕ) : ℝ) + 1 ≤ #V := by exact_mod_cast hcon
    rw [Nat.cast_sub hd] at hV'
    linarith
  · -- Some vertex `e_j` with `j ≠ last` occurs: the `j`-th coordinate is too large.
    push Not at hall
    obtain ⟨i, hiV, hne⟩ := hall
    obtain ⟨j, hj⟩ := (mem_filter.1 hiV).2
    have hjl : j ≠ Fin.last d := fun h => hne (h ▸ hj)
    have h1 := hsum j
    simp only [lemma24Point, hjl, ↓reduceIte] at h1
    have hge : (1 : ℝ) ≤ ∑ i, x i j :=
      calc (1 : ℝ) = x i j := by simp [hj]
        _ ≤ _ := single_le_sum (fun i _ => (hx i).1 j) (mem_univ i)
    rw [h1, show (n : ℝ) * ((d - 1 / 2) / (d * n)) = (d - 1 / 2) / d by field_simp,
      le_div_iff₀ hd'] at hge
    linarith

/-- **Lemma 2.4** of arXiv:1809.01613: there are no `x₁, …, xₙ ∈ Δ^d`, `d < n`, such that
`x₁, …, x_{n−d+1}` are vertices and the barycenter is `lemma24Point n d`. -/
theorem lemma_2_4 {n d : ℕ} (hd : d < n) (x : Fin n → Fin (d + 1) → ℝ)
    (hx : ∀ i, x i ∈ Simplex d)
    (hv : ∀ i : Fin n, (i : ℕ) < n - d + 1 → ∃ j, x i = Pi.single j 1) :
    (n : ℝ)⁻¹ • ∑ i, x i ≠ lemma24Point n d := by
  classical
  intro hbar
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · -- `Δ^0` is a point, and `lemma24Point n 0` is not in it.
    have h1 := sum_apply_eq_of_barycenter (by omega) hbar (Fin.last 0)
    have hone : ∀ i, x i (Fin.last 0) = 1 := fun i => by simpa using (hx i).2
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp only [hone, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      lemma24Point, ↓reduceIte, CharP.cast_eq_zero, sub_zero] at h1
    rw [mul_div_cancel₀ _ hn.ne'] at h1
    linarith
  · have hcard := lemma_2_4_card hd.le x hx hbar
    have : n - d + 1 ≤ #{i | ∃ j, x i = Pi.single j 1} := by
      calc n - d + 1 = #{i : Fin n | (i : ℕ) < n - d + 1} := by
            rw [Fin.card_filter_val_lt]
            omega
        _ ≤ _ := card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, hv i (mem_filter.1 hi).2⟩
    omega

/-- The functional `y ↦ ∑_{j ∈ supp zᵢ} y j` at the barycenter of `Δ^d`: if `∑ⱼ wⱼ zⱼ` is the
barycenter of `Δ^d`, with `zⱼ ∈ Δ^d` and `wⱼ ≥ 0`, then `wᵢ (d + 1) ≤ #(supp zᵢ)`. -/
theorem weight_mul_le_card_supp {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → ℝ)
    (z : ι → Fin (d + 1) → ℝ) (hw : ∀ j, 0 ≤ w j) (hz : ∀ j, z j ∈ Simplex d)
    (h : ∑ j, w j • z j = ctr d) (i : ι) : w i * (d + 1) ≤ #(supp (z i)) := by
  set S := supp (z i)
  have hφ : ∀ j, 0 ≤ ∑ l ∈ S, z j l := fun j => sum_nonneg fun l _ => (hz j).1 l
  have hφi : ∑ l ∈ S, z i l = 1 := by
    rw [← (hz i).2]
    exact sum_subset (subset_univ _) fun l _ hl => by simpa [S, supp] using hl
  have h1 : ∑ l ∈ S, ctr d l = ∑ j, w j * ∑ l ∈ S, z j l := by
    rw [← h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_comm
  have h2 : w i ≤ ∑ j, w j * ∑ l ∈ S, z j l := by
    calc w i = w i * ∑ l ∈ S, z i l := by rw [hφi, mul_one]
      _ ≤ _ := single_le_sum (f := fun j => w j * ∑ l ∈ S, z j l)
          (fun j _ => mul_nonneg (hw j) (hφ j)) (mem_univ i)
  rw [← h1] at h2
  simp only [ctr, sum_const, nsmul_eq_mul] at h2
  have hd : (0 : ℝ) < d + 1 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hd] at h2
  exact h2

/-- If `x₁, …, xₙ ∈ Δ^d` with `d ≥ nk` have the barycenter of `Δ^d` as their barycenter, then
each `xᵢ` has at least `k + 1` nonzero coordinates, so it lies in no `(k−1)`-face. This is the
argument of Proposition 2.3(a) of arXiv:1809.01613. -/
theorem le_card_supp_of_barycenter_ctr {n d k : ℕ} (hd : n * k ≤ d)
    (x : Fin n → Fin (d + 1) → ℝ) (hx : ∀ i, x i ∈ Simplex d)
    (hbar : (n : ℝ)⁻¹ • ∑ i, x i = ctr d) (i : Fin n) : k + 1 ≤ #(supp (x i)) := by
  have hn : 0 < n := i.pos
  have h := weight_mul_le_card_supp (fun _ => (n : ℝ)⁻¹) x (fun _ => by positivity) hx
    (by rw [← smul_sum, hbar]) i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inv_mul_eq_div, div_le_iff₀ hn'] at h
  have h' : d + 1 ≤ #(supp (x i)) * n := by exact_mod_cast h
  by_contra hlt
  have : #(supp (x i)) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
  nlinarith

/-- **Lemma 3.2** of arXiv:1809.01613: if `x₁, x₂ ∈ Δ^{nk}`, `x₁` lies in a `k`-face, and
`λ₁ x₁ + λ₂ x₂` is the barycenter of `Δ^{nk}` with `λ₁, λ₂ ≥ 0`, `λ₁ + λ₂ = 1`, then
`λ₁ ≤ (k+1)/(nk+1)`. -/
theorem lemma_3_2 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {x₁ x₂ : Fin (n * k + 1) → ℝ}
    (h₁ : x₁ ∈ skeleton (Simplex (n * k)) k) (h₂ : x₂ ∈ Simplex (n * k)) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (h : w₁ • x₁ + w₂ • x₂ = ctr (n * k)) :
    w₁ ≤ (k + 1 : ℝ) / (n * k + 1) := by
  obtain rfl : w₂ = 1 - w₁ := by linarith
  have hx₁ := skeleton_subset _ _ h₁
  have hb := weight_mul_le_card_supp ![w₁, 1 - w₁] ![x₁, x₂]
    (fun j => by fin_cases j <;> simp <;> linarith)
    (fun j => by fin_cases j <;> simpa) (by simpa [Fin.sum_univ_two] using h) 0
  have hc : ((supp x₁).card : ℝ) ≤ k + 1 := by
    exact_mod_cast (mem_skeleton_simplex_iff hx₁).1 h₁
  simp only [Matrix.cons_val_zero] at hb
  rw [le_div_iff₀ (by positivity)]
  push_cast at hb
  linarith

end SkeletonBarycenters
