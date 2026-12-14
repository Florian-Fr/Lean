module

public import TopComb.Adams.Hopf

@[expose] public section

/-!
# The arithmetic of the dimensions `1, 2, 4, 8`

The complex K-theory of `ℝP^{2k+1}` (Adams, *Vector fields on spheres*; Atiyah, *K-Theory*,
§2.7) shows that an odd family `S^{q-1} → GL_q(ℝ)` with `q = 2k + 2` even forces `2ᵏ ∣ q`, i.e.
`2^{q/2 - 1} ∣ q`; this holds only for `q ∈ {2, 4, 8}`. Together with Hopf's theorem
(`TopComb.Adams.exists_eq_two_pow_of_oddGL`), which leaves only powers of two, this gives
`q ∈ {1, 2, 4, 8}`.

* `TopComb.Adams.two_pow_half_sub_one_dvd_iff`: for even `q > 0`, `2^{q/2 - 1} ∣ q` iff
  `q ∈ {2, 4, 8}`;
* `TopComb.Adams.sub_one_eq_two_mul_add_one`: for even `q > 0`, `q - 1 = 2 (q/2 - 1) + 1`;
* `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_pow_of_dvd`: a power of two `q` with
  `2^{q/2 - 1} ∣ q` when `q` is even lies in `{1, 2, 4, 8}`;
* `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd`: an odd family
  `S^{q-1} → GL_q(ℝ)` with `2^{q/2 - 1} ∣ q` when `q` is even forces `q ∈ {1, 2, 4, 8}`.
-/

namespace TopComb.Adams

theorem four_mul_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : 4 * m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- For even `q > 0`, `2^{q/2 - 1}` divides `q` exactly for `q ∈ {2, 4, 8}`. -/
theorem two_pow_half_sub_one_dvd_iff {q : ℕ} (hq : 0 < q) (he : Even q) :
    2 ^ (q / 2 - 1) ∣ q ↔ q = 2 ∨ q = 4 ∨ q = 8 := by
  obtain ⟨m, rfl⟩ := he
  have hm : (m + m) / 2 - 1 = m - 1 := by omega
  rw [hm]
  constructor
  · intro h
    have hle := Nat.le_of_dvd hq h
    by_contra hne
    have h5 : 5 ≤ m := by
      by_contra h5
      interval_cases m <;> simp_all
    have := four_mul_lt_two_pow h5
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · rintro (h | h | h)
    · obtain rfl : m = 1 := by omega
      norm_num
    · obtain rfl : m = 2 := by omega
      norm_num
    · obtain rfl : m = 4 := by omega
      norm_num

/-- For even `q > 0`, `q - 1 = 2 (q/2 - 1) + 1`. -/
theorem sub_one_eq_two_mul_add_one {q : ℕ} (hq : 0 < q) (he : Even q) :
    q - 1 = 2 * (q / 2 - 1) + 1 := by
  obtain ⟨m, rfl⟩ := he
  omega

/-- A power of two `q` such that `2^{q/2 - 1} ∣ q` whenever `q` is even lies in `{1, 2, 4, 8}`. -/
theorem eq_one_or_two_or_four_or_eight_of_pow_of_dvd {q : ℕ} (hq : 0 < q)
    (ht : ∃ t, q = 2 ^ t) (hdvd : Even q → 2 ^ (q / 2 - 1) ∣ q) :
    q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 := by
  obtain ⟨t, rfl⟩ := ht
  rcases t with _ | t
  · exact Or.inl rfl
  · have he : Even (2 ^ (t + 1)) := (Nat.even_pow' t.succ_ne_zero).2 even_two
    exact Or.inr ((two_pow_half_sub_one_dvd_iff hq he).1 (hdvd he))

/-- An odd continuous family `S^{q-1} → GL_q(ℝ)` such that `2^{q/2 - 1} ∣ q` whenever `q` is even
forces `q ∈ {1, 2, 4, 8}` (with Hopf's theorem for the odd `q`). -/
theorem eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd {q : ℕ} (hq : 0 < q)
    (M : OddGL ℝ (q - 1) q) (hdvd : Even q → 2 ^ (q / 2 - 1) ∣ q) :
    q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 :=
  eq_one_or_two_or_four_or_eight_of_pow_of_dvd hq (exists_eq_two_pow_of_oddGL hq M) hdvd

end TopComb.Adams
