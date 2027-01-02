import SphericalRips.RipsCritical

/-!
# The zero slice of the critical configuration is a regular pentagon

For the regular pentagon `u_k = (cos(2πk/5), sin(2πk/5))` on `S¹`, the balanced probability
vectors are exactly
```
  p_k = 1/5 + ⟪z, u_{2k}⟫,     z ∈ Π = {z ∈ ℝ² : ⟪z, u_j⟫ ≥ -1/5 for all j},
```
and `z` is determined by `p` (`balanced_pentagon_iff`, `pentWeights_injective`). The region `Π`
is the intersection of five half-planes whose inner normals are the vertices of a regular
pentagon, all at the same distance `1/5` from the origin: a regular pentagon. Combined with
`balanced_crit_iff`, the zero slice `P(X_*)` of the critical configuration on `S^n` is affinely
isomorphic to this regular pentagon for every `n ≥ 1` (manuscript, Section
`subsec:lifts`: "Its balancing polytope `P_*` is a pentagon"). The five vertices are listed
explicitly in `fiveVertices_crit` (module `RipsFinal`).
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-- `cos(2π/5)`, `sin(2π/5)`, `cos(4π/5)`, `sin(4π/5)`. -/
def c1 : ℝ := cos (2 * π / 5)
def s1 : ℝ := sin (2 * π / 5)
def c2 : ℝ := cos (4 * π / 5)
def s2 : ℝ := sin (4 * π / 5)

theorem c1_eq : c1 = (√5 - 1) / 4 := by
  unfold c1
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  have := sqrt5_sq; nlinarith

theorem c2_eq : c2 = -(1 + √5) / 4 := by
  unfold c2
  rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]; ring

theorem c1_add_c2 : 1 + 2 * c1 + 2 * c2 = 0 := by rw [c1_eq, c2_eq]; ring

theorem c1_mul_c2 : 4 * (c1 * c2) = -1 := by
  rw [c1_eq, c2_eq]; have := sqrt5_sq; nlinarith

theorem polyZ_neg (p : ℕ) (k : ℤ) :
    polyZ p (-k) = !₂[cos (2 * π * k / p), -sin (2 * π * k / p)] := by
  rw [polyZ]; push_cast
  rw [show 2 * π * -(k : ℝ) / p = -(2 * π * k / p) by ring, cos_neg, sin_neg]

theorem polyZ5_0 : polyZ 5 0 = !₂[1, 0] := by simp [polyZ]
theorem polyZ5_1 : polyZ 5 1 = !₂[c1, s1] := by simp [polyZ, c1, s1]
theorem polyZ5_2 : polyZ 5 2 = !₂[c2, s2] := by
  simp only [polyZ, c2, s2]; push_cast; ring_nf
theorem polyZ5_3 : polyZ 5 3 = !₂[c2, -s2] := by
  rw [show (3 : ℤ) = -2 + ((5 : ℕ) : ℤ) * 1 by norm_num, polyZ_add_mul 5 (by norm_num), polyZ_neg]
  simp only [c2, s2]; push_cast; ring_nf
theorem polyZ5_4 : polyZ 5 4 = !₂[c1, -s1] := by
  rw [show (4 : ℤ) = -1 + ((5 : ℕ) : ℤ) * 1 by norm_num, polyZ_add_mul 5 (by norm_num), polyZ_neg]
  simp only [c1, s1]; push_cast; ring_nf
theorem polyZ5_6 : polyZ 5 6 = !₂[c1, s1] := by
  rw [show (6 : ℤ) = 1 + ((5 : ℕ) : ℤ) * 1 by norm_num, polyZ_add_mul 5 (by norm_num), polyZ5_1]
theorem polyZ5_8 : polyZ 5 8 = !₂[c2, -s2] := by
  rw [show (8 : ℤ) = 3 + ((5 : ℕ) : ℤ) * 1 by norm_num, polyZ_add_mul 5 (by norm_num), polyZ5_3]

/-- The cosine values `cos(2πr/5)` for `r = 0, …, 4`. -/
theorem cos_fifth (r : ℤ) (h0 : 0 ≤ r) (h4 : r < 5) :
    cos (2 * π * r / 5) = if r = 0 then 1 else if r = 1 ∨ r = 4 then c1 else c2 := by
  have e : ∀ k : ℤ, cos (2 * π * k / 5) = (polyZ 5 k) 0 := fun k => by simp [polyZ]
  interval_cases r
  · simp
  · rw [e, polyZ5_1]; simp
  · rw [e, polyZ5_2]; simp
  · rw [e, polyZ5_3]; simp
  · rw [e, polyZ5_4]; simp

theorem cos_fifth' (r : ℤ) :
    cos (2 * π * r / 5) =
      if r % 5 = 0 then 1 else if r % 5 = 1 ∨ r % 5 = 4 then c1 else c2 := by
  have hper : cos (2 * π * r / 5) = cos (2 * π * (r % 5 : ℤ) / 5) := by
    have := congrArg (fun v : Eu 2 => v 0) (polyZ_emod 5 (by norm_num) r)
    simpa [polyZ] using this.symm
  rw [hper, cos_fifth _ (Int.emod_nonneg r (by norm_num)) (Int.emod_lt_of_pos r (by norm_num))]

/-- The Dirichlet kernel of order two at the fifth roots of unity. -/
theorem dirichlet5 (m : ℤ) :
    1 + 2 * cos (2 * π * m / 5) + 2 * cos (2 * π * (2 * m) / 5) =
      if m % 5 = 0 then 5 else 0 := by
  rw [show (2 : ℝ) * π * (2 * (m : ℝ)) / 5 = 2 * π * ((2 * m : ℤ) : ℝ) / 5 by
    push_cast; ring, cos_fifth', cos_fifth']
  have hc := c1_add_c2
  have h : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases h with h | h | h | h | h
  · have h2 : 2 * m % 5 = 0 := by omega
    simp [h, h2]; norm_num
  · have h2 : 2 * m % 5 = 2 := by omega
    simp [h, h2]; linarith
  · have h2 : 2 * m % 5 = 4 := by omega
    simp [h, h2]; linarith
  · have h2 : 2 * m % 5 = 1 := by omega
    simp [h, h2]; linarith
  · have h2 : 2 * m % 5 = 3 := by omega
    simp [h, h2]; linarith

/-- The doubled vertices `u_{2k}`. -/
def pentE (k : Fin 5) : Eu 2 := polyZ 5 (2 * (k.val : ℤ))

/-- The pentagon weights `p_k = 1/5 + ⟪z, u_{2k}⟫`. -/
def pentWeights (z : Eu 2) (k : Fin 5) : ℝ := 1 / 5 + ⟪z, pentE k⟫

/-- The regular pentagon `Π = {z : ⟪z, u_j⟫ ≥ -1/5 for all j}`. -/
def PentRegion : Set (Eu 2) := {z | ∀ j : Fin 5, -(1 / 5) ≤ ⟪z, poly 5 j⟫}

theorem pentE_eq_poly (k : Fin 5) :
    pentE k = poly 5 ⟨(2 * k.val) % 5, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [pentE, poly, ← polyZ_emod 5 (by norm_num) (2 * (k.val : ℤ))]
  congr 1

theorem poly_eq_pentE (j : Fin 5) :
    poly 5 j = pentE ⟨(3 * j.val) % 5, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [pentE, poly, ← polyZ_emod 5 (by norm_num) (2 * (((3 * j.val) % 5 : ℕ) : ℤ))]
  congr 1
  have := j.isLt
  push_cast; omega

theorem inner_pentE (j k : Fin 5) :
    ⟪pentE j, pentE k⟫ = cos (2 * π * (2 * ((j.val : ℤ) - k.val) : ℤ) / 5) := by
  rw [pentE, pentE, inner_polyZ]; push_cast; ring_nf

theorem pentE_0 : pentE 0 = !₂[1, 0] := by rw [pentE]; simp [polyZ5_0]
theorem pentE_1 : pentE 1 = !₂[c2, s2] := by
  rw [pentE, show (2 * ((1 : Fin 5).val : ℤ)) = 2 from rfl, polyZ5_2]
theorem pentE_2 : pentE 2 = !₂[c1, -s1] := by
  rw [pentE, show (2 * ((2 : Fin 5).val : ℤ)) = 4 from rfl, polyZ5_4]
theorem pentE_3 : pentE 3 = !₂[c1, s1] := by
  rw [pentE, show (2 * ((3 : Fin 5).val : ℤ)) = 6 from rfl, polyZ5_6]
theorem pentE_4 : pentE 4 = !₂[c2, -s2] := by
  rw [pentE, show (2 * ((4 : Fin 5).val : ℤ)) = 8 from rfl, polyZ5_8]
theorem poly5_0 : poly 5 0 = !₂[1, 0] := by rw [poly]; simp [polyZ5_0]
theorem poly5_1 : poly 5 1 = !₂[c1, s1] := by
  rw [poly, show ((1 : Fin 5).val : ℤ) = 1 from rfl, polyZ5_1]
theorem poly5_2 : poly 5 2 = !₂[c2, s2] := by
  rw [poly, show ((2 : Fin 5).val : ℤ) = 2 from rfl, polyZ5_2]
theorem poly5_3 : poly 5 3 = !₂[c2, -s2] := by
  rw [poly, show ((3 : Fin 5).val : ℤ) = 3 from rfl, polyZ5_3]
theorem poly5_4 : poly 5 4 = !₂[c1, -s1] := by
  rw [poly, show ((4 : Fin 5).val : ℤ) = 4 from rfl, polyZ5_4]

theorem eu2_eq (z : Eu 2) : z = !₂[z 0, z 1] := by
  ext i; fin_cases i <;> rfl

/-- The zero slice of the regular pentagon: `p` is a balanced probability vector iff
`p = pentWeights z` for some `z` in the regular pentagon `Π`. -/
theorem balanced_pentagon_iff (p : Fin 5 → ℝ) :
    Balanced (poly 5) p ↔ ∃ z ∈ PentRegion, p = pentWeights z := by
  constructor
  · rintro ⟨hnn, hs, hz⟩
    set z : Eu 2 := (2 / 5 : ℝ) • ∑ j, p j • pentE j
    have key : ∀ k, ⟪z, pentE k⟫ = p k - 1 / 5 := by
      intro k
      have hD : ∀ j, p j * (1 + 2 * cos (2 * π * ((j.val : ℤ) - k.val : ℤ) / 5)
          + 2 * cos (2 * π * (2 * ((j.val : ℤ) - k.val) : ℤ) / 5)) =
          if j = k then 5 * p k else 0 := by
        intro j
        have := dirichlet5 ((j.val : ℤ) - k.val)
        rw [show (2 * π * ((2 * ((j.val : ℤ) - k.val) : ℤ) : ℝ) / 5) =
          2 * π * (2 * (((j.val : ℤ) - k.val : ℤ) : ℝ)) / 5 by push_cast; ring, this]
        by_cases hjk : j = k
        · subst hjk; simp [mul_comm]
        · have : ¬ ((j.val : ℤ) - k.val) % 5 = 0 := by
            have hj := j.isLt; have hk := k.isLt
            have : j.val ≠ k.val := fun e => hjk (Fin.ext e)
            omega
          simp [this, hjk]
      have hsum : ∑ j, p j * (1 + 2 * cos (2 * π * ((j.val : ℤ) - k.val : ℤ) / 5)
          + 2 * cos (2 * π * (2 * ((j.val : ℤ) - k.val) : ℤ) / 5)) = 5 * p k := by
        rw [sum_congr rfl fun j _ => hD j]; simp
      have hmid : ∑ j, p j * cos (2 * π * ((j.val : ℤ) - k.val : ℤ) / 5) = 0 := by
        have : ⟪∑ j, p j • poly 5 j, poly 5 k⟫ = 0 := by rw [hz, inner_zero_left]
        rw [sum_inner] at this
        rw [← this]
        refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, poly, poly, inner_polyZ]; push_cast; ring_nf
      have hz2 : ⟪z, pentE k⟫ =
          (2 / 5) * ∑ j, p j * cos (2 * π * (2 * ((j.val : ℤ) - k.val) : ℤ) / 5) := by
        simp only [z]
        rw [real_inner_smul_left, sum_inner]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, inner_pentE]
      have expand : ∑ j, p j * (1 + 2 * cos (2 * π * ((j.val : ℤ) - k.val : ℤ) / 5)
          + 2 * cos (2 * π * (2 * ((j.val : ℤ) - k.val) : ℤ) / 5)) =
          ∑ j, p j + 2 * ∑ j, p j * cos (2 * π * ((j.val : ℤ) - k.val : ℤ) / 5)
          + 2 * ∑ j, p j * cos (2 * π * (2 * ((j.val : ℤ) - k.val) : ℤ) / 5) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [expand, hs, hmid] at hsum
      rw [hz2]; linarith
    refine ⟨z, fun j => ?_, funext fun k => ?_⟩
    · rw [poly_eq_pentE, key]; linarith [hnn ⟨(3 * j.val) % 5, Nat.mod_lt _ (by norm_num)⟩]
    · rw [pentWeights, key]; ring
  · rintro ⟨z, hz, rfl⟩
    have hc := c1_add_c2
    have hm := c1_mul_c2
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [pentWeights, pentE_eq_poly]; linarith [hz ⟨(2 * k.val) % 5, Nat.mod_lt _ (by norm_num)⟩]
    · rw [Fin.sum_univ_five]
      simp only [pentWeights, pentE_0, pentE_1, pentE_2, pentE_3, pentE_4]
      rw [eu2_eq z]
      simp only [inner_two]
      linear_combination (z 0) * hc
    · rw [Fin.sum_univ_five]
      simp only [pentWeights, pentE_0, pentE_1, pentE_2, pentE_3, pentE_4, poly5_0, poly5_1,
        poly5_2, poly5_3, poly5_4]
      rw [eu2_eq z]
      simp only [inner_two]
      ext i; fin_cases i
      · simp
        linear_combination (1 / 5) * hc + z 0 * hm
      · simp
        ring

/-- The pentagon weights determine the point of `Π`. -/
theorem pentWeights_injective : Function.Injective pentWeights := by
  intro z z' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  simp only [pentWeights, pentE_0, pentE_1, pentE_3] at h0 h1 h3
  rw [eu2_eq z, eu2_eq z'] at h0 h1 h3 ⊢
  simp only [inner_two] at h0 h1 h3
  have hs1 : 0 < s1 := by
    apply sin_pos_of_pos_of_lt_pi (by positivity); linarith [pi_pos]
  have e0 : z 0 = z' 0 := by linarith
  have e1 : z 1 = z' 1 := by
    have : (z 1 - z' 1) * s1 = 0 := by
      rw [e0] at h3; linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hs1.ne'
  rw [e0, e1]

/-- The zero slice `P(X_*)` of the critical configuration on `S^n` (`n = k + 1`) is affinely
isomorphic to the regular pentagon `Π`: `q` is balanced on `X_*` iff
`q = critWeights k (pentWeights z)` for a (unique) `z ∈ Π`. -/
theorem balanced_crit_pentagon_iff (k : ℕ) (q : Idx k → ℝ) :
    Balanced (crit k) q ↔ ∃ z ∈ PentRegion, q = critWeights k (pentWeights z) := by
  rw [balanced_crit_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (balanced_pentagon_iff p).mp hp
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pentWeights z, (balanced_pentagon_iff _).mpr ⟨z, hz, rfl⟩, rfl⟩

theorem critPentagon_injective (k : ℕ) :
    Function.Injective (fun z => critWeights k (pentWeights z)) :=
  (critWeights_injective k).comp pentWeights_injective

end SphericalRips
