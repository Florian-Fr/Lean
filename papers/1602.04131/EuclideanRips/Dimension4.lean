module

public import EuclideanRips.Local
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Proposition 4.1 fails in dimension four

Remark 4.4 of arXiv:1602.04131. Let `ξ = exp(iπ/3)`, `1/2 < c` and `ε > 0` with
`c² + ε² < 1/3` (the paper takes `c` slightly less than `1/√3` and `ε` small). The six points
`v₀ = (c, 0)`, `v₂ = (cξ², 0)`, `v₄ = (cξ⁴, 0)`, `v₁ = (cξ, εξ)`, `v₃ = (cξ³, εξ³)`,
`v₅ = (cξ⁵, εξ⁵)` of `ℂ²` (`remarkPt c ε k`) have `|vᵢ vᵢ₊₃| > 1`, all other distances are less
than `1` (`remark_4_4_dist`), and `R(X_{v₀})` is the `4`-cycle on `v₁, v₂, v₄, v₅`
(`remark_4_4_link`). The intersection `S(X^{v₀}) ∩ S(X − v₀)` is the union of `S(X_{v₀})`, which
is path-connected, and the point `0 ∉ S(X_{v₀})`, which lies in
`conv {v₀, v₂, v₄} ∩ conv {v₁, v₃, v₅}` (`remark_4_4_inter`). So the inclusion
`S(X_{v₀}) ↪ S(X^{v₀}) ∩ S(X − v₀)` is not surjective on path components (`remark_4_4`), and
Proposition 4.1 fails in the `4`-dimensional real inner product space `ℂ²`
(`remark_4_4_exists`).

The proof: the affine dependences of `v₀, …, v₅` are the multiples of `(−1, 1, −1, 1, −1, 1)`
(`eq_mul_sgn_of_sum_smul_eq_zero`). Two convex combinations of the same point, one supported on a
face of `R(X^{v₀})` and one on a face of `R(X − v₀)`, therefore differ by such a multiple; a
nonzero multiple forces the faces `{v₀, v₂, v₄}` and `{v₁, v₃, v₅}` and the point `0`.
-/

@[expose] public section

noncomputable section

open Set Complex

namespace EuclideanRips

/-- The space `ℂ²` of Remark 4.4. -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- `ξ = exp(iπ/3)`. -/
def remarkXi : ℂ := Complex.exp (Real.pi / 3 * Complex.I)

/-- The points `v₀, …, v₅` of Remark 4.4: `vₖ = (cξᵏ, 0)` for even `k` and `(cξᵏ, εξᵏ)` for odd
`k`. -/
def remarkPt (c ε : ℝ) (k : Fin 6) : C2 :=
  !₂[c * remarkXi ^ (k : ℕ), if (k : ℕ) % 2 = 0 then 0 else ε * remarkXi ^ (k : ℕ)]

/-- The set `X = {v₀, …, v₅}` of Remark 4.4. -/
def remarkSet (c ε : ℝ) : Finset C2 :=
  Finset.univ.image (remarkPt c ε)

/-- Opposite indices `k` and `k + 3`. -/
def IsOpp (i j : Fin 6) : Prop :=
  (i : ℕ) + 3 = j ∨ (j : ℕ) + 3 = i

instance : DecidableRel IsOpp := fun _ _ => by unfold IsOpp; infer_instance

/-! ### The powers of `ξ` -/

/-- The powers `ξᵏ`, `k < 6`, in coordinates. -/
def xiPow : Fin 6 → ℂ :=
  ![1, ⟨1 / 2, √3 / 2⟩, ⟨-1 / 2, √3 / 2⟩, -1, ⟨-1 / 2, -(√3 / 2)⟩, ⟨1 / 2, -(√3 / 2)⟩]

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem remarkXi_eq : remarkXi = ⟨1 / 2, √3 / 2⟩ := by
  have h : (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [remarkXi, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp

theorem remarkXi_pow (k : Fin 6) : remarkXi ^ (k : ℕ) = xiPow k := by
  have h3 := sqrt3_sq
  have h33 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
  have h34 : √3 ^ 4 = 9 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h3]; norm_num
  have h35 : √3 ^ 5 = 9 * √3 := by rw [pow_succ, h34]
  rw [remarkXi_eq]
  fin_cases k <;> apply Complex.ext <;>
    simp [xiPow, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring_nf <;>
    linarith

/-! ### Distances -/

section Points

variable {c ε : ℝ}

/-- The squared distance of two points of `ℂ²`. -/
theorem dist_sq_C2 (x y : C2) :
    dist x y ^ 2 = Complex.normSq (x 0 - y 0) + Complex.normSq (x 1 - y 1) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Complex.dist_eq, Complex.dist_eq, Complex.sq_norm, Complex.sq_norm]

/-- The first coordinate of `vₖ`. -/
theorem remarkPt_zero (k : Fin 6) : remarkPt c ε k 0 = c * xiPow k := by
  simp [remarkPt, remarkXi_pow]

/-- The second coordinate of `vₖ`. -/
theorem remarkPt_one (k : Fin 6) :
    remarkPt c ε k 1 = if (k : ℕ) % 2 = 0 then 0 else ε * xiPow k := by
  simp [remarkPt, remarkXi_pow]

/-- The squared distance of `vᵢ` and `vⱼ`: `c² + ε²` for neighbours, `3c²` and `3(c² + ε²)` at
distance two, `4c² + ε²` for opposite points. -/
def sqDist (c ε : ℝ) (i j : Fin 6) : ℝ :=
  if i = j then 0 else if IsOpp i j then 4 * c ^ 2 + ε ^ 2
  else if (i : ℕ) % 2 = (j : ℕ) % 2 then
    (if (i : ℕ) % 2 = 0 then 3 * c ^ 2 else 3 * c ^ 2 + 3 * ε ^ 2)
  else c ^ 2 + ε ^ 2

theorem dist_sq_remarkPt_eq (i j : Fin 6) :
    dist (remarkPt c ε i) (remarkPt c ε j) ^ 2 = sqDist c ε i j := by
  have h3 := sqrt3_sq
  rw [dist_sq_C2, remarkPt_zero, remarkPt_zero, remarkPt_one, remarkPt_one]
  fin_cases i <;> fin_cases j <;>
    simp [sqDist, IsOpp, xiPow, Complex.normSq_apply] <;> ring_nf <;> simp only [h3] <;> ring

/-- The squared distances of the six points. -/
theorem dist_sq_remarkPt (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    (i j : Fin 6) :
    (i ≠ j → ¬ IsOpp i j → 0 < dist (remarkPt c ε i) (remarkPt c ε j) ^ 2 ∧
      dist (remarkPt c ε i) (remarkPt c ε j) ^ 2 < 1) ∧
    (IsOpp i j → 1 < dist (remarkPt c ε i) (remarkPt c ε j) ^ 2) := by
  have hc0 : 0 < c := by linarith
  rw [dist_sq_remarkPt_eq]
  refine ⟨fun hij ho => ?_, fun ho => ?_⟩
  · simp only [sqDist, hij, ho, ↓reduceIte]
    split_ifs <;> constructor <;> nlinarith
  · have hij : i ≠ j := by
      rintro rfl
      rcases ho with h | h <;> omega
    simp only [sqDist, hij, ho, ↓reduceIte]
    nlinarith

theorem dist_remarkPt_lt_one (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    {i j : Fin 6} (h : ¬ IsOpp i j) : dist (remarkPt c ε i) (remarkPt c ε j) < 1 := by
  by_cases hij : i = j
  · subst hij
    simp
  have := ((dist_sq_remarkPt hc hcε i j).1 hij h).2
  nlinarith [dist_nonneg (x := remarkPt c ε i) (y := remarkPt c ε j)]

theorem one_lt_dist_remarkPt (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    {i j : Fin 6} (h : IsOpp i j) : 1 < dist (remarkPt c ε i) (remarkPt c ε j) := by
  have := (dist_sq_remarkPt hc hcε i j).2 h
  nlinarith [dist_nonneg (x := remarkPt c ε i) (y := remarkPt c ε j)]

theorem dist_remarkPt_lt_one_iff (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    (i j : Fin 6) : dist (remarkPt c ε i) (remarkPt c ε j) < 1 ↔ ¬ IsOpp i j :=
  ⟨fun h hij => (one_lt_dist_remarkPt hc hcε hij).not_gt h,
    dist_remarkPt_lt_one hc hcε⟩

theorem remarkPt_injective (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    Function.Injective (remarkPt c ε) := by
  intro i j h
  by_contra hij
  by_cases ho : IsOpp i j
  · have := one_lt_dist_remarkPt hc hcε ho
    rw [h, dist_self] at this
    linarith
  · have := ((dist_sq_remarkPt hc hcε i j).1 hij ho).1
    rw [h, dist_self] at this
    simp at this

/-! ### Faces in terms of indices -/

/-- A finite set of indices is *Rips* if it is nonempty and contains no opposite pair. -/
def IsRipsIdx (S : Finset (Fin 6)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, ¬ IsOpp i j

instance (S : Finset (Fin 6)) : Decidable (IsRipsIdx S) := by
  unfold IsRipsIdx; infer_instance

theorem mem_Rips_image_iff (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    (T : Finset (Fin 6)) (s : Finset C2) :
    s ∈ Rips (T.image (remarkPt c ε)) 1 ↔
      ∃ S ⊆ T, IsRipsIdx S ∧ s = S.image (remarkPt c ε) := by
  classical
  have hinj := remarkPt_injective hc hcε
  rw [mem_Rips_iff one_pos]
  constructor
  · rintro ⟨hne, hsub, hd⟩
    refine ⟨T.filter fun k => remarkPt c ε k ∈ s, Finset.filter_subset _ _, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact ⟨k, Finset.mem_filter.2 ⟨hk, hx⟩⟩
    · intro i hi j hj
      exact (dist_remarkPt_lt_one_iff hc hcε i j).1
        (hd _ (Finset.mem_filter.1 hi).2 _ (Finset.mem_filter.1 hj).2)
    · ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hsub hx)
        exact ⟨k, ⟨hk, hx⟩, rfl⟩
      · rintro ⟨k, ⟨-, hk⟩, rfl⟩
        exact hk
  · rintro ⟨S, hST, ⟨hne, hS⟩, rfl⟩
    refine ⟨hne.image _, Finset.image_subset_image hST, ?_⟩
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact dist_remarkPt_lt_one hc hcε (hS i hi j hj)

/-- The index set of `X^{v₀}`. -/
def starIdx : Finset (Fin 6) := {0, 1, 2, 4, 5}

/-- The index set of `X_{v₀}`. -/
def linkIdx : Finset (Fin 6) := {1, 2, 4, 5}

/-- The index set of `X − v₀`. -/
def eraseIdx : Finset (Fin 6) := {1, 2, 3, 4, 5}

theorem starPts_remarkSet (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    starPts (remarkSet c ε) (remarkPt c ε 0) = starIdx.image (remarkPt c ε) := by
  ext x
  simp only [mem_starPts, remarkSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    refine ⟨k, ?_, rfl⟩
    have := (dist_remarkPt_lt_one_iff hc hcε k 0).1 hk
    fin_cases k <;> simp_all [starIdx, IsOpp]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, dist_remarkPt_lt_one hc hcε ?_⟩
    fin_cases k <;> simp_all [starIdx, IsOpp]

theorem linkPts_remarkSet (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    linkPts (remarkSet c ε) (remarkPt c ε 0) = linkIdx.image (remarkPt c ε) := by
  have hinj := remarkPt_injective hc hcε
  ext x
  simp only [mem_linkPts, remarkSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx0, ⟨k, rfl⟩, hk⟩
    refine ⟨k, ?_, rfl⟩
    have h1 := (dist_remarkPt_lt_one_iff hc hcε k 0).1 hk
    have h2 : k ≠ 0 := fun h => hx0 (by rw [h])
    fin_cases k <;> simp_all [linkIdx, IsOpp]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun h => ?_, ⟨k, rfl⟩, dist_remarkPt_lt_one hc hcε ?_⟩
    · have := hinj h
      subst this
      simp [linkIdx] at hk
    · fin_cases k <;> simp_all [linkIdx, IsOpp]

theorem erase_remarkSet (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    (remarkSet c ε).erase (remarkPt c ε 0) = eraseIdx.image (remarkPt c ε) := by
  rw [remarkSet, ← Finset.image_erase (remarkPt_injective hc hcε)]
  rfl

/-! ### Affine dependences -/

/-- The sign pattern `(−1, 1, −1, 1, −1, 1)`. -/
def sgn6 (k : Fin 6) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

/-- The affine dependences of `v₀, …, v₅` are the multiples of `(−1, 1, −1, 1, −1, 1)`. -/
theorem eq_mul_sgn_of_sum_smul_eq_zero (hc : 1 / 2 < c) (hε : 0 < ε) (γ : Fin 6 → ℝ)
    (hsum : ∑ k, γ k = 0) (hv : ∑ k, γ k • remarkPt c ε k = 0) (k : Fin 6) :
    γ k = γ 1 * sgn6 k := by
  have h3 := sqrt3_sq
  have hs : 0 < √3 := by positivity
  have h0 := congrArg (fun x : C2 => x 0) hv
  have h1 := congrArg (fun x : C2 => x 1) hv
  simp only [Fin.sum_univ_six] at hsum h0 h1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, remarkPt_zero, remarkPt_one,
    Complex.real_smul] at h0 h1
  have h0r := congrArg Complex.re h0
  have h0i := congrArg Complex.im h0
  have h1r := congrArg Complex.re h1
  have h1i := congrArg Complex.im h1
  simp [xiPow, Complex.mul_re, Complex.mul_im] at h0r h0i h1r h1i
  have hc0 : c ≠ 0 := by positivity
  have hε0 : ε ≠ 0 := hε.ne'
  have e1 : γ 1 = γ 5 := by
    have : ε * (√3 / 2) * (γ 1 - γ 5) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have e3 : γ 3 = γ 1 := by
    have : ε * (γ 1 / 2 - γ 3 + γ 5 / 2) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hε0
    linarith
  have e2 : γ 2 = γ 4 := by
    have : c * (√3 / 2) * (γ 1 + γ 2 - γ 4 - γ 5) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have e0 : γ 0 = γ 2 := by
    have : c * (γ 0 + γ 1 / 2 - γ 2 / 2 - γ 3 - γ 4 / 2 + γ 5 / 2) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hc0
    linarith
  fin_cases k <;> simp [sgn6] <;> linarith

/-- Membership in the convex hull of `{vₖ | k ∈ S}` through weights on the indices. -/
theorem mem_convexHull_image_iff (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    (S : Finset (Fin 6)) (x : C2) :
    x ∈ convexHull ℝ (↑(S.image (remarkPt c ε)) : Set C2) ↔
      ∃ α : Fin 6 → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k ∉ S, α k = 0) ∧ ∑ k, α k = 1 ∧
        ∑ k, α k • remarkPt c ε k = x := by
  classical
  have hinj := remarkPt_injective hc hcε
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, hw1, hwx⟩
    refine ⟨fun k => if k ∈ S then w (remarkPt c ε k) else 0, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · exact hw0 _ (Finset.mem_image_of_mem _ hk)
      · exact le_rfl
    · simp [hk]
    · rw [← hw1, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_ite_mem,
        Finset.univ_inter]
    · rw [← hwx, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨α, hα0, hαS, hα1, hαx⟩
    let w : C2 → ℝ := fun y => ∑ k ∈ S, if remarkPt c ε k = y then α k else 0
    have hw : ∀ k ∈ S, w (remarkPt c ε k) = α k := by
      intro k hk
      simp only [w]
      rw [Finset.sum_eq_single k (fun j _ hj => by
        simp only [show remarkPt c ε j ≠ remarkPt c ε k from fun h => hj (hinj h), ↓reduceIte])
        (fun h => absurd hk h)]
      simp
    have hsplit : ∀ f : Fin 6 → C2, ∑ k, α k • f k = ∑ k ∈ S, α k • f k := fun f =>
      (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by rw [hαS k hk, zero_smul]).symm
    refine ⟨w, fun y hy => ?_, ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      rw [hw k hk]
      exact hα0 k
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_congr rfl hw, ← hα1]
      exact (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => hαS k hk)
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h),
        Finset.sum_congr rfl (fun k hk => by rw [hw k hk]), ← hαx, hsplit]

theorem sum_even_remarkPt :
    ∑ k : Fin 6, (if (k : ℕ) % 2 = 0 then (1 / 3 : ℝ) else 0) • remarkPt c ε k = 0 := by
  ext i
  fin_cases i
  · simp [Fin.sum_univ_six, remarkPt_zero, xiPow, Complex.ext_iff]
    ring
  · simp [Fin.sum_univ_six, remarkPt_one]

theorem sum_odd_remarkPt :
    ∑ k : Fin 6, (if (k : ℕ) % 2 = 0 then (0 : ℝ) else 1 / 3) • remarkPt c ε k = 0 := by
  ext i
  fin_cases i
  · simp [Fin.sum_univ_six, remarkPt_zero, xiPow, Complex.ext_iff]
    ring
  · simp [Fin.sum_univ_six, remarkPt_one, xiPow, Complex.ext_iff]
    ring

/-! ### The intersection -/

/-- Two convex combinations of the same point, supported on a face of `R(X^{v₀})` and a face of
`R(X − v₀)`, either agree, or they are the barycenters of `{v₀, v₂, v₄}` and `{v₁, v₃, v₅}`. -/
theorem weights_cases (hc : 1 / 2 < c) (hε : 0 < ε) {SA SB : Finset (Fin 6)}
    (hSA : SA ⊆ starIdx) (hSB : SB ⊆ eraseIdx) (hA : IsRipsIdx SA) (hB : IsRipsIdx SB)
    {α β : Fin 6 → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hαS : ∀ k ∉ SA, α k = 0) (hα1 : ∑ k, α k = 1)
    (hβ0 : ∀ k, 0 ≤ β k) (hβS : ∀ k ∉ SB, β k = 0) (hβ1 : ∑ k, β k = 1)
    (hx : ∑ k, α k • remarkPt c ε k = ∑ k, β k • remarkPt c ε k) :
    α = β ∨ ∀ k, α k = (if (k : ℕ) % 2 = 0 then 1 / 3 else 0) := by
  set t := α 1 - β 1
  have hdep := eq_mul_sgn_of_sum_smul_eq_zero hc hε (fun k => α k - β k)
    (by rw [Finset.sum_sub_distrib, hα1, hβ1, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, hx, sub_self])
  by_cases ht : t = 0
  · left
    funext k
    have := hdep k
    rw [show α 1 - β 1 = t from rfl, ht, zero_mul] at this
    linarith
  right
  have h0 : β 0 = 0 := hβS 0 (by simp [eraseIdx] at hSB ⊢; exact fun h => by simpa using hSB h)
  have h3 : α 3 = 0 := hαS 3 (fun h => by simpa [starIdx] using hSA h)
  have d0 := hdep 0
  have d1 := hdep 1
  have d2 := hdep 2
  have d3 := hdep 3
  have d4 := hdep 4
  have d5 := hdep 5
  simp only [sgn6] at d0 d1 d2 d3 d4 d5
  norm_num at d0 d1 d2 d3 d4 d5
  have htneg : t < 0 := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact h
    · have := hα0 0
      have := hβ0 3
      simp only [t] at *
      linarith
  -- the indices `0, 2, 4` lie in `SA`, the indices `1, 3, 5` in `SB`
  have mA : ∀ k, α k ≠ 0 → k ∈ SA := fun k hk => by_contra fun h => hk (hαS k h)
  have mB : ∀ k, β k ≠ 0 → k ∈ SB := fun k hk => by_contra fun h => hk (hβS k h)
  have a0 : (0 : Fin 6) ∈ SA := mA 0 (by simp only [t] at *; linarith)
  have a2 : (2 : Fin 6) ∈ SA := mA 2 (by have := hβ0 2; simp only [t] at *; linarith)
  have a4 : (4 : Fin 6) ∈ SA := mA 4 (by have := hβ0 4; simp only [t] at *; linarith)
  have b1 : (1 : Fin 6) ∈ SB := mB 1 (by have := hα0 1; simp only [t] at *; linarith)
  have b3 : (3 : Fin 6) ∈ SB := mB 3 (by simp only [t] at *; linarith)
  have b5 : (5 : Fin 6) ∈ SB := mB 5 (by have := hα0 5; simp only [t] at *; linarith)
  have n1 : α 1 = 0 := hαS 1 fun h => hA.2 1 h 4 a4 (by decide)
  have n5 : α 5 = 0 := hαS 5 fun h => hA.2 5 h 2 a2 (by decide)
  have m2 : β 2 = 0 := hβS 2 fun h => hB.2 2 h 5 b5 (by decide)
  have m4 : β 4 = 0 := hβS 4 fun h => hB.2 4 h 1 b1 (by decide)
  rw [Fin.sum_univ_six] at hα1
  intro k
  fin_cases k <;> simp only [t] at * <;> norm_num <;> linarith

/-! ### Shadows in terms of indices -/

theorem mem_shadow_image_iff (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3)
    (T : Finset (Fin 6)) (x : C2) :
    x ∈ shadow (T.image (remarkPt c ε)) 1 ↔
      ∃ S ⊆ T, IsRipsIdx S ∧ x ∈ convexHull ℝ (↑(S.image (remarkPt c ε)) : Set C2) := by
  rw [mem_shadow]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨S, hST, hS, rfl⟩ := (mem_Rips_image_iff hc hcε T s).1 hs
    exact ⟨S, hST, hS, hx⟩
  · rintro ⟨S, hST, hS, hx⟩
    exact ⟨_, (mem_Rips_image_iff hc hcε T _).2 ⟨S, hST, hS, rfl⟩, hx⟩

/-- The weights `1/3` on the even indices. -/
theorem zero_mem_convexHull_even (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    (0 : C2) ∈ convexHull ℝ (↑((({0, 2, 4} : Finset (Fin 6))).image (remarkPt c ε)) : Set C2) := by
  refine (mem_convexHull_image_iff hc hcε _ _).2
    ⟨fun k => if (k : ℕ) % 2 = 0 then 1 / 3 else 0, fun k => ?_, fun k hk => ?_, ?_,
      sum_even_remarkPt⟩
  · dsimp only
    split_ifs <;> norm_num
  · fin_cases k <;> simp_all
  · simp [Fin.sum_univ_six]
    norm_num

/-- The weights `1/3` on the odd indices. -/
theorem zero_mem_convexHull_odd (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    (0 : C2) ∈ convexHull ℝ (↑((({1, 3, 5} : Finset (Fin 6))).image (remarkPt c ε)) : Set C2) := by
  refine (mem_convexHull_image_iff hc hcε _ _).2
    ⟨fun k => if (k : ℕ) % 2 = 0 then 0 else 1 / 3, fun k => ?_, fun k hk => ?_, ?_,
      sum_odd_remarkPt⟩
  · dsimp only
    split_ifs <;> norm_num
  · fin_cases k <;> simp_all
  · simp [Fin.sum_univ_six]
    norm_num

theorem zero_not_mem_shadow_link (hc : 1 / 2 < c) (hε : 0 < ε) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    (0 : C2) ∉ shadow (linkIdx.image (remarkPt c ε)) 1 := by
  intro h0
  obtain ⟨S, hS, -, hx⟩ := (mem_shadow_image_iff hc hcε _ _).1 h0
  obtain ⟨α, hα0, hαS, hα1, hαx⟩ := (mem_convexHull_image_iff hc hcε _ _).1 hx
  let β : Fin 6 → ℝ := fun k => if (k : ℕ) % 2 = 0 then 1 / 3 else 0
  have hdep := eq_mul_sgn_of_sum_smul_eq_zero hc hε (fun k => α k - β k)
    (by
      rw [Finset.sum_sub_distrib, hα1]
      simp [β, Fin.sum_univ_six]
      norm_num)
    (by
      simp only [sub_smul, Finset.sum_sub_distrib, hαx]
      rw [show ∑ k, β k • remarkPt c ε k = 0 from sum_even_remarkPt, sub_zero])
  have h3 : α 3 = 0 := hαS 3 fun h => by simpa [linkIdx] using hS h
  have h0' : α 0 = 0 := hαS 0 fun h => by simpa [linkIdx] using hS h
  have d3 := hdep 3
  have d0 := hdep 0
  simp [β, sgn6, h3, h0'] at d3 d0
  linarith

/-- The intersection `S(X^{v₀}) ∩ S(X − v₀)` in terms of indices. -/
theorem inter_eq (hc : 1 / 2 < c) (hε : 0 < ε) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    shadow (starIdx.image (remarkPt c ε)) 1 ∩ shadow (eraseIdx.image (remarkPt c ε)) 1 =
      shadow (linkIdx.image (remarkPt c ε)) 1 ∪ {0} := by
  ext x
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨SA, hSA, hRA, hxA⟩ := (mem_shadow_image_iff hc hcε _ _).1 hA
    obtain ⟨SB, hSB, hRB, hxB⟩ := (mem_shadow_image_iff hc hcε _ _).1 hB
    obtain ⟨α, hα0, hαS, hα1, hαx⟩ := (mem_convexHull_image_iff hc hcε _ _).1 hxA
    obtain ⟨β, hβ0, hβS, hβ1, hβx⟩ := (mem_convexHull_image_iff hc hcε _ _).1 hxB
    rcases weights_cases hc hε hSA hSB hRA hRB hα0 hαS hα1 hβ0 hβS hβ1 (hαx.trans hβx.symm) with
      h | h
    · left
      subst h
      refine (mem_shadow_image_iff hc hcε _ _).2 ⟨SA ∩ SB, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro k hk
        have hkA := hSA (Finset.mem_inter.1 hk).1
        have hkB := hSB (Finset.mem_inter.1 hk).2
        fin_cases k <;> simp_all [starIdx, eraseIdx, linkIdx]
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have : ∀ k, α k = 0 := fun k => by
          by_cases hk : k ∈ SA
          · exact hβS k fun hkB => by
              have : k ∈ SA ∩ SB := Finset.mem_inter.2 ⟨hk, hkB⟩
              simp [hne] at this
          · exact hαS k hk
        simp [this] at hα1
      · intro i hi j hj
        exact hRA.2 i (Finset.mem_inter.1 hi).1 j (Finset.mem_inter.1 hj).1
      · refine (mem_convexHull_image_iff hc hcε _ _).2 ⟨α, hα0, fun k hk => ?_, hα1, hαx⟩
        rcases Finset.mem_inter.not.1 hk |> not_and_or.1 with h | h
        · exact hαS k h
        · exact hβS k h
    · right
      rw [mem_singleton_iff, ← hαx, ← sum_even_remarkPt (c := c) (ε := ε)]
      exact Finset.sum_congr rfl fun k _ => by rw [h k]
  · rintro (hx | hx)
    · obtain ⟨S, hS, hR, hxS⟩ := (mem_shadow_image_iff hc hcε _ _).1 hx
      exact ⟨(mem_shadow_image_iff hc hcε _ _).2 ⟨S, hS.trans (by decide), hR, hxS⟩,
        (mem_shadow_image_iff hc hcε _ _).2 ⟨S, hS.trans (by decide), hR, hxS⟩⟩
    · rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨(mem_shadow_image_iff hc hcε _ _).2 ⟨{0, 2, 4}, by decide, by decide,
          zero_mem_convexHull_even hc hcε⟩,
        (mem_shadow_image_iff hc hcε _ _).2 ⟨{1, 3, 5}, by decide, by decide,
          zero_mem_convexHull_odd hc hcε⟩⟩

/-- Two vertices of the `4`-cycle joined by an edge. -/
theorem joinedIn_edge (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) {i j : Fin 6}
    (hi : i ∈ linkIdx) (hj : j ∈ linkIdx) (hij : ¬ IsOpp i j) :
    JoinedIn (shadow (linkIdx.image (remarkPt c ε)) 1) (remarkPt c ε i) (remarkPt c ε j) := by
  have hR : IsRipsIdx {i, j} := ⟨by simp, by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [IsOpp]
    · exact hij
    · exact fun h => hij (h.symm)
    · simp [IsOpp]⟩
  have hsub : convexHull ℝ (↑(({i, j} : Finset (Fin 6)).image (remarkPt c ε)) : Set C2) ⊆
      shadow (linkIdx.image (remarkPt c ε)) 1 := fun x hx =>
    (mem_shadow_image_iff hc hcε _ _).2
      ⟨{i, j}, by simp [Finset.insert_subset_iff, hi, hj], hR, hx⟩
  have hseg : segment ℝ (remarkPt c ε i) (remarkPt c ε j) ⊆
      shadow (linkIdx.image (remarkPt c ε)) 1 := by
    refine (segment_subset_convexHull ?_ ?_).trans hsub <;> simp
  exact (JoinedIn.of_segment_subset hseg)

/-- `S(X_{v₀})`, the `4`-cycle, is path-connected. -/
theorem isPathConnected_shadow_link (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    IsPathConnected (shadow (linkIdx.image (remarkPt c ε)) 1) := by
  set F := shadow (linkIdx.image (remarkPt c ε)) 1
  have hv : ∀ k ∈ linkIdx, JoinedIn F (remarkPt c ε k) (remarkPt c ε 1) := by
    intro k hk
    fin_cases k <;> simp [linkIdx] at hk
    · exact JoinedIn.refl (mem_shadow_of_mem (Finset.mem_image_of_mem _ (by decide)))
    · exact joinedIn_edge hc hcε (by decide) (by decide) (by decide)
    · exact (joinedIn_edge hc hcε (i := 4) (j := 5) (by decide) (by decide) (by decide)).trans
        (joinedIn_edge hc hcε (by decide) (by decide) (by decide))
    · exact joinedIn_edge hc hcε (by decide) (by decide) (by decide)
  refine ⟨remarkPt c ε 1, mem_shadow_of_mem (Finset.mem_image_of_mem _ (by decide)),
    fun x hx => ?_⟩
  obtain ⟨S, hS, hR, hxS⟩ := (mem_shadow_image_iff hc hcε _ _).1 hx
  obtain ⟨k, hk⟩ := hR.1
  have hsub : convexHull ℝ (↑(S.image (remarkPt c ε)) : Set C2) ⊆ F := fun y hy =>
    (mem_shadow_image_iff hc hcε _ _).2 ⟨S, hS, hR, hy⟩
  have hseg : segment ℝ (remarkPt c ε k) x ⊆ F :=
    ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))) hxS).trans hsub
  exact (hv k (hS hk)).symm.trans (JoinedIn.of_segment_subset hseg)

theorem isClosed_shadow (X : Finset C2) (r : ℝ) : IsClosed (shadow X r) :=
  (finite_faces_Rips X r).isClosed_biUnion fun s _ =>
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

/-- A point outside a closed set `A` is not joined to `A` inside a set `I ⊆ A ∪ {z}`. -/
theorem not_joinedIn_of_isolated {I A : Set C2} (hA : IsClosed A) {z y : C2} (hz : z ∉ A)
    (hI : I ⊆ A ∪ {z}) (hy : y ∈ A) : ¬ JoinedIn I z y := by
  rintro ⟨γ, hγ⟩
  have hT : IsClopen {t | γ t ∈ A} := by
    refine ⟨hA.preimage γ.continuous, ?_⟩
    have : {t | γ t ∈ A} = (γ ⁻¹' {z})ᶜ := by
      ext t
      simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_singleton_iff]
      constructor
      · intro ht h
        rw [h] at ht
        exact hz ht
      · intro ht
        rcases hI (hγ t) with h | h
        · exact h
        · exact absurd h ht
    rw [this]
    exact (isClosed_singleton.preimage γ.continuous).isOpen_compl
  rcases isClopen_iff.1 hT with h | h
  · have : (1 : unitInterval) ∈ {t | γ t ∈ A} := by simpa using hy
    rw [h] at this
    exact this
  · have : (0 : unitInterval) ∈ {t | γ t ∈ A} := by rw [h]; trivial
    simp at this
    exact hz this

end Points

/-! ### Remark 4.4 -/

section Remark

variable {c ε : ℝ}

/-- Remark 4.4 of arXiv:1602.04131, the distances: `|vᵢ vⱼ| > 1` for opposite points
`vᵢ, vᵢ₊₃`, and `|vᵢ vⱼ| < 1` for all other pairs. -/
theorem remark_4_4_dist (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) (i j : Fin 6) :
    (IsOpp i j → 1 < dist (remarkPt c ε i) (remarkPt c ε j)) ∧
      (¬ IsOpp i j → dist (remarkPt c ε i) (remarkPt c ε j) < 1) :=
  ⟨one_lt_dist_remarkPt hc hcε, dist_remarkPt_lt_one hc hcε⟩

/-- The faces of the `4`-cycle on `v₁, v₂, v₄, v₅`, as index sets. -/
def cycleFaces : Finset (Finset (Fin 6)) :=
  {{1}, {2}, {4}, {5}, {1, 2}, {2, 4}, {4, 5}, {1, 5}}

/-- Remark 4.4 of arXiv:1602.04131: `R(X_{v₀})` is the `4`-cycle on `v₁, v₂, v₄, v₅`. -/
theorem remark_4_4_link (hc : 1 / 2 < c) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) (s : Finset C2) :
    s ∈ Rips (linkPts (remarkSet c ε) (remarkPt c ε 0)) 1 ↔
      ∃ S ∈ cycleFaces, s = S.image (remarkPt c ε) := by
  have key : ∀ S : Finset (Fin 6), (S ⊆ linkIdx ∧ IsRipsIdx S) ↔ S ∈ cycleFaces := by decide
  rw [linkPts_remarkSet hc hcε, mem_Rips_image_iff hc hcε]
  constructor
  · rintro ⟨S, hS, hR, rfl⟩
    exact ⟨S, (key S).1 ⟨hS, hR⟩, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, ((key S).2 hS).1, ((key S).2 hS).2, rfl⟩

/-- Remark 4.4 of arXiv:1602.04131: `S(X^{v₀}) ∩ S(X − v₀)` is the union of the path-connected
set `S(X_{v₀})` and the point `0 ∉ S(X_{v₀})`, which lies in
`conv {v₀, v₂, v₄} ∩ conv {v₁, v₃, v₅}`. -/
theorem remark_4_4_inter (hc : 1 / 2 < c) (hε : 0 < ε) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    let X := remarkSet c ε
    let v₀ := remarkPt c ε 0
    shadow (starPts X v₀) 1 ∩ shadow (X.erase v₀) 1 = shadow (linkPts X v₀) 1 ∪ {0} ∧
      (0 : C2) ∉ shadow (linkPts X v₀) 1 ∧ IsPathConnected (shadow (linkPts X v₀) 1) ∧
      (0 : C2) ∈ convexHull ℝ {remarkPt c ε 0, remarkPt c ε 2, remarkPt c ε 4} ∩
        convexHull ℝ {remarkPt c ε 1, remarkPt c ε 3, remarkPt c ε 5} := by
  intro X v₀
  rw [starPts_remarkSet hc hcε, erase_remarkSet hc hcε, linkPts_remarkSet hc hcε]
  refine ⟨inter_eq hc hε hcε, zero_not_mem_shadow_link hc hε hcε,
    isPathConnected_shadow_link hc hcε, ?_, ?_⟩
  · simpa using zero_mem_convexHull_even hc hcε
  · simpa using zero_mem_convexHull_odd hc hcε

/-- Remark 4.4 of arXiv:1602.04131, pointwise form: the point `0` of `S(X^{v₀}) ∩ S(X − v₀)` is
not joined to `S(X_{v₀})` inside this set, so the conclusion of `proposition_4_1` fails for `X`. -/
theorem remark_4_4_not_joined (hc : 1 / 2 < c) (hε : 0 < ε) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    let X := remarkSet c ε
    let v₀ := remarkPt c ε 0
    (0 : C2) ∈ shadow (starPts X v₀) 1 ∩ shadow (X.erase v₀) 1 ∧
      ∀ y ∈ shadow (linkPts X v₀) 1,
        ¬ JoinedIn (shadow (starPts X v₀) 1 ∩ shadow (X.erase v₀) 1) 0 y := by
  intro X v₀
  obtain ⟨h1, h2, -⟩ := remark_4_4_inter hc hε hcε
  refine ⟨by rw [h1]; exact Or.inr rfl, fun y hy => ?_⟩
  exact not_joinedIn_of_isolated (isClosed_shadow _ _) h2 h1.subset hy

/-- Remark 4.4 of arXiv:1602.04131: Proposition 4.1 fails in dimension `4`. For the six points
`X ⊆ ℂ²`, the inclusion `S(X_{v₀}) ↪ S(X^{v₀}) ∩ S(X − v₀)` is not surjective on path
components. -/
theorem remark_4_4 (hc : 1 / 2 < c) (hε : 0 < ε) (hcε : c ^ 2 + ε ^ 2 < 1 / 3) :
    ¬ Function.Surjective (linkInclusionZerothHomotopy (remarkSet c ε) (remarkPt c ε 0)) := by
  intro hsurj
  obtain ⟨h0, hno⟩ := remark_4_4_not_joined hc hε hcε
  obtain ⟨q, hq⟩ := hsurj (Quotient.mk _ ⟨0, h0⟩)
  induction q using Quotient.inductionOn with
  | h y =>
    have hj : Joined (Set.inclusion (shadow_linkPts_subset _ _) y) ⟨0, h0⟩ := Quotient.exact hq
    exact hno y.1 y.2 ((joinedIn_iff_joined _ _).2 hj.symm)

/-- Remark 4.4 of arXiv:1602.04131: Proposition 4.1 fails in the `4`-dimensional real inner
product space `ℂ²`. -/
theorem remark_4_4_exists :
    Module.finrank ℝ C2 = 4 ∧ ∃ X : Finset C2, ∃ v : C2,
      ¬ Function.Surjective (linkInclusionZerothHomotopy X v) := by
  refine ⟨?_, remarkSet (11 / 20) (1 / 10), remarkPt (11 / 20) (1 / 10) 0,
    remark_4_4 (by norm_num) (by norm_num) (by norm_num)⟩
  rw [← Module.finrank_mul_finrank ℝ ℂ C2, Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

end Remark

end EuclideanRips
