module

public import TopComb.PeckPosets.RaisingOperators
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Representations of `sl₂` on posets

Let `P` be a finite poset with a rank function `r : P → ℕ` with values at most `N`. A pair of
matrices `E`, `F` is a representation of `sl₂` on `P` if `E` raises the rank by one and maps the
basis vector of `x` to a combination of larger elements, `F` lowers the rank by one, and
`E F - F E` multiplies the basis vector of `x` by `2 r(x) - N`.

* `TopComb.PeckPosets.IsSlTwoPair.hasLefschetzProperty`: in characteristic zero `E` has the
  Lefschetz property.
* `TopComb.PeckPosets.IsSlTwoPair.isPeck`: hence `P` is rank-symmetric, rank-unimodal and strongly
  Sperner.
* `TopComb.PeckPosets.IsSlTwoPair.prod`: the product of two posets with such representations has
  one, the tensor product.
* `TopComb.PeckPosets.IsSlTwoPair.isSl2Triple`: the matrices form an `sl₂`-triple in the sense of
  Mathlib.

The method is due to R. A. Proctor, *Representations of `sl(2, ℂ)` on posets and the Sperner
property* (1982). No condition on the coefficients of `F` is needed.
-/

@[expose] public section

open Finset Module Matrix

namespace TopComb.PeckPosets

variable {K P Q : Type*} [Field K] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-! ### Injectivity of the powers of the raising matrix -/

section Injective

variable {r : P → ℕ} {N : ℕ} {E F : Matrix P P K}

theorem toLin'_lower_mem (hF : ∀ x y, F y x ≠ 0 → r x = r y + 1) {i : ℕ} {φ : P → K}
    (h : φ ∈ rankSpace K r (i + 1)) : Matrix.toLin' F φ ∈ rankSpace K r i := by
  intro y hy
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine sum_eq_zero fun x _ => ?_
  by_cases hne : F y x = 0
  · rw [hne, zero_mul]
  · rw [h x fun hx => hy (by
      have h1 := hF x y hne
      have h2 : r x = i + 1 := hx
      change r y = i
      omega), mul_zero]

theorem toLin'_lower_eq_zero (hF : ∀ x y, F y x ≠ 0 → r x = r y + 1) {φ : P → K}
    (h : φ ∈ rankSpace K r 0) : Matrix.toLin' F φ = 0 := by
  ext y
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine sum_eq_zero fun x _ => ?_
  by_cases hne : F y x = 0
  · rw [hne, zero_mul]
  · rw [h x fun hx => by
      have h1 := hF x y hne
      have h2 : r x = 0 := hx
      omega, mul_zero]

/-- The commutator of `F` with the powers of `E`. -/
theorem toLin'_lower_pow (hE : ∀ x y, E y x ≠ 0 → r y = r x + 1)
    (hEF : E * F - F * E = diagonal fun x => 2 * (r x : K) - N) {i : ℕ} {φ : P → K}
    (h : φ ∈ rankSpace K r i) (j : ℕ) :
    Matrix.toLin' F ((Matrix.toLin' E ^ (j + 1)) φ) =
      (Matrix.toLin' E ^ (j + 1)) (Matrix.toLin' F φ) +
        (((j : K) + 1) * (N - 2 * i - j)) • (Matrix.toLin' E ^ j) φ := by
  have hcomm : ∀ {m : ℕ} {ψ : P → K}, ψ ∈ rankSpace K r m →
      Matrix.toLin' F (Matrix.toLin' E ψ) =
        Matrix.toLin' E (Matrix.toLin' F ψ) + ((N : K) - 2 * m) • ψ := by
    intro m ψ hψ
    have h1 := congrArg (fun M => M *ᵥ ψ) hEF
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h1
    simp only [Matrix.toLin'_apply]
    have h2 : (diagonal fun x => 2 * (r x : K) - N) *ᵥ ψ = (2 * (m : K) - N) • ψ := by
      ext x
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hx : r x = m
      · rw [hx]
      · rw [hψ x hx, mul_zero, mul_zero]
    rw [h2] at h1
    rw [show ((N : K) - 2 * m) = -(2 * (m : K) - N) by ring, neg_smul, ← h1]
    abel
  induction j with
  | zero => simpa using hcomm h
  | succ j ih =>
    rw [pow_succ' _ (j + 1), mul_apply_eq_comp, hcomm (toLin'_pow_mem hE (j + 1) h), ih,
      map_add, map_smul, mul_apply_eq_comp, add_assoc]
    congr 1
    rw [← mul_apply_eq_comp, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

/-- For `2 i + j ≤ N` the power `E ^ j` is injective on the span of the elements of rank `i`. -/
theorem eq_zero_of_toLin'_pow_eq_zero [CharZero K] (hE : ∀ x y, E y x ≠ 0 → r y = r x + 1)
    (hF : ∀ x y, F y x ≠ 0 → r x = r y + 1)
    (hEF : E * F - F * E = diagonal fun x => 2 * (r x : K) - N) (i : ℕ) :
    ∀ j, 2 * i + j ≤ N → ∀ φ ∈ rankSpace K r i, (Matrix.toLin' E ^ j) φ = 0 → φ = 0 := by
  have step : ∀ i, (∀ j, 2 * i + (j + 1) ≤ N → ∀ φ ∈ rankSpace K r i,
      (Matrix.toLin' E ^ (j + 1)) φ = 0 → Matrix.toLin' F φ = 0) →
      ∀ j, 2 * i + j ≤ N → ∀ φ ∈ rankSpace K r i, (Matrix.toLin' E ^ j) φ = 0 → φ = 0 := by
    intro i hY j
    induction j with
    | zero => intro _ φ _ h0; simpa using h0
    | succ j ih =>
      intro hj φ hφ h0
      have h1 := toLin'_lower_pow hE hEF hφ j
      rw [h0, hY j hj φ hφ h0, map_zero, map_zero, zero_add] at h1
      refine ih (by omega) φ hφ ((smul_eq_zero.1 h1.symm).resolve_left ?_)
      refine mul_ne_zero (Nat.cast_add_one_ne_zero j) ?_
      have h2 : (N : K) - 2 * i - j = ((N - 2 * i - j : ℕ) : K) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h2, Nat.cast_ne_zero]
      omega
  induction i with
  | zero => exact step 0 fun _ _ φ hφ _ => toLin'_lower_eq_zero hF hφ
  | succ i ih =>
    refine step (i + 1) fun j hj φ hφ h0 => ?_
    refine ih (j + 2) (by omega) _ (toLin'_lower_mem hF hφ) ?_
    have h1 := toLin'_lower_pow hE hEF hφ j
    rw [h0, map_zero] at h1
    have hstep : ∀ (m : ℕ) (ψ : P → K),
        Matrix.toLin' E ((Matrix.toLin' E ^ m) ψ) = (Matrix.toLin' E ^ (m + 1)) ψ := fun m ψ => by
      rw [pow_succ', mul_apply_eq_comp]
    have h2 := congrArg (Matrix.toLin' E) h1
    rwa [map_zero, map_add, map_smul, hstep, hstep, h0, smul_zero, add_zero, eq_comm] at h2

end Injective

/-! ### Representations of `sl₂` on a poset -/

variable [PartialOrder P] [PartialOrder Q]

/-- The matrices `E` and `F` define a representation of `sl₂` on the poset `P` with the rank
function `r`: the raising matrix `E` maps `x` to a combination of elements above `x` of rank
`r x + 1`, the lowering matrix `F` lowers the rank by one, and `E F - F E` acts on `x` by the scalar
`2 r x - N`. -/
structure IsSlTwoPair (r : P → ℕ) (N : ℕ) (E F : Matrix P P K) : Prop where
  /-- The ranks are at most `N`. -/
  rank_le : ∀ x, r x ≤ N
  /-- `E` raises the rank by one, along the order. -/
  isRankRaising : IsRankRaising r E
  /-- `F` lowers the rank by one. -/
  rank_lowering : ∀ x y, F y x ≠ 0 → r x = r y + 1
  /-- The commutator is diagonal, with the entries `2 r x - N`. -/
  commutator : E * F - F * E = diagonal fun x => 2 * (r x : K) - N

omit [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q] in
theorem ne_zero_of_kronecker_add {A : Matrix P P K} {B : Matrix Q Q K} {x y : P × Q}
    (h : (kronecker A (1 : Matrix Q Q K) + kronecker (1 : Matrix P P K) B) y x ≠ 0) :
    (A y.1 x.1 ≠ 0 ∧ y.2 = x.2) ∨ (B y.2 x.2 ≠ 0 ∧ y.1 = x.1) := by
  by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;>
    simp_all [kronecker]
  by_contra! h3
  simp [h3] at h

namespace IsSlTwoPair

variable {r : P → ℕ} {N : ℕ} {E F : Matrix P P K}

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The matrices of a representation of `sl₂` on a poset form an `sl₂`-triple, unless all ranks
are `N / 2`. -/
theorem isSl2Triple [CharZero K] (h : IsSlTwoPair r N E F) (hne : ∃ x, 2 * r x ≠ N) :
    IsSl2Triple (diagonal fun x => 2 * (r x : K) - N) E F where
  h_ne_zero h0 := by
    obtain ⟨x, hx⟩ := hne
    have h1 := congrFun (congrFun h0 x) x
    rw [diagonal_apply_eq, Matrix.zero_apply, sub_eq_zero] at h1
    exact hx (by exact_mod_cast h1)
  lie_e_f := h.commutator
  lie_h_e_nsmul := by
    ext y x
    rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply]
    by_cases hne : E y x = 0
    · simp [hne]
    · rw [(h.isRankRaising x y hne).2, nsmul_eq_mul]
      push_cast
      ring
  lie_h_f_nsmul := by
    ext y x
    rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.neg_apply, Matrix.smul_apply]
    by_cases hne : F y x = 0
    · simp [hne]
    · rw [h.rank_lowering x y hne, nsmul_eq_mul]
      push_cast
      ring

/-- **The Lefschetz property of representations of `sl₂`.** In characteristic zero, for
`2 i ≤ N` the power `E ^ (N - 2 i)` is a bijection of the span of the elements of rank `i` with the
span of the elements of rank `N - i`. -/
theorem hasLefschetzProperty [CharZero K] (h : IsSlTwoPair r N E F) :
    HasLefschetzProperty r N E where
  rank_le := h.rank_le
  isRankRaising := h.isRankRaising
  bijOn i hi := by
    have hE : ∀ x y, E y x ≠ 0 → r y = r x + 1 := fun x y hxy => (h.isRankRaising x y hxy).2
    have hmaps : ∀ φ ∈ rankSpace K r i, (toLin' E ^ (N - 2 * i)) φ ∈ rankSpace K r (N - i) := by
      intro φ hφ
      have := toLin'_pow_mem hE (N - 2 * i) hφ
      rwa [show i + (N - 2 * i) = N - i by omega] at this
    have hinj := eq_zero_of_toLin'_pow_eq_zero hE h.rank_lowering h.commutator i (N - 2 * i)
      (by omega)
    -- the lowering matrix raises the rank `N - r`
    have hinj' := eq_zero_of_toLin'_pow_eq_zero (r := fun x => N - r x) (N := N) (E := F) (F := E)
      (fun x y hxy => by
        have h1 := h.rank_lowering x y hxy
        have h2 := h.rank_le x
        change N - r y = N - r x + 1
        omega)
      (fun x y hxy => by
        have h1 := hE x y hxy
        have h2 := h.rank_le y
        change N - r x = N - r y + 1
        omega)
      (by
        rw [← neg_sub, h.commutator, diagonal_neg]
        congr 1
        ext x
        rw [Nat.cast_sub (h.rank_le x)]
        ring) i (N - 2 * i) (by omega)
    have hsp : rankSpace K (fun x => N - r x) i = rankSpace K r (N - i) := by
      unfold rankSpace
      congr 1
      ext x
      have := h.rank_le x
      change N - r x = i ↔ r x = N - i
      omega
    have hsp' : rankSpace K (fun x => N - r x) (N - i) = rankSpace K r i := by
      unfold rankSpace
      congr 1
      ext x
      have := h.rank_le x
      change N - r x = N - i ↔ r x = i
      omega
    rw [hsp] at hinj'
    have hmaps' : ∀ φ ∈ rankSpace K r (N - i), (toLin' F ^ (N - 2 * i)) φ ∈ rankSpace K r i := by
      intro φ hφ
      rw [← hsp] at hφ
      have := toLin'_pow_mem (r := fun x => N - r x) (X := F) (fun x y hxy => by
        have h1 := h.rank_lowering x y hxy
        have h2 := h.rank_le x
        change N - r y = N - r x + 1
        omega) (N - 2 * i) hφ
      rwa [show i + (N - 2 * i) = N - i by omega, hsp'] at this
    let f := (toLin' E ^ (N - 2 * i)).restrict hmaps
    let g := (toLin' F ^ (N - 2 * i)).restrict hmaps'
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun φ hφ => Subtype.ext (hinj φ φ.2 (congrArg Subtype.val hφ))
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun φ hφ => Subtype.ext (hinj' φ φ.2 (congrArg Subtype.val hφ))
    have hdim := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
      (LinearMap.finrank_le_finrank_of_injective hg)
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hf
    refine ⟨hmaps, fun a ha b hb hab => ?_, fun b hb => ?_⟩
    · exact congrArg Subtype.val (@hf ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext hab))
    · obtain ⟨a, ha⟩ := hsurj ⟨b, hb⟩
      exact ⟨a, a.2, congrArg Subtype.val ha⟩

/-- **Proctor's theorem.** A finite poset with a representation of `sl₂` in characteristic zero is
rank-symmetric, rank-unimodal and strongly Sperner. -/
theorem isPeck [CharZero K] (h : IsSlTwoPair r N E F) : IsPeck r N :=
  h.hasLefschetzProperty.isPeck

/-- The tensor product of representations of `sl₂` on `P` and on `Q` is a representation on
`P × Q`, with the sum of the rank functions. -/
theorem prod {r' : Q → ℕ} {N' : ℕ} {E' F' : Matrix Q Q K} (h : IsSlTwoPair r N E F)
    (h' : IsSlTwoPair r' N' E' F') :
    IsSlTwoPair (fun x : P × Q => r x.1 + r' x.2) (N + N')
      (kronecker E (1 : Matrix Q Q K) + kronecker (1 : Matrix P P K) E')
      (kronecker F (1 : Matrix Q Q K) + kronecker (1 : Matrix P P K) F') where
  rank_le x := Nat.add_le_add (h.rank_le _) (h'.rank_le _)
  isRankRaising := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩ hne
    rcases ne_zero_of_kronecker_add hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨h3, h4⟩ := h.isRankRaising x y h1
      obtain rfl : y' = x' := h2
      exact ⟨Prod.mk_lt_mk_iff_left.2 h3, by simp only; omega⟩
    · obtain ⟨h3, h4⟩ := h'.isRankRaising x' y' h1
      obtain rfl : y = x := h2
      exact ⟨Prod.mk_lt_mk_iff_right.2 h3, by simp only; omega⟩
  rank_lowering := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩ hne
    rcases ne_zero_of_kronecker_add hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := h.rank_lowering x y h1
      obtain rfl : y' = x' := h2
      simp only
      omega
    · have h3 := h'.rank_lowering x' y' h1
      obtain rfl : y = x := h2
      simp only
      omega
  commutator := by
    have h1 : kronecker (E * F - F * E) (1 : Matrix Q Q K) +
        kronecker (1 : Matrix P P K) (E' * F' - F' * E') =
        diagonal fun x : P × Q => 2 * ((r x.1 + r' x.2 : ℕ) : K) - ((N + N' : ℕ) : K) := by
      rw [h.commutator, h'.commutator]
      ext ⟨x, x'⟩ ⟨y, y'⟩
      by_cases h1 : x = y <;> by_cases h2 : x' = y' <;> simp [kronecker, h1, h2]
      ring
    rw [← h1]
    simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul, kronecker,
      sub_eq_add_neg]
    ext ⟨x, x'⟩ ⟨y, y'⟩
    simp only [Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply]
    ring

end IsSlTwoPair

end TopComb.PeckPosets
