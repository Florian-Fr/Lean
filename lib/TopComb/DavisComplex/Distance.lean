module

public import TopComb.DavisComplex.Spherical

import Mathlib.Data.Set.Finite.List

/-!
# The distance to a standard parabolic subgroup

Let `cs : CoxeterSystem M W` be a Coxeter system and let `S` be a set of simple reflections. The
distance of `x` to `W_S` in the Cayley graph, with edges between `w` and `w (s i)`, is the length of
the shortest element of the coset `W_S x`.

* `TopComb.DavisComplex.parabolicDistance`: the distance.
* `TopComb.DavisComplex.nearDirections cs S x`: the set of all `i` such that `x (s i)` is not
  farther away from `W_S` than `x`. This set is spherical if `S` is spherical
  (`TopComb.DavisComplex.isSpherical_nearDirections`).
* `TopComb.DavisComplex.parabolicDistance_mul`: **the nearest elements of a coset.** If the distance
  has a local minimum at `x` on the coset `x W_T`, then the minimum is global, and the elements of
  `x W_T` with the same distance form the coset `x W_U` with `U = T ∩ nearDirections cs S x`.

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer, 2005.
-/

@[expose] public section

open TopComb.Coxeter

namespace TopComb.DavisComplex

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The distance of `x` to the standard parabolic subgroup `W_S`: the length of the shortest element
of the coset `W_S x`. -/
noncomputable def parabolicDistance (S : Set B) (x : W) : ℕ :=
  cs.length (cs.minimalCosetRep S x⁻¹)

variable {cs} {S T : Set B}

/-- The shortest element of `W_S x`. -/
theorem exists_eq_mul_shortest (S : Set B) (x : W) : ∃ a ∈ cs.parabolic S, ∃ d,
    cs.IsMinimalCosetRep S d⁻¹ ∧ x = a * d ∧ cs.length d = parabolicDistance cs S x := by
  refine ⟨x * cs.minimalCosetRep S x⁻¹, ?_, (cs.minimalCosetRep S x⁻¹)⁻¹, ?_, by group,
    cs.length_inv _⟩
  · simpa using cs.inv_mul_minimalCosetRep_mem S x⁻¹
  · rw [inv_inv]
    exact cs.isMinimalCosetRep_minimalCosetRep S _

theorem parabolicDistance_mul_left {a : W} (ha : a ∈ cs.parabolic S) (x : W) :
    parabolicDistance cs S (a * x) = parabolicDistance cs S x := by
  rw [parabolicDistance, parabolicDistance]
  congr 1
  rw [cs.minimalCosetRep_eq_minimalCosetRep_iff]
  simpa [mul_assoc] using ha

theorem parabolicDistance_eq_length {d : W} (hd : cs.IsMinimalCosetRep S d⁻¹) :
    parabolicDistance cs S d = cs.length d := by
  rw [parabolicDistance, hd.minimalCosetRep_eq, cs.length_inv]

theorem length_mul_of_shortest {a d : W} (ha : a ∈ cs.parabolic S)
    (hd : cs.IsMinimalCosetRep S d⁻¹) : cs.length (a * d) = cs.length a + cs.length d := by
  have h := cs.length_mul_of_isMinimalCosetRep hd (inv_mem ha)
  rw [← mul_inv_rev] at h
  simp only [cs.length_inv] at h
  omega

theorem parabolicDistance_le_length (x : W) : parabolicDistance cs S x ≤ cs.length x := by
  obtain ⟨a, ha, d, hd, rfl, h⟩ := exists_eq_mul_shortest (cs := cs) S x
  rw [← h, length_mul_of_shortest ha hd]
  omega

theorem parabolicDistance_eq_zero_iff {x : W} :
    parabolicDistance cs S x = 0 ↔ x ∈ cs.parabolic S := by
  constructor
  · intro h₀
    obtain ⟨a, ha, d, hd, rfl, h⟩ := exists_eq_mul_shortest (cs := cs) S x
    rw [h₀, cs.length_eq_zero_iff] at h
    simpa [h] using ha
  · intro h
    have h₁ := parabolicDistance_mul_left (cs := cs) h 1
    rw [mul_one] at h₁
    have h₂ := parabolicDistance_le_length (cs := cs) (S := S) 1
    rw [cs.length_one] at h₂
    omega

variable (cs) in
/-- The set of all `i` such that `x (s i)` is not farther away from `W_S` than `x`. -/
def nearDirections (S : Set B) (x : W) : Set B :=
  {i | parabolicDistance cs S (x * cs.simple i) ≤ parabolicDistance cs S x}

theorem nearDirections_mul_left {a : W} (ha : a ∈ cs.parabolic S) (x : W) :
    nearDirections cs S (a * x) = nearDirections cs S x := by
  ext i
  simp only [nearDirections, Set.mem_ofPred_eq, mul_assoc, parabolicDistance_mul_left ha]

/-- If `S` is spherical, then so is the set of the near directions: it consists of descents of the
longest element of the coset `W_S x`. -/
theorem isSpherical_nearDirections (hS : IsSpherical cs S) (x : W) :
    IsSpherical cs (nearDirections cs S x) := by
  obtain ⟨a, ha, d, hd, rfl, h⟩ := exists_eq_mul_shortest (cs := cs) S x
  obtain ⟨v, hv, -, hv'⟩ := hS.exists_longest
  refine (isSpherical_descentSet cs (v * d)).mono fun i hi => ?_
  rw [mem_descentSet, CoxeterSystem.IsRightDescent]
  have hi' : parabolicDistance cs S (d * cs.simple i) ≤ cs.length d := by
    have h₁ : parabolicDistance cs S (a * d * cs.simple i) ≤ parabolicDistance cs S (a * d) := hi
    rwa [mul_assoc, parabolicDistance_mul_left ha, ← h] at h₁
  obtain ⟨b, hb, e, he, hbe, h₂⟩ := exists_eq_mul_shortest (cs := cs) S (d * cs.simple i)
  have h₃ : cs.length (v * d * cs.simple i) = cs.length (v * b) + cs.length e := by
    rw [mul_assoc, hbe, ← mul_assoc, length_mul_of_shortest (mul_mem hv hb) he]
  have h₄ := length_mul_of_shortest hv hd
  have h₅ := hv' b hb
  have h₆ := cs.length_mul_simple_ne (v * d) i
  omega

/-- Let `d` be the shortest element of `W_S d` and of `d W_T`, and let `t ∈ W_T` be without a left
descent `i` with `d (s i) d⁻¹ ∈ W_S`. Then `d t` is the shortest element of `W_S d t`. -/
theorem isMinimalCosetRep_inv_mul {d : W} (hd : cs.IsMinimalCosetRep S d⁻¹)
    (hd' : cs.IsMinimalCosetRep T d) {t : W} (ht : t ∈ cs.parabolic T)
    (h : ∀ i ∈ T, d * cs.simple i * d⁻¹ ∈ cs.parabolic S → ¬ cs.IsLeftDescent t i) :
    cs.IsMinimalCosetRep S (d * t)⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length t = n := ⟨_, rfl⟩
  induction n generalizing t with
  | zero =>
    rw [cs.length_eq_zero_iff] at hn
    simpa [hn] using hd
  | succ n ih =>
    have ht₁ : t ≠ 1 := by
      rintro rfl
      simp at hn
    obtain ⟨k, hk, hkt⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one ht ht₁
    have hlen : cs.length (t * cs.simple k) + 1 = cs.length t := cs.isRightDescent_iff.mp hkt
    have hmem : t * cs.simple k ∈ cs.parabolic T := mul_mem ht (cs.simple_mem_parabolic hk)
    have h₁ := ih hmem (fun i hi hiS hdesc => h i hi hiS (by
      rw [CoxeterSystem.IsLeftDescent] at hdesc ⊢
      have h₂ := cs.length_mul_le (cs.simple i * (t * cs.simple k)) (cs.simple k)
      rw [cs.length_simple, mul_assoc, mul_assoc, cs.simple_mul_simple_self, mul_one] at h₂
      omega)) (by omega)
    have hinv : cs.simple k * (d * (t * cs.simple k))⁻¹ = (d * t)⁻¹ := by
      simp only [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]
    rcases h₁.simple_mul_or_exists_eq_mul_simple cs k with h₂ | ⟨j, hj, h₂⟩
    · rwa [hinv] at h₂
    · exfalso
      set r := t * cs.simple k * t⁻¹ with hr
      have hrT : r ∈ cs.parabolic T :=
        mul_mem (mul_mem ht (cs.simple_mem_parabolic hk)) (inv_mem ht)
      have h₃ : d * r = cs.simple j * d := by
        rw [hinv] at h₂
        have h₅ : (d * t)⁻¹ = (d * (t * cs.simple k))⁻¹ * cs.simple j := h₂
        have h₆ : cs.simple j * (d * t) = d * (t * cs.simple k) := by
          have := congrArg (·⁻¹) h₅
          simp only [mul_inv_rev, cs.inv_simple, inv_inv] at this
          rw [this, cs.simple_mul_simple_cancel_left]
        calc d * (t * cs.simple k * t⁻¹) = d * (t * cs.simple k) * t⁻¹ := by group
          _ = cs.simple j * d := by rw [← h₆]; group
      have h₄ := cs.length_mul_of_isMinimalCosetRep hd' hrT
      have h₅ := cs.length_mul_le (cs.simple j) d
      rw [← h₃, h₄, cs.length_simple] at h₅
      have h₆ : cs.length r ≠ 0 := by
        rw [Ne, cs.length_eq_zero_iff]
        intro h₇
        rw [h₇, mul_one] at h₃
        have := congrArg cs.length (mul_eq_right.mp h₃.symm)
        simp at this
      obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp (show cs.length r = 1 by omega)
      have hiT : i ∈ T := cs.simple_mem_parabolic_iff.mp (hi ▸ hrT)
      refine h i hiT ?_ ?_
      · rw [← hi, h₃, mul_inv_cancel_right]
        exact cs.simple_mem_parabolic hj
      · rw [CoxeterSystem.IsLeftDescent, ← hi, hr]
        have : t * cs.simple k * t⁻¹ * t = t * cs.simple k := by group
        rw [this]
        omega

/-- **The nearest elements of a coset.** If the distance to `W_S` has a local minimum at `x` on the
coset `x W_T`, then this is the minimum on the whole coset, and it is attained at the elements of
the coset `x W_U`, where `U` is the set of the near directions in `T`. -/
theorem parabolicDistance_mul {x : W}
    (h : ∀ i ∈ T, parabolicDistance cs S x ≤ parabolicDistance cs S (x * cs.simple i)) {t : W}
    (ht : t ∈ cs.parabolic T) :
    parabolicDistance cs S x ≤ parabolicDistance cs S (x * t) ∧
      (parabolicDistance cs S (x * t) = parabolicDistance cs S x ↔
        t ∈ cs.parabolic (T ∩ nearDirections cs S x)) := by
  obtain ⟨a, ha, d, hd, rfl, hlen⟩ := exists_eq_mul_shortest (cs := cs) S x
  rw [nearDirections_mul_left ha]
  simp only [mul_assoc, parabolicDistance_mul_left ha] at h hlen ⊢
  rw [← hlen] at h ⊢
  have hd' : cs.IsMinimalCosetRep T d := cs.isMinimalCosetRep_iff.mpr fun i hi hdi => by
    have h₁ := h i hi
    have h₂ := parabolicDistance_le_length (cs := cs) (S := S) (d * cs.simple i)
    rw [CoxeterSystem.IsRightDescent] at hdi
    omega
  have hU {i : B} (hi : i ∈ T) :
      i ∈ nearDirections cs S d ↔ d * cs.simple i * d⁻¹ ∈ cs.parabolic S := by
    constructor
    · intro h₁
      by_contra h₂
      have h₃ := isMinimalCosetRep_inv_mul hd hd' (cs.simple_mem_parabolic hi) fun k _ hk hdk => by
        rw [CoxeterSystem.IsLeftDescent, cs.length_simple, Nat.lt_one_iff, cs.length_eq_zero_iff,
          mul_eq_one_iff_eq_inv, cs.inv_simple] at hdk
        exact h₂ (hdk ▸ hk)
      have h₄ : parabolicDistance cs S (d * cs.simple i) ≤ parabolicDistance cs S d := h₁
      rw [parabolicDistance_eq_length h₃, ← hlen,
        cs.length_mul_of_isMinimalCosetRep hd' (cs.simple_mem_parabolic hi), cs.length_simple] at h₄
      omega
    · intro h₁
      have h₂ := parabolicDistance_mul_left (cs := cs) h₁ d
      rw [inv_mul_cancel_right] at h₂
      exact h₂.le
  have hUS {u : W} (hu : u ∈ cs.parabolic (T ∩ nearDirections cs S d)) :
      d * u * d⁻¹ ∈ cs.parabolic S := by
    have h₁ : cs.parabolic (T ∩ nearDirections cs S d) ≤
        (cs.parabolic S).comap (MulAut.conj d).toMonoidHom :=
      cs.parabolic_le_iff.mpr fun i hi => (hU hi.1).mp hi.2
    exact h₁ hu
  have hmul {u : W} (hu : u ∈ cs.parabolic (T ∩ nearDirections cs S d)) (y : W) :
      parabolicDistance cs S (d * (u * y)) = parabolicDistance cs S (d * y) := by
    rw [← parabolicDistance_mul_left (hUS hu) (d * y)]
    congr 1
    group
  obtain ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, -⟩ :=
    cs.existsUnique_mem_parabolic_mul (T ∩ nearDirections cs S d) t
  have hvT : v ∈ cs.parabolic T :=
    (mul_mem_cancel_left (cs.parabolic_mono Set.inter_subset_left hu)).mp ht
  have h₁ := isMinimalCosetRep_inv_mul hd hd' hvT fun i hi hiS => hv i ⟨hi, (hU hi).mpr hiS⟩
  have h₂ : parabolicDistance cs S (d * (u * v)) = cs.length d + cs.length v := by
    rw [hmul hu, parabolicDistance_eq_length h₁, cs.length_mul_of_isMinimalCosetRep hd' hvT]
  change cs.length d ≤ parabolicDistance cs S (d * (u * v)) ∧
    (parabolicDistance cs S (d * (u * v)) = cs.length d ↔ u * v ∈ _)
  refine ⟨by omega, ?_⟩
  constructor
  · intro h₃
    have h₄ : cs.length v = 0 := by omega
    rw [cs.length_eq_zero_iff] at h₄
    simpa [h₄] using hu
  · intro h₃
    have h₄ := hmul h₃ 1
    rwa [mul_one, mul_one, ← hlen] at h₄

/-- There are only finitely many elements with a bounded distance to `W_S`, if `S` is spherical and
there are finitely many simple reflections. -/
theorem finite_parabolicDistance_le [Finite B] (hS : IsSpherical cs S) (n : ℕ) :
    {x | parabolicDistance cs S x ≤ n}.Finite := by
  have : Finite (cs.parabolic S) := hS
  have h : {d : W | cs.length d ≤ n}.Finite := by
    refine ((List.finite_length_le B n).image cs.wordProd).subset fun d hd => ?_
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced d
    exact ⟨ω, le_of_eq_of_le (Eq.symm hω) hd, rfl⟩
  refine (Set.Finite.image2 (· * ·) (Set.toFinite (cs.parabolic S : Set W)) h).subset fun x hx => ?_
  obtain ⟨a, ha, d, -, hxd, hd⟩ := exists_eq_mul_shortest (cs := cs) S x
  exact ⟨a, ha, d, hd.trans_le hx, hxd.symm⟩

end TopComb.DavisComplex
