module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Subgroups of `ℤ^ι` described by triangular congruences

Let `S` be a subgroup of `ℤ^ι`, for a finite partially ordered index set `ι`, and let `w i` be
positive integers. Suppose that `S` contains elements `e i` with `e i i = w i`, with `e i j = 0`
unless `j ≤ i`, and with all values divisible by `w i`; and that `w i` divides `z i` for all `z` in
`S` which vanish above `i`. Then

* the elements `e i` form a basis of `S` (`TopComb.TriangularSystem.exists_basis`);
* `S` is defined by congruences `∑_{j ≥ i} n(i, j) z(j) ≡ 0 mod w i` with `n(i, i) = 1`
  (`TopComb.TriangularSystem.exists_congruences`);
* the exponent of `ℤ^ι / S` is the least common multiple of the `w i`
  (`TopComb.TriangularSystem.exponent_quotient`).

This is the algebra in the proof of tom Dieck, *Transformation Groups*, II(4.19), pp. 131–132.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- Triangular elements `e i` of a subgroup `S` of `ℤ^ι` with respect to a transitive relation `r`,
which is strictly monotone for the function `N`. -/
structure TriangularSystem (S : AddSubgroup (ι → ℤ)) (w : ι → ℕ) (r : ι → ι → Prop) (N : ι → ℕ)
    (e : ι → ι → ℤ) : Prop where
  refl : ∀ i, r i i
  trans : ∀ i j k, r i j → r j k → r i k
  eq_or_lt : ∀ i j, r i j → j = i ∨ N i < N j
  pos : ∀ i, 0 < w i
  mem : ∀ i, e i ∈ S
  diag : ∀ i, e i i = w i
  upper : ∀ i j, e i j ≠ 0 → r j i
  dvd : ∀ i j, (w i : ℤ) ∣ e i j
  dvd_of_vanishing : ∀ z ∈ S, ∀ i, (∀ j, j ≠ i → r i j → z j = 0) → (w i : ℤ) ∣ z i

namespace TriangularSystem

variable {S : AddSubgroup (ι → ℤ)} {w : ι → ℕ} {r : ι → ι → Prop} {N : ι → ℕ} {e : ι → ι → ℤ}
  (h : TriangularSystem S w r N e)
include h

/-- The elements `e i / w i` are the rows of an invertible unitriangular matrix. -/
theorem exists_inverse [DecidableEq ι] : ∃ u v : Matrix ι ι ℤ, u * v = 1 ∧ v * u = 1 ∧
    (∀ i j, e i j = w i * u i j) ∧ (∀ i, v i i = 1) ∧ ∀ i j, v i j ≠ 0 → r j i := by
  choose u hu using h.dvd
  have hw (i : ι) : (w i : ℤ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  have hd (i : ι) : u i i = 1 := mul_left_cancel₀ (hw i) (by rw [← hu, h.diag, mul_one])
  let x : Matrix ι ι ℤ := 1 - Matrix.of u
  have hx (k : ℕ) : ∀ i j, (x ^ k) i j ≠ 0 → r j i ∧ N j + k ≤ N i := by
    induction k with
    | zero =>
      intro i j hij
      by_cases hc : i = j
      · subst hc
        exact ⟨h.refl i, le_rfl⟩
      · exact absurd (one_apply_ne hc) (by rwa [pow_zero] at hij)
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hij
      obtain ⟨h1, h2⟩ := ih i l (left_ne_zero_of_mul hl)
      have h3 : x l j ≠ 0 := right_ne_zero_of_mul hl
      have h4 : j ≠ l := by
        rintro rfl
        exact h3 (by simp [x, hd])
      have h5 : r j l := h.upper l j fun h0 ↦ h3 (by
        rw [hu, mul_eq_zero, or_iff_right (hw l)] at h0
        simp [x, one_apply_ne h4.symm, h0])
      have h6 := (h.eq_or_lt j l h5).resolve_left h4.symm
      exact ⟨h.trans _ _ _ h5 h1, by omega⟩
  let m := univ.sup N + 1
  have hm : x ^ m = 0 := by
    ext i j
    by_contra hc
    have h1 := (hx m i j hc).2
    have h2 : N i ≤ univ.sup N := le_sup (mem_univ i)
    omega
  have hxu : 1 - x = Matrix.of u := sub_sub_cancel _ _
  refine ⟨Matrix.of u, ∑ k ∈ range m, x ^ k, ?_, ?_, hu, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← hxu, mul_neg_geom_sum, hm, sub_zero]
  · rw [← hxu, geom_sum_mul_neg, hm, sub_zero]
  · rw [Matrix.sum_apply, sum_eq_single_of_mem 0 (by simp [m]), pow_zero, one_apply_eq]
    intro k _ hk
    by_contra hc
    have := (hx k i i hc).2
    omega
  · rw [Matrix.sum_apply] at hij
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hij
    exact (hx k i j hk).1

/-- An element `z` of `ℤ^ι` belongs to `S` if and only if the coefficients of `z` with respect to
the rows `e i / w i` are divisible by `w i`. -/
theorem mem_iff [DecidableEq ι] {u v : Matrix ι ι ℤ} (hvu : v * u = 1)
    (hu : ∀ i j, e i j = w i * u i j) (z : ι → ℤ) : z ∈ S ↔ ∀ i, (w i : ℤ) ∣ (z ᵥ* v) i := by
  have hw (i : ι) : (w i : ℤ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  have hd (i : ι) : u i i = 1 := mul_left_cancel₀ (hw i) (by rw [← hu, h.diag, mul_one])
  have hz (j : ι) : z j = ∑ i, (z ᵥ* v) i * u i j := by
    have h1 : (z ᵥ* v) ᵥ* u = z := by rw [vecMul_vecMul, hvu, vecMul_one]
    exact (congrFun h1 j).symm
  constructor
  · intro hzS
    by_contra! hc
    -- choose `i` maximal such that the coefficient is not divisible by `w i`
    obtain ⟨i, hi, hmax⟩ := (univ.filter fun i ↦ ¬ (w i : ℤ) ∣ (z ᵥ* v) i).exists_max_image N
      (hc.imp fun i hi ↦ by simpa using hi)
    replace hi : ¬ (w i : ℤ) ∣ (z ᵥ* v) i := by simpa using hi
    have hgt (j : ι) (hj : j ≠ i) (hr : r i j) : (w j : ℤ) ∣ (z ᵥ* v) j := by
      by_contra hn
      exact (hmax j (by simpa using hn)).not_gt ((h.eq_or_lt i j hr).resolve_left hj)
    classical
    let T := univ.filter fun j ↦ j ≠ i ∧ r i j
    have hT (j : ι) : j ∈ T ↔ j ≠ i ∧ r i j := by simp [T]
    let z' := z - ∑ j ∈ T, ((z ᵥ* v) j / w j) • e j
    have hz'S : z' ∈ S := S.sub_mem hzS (S.sum_mem fun j _ ↦ S.zsmul_mem (h.mem j) _)
    have hz' (j : ι) : z' j = ∑ k ∈ univ \ T, (z ᵥ* v) k * u k j := by
      have h1 : (∑ k ∈ T, ((z ᵥ* v) k / w k) • e k) j = ∑ k ∈ T, (z ᵥ* v) k * u k j := by
        rw [Finset.sum_apply]
        refine sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := (hT k).mp hk
        rw [Pi.smul_apply, smul_eq_mul, hu, ← mul_assoc, Int.ediv_mul_cancel (hgt k hk1 hk2)]
      change z j - (∑ k ∈ T, ((z ᵥ* v) k / w k) • e k) j = _
      rw [h1, hz j, ← sum_sdiff (subset_univ T), add_sub_cancel_right]
    have hu0 (k j : ι) (hkj : r i j) (hk : k ∉ T) (hne : u k j ≠ 0) : k = i := by
      by_contra hki
      refine hk ((hT k).mpr ⟨hki, h.trans _ _ _ hkj (h.upper k j ?_)⟩)
      rw [hu]
      exact mul_ne_zero (hw k) hne
    have h1 := h.dvd_of_vanishing z' hz'S i fun j hj hij ↦ by
      rw [hz']
      refine sum_eq_zero fun k hk ↦ ?_
      by_contra hne
      have hki := hu0 k j hij (mem_sdiff.mp hk).2 (right_ne_zero_of_mul hne)
      subst hki
      have h2 := h.upper k j (by rw [hu]; exact mul_ne_zero (hw k) (right_ne_zero_of_mul hne))
      have h3 := (h.eq_or_lt _ _ h2).resolve_left hj.symm
      have h4 := (h.eq_or_lt _ _ hij).resolve_left hj
      omega
    rw [hz', sum_eq_single_of_mem i (mem_sdiff.mpr ⟨mem_univ i, fun hc ↦ ((hT i).mp hc).1 rfl⟩),
      hd, mul_one] at h1
    · exact hi h1
    · intro k hk hki
      by_contra hne
      exact hki (hu0 k i (h.refl i) (mem_sdiff.mp hk).2 (right_ne_zero_of_mul hne))
  · intro hdvd
    have h1 : z = ∑ i, ((z ᵥ* v) i / w i) • e i := by
      ext j
      rw [hz j, Finset.sum_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, hu, ← mul_assoc, Int.ediv_mul_cancel (hdvd i)]
    rw [h1]
    exact S.sum_mem fun i _ ↦ S.zsmul_mem (h.mem i) _

/-- The subgroup `S` is defined by the congruences `∑_j n(i, j) z(j) ≡ 0 mod w i`, where
`n(i, i) = 1` and `n(i, j) = 0` unless `i ≤ j`. -/
theorem exists_congruences : ∃ n : ι → ι → ℤ, (∀ i, n i i = 1) ∧ (∀ i j, n i j ≠ 0 → r i j) ∧
    ∀ z, z ∈ S ↔ ∀ i, ∑ j, n i j * z j ≡ 0 [ZMOD w i] := by
  classical
  obtain ⟨u, v, huv, hvu, hu, hv1, hv⟩ := h.exists_inverse
  refine ⟨fun i j ↦ v j i, hv1, fun i j ↦ hv j i, fun z ↦ ?_⟩
  rw [h.mem_iff hvu hu]
  refine forall_congr' fun i ↦ ?_
  rw [Int.modEq_zero_iff_dvd, show (z ᵥ* v) i = ∑ j, v j i * z j from
    sum_congr rfl fun j _ ↦ mul_comm _ _]

/-- The elements `e i` form a basis of `S`. -/
theorem exists_basis : ∃ b : Module.Basis ι ℤ S, ∀ i, (b i : ι → ℤ) = e i := by
  classical
  obtain ⟨u, v, huv, hvu, hu, -, -⟩ := h.exists_inverse
  have hw (i : ι) : (w i : ℤ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  let b₀ : ι → S := fun i ↦ ⟨e i, h.mem i⟩
  have hsum (c : ι → ℤ) : ((∑ i, c i • b₀ i : S) : ι → ℤ) = (fun i ↦ c i * w i) ᵥ* u := by
    rw [AddSubgroup.val_finsetSum]
    ext j
    rw [Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    change c i * e i j = c i * w i * u i j
    rw [hu, mul_assoc]
  have hli : LinearIndependent ℤ b₀ := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h1 : (fun i ↦ c i * (w i : ℤ)) = 0 := by
      rw [← vecMul_one (fun i ↦ c i * (w i : ℤ)), ← huv, ← vecMul_vecMul, ← hsum, hc]
      exact zero_vecMul v
    exact (mul_eq_zero.mp (congrFun h1 i)).resolve_right (hw i)
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range b₀) := by
    rintro ⟨z, hz⟩ -
    have h1 := (h.mem_iff hvu hu z).mp hz
    have h2 : (⟨z, hz⟩ : S) = ∑ i, ((z ᵥ* v) i / w i) • b₀ i := by
      refine Subtype.ext ?_
      rw [hsum, show (fun i ↦ (z ᵥ* v) i / (w i : ℤ) * w i) = z ᵥ* v from
        funext fun i ↦ Int.ediv_mul_cancel (h1 i), vecMul_vecMul, hvu, vecMul_one]
    rw [h2]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨.mk hli hsp, fun i ↦ congrArg Subtype.val (Module.Basis.mk_apply hli hsp i)⟩

/-- The exponent of the quotient `ℤ^ι / S` is the least common multiple of the numbers `w i`. -/
theorem exponent_quotient : AddMonoid.exponent ((ι → ℤ) ⧸ S) = univ.lcm w := by
  classical
  obtain ⟨u, v, huv, hvu, hu, -, -⟩ := h.exists_inverse
  have hk (k : ℕ) (z : ι → ℤ) :
      k • (z : (ι → ℤ) ⧸ S) = 0 ↔ ∀ i, (w i : ℤ) ∣ k * (z ᵥ* v) i := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, h.mem_iff hvu hu]
    refine forall_congr' fun i ↦ ?_
    rw [← natCast_zsmul, smul_vecMul, Pi.smul_apply, smul_eq_mul]
  refine Nat.dvd_antisymm ?_ (Finset.lcm_dvd fun i _ ↦ ?_)
  · refine AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr fun q ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (hk _ z).mpr fun i ↦ (Int.natCast_dvd_natCast.mpr (dvd_lcm (mem_univ i))).mul_right _
  · have h1 := (hk _ (Pi.single i 1 ᵥ* u)).mp (AddMonoid.exponent_nsmul_eq_zero _) i
    rw [vecMul_vecMul, huv, vecMul_one, Pi.single_eq_same, mul_one] at h1
    exact Int.natCast_dvd_natCast.mp h1

end TriangularSystem

end TopComb
