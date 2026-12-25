module

public import TopComb.WreathSquare.Detection

@[expose] public section

/-!
# Products in the cohomology of `(X × X × S^k)/±`

Let `W = WreathSquare X k` and `f ∈ H¹(W; 𝔽₂)` the class of the double cover `X × X × S^k → W`. The
additive basis `powerBasis` of `H*(W; 𝔽₂)` consists of classes `P(v) f^j`, `T(b)` and `T'(b)`. Their
products are as follows.

* `powerOp_cup`: **`P(ab) = P(a) P(b)`**, for a space `X` with finite dimensional cohomology groups.
  In large degrees `k` it follows from the detection theorem: on a fibre both sides are
  `ab × ab = (a × a)(b × b)`, and on the diagonal the formula is the Cartan formula for the squares.
  The other cases follow by restriction. Moreover `P(1) = 1` (`powerOp_one`) and
  `P(a + b) = P(a) + P(b) + T(a × b)` (`cls_powerOp_add`).
* `transferClass_mul_powerOp`: `T(b) P(a) = T(b (a × a))` and `T'(b) P(a) = T'(b (a × a))`.
* `transferClass_mul_transferProd`: `T(b) T(c) = T(b (c + τ^* c))` and
  `T'(b) T(c) = T'(b (c + τ^* c))` for `k ≥ 1`, where `τ` interchanges the factors of `X × X`.
* `transferSphere_mul_transferSphere`: `T'(b) T'(c) = 0` for `k ≥ 1`.
* `firstClass_mul_eq_zero_iff`: the classes `T(b) + T'(c)` form an ideal, the annihilator of `f`,
  for `k ≥ 1`.

Together with `f^{k+1} = 0` and `f T(b) = f T'(b) = 0` these formulas determine all products of the
elements of the basis.

Sources: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3; N. E. Steenrod and
D. B. A. Epstein, *Cohomology operations* (1962), Chapter VII.
-/

noncomputable section

namespace TopComb.WreathSquare

open Topology Examples Module Height Height.DoubleCover IsSwapSequence
open TopComb.Postnikov (pull pull_comp pull_id)

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-! ### The classes `P(a)` -/

/-- The product of two polynomials in `t` with coefficients `A_i`, `B_j`, written with the powers
`t^{p - i}` and `t^{q - j}`. -/
theorem sum_mul_sum_antidiagonal {S : Type*} [CommRing S] (t : S) {A B : ℕ → S} {p q n : ℕ}
    (hn : p + q = n) (hA : ∀ i, p < i → A i = 0) (hB : ∀ i, q < i → B i = 0) :
    ∑ i ∈ Finset.range (n + 1), t ^ (n - i) * ∑ s ∈ Finset.antidiagonal i, A s.1 * B s.2 =
      (∑ i ∈ Finset.range (p + 1), t ^ (p - i) * A i) *
        ∑ i ∈ Finset.range (q + 1), t ^ (q - i) * B i := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun s : ℕ × ℕ ↦ s.1 + s.2) (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    symm
    refine (Finset.sum_congr rfl (g := fun s ↦ t ^ (n - i) * (A s.1 * B s.2)) fun s hs ↦ ?_).trans
      (Finset.sum_subset ?_ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
      rw [show n - i = (p - s.1) + (q - s.2) by omega, pow_add]
      ring
    · intro s hs
      exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hs).2
    · intro s hs hs'
      have h1 := Finset.mem_antidiagonal.mp hs
      have h2 : p < s.1 ∨ q < s.2 := by
        by_contra h
        refine hs' (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, h1⟩)
      rcases h2 with h2 | h2
      · rw [hA _ h2, zero_mul, mul_zero]
      · rw [hB _ h2, mul_zero, mul_zero]
  · intro s hs
    simp only [Finset.mem_product, Finset.mem_range] at hs ⊢
    omega

/-- The restrictions of `P(ab)` and of `P(a) P(b)` to the diagonal agree, by the Cartan formula. -/
theorem pullRing_diagonal_powerOp_cup {p q n : ℕ} (h : p + q = n) (a : H X p) (b : H X q) :
    pullRing (diagonal X k) (cls (2 * n) (powerOp k (cup h a b))) =
      pullRing (diagonal X k) (cls (2 * p) (powerOp k a) * cls (2 * q) (powerOp k b)) := by
  rw [map_mul, pullRing_diagonal_powerOp, pullRing_diagonal_powerOp, pullRing_diagonal_powerOp,
    ← sum_mul_sum_antidiagonal _ h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cls_sq_cup, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ map_mul _ _ _)
  · intro i hi
    rw [sq_eq_zero_of_lt hi, map_zero, map_zero]
  · intro i hi
    rw [sq_eq_zero_of_lt hi, map_zero, map_zero]

/-- **`P(ab) = P(a) P(b)`**: the power operation is multiplicative, for a space `X` with finite
dimensional cohomology groups `Hⁱ(X; 𝔽₂)` and all `k ≥ 0`. -/
theorem powerOp_cup (hX : ∀ p, Module.Finite F (H X p)) (k : ℕ) {p q n : ℕ} (h : p + q = n)
    (hm : 2 * p + 2 * q = 2 * n) (a : H X p) (b : H X q) :
    powerOp k (cup h a b) = cup hm (powerOp k a) (powerOp k b) := by
  refine forall_of_forall_lt
    (p := fun k ↦ powerOp k (cup h a b) = cup hm (powerOp k a) (powerOp k b)) (2 * n)
    (fun k hk ↦ ?_) (fun k h1 ↦ ?_) k
  · obtain ⟨s⟩ := sphere_nonempty k
    refine pull_ext_of_fibre_of_diagonal hX hk s ?_ ?_
    · refine cls_injective _ ?_
      rw [pull_fibre_powerOp, pull_cup, ← cls_mul, pull_fibre_powerOp, pull_fibre_powerOp,
        ← crossRing_cls, ← crossRing_cls, ← crossRing_cls, crossRing_mul, cls_mul h]
    · refine cls_injective _ ?_
      rw [← pullRing_cls, ← pullRing_cls, pullRing_diagonal_powerOp_cup, cls_mul hm]
  · rw [← pull_inclusion_powerOp, h1, pull_cup, pull_inclusion_powerOp, pull_inclusion_powerOp]

/-- `P(ab) = P(a) P(b)` in the ring `H*(WreathSquare X k; 𝔽₂)`. -/
theorem cls_powerOp_mul (hX : ∀ p, Module.Finite F (H X p)) {p q n : ℕ} (h : p + q = n) (a : H X p)
    (b : H X q) : cls (2 * p) (powerOp k a) * cls (2 * q) (powerOp k b) =
      cls (2 * n) (powerOp k (cup h a b)) := by
  rw [cls_mul (show 2 * p + 2 * q = 2 * n by omega), powerOp_cup hX k h]

/-- The product of two elements `P(a) f^i` and `P(b) f^j`; it is zero for `i + j > k`. -/
theorem powerOp_mul_pow_mul (hX : ∀ p, Module.Finite F (H X p)) {p q n : ℕ} (h : p + q = n)
    (a : H X p) (b : H X q) (i j : ℕ) :
    (cls (2 * p) (powerOp k a) * cls 1 (firstClass X k) ^ i) *
        (cls (2 * q) (powerOp k b) * cls 1 (firstClass X k) ^ j) =
      cls (2 * n) (powerOp k (cup h a b)) * cls 1 (firstClass X k) ^ (i + j) := by
  rw [← cls_powerOp_mul hX h, pow_add]
  ring

/-- `f^m = 0` for `m > k`. -/
theorem firstClass_pow_eq_zero {m : ℕ} (hm : k < m) :
    (cls 1 (firstClass X k) : HRing (WreathSquare X k)) ^ m = 0 := by
  rw [← cls_mono, mono_firstClass_eq_zero_of_lt X hm, map_zero]

/-- `P(a + b) = P(a) + P(b) + T(a × b)`, in total cohomology. -/
theorem cls_powerOp_add {j : ℕ} (a b : H X j) : cls (2 * j) (powerOp k (a + b)) =
    cls (2 * j) (powerOp k a) + cls (2 * j) (powerOp k b) +
      transferProd X k (crossRing (cls j a) (cls j b)) := by
  rw [powerOp_add, map_add, map_add, crossRing_cls (two_mul j).symm, transferProd_cls]

/-! ### The classes `T(b)` and `T'(b)` -/

/-- `T(b) P(a) = T(b (a × a))` and `T'(b) P(a) = T'(b (a × a))`. -/
theorem transferClass_mul_powerOp (e : Fin 2) (b : HRing (X × X)) {j : ℕ} (a : H X j) :
    transferClass X k e b * cls (2 * j) (powerOp k a) =
      transferClass X k e (b * crossRing (cls j a) (cls j a)) :=
  transferClass_mul e b (pullRing_mk_powerOp a)

/-- `T(v × w) P(a) = T(va × wa)` and `T'(v × w) P(a) = T'(va × wa)`. -/
theorem transferClass_crossRing_mul_powerOp (e : Fin 2) (v w : HRing X) {j : ℕ} (a : H X j) :
    transferClass X k e (crossRing v w) * cls (2 * j) (powerOp k a) =
      transferClass X k e (crossRing (v * cls j a) (w * cls j a)) := by
  rw [transferClass_mul_powerOp, crossRing_mul]

/-- `T(b) T(c) = T(b (c + τ^* c))` and `T'(b) T(c) = T'(b (c + τ^* c))` for `k ≥ 1`, where `τ`
interchanges the factors of `X × X`. -/
theorem transferClass_mul_transferProd (hk : 1 ≤ k) (e : Fin 2) (b c : HRing (X × X)) :
    transferClass X k e b * transferProd X k c =
      transferClass X k e (b * (c + pullRing .prodSwap c)) :=
  transferClass_mul e b ((pullRing_mk_transferClass hk 0 c).trans (coverClass_zero _))

/-- `T'(b) T'(c) = 0` for `k ≥ 1`. -/
theorem transferSphere_mul_transferSphere (hk : 1 ≤ k) (b c : HRing (X × X)) :
    transferSphere X k b * transferSphere X k c = 0 := by
  have hz : (cls k (sphereClass k) : HRing (Sphere k)) * cls k (sphereClass k) = 0 := by
    have := subsingleton_sphere_of_ne (k := k) (i := k + k) (by omega) (by omega)
    rw [cls_mul rfl, Subsingleton.elim (cup rfl (sphereClass k) (sphereClass k)) 0, map_zero]
  change transferRing _ (coverClass X k 1 b) * _ = 0
  rw [← transferRing_mul_pullRing, pullRing_mk_transferClass hk, coverClass_one, coverClass_one,
    mul_mul_mul_comm, ← map_mul (pullRing Cover.toSphere), hz, map_zero, mul_zero, map_zero]

/-- **The ideal of the classes `T(b) + T'(c)`** is the annihilator of `f`, for `k ≥ 1` and a space
`X` with finite dimensional cohomology groups. -/
theorem firstClass_mul_eq_zero_iff (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (x : HRing (WreathSquare X k)) : cls 1 (firstClass X k) * x = 0 ↔
      ∃ b c, transferProd X k b + transferSphere X k c = x := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (cls_w₁_mul_eq_zero_iff isQuotientCoveringMap_mk x).mp h
    let v := homogeneousBasis (X := X) fun p ↦ finBasis F (H X p)
    have hy : y ∈ Submodule.span F (Set.range (coverBasis hk hX v)) :=
      (coverBasis hk hX v).span_eq ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero, map_zero, add_zero]⟩
    | add y z _ _ hy hz =>
      have h1 (y) : cls 1 (firstClass X k) * transferRing isQuotientCoveringMap_mk y = 0 :=
        (cls_w₁_mul_eq_zero_iff isQuotientCoveringMap_mk _).mpr ⟨y, rfl⟩
      obtain ⟨b, c, hbc⟩ := hy (h1 y)
      obtain ⟨b', c', hbc'⟩ := hz (h1 z)
      refine ⟨b + b', c + c', ?_⟩
      rw [map_add, map_add, map_add, ← hbc, ← hbc', add_add_add_comm]
    | smul r y _ hy =>
      obtain ⟨b, c, hbc⟩ := hy ((cls_w₁_mul_eq_zero_iff isQuotientCoveringMap_mk _).mpr ⟨y, rfl⟩)
      refine ⟨r • b, r • c, ?_⟩
      rw [map_smul, map_smul, map_smul, ← hbc, smul_add]
    | mem y hy =>
      obtain ⟨⟨⟨i, j⟩, e⟩, rfl⟩ := hy
      rw [coverBasis_apply]
      fin_cases e
      · exact ⟨crossRing (v i) (v j), 0, by rw [map_zero, add_zero]; rfl⟩
      · exact ⟨0, crossRing (v i) (v j), by rw [map_zero, zero_add]; rfl⟩
  · rintro ⟨b, c, rfl⟩
    rw [mul_add, firstClass_mul_transferClass, firstClass_mul_transferClass, add_zero]

end TopComb.WreathSquare
