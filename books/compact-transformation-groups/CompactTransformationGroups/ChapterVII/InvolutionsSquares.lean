module

public import TopComb.CechBorel.InvolutionSquaresPairs
public import TopComb.CechBorel.InvolutionSquaresProducts
public import TopComb.CechBorel.InvolutionSquaresMaps

/-!
# Chapter VII, Sections 8 and 11: involutions and Steenrod squares

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.8.2 (p. 412) and Theorems
VII.11.1–VII.11.4 (pp. 425–428). An involution on a space `X` is an action by homeomorphisms of a
group `G` of order two (`Nat.card G = 2`) with fixed set `F = fixedPoints G X`; "finitistic" is
`TopComb.Cech.Finitistic X`.

* `PairGroup (ZMod 2) X A n` is the Čech group `Ȟⁿ(X, A; ℤ₂)`, and `Cech.sq A k n m h` is the
  Steenrod square `Sqᵏ : Ȟⁿ(X, A; ℤ₂) → Ȟᵐ(X, A; ℤ₂)`, `h : k + n = m`.
* `IsCohomologySphereProduct (ZMod 2) X n m` is `X ∼₂ Sⁿ × Sᵐ`, and
  `IsCohomologyProjectiveSum (ZMod 2) F q` is `F ∼₂ P²(q) # −P²(q)`, as in Theorem VII.8.1.
* `UnitSphere N` is the unit sphere `Sᴺ⁻¹` of `ℝᴺ`, `flipSphere u` is the involution
  `T_u = diag(−I_u, I)` on it, and `fixedInclusion h`, `h : u + e = N`, is the inclusion of the
  fixed set `F(T_u, Sᴺ⁻¹) ≈ Sᵉ⁻¹`.
* `MapCone φ` is the mapping cone of `φ`.
* The conditions on the class `[φ]` in the stable stem of dimension `k - 1`, `k = 2, 4, 8`, are
  expressed by the condition that `Sqᵏ` is nonzero on the mapping cone of `φ : Sᵐ⁺ᵏ⁻¹ → Sᵐ`. This is
  the property of `φ` that the book uses: for `k = 2` it corresponds to `0 ≠ [φ] ∈ π₁ˢ`, and for
  `k = 4, 8` to `[φ]` being an odd multiple of a generator of `π₃ˢ ≈ ℤ₂₄`, `π₇ˢ ≈ ℤ₂₄₀`. These
  computations of stable stems are not part of the statements.

The results:

* Theorem VII.8.2: `theorem_VII_8_2`.
* Theorem VII.11.1: `theorem_VII_11_1`, and `theorem_VII_11_1_remark` for the last sentence.
* The fixed set of `T_u`: `fixedPoints_flipSphere`.
* Theorem VII.11.2: `theorem_VII_11_2`.
* Theorem VII.11.3: `theorem_VII_11_3`.
* Theorem VII.11.4: `theorem_VII_11_4`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel Module Set
open scoped Pointwise

namespace CompactTransformationGroups

universe u

section Involutions

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)

include hG hX

/-- **Theorem VII.8.2** (p. 412). Suppose that `ℤ₂` acts on the finitistic space `X ∼₂ Sⁿ × Sᵐ`,
`n ≤ m`, and assume that `F ∼₂ P²(q) # −P²(q)`. If `Sqⁿ : Ȟᵐ(X; ℤ₂) → Ȟᵐ⁺ⁿ(X; ℤ₂)` is trivial, then
`q ≤ n < 2 q ≤ m`, and if, on the other hand, it is nontrivial, then `n < m` and `n = q` or
`n = 2 q`.

The remark of the book that `q` is `1`, `2`, `4` or `8` is not used. -/
theorem theorem_VII_8_2 {n m q : ℕ} (hnm : n ≤ m) (h : IsCohomologySphereProduct (ZMod 2) X n m)
    (hF : IsCohomologyProjectiveSum (ZMod 2) (fixedPoints G X) q) :
    (Cech.sq (∅ : Set X) n m (n + m) rfl = 0 → q ≤ n ∧ n < 2 * q ∧ 2 * q ≤ m) ∧
      (Cech.sq (∅ : Set X) n m (n + m) rfl ≠ 0 → n < m ∧ (n = q ∨ n = 2 * q)) :=
  involution_projectiveSum hG hX h hF hnm

variable {x : X} (hx : x ∈ fixedPoints G X) {n k : ℕ}
  (hr : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) X {x} i) =
    if i = n ∨ i = n + k then 1 else 0)
  (hS : Cech.sq ({x} : Set X) k n (n + k) (Nat.add_comm k n) ≠ 0)

include hx hr hS

/-- **Theorem VII.11.1** (p. 425). Suppose that `T` is an involution on the finitistic space `X`
with fixed set `F`. Let `x ∈ F` and assume that `Ȟⁱ(X, x; ℤ₂)` is `ℤ₂` for `i = n, n + k` and `0`
otherwise, and that `Sqᵏ : Ȟⁿ(X, x; ℤ₂) → Ȟⁿ⁺ᵏ(X, x; ℤ₂)` is nontrivial. Suppose that
`Ȟⁱ(F, x; ℤ₂)` is `ℤ₂` for `i = q, q + r` and `0` otherwise, and that `k ≠ r`. Then `q + r ≤ n`. If
`r < k` then `2 r = k` and `Sqʳ : Ȟ^q(F, x; ℤ₂) → Ȟ^{q+r}(F, x; ℤ₂)` is nontrivial. If `r > k`, then
`r = k + 2 k i` for some integer `i > 0`. -/
theorem theorem_VII_11_1 {q r : ℕ}
    (hF : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) (fixedPoints G X) {⟨x, hx⟩} i) =
      if i = q ∨ i = q + r then 1 else 0) (hkr : k ≠ r) :
    q + r ≤ n ∧
      (r < k → 2 * r = k ∧ Cech.sq ({⟨x, hx⟩} : Set (fixedPoints G X)) r q (q + r)
        (Nat.add_comm r q) ≠ 0) ∧
      (k < r → ∃ i, 0 < i ∧ r = k + 2 * k * i) := by
  have hA' : ∀ g : G, g • ({x} : Set X) ⊆ {x} := fun g => by
    rw [Set.smul_set_singleton, hx g]
  have h : (Subtype.val ⁻¹' {x} : Set (fixedPoints G X)) = {⟨x, hx⟩} :=
    Set.ext fun y => (Subtype.ext_iff (a1 := y) (a2 := ⟨x, hx⟩)).symm
  rw [← h] at hF ⊢
  exact involution_square_pair hG hX isClosed_singleton hA' hr hS hF hkr

/-- **Theorem VII.11.1, last sentence** (p. 426). In the situation of Theorem VII.11.1 with `k > 0`,
the possibility that `r = 0` and `Ȟ^q(F, x; ℤ₂) ≈ ℤ₂ ⊕ ℤ₂` is also excluded: the groups
`Ȟⁱ(F, x; ℤ₂)` are not concentrated in one degree `q`, whatever the group in this degree is. -/
theorem theorem_VII_11_1_remark (hk : 0 < k) (q : ℕ) :
    ¬ ∀ i, i ≠ q → Subsingleton (PairGroup (ZMod 2) (fixedPoints G X) {⟨x, hx⟩} i) := by
  have hA' : ∀ g : G, g • ({x} : Set X) ⊆ {x} := fun g => by
    rw [Set.smul_set_singleton, hx g]
  have h : (Subtype.val ⁻¹' {x} : Set (fixedPoints G X)) = {⟨x, hx⟩} :=
    Set.ext fun y => (Subtype.ext_iff (a1 := y) (a2 := ⟨x, hx⟩)).symm
  rw [← h]
  exact not_involution_square_single hG hX isClosed_singleton hA' hr hS hk q

end Involutions

section Maps

/-- **The fixed set of `T_u`** (p. 427): `F(T_u, Sᴺ⁻¹) ≈ Sᵉ⁻¹` for `u + e = N`; the inclusion of the
unit sphere of the last `e` coordinates is an embedding onto the fixed set of `T_u`. -/
theorem fixedPoints_flipSphere {N u e : ℕ} (h : u + e = N) :
    Topology.IsClosedEmbedding (fixedInclusion h) ∧
      range (fixedInclusion h) = {x | flipSphere u x = x} :=
  ⟨(fixedInclusion h).continuous.isClosedEmbedding (fixedInclusion_injective h),
    Set.ext fun _ => mem_range_fixedInclusion h⟩

variable {m u w : ℕ}

/-- **Theorem VII.11.2** (p. 427). Let `φ : (Sᵐ⁺¹, T_u) → (Sᵐ, T_w)` be equivariant and suppose that
`Sq²` is nonzero on `Ȟᵐ` of the mapping cone of `φ` (in the book: `0 ≠ [φ] ∈ π₁ˢ`). Then either
`u - w ≡ 0 (mod 4)` or `u - w = 1`. In the latter case the restriction `φ^G : Sᵐ⁻ʷ → Sᵐ⁻ʷ` to the
fixed point sets has degree congruent to `2` modulo `4`. Moreover, if `u ≠ w`, then `u ≥ 2`.

Here `d = m - w`, and the degree of `φ^G = ψ` is the integer `D` by which `ψ^*` acts on
`Ȟᵈ(Sᵈ; ℤ)`. -/
theorem theorem_VII_11_2 (hu : u ≤ m + 2) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 2), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) 2 m (m + 2) (Nat.add_comm 2 m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 4] ∨ u = w + 1 ∧ ∃ (d : ℕ) (hu' : u + (d + 1) = m + 2)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 1), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧ ∃ D : ℤ, D ≡ 2 [ZMOD 4] ∧
        ∀ x : Cech.cohomology PUnit.{1} (UnitSphere (d + 1)) ∅ intCoeff.{0} d,
          (Cech.cohomologyMap .rel intCoeff.{0} d ψ.continuous (punit_equivariant ψ)
            (empty_subset _)).hom x = D • x) ∧ (u ≠ w → 2 ≤ u) :=
  involution_sphereMap_two hu hw φ hφ hSq

/-- **Theorem VII.11.3** (p. 428). Let `φ : (Sᵐ⁺³, T_u) → (Sᵐ, T_w)` be equivariant and suppose that
`Sq⁴` is nonzero on `Ȟᵐ` of the mapping cone of `φ` (in the book: `[φ] ∈ π₃ˢ ≈ ℤ₂₄` is an odd
multiple of a generator). Then either `u - w ≡ 0 (mod 8)` or `u - w = 2`. In the latter case `Sq²`
is nonzero on `Ȟᵈ`, `d = m - w`, of the mapping cone of the restriction `φ^G : Sᵈ⁺¹ → Sᵈ` to the
fixed point sets (in the book: `0 ≠ [φ^G] ∈ π₁ˢ ≈ ℤ₂`). Moreover, if `u ≠ w`, then `u ≥ 4`. -/
theorem theorem_VII_11_3 (hu : u ≤ m + 4) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 4), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) 4 m (m + 4) (Nat.add_comm 4 m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 8] ∨ u = w + 2 ∧ ∃ (d : ℕ) (hu' : u + (d + 2) = m + 4)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 2), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) 2 d (d + 2) (Nat.add_comm 2 d) ≠ 0) ∧ (u ≠ w → 4 ≤ u) :=
  involution_sphereMap_four hu hw φ hφ hSq

/-- **Theorem VII.11.4** (p. 428). Let `φ : (Sᵐ⁺⁷, T_u) → (Sᵐ, T_w)` be equivariant and suppose that
`Sq⁸` is nonzero on `Ȟᵐ` of the mapping cone of `φ` (in the book: `[φ] ∈ π₇ˢ ≈ ℤ₂₄₀` is an odd
multiple of a generator). Then either `u - w ≡ 0 (mod 16)` or `u - w = 4`. In the latter case `Sq⁴`
is nonzero on `Ȟᵈ`, `d = m - w`, of the mapping cone of the restriction `φ^G : Sᵈ⁺³ → Sᵈ` to the
fixed point sets (in the book: `[φ^G] ∈ π₃ˢ ≈ ℤ₂₄` is an odd multiple of a generator). Moreover, if
`u ≠ w`, then `u ≥ 8`. -/
theorem theorem_VII_11_4 (hu : u ≤ m + 8) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 8), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) 8 m (m + 8) (Nat.add_comm 8 m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 16] ∨ u = w + 4 ∧ ∃ (d : ℕ) (hu' : u + (d + 4) = m + 8)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 4), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) 4 d (d + 4) (Nat.add_comm 4 d) ≠ 0) ∧ (u ≠ w → 8 ≤ u) :=
  involution_sphereMap_eight hu hw φ hφ hSq

end Maps

end CompactTransformationGroups
