module

public import TopComb.CechBorel.SquaresDuality

/-!
# Chapter VII, Section 7: a theorem on involutions

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.7.1, Corollaries VII.7.2 and
VII.7.3, Theorem VII.7.4 and Corollaries VII.7.5 and VII.7.6 (pp. 405–408). An involution `T` on a
Hausdorff space `X` is an action by homeomorphisms of a group `G` of order two (`Nat.card G = 2`)
with the nontrivial element `T` (`T ≠ 1`); "finitistic" is `TopComb.Cech.Finitistic X`.

* `Ȟⁿ(X; ℤ₂)` is `Cech.cohomology PUnit X ∅ (Fp 2) n`, and `Ȟⁿ_G(X; ℤ₂)`, the book's
  `Ȟⁿ(X_G; ℤ₂)`, is `HG 2 G (∅ : Set X) n`, as in Section VII.1.
* `cupTwo h a b` is the product `a b ∈ Ȟⁿ(X; ℤ₂)` of classes of degrees `i`, `j`, `h : i + j = n`,
  and `pullTwo X T n` is the map `T^*` on `Ȟⁿ(X; ℤ₂)`.
* `toCech ∅ (Fp 2) n` is the restriction `i^* : Ȟⁿ_G(X; ℤ₂) → Ȟⁿ(X; ℤ₂)` to the fibre, and
  `fixedRestriction ∅ (Fp 2) n` is `j^* : Ȟⁿ_G(X; ℤ₂) → Ȟⁿ_G(F; ℤ₂)`.
* `F` is the fixed set, as a `G`-space `fixedSub G X`; its points are those of `fixedPoints G X`.
  `cechFixedRestriction G ∅ n` is the restriction `Ȟⁿ(X; ℤ₂) → Ȟⁿ(F; ℤ₂)`, `a ↦ a|F`.
* `t` is the generator of `H¹(BG; ℤ₂)`, the element that is not zero, and `classPow t k` is `tᵏ`.
  The element `tᵏ ⊗ x` of `Ȟ^*(BG; ℤ₂) ⊗ Ȟ^*(F; ℤ₂)`, read in `Ȟ^*_G(F; ℤ₂)`, is the product
  `act … (classPow t k) (fromBase … x)` of `tᵏ` and the image of `x` under the projection of
  `F_G = BG × F` to `F`.
* `Cech.sq ∅ i n (i + n) rfl` is the Steenrod square `Sqⁱ : Ȟⁿ → Ȟⁱ⁺ⁿ`.

The results:

* Theorem VII.7.1: `theorem_VII_7_1`.
* Corollary VII.7.2: `corollary_VII_7_2`.
* Corollary VII.7.3: `corollary_VII_7_3`.
* Theorem VII.7.4: `theorem_VII_7_4`.
* Corollary VII.7.5: `corollary_VII_7_5`.
* Corollary VII.7.6: `corollary_VII_7_6`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel Module
open scoped Pointwise

namespace CompactTransformationGroups

universe u

variable {G : Type} [Group G] (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

include hG hT in
/-- **Theorem VII.7.1** (p. 406). For involutions `T` on Hausdorff spaces `X` there is a natural map
`Q : Ȟⁿ(X; ℤ₂) → Ȟ²ⁿ_G(X; ℤ₂)`, not a homomorphism, such that `i^*Q(a) = a · T^*a ∈ Ȟ²ⁿ(X; ℤ₂)`
and `j^*Q(a) = ∑ᵢ tⁿ⁻ⁱ ⊗ Sqⁱ(a|F)`.

Natural means `f^*Q(a) = Q(f^*a)` for equivariant maps `f : X → Y`. The spaces need not be
paracompact. -/
theorem theorem_VII_7_1 {t : HBG.{u} 2 G 1} (ht : t ≠ 0) (n : ℕ) :
    ∃ Q : ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X],
        Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n → HG 2 G (∅ : Set X) (2 * n),
      (∀ (X Y : Type u) [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
        [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] (f : X → Y)
        (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
        (a : Cech.cohomology PUnit.{1} Y ∅ (Fp.{u} 2) n),
        (cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) (Set.empty_subset _)
            (CoeffHom.id (trivialCoeff G (Fp.{u} 2))) (2 * n)).hom (Q Y a) =
          Q X ((Cech.cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} 2) n hf (fun _ _ => rfl)
            (Set.empty_subset _)).hom a)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
        (a : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n),
        (toCech (G := G) (∅ : Set X) (Fp.{u} 2) (2 * n)).hom (Q X a) =
            cupTwo (two_mul n).symm a (pullTwo X T n a) ∧
          (fixedRestriction (G := G) (∅ : Set X) (Fp.{u} 2) (2 * n)).hom (Q X a) =
            ∑ i : Fin (n + 1), act Set.univ _ _ (show (n - i) + (i + n) = 2 * n by omega)
              (classPow t (n - i)) ((fromBase 2 _ fixedSub_smul (i + n)).hom
                ((Cech.sq _ i n (i + n) rfl).hom ((cechFixedRestriction G ∅ n).hom a))) :=
  ⟨fun _ _ _ _ _ => steenrodClass ∅ smul_empty_subset hG hT n (2 * n),
    fun _ _ _ _ _ _ _ _ _ _ _ hf hfe a => steenrodClass_naturality smul_empty_subset hG hT
      smul_empty_subset hf hfe (Set.empty_subset _) n (2 * n) a,
    fun _ _ _ _ _ a => ⟨toCech_steenrodClass smul_empty_subset hG hT (two_mul n).symm a,
      fixedRestriction_steenrodClass smul_empty_subset hG hT ht (two_mul n).symm a⟩⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]

include hG hT in
/-- **Corollary VII.7.2** (p. 406). For any `a ∈ Ȟⁿ(X; ℤ₂)` the element `a · T^*a` of
`Ȟ²ⁿ(X; ℤ₂)^G` is a permanent cocycle in the spectral sequence of `X_G → BG`: it is invariant under
`T^*`, and it lies in the image of `i^* : Ȟ²ⁿ_G(X; ℤ₂) → Ȟ²ⁿ(X; ℤ₂)`.

The statement is given without the spectral sequence: the image of the edge homomorphism `i^*`
consists of the permanent cocycles in `E₂^{0,2n} = Ȟ²ⁿ(X; ℤ₂)^G`. -/
theorem corollary_VII_7_2 {n : ℕ} (a : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n) :
    pullTwo X T (2 * n) (cupTwo (two_mul n).symm a (pullTwo X T n a)) =
        cupTwo (two_mul n).symm a (pullTwo X T n a) ∧
      cupTwo (two_mul n).symm a (pullTwo X T n a) ∈
        LinearMap.range (toCech (G := G) (∅ : Set X) (Fp.{u} 2) (2 * n)).hom := by
  have h := toCech_steenrodClass (X := X) smul_empty_subset hG hT (two_mul n).symm a
  refine ⟨?_, _, h⟩
  exact (congrArg _ h.symm).trans ((smulCohomologyMap_toCech smul_empty_subset T (2 * n) _).trans h)

variable [ParacompactSpace X] (hX : Finitistic X)

include hG hX in
/-- **Corollary VII.7.3** (p. 407). Suppose that `G = ℤ₂` acts on the finitistic space `X` and that
`X` is totally nonhomologous to zero in `X_G`. Then any class `a ∈ Ȟⁿ(X; ℤ₂)` with `a² ≠ 0`
restricts nontrivially to `F`. -/
theorem corollary_VII_7_3 (hTn : TotallyNonhomologous (G := G) 2 (∅ : Set X)) {n : ℕ}
    {a : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n} (ha : cupTwo (two_mul n).symm a a ≠ 0) :
    (cechFixedRestriction G ∅ n).hom a ≠ 0 :=
  restrict_ne_zero_of_totallyNonhomologous smul_empty_subset hG isClosed_empty hX hTn
    (two_mul n).symm ha

include hG hT hX

/-- **Theorem VII.7.4** (p. 407). Let `T` be an involution on the finitistic space `X`, and suppose
that `Ȟⁱ(X; ℤ₂) = 0` for `i > 2n` and that `T^*` is the identity on `Ȟ²ⁿ(X; ℤ₂)`. Suppose that
`a ∈ Ȟⁿ(X; ℤ₂)` is an element such that `a · T^*a ≠ 0`. Then the fixed point set `F` of `T` on `X`
is nonempty, and `a|F ∈ Ȟⁿ(F; ℤ₂)` is not zero. -/
theorem theorem_VII_7_4 {n : ℕ}
    (hn : ∀ i > 2 * n, Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) i))
    (hTn : pullTwo X T (2 * n) = LinearMap.id) {a : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n}
    (ha : cupTwo (two_mul n).symm a (pullTwo X T n a) ≠ 0) :
    (fixedPoints G X).Nonempty ∧ (cechFixedRestriction G ∅ n).hom a ≠ 0 := by
  have h := restrict_ne_zero_of_cup_smul_ne_zero smul_empty_subset hG hT isClosed_empty hX
    (two_mul n).symm hn (LinearMap.congr_fun hTn) ha
  exact ⟨nonempty_fixedPoints_of_ne_zero h, h⟩

/-- **The example in Theorem VII.7.4** (p. 407): `T^*` is the identity on `Ȟ²ⁿ(X; ℤ₂)` if this
group is isomorphic to `ℤ₂`. -/
theorem theorem_VII_7_4_example {n : ℕ}
    (hn : ∀ i > 2 * n, Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) i))
    (htop : finrank (ZMod 2) (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) (2 * n)) = 1)
    {a : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n}
    (ha : cupTwo (two_mul n).symm a (pullTwo X T n a) ≠ 0) :
    (fixedPoints G X).Nonempty ∧ (cechFixedRestriction G ∅ n).hom a ≠ 0 :=
  theorem_VII_7_4 hG hT hX hn
    (LinearMap.ext (eq_self_of_finrank_eq_one htop (injective_pullTwo hG T (2 * n)))) ha

/-- **Corollary VII.7.5** (p. 407). Let `T` be an involution on the finitistic space
`X ∼₂ Sⁿ × Sⁿ`, `n ≥ 1`, and suppose that `T^* ≠ 1` on `Ȟⁿ(X; ℤ₂)`. Then `F` is nonempty and
`F ∼₂ Sⁿ`.

`X ∼₂ Sⁿ × Sⁿ` is `IsCohomologySphereProduct (ZMod 2) X n n`: there are classes `a`, `b` of degree
`n` such that `1, a, b, a b` is a basis of the ring `Ȟ^*(X; ℤ₂)`, and `a² = 0 = b²`. -/
theorem corollary_VII_7_5 {n : ℕ} (hn : 0 < n) (hS : IsCohomologySphereProduct (ZMod 2) X n n)
    (hTn : pullTwo X T n ≠ LinearMap.id) :
    (fixedPoints G X).Nonempty ∧ IsModCohomologySphere 2 (fixedPoints G X) n :=
  isModCohomologySphere_fixedPoints_of_sphereProduct hG hT hX hn hS hTn

/-- **Corollary VII.7.6** (p. 408). Let `T` be an involution on the finitistic Poincaré duality
space `X` over `ℤ₂`, and suppose that the Euler characteristic `χ(X)` is odd. Then `F ≠ ∅`, the
formal dimension `N` of `X` is an even number `2n`, and the restriction
`Ȟⁿ(X; ℤ₂) → Ȟⁿ(F; ℤ₂)` is not zero.

`X` is a Poincaré duality space over `ℤ₂` of formal dimension `N` (p. 400) if the pair `(X, ∅)` is a
Poincaré duality pair, `IsPoincareDualityPair (ZMod 2) X ∅ N`: `Ȟ^*(X; ℤ₂)` is finitely generated,
`Ȟⁱ(X; ℤ₂) = 0` for `i > N`, `Ȟᴺ(X; ℤ₂) ≅ ℤ₂`, and the products
`Ȟⁱ(X; ℤ₂) ⊗ Ȟʲ(X; ℤ₂) → Ȟᴺ(X; ℤ₂)`, `i + j = N`, are nonsingular. -/
theorem corollary_VII_7_6 {N : ℕ} (hP : IsPoincareDualityPair (ZMod 2) X ∅ N)
    (hχ : Odd (gradedEulerChar (ZMod 2)
      fun j => (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) j : Type u))) :
    (fixedPoints G X).Nonempty ∧ ∃ n, N = 2 * n ∧ cechFixedRestriction G (∅ : Set X) n ≠ 0 := by
  obtain ⟨n, hn, a, ha⟩ := exists_restrict_ne_zero_of_odd_eulerChar hG hT hX hP hχ
  refine ⟨nonempty_fixedPoints_of_ne_zero ha, n, by omega, fun h => ha ?_⟩
  rw [h]
  rfl

end CompactTransformationGroups
