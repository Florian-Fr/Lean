module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.ProductMonomials
public import TopComb.Cohomology.CyclicCohomologyRing
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The mod `p` cohomology ring of `(Bℤ/p)ⁿ`

* `TopComb.exists_tensorExteriorEquiv`: if the powers `tᵏ` and the products `tᵏ s` of classes
  `t ∈ H²(X; K)` and `s ∈ H¹(X; K)` form a basis of `H*(X; K)`, and `2 ≠ 0` in the field `K`, then
  `H*(Xⁿ; K) ≅ K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]`;
* `TopComb.exists_mvPolynomialEquiv`: if `K` has characteristic two and the powers of
  `s ∈ H¹(X; K)` form a basis of `H*(X; K)`, then `H*(Xⁿ; K) ≅ K[s₁, …, sₙ]`;
* `TopComb.CyclicCohomologyRing.exists_powerRingEquiv_odd`,
  `TopComb.CyclicCohomologyRing.exists_powerRingEquiv_two`: the case `X = Bℤ/p`.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 4, p. 189.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Module
open scoped TensorProduct

namespace TopComb

/-! ### The sequence `1, s, t, t s, t², …` -/

section Sequence

variable {R S : Type*} [Ring R] [Ring S]

/-- The sequence `1, s, t, t s, t², t² s, …` in a ring. -/
def alternatingPow (t s : R) : ℕ → R
  | 0 => 1
  | 1 => s
  | k + 2 => t * alternatingPow t s k

/-- Ring maps preserve the sequence `1, s, t, t s, …`. -/
theorem map_alternatingPow {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (t s : R) :
    ∀ k, f (alternatingPow t s k) = alternatingPow (f t) (f s) k
  | 0 => map_one f
  | 1 => rfl
  | k + 2 => (map_mul f _ _).trans (congrArg (f t * ·) (map_alternatingPow f t s k))

/-- The product of a member of the sequence with a central element `t`. -/
theorem alternatingPow_mul_left {t s : R} (ht : ∀ x, x * t = t * x) (k : ℕ) :
    alternatingPow t s k * t = alternatingPow t s (k + 2) := ht _

/-- The product of a member of the sequence with `s`, for `s² = 0`. -/
theorem alternatingPow_mul_right {t s : R} (hs : s * s = 0) : ∀ k,
    alternatingPow t s k * s = alternatingPow t s (k + 1) ∨ alternatingPow t s k * s = 0
  | 0 => Or.inl (one_mul s)
  | 1 => Or.inr hs
  | k + 2 => by
    change t * alternatingPow t s k * s = t * alternatingPow t s (k + 1) ∨
      t * alternatingPow t s k * s = 0
    rw [mul_assoc]
    rcases alternatingPow_mul_right (t := t) hs k with h | h
    · exact Or.inl (congrArg (t * ·) h)
    · exact Or.inr (by rw [h, mul_zero])

/-- An element `r` that anticommutes with `s` commutes up to a scalar with the members of the
sequence. -/
theorem exists_alternatingPow_mul {K : Type*} [Field K] [Algebra K R] {t s r : R}
    (ht : ∀ x, x * t = t * x) (hs : s * r = -(r * s)) :
    ∀ k, ∃ c : K, alternatingPow t s k * r = c • (r * alternatingPow t s k)
  | 0 => ⟨1, by rw [one_smul]; exact (one_mul r).trans (mul_one r).symm⟩
  | 1 => ⟨-1, by rw [neg_one_smul]; exact hs⟩
  | k + 2 => by
    obtain ⟨c, hc⟩ := exists_alternatingPow_mul (K := K) ht hs k
    refine ⟨c, ?_⟩
    change t * alternatingPow t s k * r = c • (r * (t * alternatingPow t s k))
    rw [mul_assoc, hc, mul_smul_comm, ← mul_assoc, ← mul_assoc, ht r]

end Sequence

/-! ### The tensor product of a polynomial and an exterior algebra -/

section TensorAlgebra

variable (K : Type*) [Field K] (n : ℕ)

/-- The algebra `K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]`. -/
abbrev PolynomialTensorExterior : Type _ :=
  MvPolynomial (Fin n) K ⊗[K] ExteriorAlgebra K (Fin n → K)

variable {n}

/-- The generator `tᵢ` of `K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]`. -/
def polynomialGenerator (i : Fin n) : PolynomialTensorExterior K n := MvPolynomial.X i ⊗ₜ 1

/-- The generator `sᵢ` of `K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]`. -/
def exteriorGenerator (i : Fin n) : PolynomialTensorExterior K n :=
  1 ⊗ₜ ExteriorAlgebra.ι K (Pi.single i 1)

/-- The generators `tᵢ` are central. -/
theorem mul_polynomialGenerator (i : Fin n) (x : PolynomialTensorExterior K n) :
    x * polynomialGenerator K i = polynomialGenerator K i * x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [polynomialGenerator, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

/-- The squares of the generators `sᵢ` are zero. -/
theorem exteriorGenerator_mul_self (i : Fin n) :
    exteriorGenerator K i * exteriorGenerator K i = 0 := by
  rw [exteriorGenerator, Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.tmul_zero]

/-- The generators `sᵢ` anticommute. -/
theorem exteriorGenerator_mul_comm (i j : Fin n) :
    exteriorGenerator K i * exteriorGenerator K j =
      -(exteriorGenerator K j * exteriorGenerator K i) := by
  have h := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K)
    (Pi.single i 1 : Fin n → K) (Pi.single j 1))
  rw [exteriorGenerator, exteriorGenerator, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.tmul_neg]
  exact congrArg (_ ⊗ₜ[K] ·) h

/-- The elements `tᵢ` and `sᵢ` generate the algebra `K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]`. -/
theorem adjoin_generators : Algebra.adjoin K (Set.range
    (Sum.elim (polynomialGenerator K (n := n)) (exteriorGenerator K))) = ⊤ := by
  set A := Algebra.adjoin K (Set.range
    (Sum.elim (polynomialGenerator K (n := n)) (exteriorGenerator K))) with hA
  have h₁ : ∀ a : MvPolynomial (Fin n) K,
      Algebra.TensorProduct.includeLeft (S := K) (B := ExteriorAlgebra K (Fin n → K)) a ∈ A := by
    intro a
    have ha : a ∈ Algebra.adjoin K (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) :=
      MvPolynomial.adjoin_range_X (R := K) ▸ Algebra.mem_top
    change a ∈ A.comap (Algebra.TensorProduct.includeLeft (S := K)
      (B := ExteriorAlgebra K (Fin n → K)))
    refine Algebra.adjoin_le ?_ ha
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
  have h₂ : ∀ b : ExteriorAlgebra K (Fin n → K),
      Algebra.TensorProduct.includeRight (A := MvPolynomial (Fin n) K) b ∈ A := by
    intro b
    have hb : b ∈ Algebra.adjoin K (Set.range (ExteriorAlgebra.ι K (M := Fin n → K))) :=
      (CliffordAlgebra.adjoin_range_ι (Q := (0 : QuadraticForm K (Fin n → K)))) ▸ Algebra.mem_top
    change b ∈ A.comap (Algebra.TensorProduct.includeRight (A := MvPolynomial (Fin n) K))
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨v, rfl⟩
    rw [pi_eq_sum_univ' v, map_sum]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    have hi : ExteriorAlgebra.ι K (Pi.single i 1 : Fin n → K) ∈
        A.comap (Algebra.TensorProduct.includeRight (A := MvPolynomial (Fin n) K)) :=
      Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩
    exact Subalgebra.smul_mem _ hi _
  refine eq_top_iff.2 fun x _ ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have := mul_mem (h₁ a) (h₂ b)
    rwa [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

end TensorAlgebra

/-! ### The cohomology rings of powers -/

section PowerRing

variable {K : Type} [Field K]

/-- The map of a polynomial ring to a cohomology ring given by central classes. -/
def centralAeval {n : ℕ} {Y : TopCat.{0}} (τ : Fin n → CohomologyRing K Y)
    (hτ : ∀ i x, x * τ i = τ i * x) : MvPolynomial (Fin n) K →ₐ[K] CohomologyRing K Y :=
  (Subalgebra.center K (CohomologyRing K Y)).val.comp
    (MvPolynomial.aeval fun i ↦ ⟨τ i, Subalgebra.mem_center_iff.2 (hτ i)⟩)

/-- The map given by central classes on the variables. -/
theorem centralAeval_X {n : ℕ} {Y : TopCat.{0}} (τ : Fin n → CohomologyRing K Y)
    (hτ : ∀ i x, x * τ i = τ i * x) (i : Fin n) : centralAeval τ hτ (MvPolynomial.X i) = τ i :=
  congrArg Subtype.val (MvPolynomial.aeval_X _ i)

/-- The values of the map given by central classes are central. -/
theorem centralAeval_commute {n : ℕ} {Y : TopCat.{0}} (τ : Fin n → CohomologyRing K Y)
    (hτ : ∀ i x, x * τ i = τ i * x) (a : MvPolynomial (Fin n) K) (x : CohomologyRing K Y) :
    Commute (centralAeval τ hτ a) x :=
  (Subalgebra.mem_center_iff.1 (Subtype.property (MvPolynomial.aeval
    (fun i ↦ (⟨τ i, Subalgebra.mem_center_iff.2 (hτ i)⟩ :
      Subalgebra.center K (CohomologyRing K Y))) a)) x).symm

/-- Classes of degree one anticommute. -/
theorem cohomologyOf_one_mul_comm {Y : TopCat.{0}} (a b : CohomologyGroup K Y 1) :
    cohomologyOf 1 a * cohomologyOf 1 b = -(cohomologyOf 1 b * cohomologyOf 1 a) := by
  rw [of_mul_of_comm, mul_one, pow_one, neg_one_zsmul]

/-- For `2 ≠ 0` in `K` the squares of classes of degree one are zero. -/
theorem cohomologyOf_one_mul_self (h2 : (2 : K) ≠ 0) {Y : TopCat.{0}}
    (a : CohomologyGroup K Y 1) : cohomologyOf 1 a * cohomologyOf 1 a = 0 := by
  have h := cohomologyOf_one_mul_comm a a
  rw [eq_neg_iff_add_eq_zero, ← two_smul K] at h
  exact (smul_eq_zero.1 h).resolve_left h2

/-- The unit class is nonzero if some class is nonzero. -/
theorem cohomologyOne_ne_zero_of_ne_zero {Y : TopCat.{0}} {q : ℕ} {x : CohomologyGroup K Y q}
    (hx : x ≠ 0) : cohomologyOne (K := K) (X := Y) ≠ 0 := fun h ↦ hx <| by
  rw [← cohomologyCup_one_left (zero_add q) x, h, map_zero, LinearMap.zero_apply]

/-- The classes `1, s, t, t s, t², …` of degrees `0, 1, 2, …`. -/
def alternatingClass {Y : TopCat.{0}} (t : CohomologyGroup K Y 2) (s : CohomologyGroup K Y 1) :
    ∀ k, CohomologyGroup K Y k
  | 0 => cohomologyOne
  | 1 => s
  | k + 2 => cohomologyCup (add_comm 2 k) t (alternatingClass t s k)

/-- The classes `1, s, t, t s, …` in the cohomology ring. -/
theorem cohomologyOf_alternatingClass {Y : TopCat.{0}} (t : CohomologyGroup K Y 2)
    (s : CohomologyGroup K Y 1) : ∀ k, cohomologyOf k (alternatingClass t s k) =
      alternatingPow (cohomologyOf 2 t) (cohomologyOf 1 s) k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => (cohomologyOf_mul (add_comm 2 k) _ _).symm.trans
      (congrArg (cohomologyOf 2 t * ·) (cohomologyOf_alternatingClass t s k))

variable {X : Type} [TopologicalSpace X]

/-- **The cohomology ring of a power, odd case.** Let `K` be a field with `2 ≠ 0` and `X` a space
such that `Hᵏ(X; K)` is one-dimensional with the generator `tⁱ` for `k = 2i` and `tⁱ s` for
`k = 2i + 1`, where `t ∈ H²` and `s ∈ H¹`. Then
`K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ] ≅ H*(Xⁿ; K)` with `tᵢ ↦ pr_i^* t` and `sᵢ ↦ pr_i^* s`. -/
theorem exists_tensorExteriorEquiv (h2 : (2 : K) ≠ 0)
    (hX : ∀ p, finrank K (CohomologyGroup K (TopCat.of X) p) = 1)
    (t : CohomologyGroup K (TopCat.of X) 2) (s : CohomologyGroup K (TopCat.of X) 1)
    (hts : ∀ k, alternatingClass t s k ≠ 0) (n : ℕ) :
    ∃ e : PolynomialTensorExterior K n ≃ₐ[K] CohomologyRing K (TopCat.of (Fin n → X)),
      (∀ i, e (polynomialGenerator K i) =
        cohomologyOf 2 (cohomologyMap (TopCat.ofHom (powerProj X i)) 2 t)) ∧
      ∀ i, e (exteriorGenerator K i) =
        cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj X i)) 1 s) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_power hX _ hts n
  let τ : Fin n → CohomologyRing K (TopCat.of (Fin n → X)) := fun i ↦
    cohomologyOf 2 (cohomologyMap (TopCat.ofHom (powerProj X i)) 2 t)
  have hτ : ∀ i x, x * τ i = τ i * x := fun i x ↦ commute_of_even even_two _ x
  let σ : (Fin n → K) →ₗ[K] CohomologyGroup K (TopCat.of (Fin n → X)) 1 :=
    Fintype.linearCombination K fun i ↦ cohomologyMap (TopCat.ofHom (powerProj X i)) 1 s
  let g : ExteriorAlgebra K (Fin n → K) →ₐ[K] CohomologyRing K (TopCat.of (Fin n → X)) :=
    ExteriorAlgebra.lift K ⟨cohomologyOf 1 ∘ₗ σ, fun m ↦ cohomologyOf_one_mul_self h2 (σ m)⟩
  let f : PolynomialTensorExterior K n →ₐ[K] CohomologyRing K (TopCat.of (Fin n → X)) :=
    Algebra.TensorProduct.lift (centralAeval τ hτ) g
      fun a y ↦ centralAeval_commute τ hτ a (g y)
  have hf₁ : ∀ i, f (polynomialGenerator K i) = τ i := fun i ↦ by
    change centralAeval τ hτ (MvPolynomial.X i) * g 1 = τ i
    rw [map_one, mul_one, centralAeval_X]
  have hf₂ : ∀ i, f (exteriorGenerator K i) =
      cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj X i)) 1 s) := fun i ↦ by
    change centralAeval τ hτ 1 * g (ExteriorAlgebra.ι K (Pi.single i 1)) = _
    rw [map_one, one_mul, ExteriorAlgebra.lift_ι_apply]
    change cohomologyOf 1 (σ (Pi.single i 1)) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
  let v : Fin n → ℕ → PolynomialTensorExterior K n := fun i ↦
    alternatingPow (polynomialGenerator K i) (exteriorGenerator K i)
  have hv : ∀ d, b d = f (orderedMonomial v d) := fun d ↦ by
    rw [hb, map_orderedMonomial]
    refine congrArg (fun u : Fin n → ℕ → CohomologyRing K (TopCat.of (Fin n → X)) ↦
      orderedMonomial u d) (funext fun i ↦ funext fun k ↦ ?_)
    rw [map_alternatingPow, hf₁, hf₂, cohomologyOf_alternatingClass, map_alternatingPow,
      cohomologyRingMap_of, cohomologyRingMap_of]
  have hbij : Function.Bijective f := by
    refine bijective_of_orderedMonomial f v (fun _ ↦ rfl) _ (adjoin_generators K) ?_ b hv
    rintro (i | i) x hx
    · refine span_orderedMonomial_mul_mem v i _ (fun k ↦ ?_) (fun j _ k ↦ ⟨1, ?_⟩) hx
      · rw [Sum.elim_inl, alternatingPow_mul_left (mul_polynomialGenerator K i)]
        exact Submodule.subset_span ⟨k + 2, rfl⟩
      · rw [one_smul, Sum.elim_inl, mul_polynomialGenerator]
    · refine span_orderedMonomial_mul_mem v i _ (fun k ↦ ?_) (fun j _ k ↦ ?_) hx
      · rw [Sum.elim_inr]
        rcases alternatingPow_mul_right (t := polynomialGenerator K i)
          (exteriorGenerator_mul_self K i) k with h | h
        · rw [h]
          exact Submodule.subset_span ⟨k + 1, rfl⟩
        · rw [h]
          exact zero_mem _
      · exact exists_alternatingPow_mul (mul_polynomialGenerator K j)
          (exteriorGenerator_mul_comm K j i) k
  exact ⟨AlgEquiv.ofBijective f hbij, hf₁, hf₂⟩

/-- The powers of a class of degree one. -/
def classPow {Y : TopCat.{0}} (s : CohomologyGroup K Y 1) : ∀ k, CohomologyGroup K Y k
  | 0 => cohomologyOne
  | k + 1 => cohomologyCup (add_comm 1 k) s (classPow s k)

/-- The powers of a class of degree one in the cohomology ring. -/
theorem cohomologyOf_classPow {Y : TopCat.{0}} (s : CohomologyGroup K Y 1) :
    ∀ k, cohomologyOf k (classPow s k) = cohomologyOf 1 s ^ k
  | 0 => (pow_zero _).symm
  | k + 1 => (cohomologyOf_mul (add_comm 1 k) _ _).symm.trans
      ((congrArg (cohomologyOf 1 s * ·) (cohomologyOf_classPow s k)).trans (pow_succ' _ _).symm)

/-- In characteristic two classes of degree one are central. -/
theorem mul_cohomologyOf_one_of_two (h2 : (2 : K) = 0) {Y : TopCat.{0}}
    (a : CohomologyGroup K Y 1) (x : CohomologyRing K Y) :
    x * cohomologyOf 1 a = cohomologyOf 1 a * x := by
  have hn : ∀ y : CohomologyRing K Y, -y = y := fun y ↦ by
    rw [neg_eq_iff_add_eq_zero, ← two_smul K, h2, zero_smul]
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | of q b =>
    change cohomologyOf q b * cohomologyOf 1 a = cohomologyOf 1 a * cohomologyOf q b
    rw [of_mul_of_comm]
    rcases neg_one_pow_eq_or ℤ (1 * q) with h | h
    · rw [h, one_smul]
    · rw [h, neg_one_zsmul, hn]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

/-- **The cohomology ring of a power, characteristic two.** Let `K` be a field with `2 = 0` and `X`
a space such that `Hᵏ(X; K)` is one-dimensional with the generator `sᵏ`, where `s ∈ H¹`. Then
`K[s₁, …, sₙ] ≅ H*(Xⁿ; K)` with `sᵢ ↦ pr_i^* s`. -/
theorem exists_mvPolynomialEquiv (h2 : (2 : K) = 0)
    (hX : ∀ p, finrank K (CohomologyGroup K (TopCat.of X) p) = 1)
    (s : CohomologyGroup K (TopCat.of X) 1) (hs : ∀ k, classPow s k ≠ 0) (n : ℕ) :
    ∃ e : MvPolynomial (Fin n) K ≃ₐ[K] CohomologyRing K (TopCat.of (Fin n → X)),
      ∀ i, e (MvPolynomial.X i) =
        cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj X i)) 1 s) := by
  obtain ⟨b, hb⟩ := exists_basis_power hX _ hs n
  let σ : Fin n → CohomologyRing K (TopCat.of (Fin n → X)) := fun i ↦
    cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj X i)) 1 s)
  have hσ : ∀ i x, x * σ i = σ i * x := fun i x ↦ mul_cohomologyOf_one_of_two h2 _ x
  let v : Fin n → ℕ → MvPolynomial (Fin n) K := fun i k ↦ MvPolynomial.X i ^ k
  have hv : ∀ d, b d = centralAeval σ hσ (orderedMonomial v d) := fun d ↦ by
    rw [hb, map_orderedMonomial]
    refine congrArg (fun u : Fin n → ℕ → CohomologyRing K (TopCat.of (Fin n → X)) ↦
      orderedMonomial u d) (funext fun i ↦ funext fun k ↦ ?_)
    rw [map_pow, centralAeval_X, cohomologyOf_classPow, map_pow, cohomologyRingMap_of]
  refine ⟨AlgEquiv.ofBijective (centralAeval σ hσ) (bijective_of_orderedMonomial _ v
    (fun _ ↦ pow_zero _) MvPolynomial.X MvPolynomial.adjoin_range_X (fun i x hx ↦ ?_) b hv),
    fun i ↦ centralAeval_X σ hσ i⟩
  refine span_orderedMonomial_mul_mem v i _ (fun k ↦ ?_) (fun j _ k ↦ ⟨1, ?_⟩) hx
  · rw [← pow_succ]
    exact Submodule.subset_span ⟨k + 1, rfl⟩
  · rw [one_smul, mul_comm]

end PowerRing

/-! ### The powers of `Bℤ/p` -/

namespace CyclicCohomologyRing

variable (p : ℕ) [Fact p.Prime]

/-- The classes `1, s, t, t s, …` of `Bℤ/p` are nonzero for nonzero `t ∈ H²` and `s ∈ H¹`. -/
theorem alternatingClass_ne_zero {t : CohomologyGroup (ZMod p) (BZ p) 2} (ht : t ≠ 0)
    {s : CohomologyGroup (ZMod p) (BZ p) 1} (hs : s ≠ 0) : ∀ k, alternatingClass t s k ≠ 0
  | 0 => cohomologyOne_ne_zero_of_ne_zero ht
  | 1 => hs
  | k + 2 => fun h ↦ alternatingClass_ne_zero ht hs k
      ((bijective_cup_of_ne_zero_two p ht (add_comm 2 k)).1 (h.trans (map_zero _).symm))

/-- The powers of the nonzero class `s ∈ H¹(Bℤ/2; ℤ/2)` are nonzero. -/
theorem classPow_ne_zero {s : CohomologyGroup (ZMod 2) (BZ 2) 1} (hs : s ≠ 0) :
    ∀ k, classPow s k ≠ 0
  | 0 => cohomologyOne_ne_zero_of_ne_zero hs
  | k + 1 => fun h ↦ classPow_ne_zero hs k
      ((bijective_cup_of_ne_zero_one hs (add_comm 1 k)).1 (h.trans (map_zero _).symm))

/-- **The mod `p` cohomology ring of `(Bℤ/p)ⁿ` for an odd prime `p`**: it is
`ℤ/p[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]` with `tᵢ = pr_i^* t` and `sᵢ = pr_i^* s`, for all nonzero
`t ∈ H²(Bℤ/p; ℤ/p)` and `s ∈ H¹(Bℤ/p; ℤ/p)`. -/
theorem exists_powerRingEquiv_odd (hp : p ≠ 2) {t : CohomologyGroup (ZMod p) (BZ p) 2}
    (ht : t ≠ 0) {s : CohomologyGroup (ZMod p) (BZ p) 1} (hs : s ≠ 0) (n : ℕ) :
    ∃ e : PolynomialTensorExterior (ZMod p) n ≃ₐ[ZMod p] CohomologyRing (ZMod p)
        (TopCat.of (Fin n → classifyingSpace (Multiplicative (ZMod p)))),
      (∀ i, e (polynomialGenerator (ZMod p) i) =
        cohomologyOf 2 (cohomologyMap (TopCat.ofHom (powerProj _ i)) 2 t)) ∧
      ∀ i, e (exteriorGenerator (ZMod p) i) =
        cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj _ i)) 1 s) := by
  refine exists_tensorExteriorEquiv (fun h ↦ ?_) (finrank_coh p) t s
    (alternatingClass_ne_zero p ht hs) n
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h1
  · exact (Fact.out : p.Prime).one_lt.ne' h1
  · exact hp h1

/-- **The mod `2` cohomology ring of `(Bℤ/2)ⁿ`**: it is `ℤ/2[s₁, …, sₙ]` with `sᵢ = pr_i^* s` for
the nonzero class `s ∈ H¹(Bℤ/2; ℤ/2)`. -/
theorem exists_powerRingEquiv_two {s : CohomologyGroup (ZMod 2) (BZ 2) 1} (hs : s ≠ 0) (n : ℕ) :
    ∃ e : MvPolynomial (Fin n) (ZMod 2) ≃ₐ[ZMod 2] CohomologyRing (ZMod 2)
        (TopCat.of (Fin n → classifyingSpace (Multiplicative (ZMod 2)))),
      ∀ i, e (MvPolynomial.X i) =
        cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj _ i)) 1 s) :=
  exists_mvPolynomialEquiv (by decide) (finrank_coh 2) s (classPow_ne_zero hs) n

end CyclicCohomologyRing

end TopComb
