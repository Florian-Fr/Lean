module

public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic
public import TopComb.LoopHomology.PointCross

@[expose] public section

/-!
# Powers in the Pontryagin algebra of a topological monoid

Let `M` be a topological monoid and `R` a commutative ring.

* `pontryagin p q n h`: the Pontryagin product `H_p(M; R) × H_q(M; R) → Hₙ(M; R)`, `p + q = n`;
  it is associative (`pontryagin_assoc`), and the class of `1 ∈ M` is a two-sided unit
  (`one_pontryagin`, `pontryagin_one`).
* `pontryaginPow x j ∈ H_{kj}(M; R)`: the powers of a class `x ∈ H_k(M; R)`, with
  `xⁱ xʲ = xⁱ⁺ʲ` (`pontryaginPow_mul_pontryaginPow`).
* `IsFreeGenerator x`: the right multiplication by `x` is a bijection `H_m(M; R) → H_{m+k}(M; R)`
  for all `m`, and `Hₙ(M; R) = 0` for `0 < n < k`. If `M` is path connected, then `H_{kj}(M; R)`
  is free on `xʲ` (`IsFreeGenerator.bijective_smul_pow`) and the homology vanishes in the degrees
  that are not divisible by `k` (`IsFreeGenerator.subsingleton`): the homology of `M` is the
  polynomial algebra `R[x]`.
* `IsFreeGenerator.of_bijective`: in this case every basis of `H_k(M; R)` has the same property.
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open TopCat (singularHomologyCrossBilinear pontryaginMul)
open ContinuousMap (singularHomologyMap)
open scoped TensorProduct

universe u

namespace TopComb.LoopHomology

variable {R : Type u} [CommRing R] {M : Type u} [TopologicalSpace M] [Monoid M] [ContinuousMul M]

/-- The Pontryagin product `H_p(M; R) × H_q(M; R) → Hₙ(M; R)`, `p + q = n`. -/
def pontryagin (p q n : ℕ) (h : p + q = n) :
    Homol R M p →ₗ[R] Homol R M q →ₗ[R] Homol R M n :=
  pontryaginMul R (TopCat.of M) p q n h

/-- The product of two families of elements of `M`. -/
def mulFamily {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, M))
    (g : C(B, M)) : C(A × B, M) := ⟨fun q ↦ f q.1 * g q.2, by fun_prop⟩

/-- The product `f_* a · g_* c` is the image of `a × c` under `(s, t) ↦ f s · g t`. -/
theorem pontryagin_map_map {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, M))
    (g : C(B, M)) {p q n : ℕ} (h : p + q = n) (a : Homol R A p) (c : Homol R B q) :
    pontryagin p q n h (singularHomologyMap R p f a) (singularHomologyMap R q g c) =
      singularHomologyMap R n (mulFamily f g)
        (singularHomologyCrossBilinear R (TopCat.of A) (TopCat.of B) p q n h a c) := by
  refine (TopCat.pontryaginMul_map_map (k := R) (G := TopCat.of M) (TopCat.ofHom f)
    (TopCat.ofHom g) p q n h a c).trans ?_
  rw [TopCat.singularHomologyCrossBilinear_apply]
  rfl

theorem pontryagin_assoc {p q r pq qr n : ℕ} (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n) (a : Homol R M p) (b : Homol R M q) (c : Homol R M r) :
    pontryagin pq r n hn (pontryagin p q pq hpq a b) c =
      pontryagin p qr n hn' a (pontryagin q r qr hqr b c) :=
  TopCat.pontryaginMul_assoc (G := TopCat.of M) p q r pq qr n hpq hqr hn hn' a b c

/-- The class of `1 ∈ M` is a right unit. -/
theorem pontryagin_one {n : ℕ} (a : Homol R M n) :
    pontryagin n 0 n rfl a (pointClass R (1 : M)) = a := by
  let c : C(PUnit.{u + 1}, M) := ContinuousMap.const _ 1
  have h := pontryagin_map_map (R := R) (ContinuousMap.id M) c (add_zero n) a
    (pointClass R PUnit.unit)
  rw [ContinuousMap.singularHomologyMap_id, singularHomologyMap_pointClass] at h
  refine h.trans ?_
  rw [show mulFamily (ContinuousMap.id M) c = ContinuousMap.fst from
    ContinuousMap.ext fun q ↦ mul_one q.1]
  exact singularHomologyMap_fst_cross_pointClass _ a

/-- The class of `1 ∈ M` is a left unit. -/
theorem one_pontryagin {n : ℕ} (a : Homol R M n) :
    pontryagin 0 n n (zero_add n) (pointClass R (1 : M)) a = a := by
  let c : C(PUnit.{u + 1}, M) := ContinuousMap.const _ 1
  have h := pontryagin_map_map (R := R) c (ContinuousMap.id M) (zero_add n)
    (pointClass R PUnit.unit) a
  rw [ContinuousMap.singularHomologyMap_id, singularHomologyMap_pointClass] at h
  refine h.trans ?_
  rw [show mulFamily c (ContinuousMap.id M) = ContinuousMap.snd from
    ContinuousMap.ext fun q ↦ one_mul q.2]
  exact singularHomologyMap_snd_pointClass_cross _ a

/-! ### Powers -/

/-- The power `xʲ ∈ H_{kj}(M; R)` of a class `x ∈ H_k(M; R)`. -/
def pontryaginPow {k : ℕ} (x : Homol R M k) : ∀ j : ℕ, Homol R M (k * j)
  | 0 => pointClass R (1 : M)
  | j + 1 => pontryagin (k * j) k (k * (j + 1)) rfl (pontryaginPow x j) x

@[simp] theorem pontryaginPow_zero {k : ℕ} (x : Homol R M k) :
    pontryaginPow x 0 = pointClass R (1 : M) := rfl

theorem pontryaginPow_succ {k : ℕ} (x : Homol R M k) (j : ℕ) :
    pontryaginPow x (j + 1) =
      pontryagin (k * j) k (k * (j + 1)) rfl (pontryaginPow x j) x := rfl

/-- The product `xⁱ xʲ = xⁱ⁺ʲ`. -/
theorem pontryaginPow_mul_pontryaginPow {k : ℕ} (x : Homol R M k) (i j : ℕ) :
    pontryagin (k * i) (k * j) (k * (i + j)) (Nat.mul_add k i j).symm (pontryaginPow x i)
      (pontryaginPow x j) = pontryaginPow x (i + j) := by
  induction j with
  | zero => exact pontryagin_one _
  | succ j ih =>
    rw [pontryaginPow_succ x j]
    refine (pontryagin_assoc (Nat.mul_add k i j).symm rfl rfl _ _ _ _).symm.trans ?_
    rw [ih]
    rfl

/-! ### Free generators -/

/-- The right multiplication by `x ∈ H_k(M; R)` is a bijection `H_m(M; R) → H_{m+k}(M; R)` for all
`m`, and the homology of `M` vanishes in the degrees `0 < n < k`. -/
structure IsFreeGenerator {k : ℕ} (x : Homol R M k) : Prop where
  /-- The degree of `x` is positive. -/
  ne_zero : k ≠ 0
  /-- Right multiplication by `x` is bijective. -/
  bijective_mul : ∀ m, Function.Bijective fun a : Homol R M m ↦ pontryagin m k (m + k) rfl a x
  /-- The homology vanishes in the degrees between `0` and `k`. -/
  subsingleton_of_lt : ∀ n, n ≠ 0 → n < k → Subsingleton (Homol R M n)

namespace IsFreeGenerator

variable {k : ℕ} {x : Homol R M k}

/-- `H_{kj}(M; R)` is free on `xʲ`. -/
theorem bijective_smul_pow [PathConnectedSpace M] (hx : IsFreeGenerator x) (j : ℕ) :
    Function.Bijective fun r : R ↦ r • pontryaginPow x j := by
  induction j with
  | zero => exact bijective_smul_pointClass (R := R) (1 : M)
  | succ j ih =>
    have h := (hx.bijective_mul (k * j)).comp ih
    refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr h
    rw [pontryaginPow_succ, Function.comp_apply, map_smul, LinearMap.smul_apply]
    rfl

theorem bijective_mul_of_eq (hx : IsFreeGenerator x) {m n : ℕ} (h : m + k = n) :
    Function.Bijective fun a : Homol R M m ↦ pontryagin m k n h a x := by
  subst h
  exact hx.bijective_mul m

/-- `H_k(M; R)` is free on `x`. -/
theorem bijective_smul [PathConnectedSpace M] (hx : IsFreeGenerator x) :
    Function.Bijective fun r : R ↦ r • x := by
  have h := (hx.bijective_mul_of_eq (zero_add k)).comp (bijective_smul_pointClass (R := R) (1 : M))
  refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr h
  rw [Function.comp_apply, map_smul, LinearMap.smul_apply, one_pontryagin]

/-- The homology of `M` vanishes in the degrees that are not divisible by `k`. -/
theorem subsingleton (hx : IsFreeGenerator x) {n : ℕ} (hn : ¬k ∣ n) :
    Subsingleton (Homol R M n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < k
    · exact hx.subsingleton_of_lt n (by rintro rfl; exact hn (dvd_zero k)) h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
      have := ih m (by have := hx.ne_zero; omega) fun h ↦ hn ((Nat.dvd_add_self_right).2 h)
      exact (hx.bijective_mul m).surjective.subsingleton

/-- The homology of `M` is free, in particular projective. -/
theorem projective [PathConnectedSpace M] (hx : IsFreeGenerator x) (n : ℕ) :
    Module.Projective R (Homol R M n) := by
  by_cases h : k ∣ n
  · obtain ⟨j, rfl⟩ := h
    exact .of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (pontryaginPow x j))
      (hx.bijective_smul_pow j))
  · have := hx.subsingleton h
    infer_instance

/-- **Every basis of `H_k(M; R)` is a free generator**, if there is one. -/
theorem of_bijective [PathConnectedSpace M] (hx : IsFreeGenerator x) {y : Homol R M k}
    (hy : Function.Bijective fun r : R ↦ r • y) : IsFreeGenerator y := by
  have h1 := hx.bijective_smul
  obtain ⟨u, hu⟩ := h1.surjective y
  obtain ⟨v, hv⟩ := hy.surjective x
  have huv : v * u = 1 := h1.injective (by simp only [mul_smul, hu, hv, one_smul])
  refine ⟨hx.ne_zero, fun m ↦ ?_, hx.subsingleton_of_lt⟩
  have h2 : Function.Bijective fun a : Homol R M m ↦ u • a :=
    ⟨fun a b h ↦ by simpa only [← mul_smul, huv, one_smul] using congrArg (v • ·) h,
      fun a ↦ ⟨v • a, by simp only [← mul_smul, mul_comm u v, huv, one_smul]⟩⟩
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr ((hx.bijective_mul m).comp h2)
  rw [← hu, Function.comp_apply, map_smul, map_smul, LinearMap.smul_apply]

end IsFreeGenerator

end TopComb.LoopHomology
