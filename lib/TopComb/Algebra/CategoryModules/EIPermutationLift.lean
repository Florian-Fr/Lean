module

public import TopComb.Algebra.CategoryModules.EIPermutation
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Lifting traces of equivariant permutation matrices

Suppose two equivariant column-finite matrices are mutual inverses over an
arbitrary nonzero commutative ring. With finitely many orbits there are only
finitely many distinct coefficients. Lift them to independent variables over
ℤ, and correct one of the lifts by the Newton iteration. Both inverse errors
square at each step. A weighted trace identity over the polynomial ring then
compares the integer weights modulo every power of the evaluation kernel.
Krull intersection gives equality of the integer sums.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.PermutationLift

variable {A R G X Y Z W I J : Type u} [CommRing A] [CommRing R] [Group G]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Matrix composition in the order of application. -/
def product (P : X → Y →₀ A) (Q : Y → Z →₀ A) : X → Z →₀ A :=
  fun x => Finsupp.linearCombination A Q (P x)

/-- The identity matrix. -/
def diag : X → X →₀ A := fun x => Finsupp.single x 1

lemma product_apply (P : X → Y →₀ A) (Q : Y → Z →₀ A) (x : X) (z : Z) :
    product P Q x z = (P x).sum (fun y a => a * Q y z) := by
  simp only [product, Finsupp.linearCombination_apply, Finsupp.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]

lemma product_assoc (P : X → Y →₀ A) (Q : Y → Z →₀ A) (S : Z → W →₀ A) :
    product (product P Q) S = product P (product Q S) := by
  have e : Finsupp.linearCombination A S ∘ₗ Finsupp.linearCombination A Q =
      Finsupp.linearCombination A (product Q S) := by
    apply Finsupp.lhom_ext
    intro i a
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
      Finsupp.linearCombination_single]
    rfl
  exact funext fun x => LinearMap.congr_fun e (P x)

lemma diag_product (P : X → Y →₀ A) : product diag P = P := by
  funext x
  rw [product, diag, Finsupp.linearCombination_single, one_smul]

lemma product_diag (P : X → Y →₀ A) : product P diag = P := by
  have e : Finsupp.linearCombination A (diag (X := Y) (A := A)) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i a
    rw [Finsupp.linearCombination_single, diag, Finsupp.smul_single, smul_eq_mul,
      mul_one, LinearMap.id_apply]
  exact funext fun x => LinearMap.congr_fun e (P x)

lemma add_product (P S : X → Y →₀ A) (Q : Y → Z →₀ A) :
    product (P + S) Q = product P Q + product S Q :=
  funext fun x => map_add (Finsupp.linearCombination A Q) (P x) (S x)

lemma sub_product (P S : X → Y →₀ A) (Q : Y → Z →₀ A) :
    product (P - S) Q = product P Q - product S Q :=
  funext fun x => map_sub (Finsupp.linearCombination A Q) (P x) (S x)

lemma product_add (P : X → Y →₀ A) (Q S : Y → Z →₀ A) :
    product P (Q + S) = product P Q + product P S := by
  funext x
  simp only [product, Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]

lemma product_sub (P : X → Y →₀ A) (Q S : Y → Z →₀ A) :
    product P (Q - S) = product P Q - product P S := by
  funext x
  simp only [product, Finsupp.linearCombination_apply, Pi.sub_apply, smul_sub, Finsupp.sum,
    Finset.sum_sub_distrib]

theorem Equivariant.product {P : X → Y →₀ A} {Q : Y → Z →₀ A}
    (hp : Equivariant G P) (hq : Equivariant G Q) :
    Equivariant G (PermutationLift.product P Q) := by
  intro g x z
  rw [product_apply, product_apply, Finsupp.sum, Finsupp.sum]
  symm
  exact Finset.sum_equiv (MulAction.toPerm g)
    (fun y => by rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, MulAction.toPerm_apply, hp])
    (fun y _ => by rw [MulAction.toPerm_apply, hp, hq])

/-- A Newton correction of the candidate inverse Q. -/
def improve (P : X → Y →₀ A) (Q : Y → X →₀ A) : Y → X →₀ A :=
  Q + Q - product (product Q P) Q

lemma Equivariant.improve {P : X → Y →₀ A} {Q : Y → X →₀ A}
    (hp : Equivariant G P) (hq : Equivariant G Q) :
    Equivariant G (PermutationLift.improve P Q) := by
  intro g y x
  simp only [PermutationLift.improve, Pi.sub_apply, Pi.add_apply,
    Finsupp.sub_apply, Finsupp.add_apply, hq g, ((hq.product hp).product hq) g]

lemma improve_left (P : X → Y →₀ A) (Q : Y → X →₀ A) :
    diag - product P (improve P Q) =
      product (diag - product P Q) (diag - product P Q) := by
  rw [improve, product_sub, product_add, sub_product, diag_product, product_sub,
    product_diag, product_assoc P Q]
  rw [product_assoc Q P Q]
  abel

lemma improve_right (P : X → Y →₀ A) (Q : Y → X →₀ A) :
    diag - product (improve P Q) P =
      product (diag - product Q P) (diag - product Q P) := by
  rw [improve, sub_product, add_product, sub_product, diag_product, product_sub,
    product_diag, product_assoc (product Q P) Q P]
  abel

/-- All entries lie in the given ideal. -/
def InIdeal (D : Ideal A) (P : X → Y →₀ A) : Prop := ∀ x y, P x y ∈ D

theorem InIdeal.square {D : Ideal A} {P : X → X →₀ A} (hp : InIdeal D P) :
    InIdeal (D * D) (product P P) := by
  intro x z
  rw [product_apply, Finsupp.sum]
  exact Ideal.sum_mem _ fun y _ => Ideal.mul_mem_mul (hp x y) (hp y z)

/-- For any precision, an equivariant approximate inverse exists with both
errors in the specified power of D. -/
theorem approximate {D : Ideal A} {P : X → Y →₀ A} {Q : Y → X →₀ A}
    (hp : Equivariant G P) (hq : Equivariant G Q)
    (hl : InIdeal D (diag - product P Q)) (hr : InIdeal D (diag - product Q P)) (n : ℕ) :
    ∃ S : Y → X →₀ A, Equivariant G S ∧
      InIdeal (D ^ (n + 1)) (diag - product P S) ∧
      InIdeal (D ^ (n + 1)) (diag - product S P) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, pow_one]
    exact ⟨Q, hq, hl, hr⟩
  | succ n ih =>
    obtain ⟨S, hs, h1, h2⟩ := ih
    have hle : D ^ (n + 1) * D ^ (n + 1) ≤ D ^ (n + 1 + 1) := by
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
    refine ⟨improve P S, hp.improve hs, ?_, ?_⟩
    · rw [improve_left]
      exact fun i j => hle (h1.square i j)
    · rw [improve_right]
      exact fun i j => hle (h2.square i j)

variable [Fintype I] [Fintype J]

theorem weighted_error {D : Ideal A} {U : X → X →₀ A} (hu : InIdeal D (diag - U))
    (x : I → X) (m : I → ℕ) :
    ((∑ i, m i : ℕ) : A) - (∑ i, (m i : A) * U (x i) (x i)) ∈ D := by
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  have h := D.mul_mem_left (m i : A) (hu (x i) (x i))
  rwa [Pi.sub_apply, Finsupp.sub_apply, diag, Finsupp.single_eq_same, mul_sub, mul_one] at h

/-- Lifting a pair of inverses modulo D to a Noetherian domain of characteristic
zero suffices for exact equality of the integer traces. -/
theorem trace_of_lift [IsNoetherianRing A] [IsDomain A] [CharZero A]
    (x : I → X) (y : J → Y) (m : I → ℕ) (n : J → ℕ)
    {D : Ideal A} (hd : D ≠ ⊤) {P : X → Y →₀ A} {Q : Y → X →₀ A}
    (hp : Equivariant G P) (hq : Equivariant G Q)
    (hl : InIdeal D (diag - product P Q)) (hr : InIdeal D (diag - product Q P))
    (ht : ∀ S : Y → X →₀ A, Equivariant G S →
      (∑ i, (m i : A) * product P S (x i) (x i)) =
        ∑ j, (n j : A) * product S P (y j) (y j)) :
    ∑ i, m i = ∑ j, n j := by
  apply Nat.cast_injective (R := A)
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain D hd]
  apply Ideal.mem_iInf.mpr
  intro r
  obtain ⟨S, hs, h1, h2⟩ := approximate hp hq hl hr r
  have h := (D ^ (r + 1)).sub_mem (weighted_error h1 x m) (weighted_error h2 y n)
  rw [ht S hs, sub_sub_sub_cancel_right] at h
  exact (Ideal.pow_le_pow_right (Nat.le_succ r)) h

/-- The entries of a column-finite equivariant matrix range over a finite set
whenever the source has only finitely many orbits. -/
theorem finite_coefficients (x : I → X) (hx : ∀ a, ∃ i, ∃ g : G, g • x i = a)
    (U : X → Y →₀ R) (hu : Equivariant G U) :
    (Set.range (fun p : X × Y => U p.1 p.2)).Finite := by
  have h (i : I) : (Set.range (fun y => U (x i) y)).Finite := by
    have he := ((U (x i)).support.finite_toSet.image (U (x i))).insert 0
    refine he.subset ?_
    rintro _ ⟨y, rfl⟩
    by_cases h0 : U (x i) y = 0
    · exact Or.inl h0
    exact Or.inr ⟨y, Finsupp.mem_support_iff.mpr h0, rfl⟩
  apply (Set.finite_iUnion h).subset
  rintro _ ⟨⟨a, b⟩, rfl⟩
  obtain ⟨i, g, rfl⟩ := hx a
  apply Set.mem_iUnion.mpr
  exact ⟨i, g⁻¹ • b, by simpa only [smul_inv_smul] using (hu g (x i) (g⁻¹ • b)).symm⟩

/-- Apply a zero-preserving function to coefficients. It need not be additive. -/
def relabel (l : R → A) (hl : l 0 = 0) (U : X → Y →₀ R) : X → Y →₀ A :=
  fun x => Finsupp.mapRange l hl (U x)

theorem Equivariant.relabel {U : X → Y →₀ R} (hu : Equivariant G U)
    (l : R → A) (hl : l 0 = 0) : Equivariant G (PermutationLift.relabel l hl U) := by
  intro g x y
  rw [PermutationLift.relabel, PermutationLift.relabel, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, hu]

theorem evaluate_product (π : A →+* R) (l : R → A) (hl : l 0 = 0)
    {U : X → Y →₀ R} {V : Y → Z →₀ R}
    (hu : ∀ x y, π (l (U x y)) = U x y) (hv : ∀ y z, π (l (V y z)) = V y z)
    (x : X) (z : Z) :
    π (product (relabel l hl U) (relabel l hl V) x z) = product U V x z := by
  rw [product_apply, product_apply, relabel, Finsupp.sum_mapRange_index (by intro; rw [zero_mul])]
  simp only [relabel, Finsupp.mapRange_apply, Finsupp.sum, map_sum, map_mul, hu, hv]

theorem lifted_error (π : A →+* R) (l : R → A) (hl : l 0 = 0)
    {U : X → Y →₀ R} {V : Y → X →₀ R}
    (hu : ∀ x y, π (l (U x y)) = U x y) (hv : ∀ y x, π (l (V y x)) = V y x)
    (huv : ∀ a, Finsupp.linearCombination R V (U a) = Finsupp.single a 1) :
    InIdeal (RingHom.ker π) (diag - product (relabel l hl U) (relabel l hl V)) := by
  intro x y
  rw [Pi.sub_apply, Finsupp.sub_apply, RingHom.mem_ker, map_sub, evaluate_product π l hl hu hv,
    product, huv, diag, sub_eq_zero, Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp

/-- Lift coefficients in T to variables indexed by T, and zero to zero. -/
def liftCoeff (T : Set R) (r : R) : MvPolynomial T ℤ :=
  if r = 0 then 0 else if h : r ∈ T then MvPolynomial.X ⟨r, h⟩ else 0

theorem liftCoeff_zero (T : Set R) : liftCoeff T 0 = 0 := by simp [liftCoeff]

/-- Evaluate each variable at its original coefficient. -/
def reduce (T : Set R) : MvPolynomial T ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) Subtype.val

theorem reduce_liftCoeff {T : Set R} {r : R} (hr : r ∈ T) : reduce T (liftCoeff T r) = r := by
  by_cases h : r = 0
  · rw [h, liftCoeff_zero, map_zero]
  rw [liftCoeff, ite_eq_right h, dite_eq_left hr, reduce, MvPolynomial.eval₂Hom_X']

variable [Nontrivial R]

/-- An equivariant isomorphism preserves integer weighted orbit counts
whenever the corresponding trace identity holds for equivariant rectangular
matrices over all commutative rings. -/
theorem trace (x : I → X) (y : J → Y)
    (hx : ∀ a, ∃ i, ∃ g : G, g • x i = a) (hy : ∀ b, ∃ j, ∃ g : G, g • y j = b)
    (U : X → Y →₀ R) (V : Y → X →₀ R)
    (hu : Equivariant G U) (hv : Equivariant G V)
    (huv : ∀ a, Finsupp.linearCombination R V (U a) = Finsupp.single a 1)
    (hvu : ∀ b, Finsupp.linearCombination R U (V b) = Finsupp.single b 1)
    (m : I → ℕ) (n : J → ℕ)
    (htrace : ∀ (A : Type u) [CommRing A] (P : X → Y →₀ A) (Q : Y → X →₀ A),
      Equivariant G P → Equivariant G Q →
      (∑ i, (m i : A) * Finsupp.linearCombination A Q (P (x i)) (x i)) =
        ∑ j, (n j : A) * Finsupp.linearCombination A P (Q (y j)) (y j)) :
    ∑ i, m i = ∑ j, n j := by
  let T := Set.range (fun p : X × Y => U p.1 p.2) ∪ Set.range (fun p : Y × X => V p.1 p.2)
  have hT : T.Finite := (finite_coefficients x hx U hu).union (finite_coefficients y hy V hv)
  have : Finite T := Set.finite_coe_iff.mpr hT
  have : CharZero (MvPolynomial T ℤ) := ⟨by
    intro a b h
    have he := congrArg (MvPolynomial.constantCoeff (σ := T) (R := ℤ)) h
    rwa [map_natCast, map_natCast, Nat.cast_inj] at he⟩
  have u (a b) : reduce T (liftCoeff T (U a b)) = U a b :=
    reduce_liftCoeff (Or.inl ⟨(a, b), rfl⟩)
  have v (b a) : reduce T (liftCoeff T (V b a)) = V b a :=
    reduce_liftCoeff (Or.inr ⟨(b, a), rfl⟩)
  have hp := hu.relabel (liftCoeff T) (liftCoeff_zero T)
  have hq := hv.relabel (liftCoeff T) (liftCoeff_zero T)
  exact trace_of_lift x y m n (RingHom.ker_ne_top (reduce T)) hp hq
    (lifted_error _ _ _ u v huv) (lifted_error _ _ _ v u hvu)
    (fun S hs => htrace _ _ S hp hs)

end TopComb.PermutationLift
