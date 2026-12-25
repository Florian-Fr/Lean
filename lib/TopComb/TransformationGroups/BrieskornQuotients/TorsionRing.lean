module

public import TopComb.TransformationGroups.BrieskornQuotients.EulerPowers
public import TopComb.Cech.OddSphereProducts
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ring `ℤ[x, y]/(xⁿ - q y, y²)` as the cohomology of an orbit space

Let the circle act freely on a compact connected space `P` whose integral cohomology is that of the
Brieskorn manifold `W_q^{4n-1}`: `Ȟ²ⁿ(P; ℤ) ≅ ℤ_q`, `Ȟ⁴ⁿ⁻¹(P; ℤ)` is cyclic, and the other groups of
positive degree vanish. Then the Gysin sequence shows that `Ȟ^*(P/S¹; ℤ) ≅ ℤ[x, y]/(xⁿ - q y, y²)`,
where `x` is the Euler class and `y` has degree `2n` (Bredon, *Introduction to Compact
Transformation Groups*, p. 392).

* `TopComb.brieskornIdeal`: the ideal `(xⁿ - q y, y²)`;
* `TopComb.exists_algEquiv_brieskornIdeal`: an algebra with the basis `1, a, …, aⁿ⁻¹, b, a b, …,
  aⁿ⁻¹ b` and the relations `aⁿ = q b`, `b² = 0` is this quotient;
* `TopComb.Cech.CircleQuotient.exists_generator`: the class `y`;
* `TopComb.Cech.CircleQuotient.exists_eulerPow_eq_smul`: `xᵏ` is `q` times a generator of
  `Ȟ²ᵏ(P/S¹; ℤ)` for `n ≤ k < 2n`;
* `TopComb.Cech.CircleQuotient.exists_algEquiv`: the cohomology ring.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb

section Algebra

variable (R : Type*) [CommRing R]

/-- **The ideal `(xⁿ - q y, y²)`** of `R[x, y]`. -/
def brieskornIdeal (n : ℕ) (q : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 0 ^ n - MvPolynomial.C q * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}

variable {R} {A : Type*} [Ring A] [Algebra R A] {n : ℕ} {q : R} {a b : A}

/-- The monomials `1, a, …, aⁿ⁻¹, b, a b, …, aⁿ⁻¹ b`. -/
def brieskornMonomial (n : ℕ) (a b : A) : Fin n ⊕ Fin n → A :=
  Sum.elim (fun j => a ^ (j : ℕ)) fun j => a ^ (j : ℕ) * b

/-- If `aⁿ = q b`, `b² = 0` and `a`, `b` commute, the span of the monomials `aʲ`, `aʲ b`, `j < n`,
is closed under the products with `a` and `b`. -/
theorem mul_mem_span_brieskornMonomial (hab : Commute a b) (h1 : a ^ n = q • b) (h2 : b * b = 0)
    {x : A} (hx : x ∈ Submodule.span R (range (brieskornMonomial n a b))) :
    a * x ∈ Submodule.span R (range (brieskornMonomial n a b)) ∧
      b * x ∈ Submodule.span R (range (brieskornMonomial n a b)) := by
  set S := Submodule.span R (range (brieskornMonomial n a b))
  have hl : ∀ j < n, a ^ j ∈ S := fun j hj => Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩
  have hr : ∀ j < n, a ^ j * b ∈ S := fun j hj => Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, hj⟩ | ⟨j, hj⟩, rfl⟩ := hx
    · refine ⟨?_, ?_⟩
      · change a * a ^ j ∈ S
        rw [← pow_succ']
        rcases (show j + 1 ≤ n from hj).lt_or_eq with h | h
        · exact hl _ h
        · rw [h, h1]
          exact S.smul_mem _ (by simpa using hr 0 (by omega))
      · change b * a ^ j ∈ S
        rw [(hab.symm.pow_right j).eq]
        exact hr j hj
    · refine ⟨?_, ?_⟩
      · change a * (a ^ j * b) ∈ S
        rw [← mul_assoc, ← pow_succ']
        rcases (show j + 1 ≤ n from hj).lt_or_eq with h | h
        · exact hr _ h
        · rw [h, h1, smul_mul_assoc, h2, smul_zero]
          exact S.zero_mem
      · change b * (a ^ j * b) ∈ S
        rw [← mul_assoc, (hab.symm.pow_right j).eq, mul_assoc, h2, mul_zero]
        exact S.zero_mem
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, mul_add]
    exact ⟨S.add_mem hx.1 hy.1, S.add_mem hx.2 hy.2⟩
  | smul r x _ hx =>
    rw [mul_smul_comm, mul_smul_comm]
    exact ⟨S.smul_mem r hx.1, S.smul_mem r hx.2⟩

/-- **The algebra `R[x, y]/(xⁿ - q y, y²)`**: if the elements `aʲ`, `aʲ b`, `j < n`, are a basis of
`A`, and `aⁿ = q b`, `b² = 0`, `a b = b a`, then `x ↦ a`, `y ↦ b` defines an isomorphism of
`R[x, y]/(xⁿ - q y, y²)` with `A`. -/
theorem exists_algEquiv_brieskornIdeal (hn : 0 < n) (hab : Commute a b) (h1 : a ^ n = q • b)
    (h2 : b * b = 0) (hbij : Function.Bijective fun c : Fin n ⊕ Fin n → R =>
      ∑ i, c i • brieskornMonomial n a b i) :
    ∃ Φ : (MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q) ≃ₐ[R] A,
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = a ∧
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = b := by
  -- `A` is commutative
  have hmem : ∀ S : Subalgebra R A, a ∈ S → b ∈ S → ∀ x, x ∈ S := fun S ha hb x => by
    obtain ⟨c, rfl⟩ := hbij.2 x
    refine S.sum_mem fun i _ => S.smul_mem ?_ _
    rcases i with j | j
    · exact S.pow_mem ha _
    · exact S.mul_mem (S.pow_mem ha _) hb
  have hcen : ∀ x, a * x = x * a ∧ b * x = x * b := fun x => by
    have := hmem (Subalgebra.centralizer R {a, b})
      ((Subalgebra.mem_centralizer_iff R).2 (by rintro _ (rfl | rfl); exacts [rfl, hab.eq.symm]))
      ((Subalgebra.mem_centralizer_iff R).2 (by rintro _ (rfl | rfl); exacts [hab.eq, rfl])) x
    rw [Subalgebra.mem_centralizer_iff] at this
    exact ⟨this a (by simp), this b (by simp)⟩
  have hcomm : ∀ x y : A, x * y = y * x := fun x y => by
    have := hmem (Subalgebra.centralizer R {y})
      ((Subalgebra.mem_centralizer_iff R).2 (by rintro _ rfl; exact (hcen _).1.symm))
      ((Subalgebra.mem_centralizer_iff R).2 (by rintro _ rfl; exact (hcen _).2.symm)) x
    exact ((Subalgebra.mem_centralizer_iff R).1 this y rfl).symm
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm }
  let φ : (MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q) →ₐ[R] A :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a, b]) fun P hP => by
      refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := R) ![a, b]))).2 ?_ hP
      rintro _ (rfl | rfl)
      · change MvPolynomial.aeval (R := R) ![a, b] _ = 0
        rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, ← Algebra.smul_def]
        exact sub_eq_zero.2 h1
      · change MvPolynomial.aeval (R := R) ![a, b] _ = 0
        rw [map_pow, MvPolynomial.aeval_X, sq]
        exact h2
  let x : MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let y : MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  have hφx : φ x = a := MvPolynomial.aeval_X (R := R) ![a, b] 0
  have hφy : φ y = b := MvPolynomial.aeval_X (R := R) ![a, b] 1
  have hx : x ^ n = q • y := by
    refine Ideal.Quotient.eq.2 ?_
    change MvPolynomial.X 0 ^ n - q • MvPolynomial.X 1 ∈ _
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.subset_span (Or.inl rfl)
  have hy : y * y = 0 := by
    rw [← sq]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr rfl))
  have hspan : ∀ z, z ∈ Submodule.span R (range (brieskornMonomial n x y)) := by
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C r =>
      have : Ideal.Quotient.mk (brieskornIdeal R n q) (MvPolynomial.C r) = r • x ^ 0 := by
        rw [pow_zero]
        exact Algebra.algebraMap_eq_smul_one (A := MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q) r
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl ⟨0, hn⟩, rfl⟩)
    | add P Q hP hQ => rw [map_add]; exact Submodule.add_mem _ hP hQ
    | mul_X P i hP =>
      have := mul_mem_span_brieskornMonomial (Commute.all x y) hx hy hP
      rw [map_mul, mul_comm]
      fin_cases i
      exacts [this.1, this.2]
  refine ⟨AlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun z hz => ?_, fun z => ?_⟩,
    hφx, hφy⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hspan z)
    have hc : c = 0 := hbij.1 (by
      dsimp only
      rw [map_sum] at hz
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      rw [← hz]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rcases i with j | j
      · change _ • a ^ _ = _ • φ (x ^ _)
        rw [map_pow, hφx]
      · change _ • (a ^ _ * b) = _ • φ (x ^ _ * y)
        rw [map_mul, map_pow, hφx, hφy])
    simp [hc]
  · obtain ⟨c, rfl⟩ := hbij.2 z
    refine ⟨∑ i, c i • brieskornMonomial n x y i, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rcases i with j | j
    · change _ • φ (x ^ _) = _ • a ^ _
      rw [map_pow, hφx]
    · change _ • φ (x ^ _ * y) = _ • (a ^ _ * b)
      rw [map_mul, map_pow, hφx, hφy]

end Algebra

namespace Cech.CircleQuotient

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [CompactSpace P]

section Products

variable (R : Type) [CommRing R] (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)

/-- **The product with `eʲ`** as a homomorphism `Ȟⁱ(P/S¹) → Ȟ²ʲ⁺ⁱ(P/S¹)`. It is bijective if the
groups `Ȟᵏ(P)`, `i < k ≤ 2j + i`, vanish. -/
theorem exists_eulerPow_mul {i : ℕ} (j : ℕ) {m : ℕ} (hm : 2 * j + i = m) :
    ∃ L : CohomologyGroup R (orbitRel.Quotient Circle P) i →ₗ[R]
        CohomologyGroup R (orbitRel.Quotient Circle P) m,
      (∀ b, DirectSum.of (CohomologyGroup R (orbitRel.Quotient Circle P)) 2 (euler R hfree) ^ j *
        DirectSum.of _ i b = DirectSum.of _ m (L b)) ∧
      ((∀ k, i < k → k ≤ m → Subsingleton (CohomologyGroup R P k)) → Function.Bijective L) := by
  induction j generalizing m with
  | zero =>
    obtain rfl : i = m := by omega
    exact ⟨LinearMap.id, fun b => by rw [pow_zero, one_mul]; rfl, fun _ => Function.bijective_id⟩
  | succ j ih =>
    obtain ⟨L, hL, hL'⟩ := ih rfl
    have h : 2 + (2 * j + i) = m := by omega
    refine ⟨(ringCup h (euler R hfree)).comp L, fun b => ?_, fun hP => ?_⟩
    · rw [pow_succ', mul_assoc, hL, of_mul_of_eq h]
      rfl
    · exact Function.Bijective.comp (g := ringCup h (euler R hfree))
        ⟨injective_cup_euler R hfree h (hP _ (by omega) (by omega)),
          surjective_cup_euler R hfree h (hP _ (by omega) le_rfl)⟩
        (hL' fun k h1 h2 => hP k h1 (by omega))

end Products

section Torsion

variable {R : Type} [CommRing R] [IsDomain R] [ConnectedSpace P]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1) {n : ℕ} {q : R} (hn : 0 < n)
  (hP : ∀ i, i ≠ 0 → i ≠ 2 * n → i ≠ 4 * n - 1 → Subsingleton (CohomologyGroup R P i))
  (hmid : ∃ g : CohomologyGroup R P (2 * n), (∀ x, ∃ r : R, r • g = x) ∧ ∀ r : R, r • g = 0 ↔ q ∣ r)
  (htop : ∃ g : CohomologyGroup R P (4 * n - 1), ∀ x, ∃ r : R, r • g = x)

include hn hP hfree

omit [ConnectedSpace P] [IsDomain R] in
/-- The odd groups of `P/S¹` vanish. -/
theorem subsingleton_odd {i : ℕ} (hi : Odd i) :
    Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) i) := by
  rcases le_or_gt (4 * n - 1) i with h | h
  · exact subsingleton_of_le R hfree (fun j hj => hP j (by omega) (by omega) hj.ne') h
  · exact subsingleton_of_odd R hfree hi fun j hj hji => hP j (by rintro rfl; simp at hj)
      (by rintro rfl; exact Nat.not_odd_iff_even.2 (even_two_mul n) hj) (by omega)

omit [ConnectedSpace P] [IsDomain R] in
/-- The groups of `P/S¹` above the degree `4n - 2` vanish. -/
theorem subsingleton_of_gt {i : ℕ} (hi : 4 * n - 2 < i) :
    Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) i) :=
  subsingleton_of_le R hfree (d := 4 * n - 1) (fun j hj => hP j (by omega) (by omega) hj.ne')
    (by omega)

include hmid htop

/-- **The class `y`** (Bredon, *Introduction to Compact Transformation Groups*, p. 392): there is a
basis `y` of `Ȟ²ⁿ(P/S¹; R)` such that `xⁿ = q y` for the Euler class `x`. -/
theorem exists_generator : ∃ y : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * n),
    eulerPow R hfree n = q • y ∧ Function.Bijective fun r : R => r • y := by
  -- `Ȟ²ⁿ(P/S¹)` is cyclic
  obtain ⟨y', hy'⟩ : ∃ y' : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * n),
      ∀ x, ∃ r : R, r • y' = x := by
    obtain ⟨g, hg⟩ := htop
    obtain ⟨δ, -, hδ⟩ := exists_boundary R hfree (i := 4 * n - 2) (m := 4 * n - 1)
      (by omega) rfl
    have h0 := subsingleton_of_gt hfree hn hP (i := 2 + (4 * n - 2)) (by omega)
    obtain ⟨L, -, hL⟩ := exists_eulerPow_mul (P := P) R hfree (i := 2 * n) (n - 1)
      (m := 4 * n - 2) (by omega)
    have hL := hL fun k h1 h2 => hP k (by omega) (by omega) (by omega)
    obtain ⟨y', hy'⟩ := hL.2 (δ g)
    refine ⟨y', fun x => ?_⟩
    obtain ⟨z, hz⟩ := (hδ (L x)).1 (Subsingleton.elim _ _)
    obtain ⟨r, rfl⟩ := hg z
    exact ⟨r, hL.1 (by rw [map_smul, hy', ← hz, map_smul])⟩
  -- the multiples of `xⁿ` are the kernel of the map onto `Ȟ²ⁿ(P)`
  have h1 := bijective_eulerPow_of_lt R hfree (m := 2 * n)
    (fun i h0 hi => hP i h0 hi.ne (by omega)) (k := n - 1) (by omega)
  have hdeg : 2 + 2 * (n - 1) = 2 * n := by omega
  have he : eulerPow R hfree n = ringCup hdeg (euler R hfree) (eulerPow R hfree (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  have hinj : ∀ r : R, r • eulerPow R hfree n = 0 → r = 0 := fun r hr => by
    rw [he, ← map_smul] at hr
    have := injective_cup_euler R hfree hdeg (hP _ (by omega) (by omega) (by omega))
      (hr.trans (map_zero _).symm)
    exact h1.1 (this.trans (zero_smul R _).symm)
  have hker : ∀ x, proj P R (2 * n) x = 0 ↔ ∃ r : R, r • eulerPow R hfree n = x := fun x => by
    refine (exact_euler_proj R hfree hdeg x).trans ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨r, rfl⟩ := h1.2 b
      exact ⟨r, by rw [he]; exact (map_smul _ r _).symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r • eulerPow R hfree (n - 1), by rw [he, map_smul]⟩
  have hsurj := surjective_proj R hfree (i := 2 * n - 1) (m := 2 * n) (by omega)
    (subsingleton_odd hfree hn hP ⟨n - 1, by omega⟩)
  obtain ⟨k, hk⟩ := hy' (eulerPow R hfree n)
  have hinj' : ∀ r s : R, r • y' = s • y' → r = s := fun r s hr => by
    refine sub_eq_zero.1 (hinj _ ?_)
    rw [← hk, smul_comm, sub_smul, hr, sub_self, smul_zero]
  -- `k` and `q` have the same multiples
  obtain ⟨g, hg, hg'⟩ := hmid
  have hu : ∃ s : R, s • proj P R (2 * n) y' = g := by
    obtain ⟨x, hx⟩ := hsurj g
    obtain ⟨s, rfl⟩ := hy' x
    exact ⟨s, by rw [← hx, map_smul]⟩
  have hdvd : ∀ r : R, k ∣ r ↔ q ∣ r := fun r => by
    have h2 : r • proj P R (2 * n) y' = 0 ↔ k ∣ r := by
      rw [← map_smul, hker]
      refine exists_congr fun s => ?_
      rw [← hk, smul_smul]
      exact ⟨fun h => (hinj' _ _ h).symm.trans (mul_comm _ _), fun h =>
        congrArg (· • y') ((mul_comm s k).trans h.symm)⟩
    rw [← h2, ← hg']
    obtain ⟨s, hs⟩ := hu
    obtain ⟨t, ht⟩ := hg (proj P R (2 * n) y')
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hs, smul_comm, h, smul_zero]
    · rw [← ht, smul_comm, h, smul_zero]
  obtain ⟨u, hu⟩ : Associated q k :=
    dvd_dvd_iff_associated.1 ⟨(hdvd k).1 dvd_rfl, (hdvd q).2 dvd_rfl⟩
  refine ⟨(u : R) • y', by rw [smul_smul, hu, hk], fun r s h => ?_, fun x => ?_⟩
  · dsimp only at h
    rw [smul_smul, smul_smul] at h
    exact u.isUnit.mul_left_injective (hinj' _ _ h)
  · obtain ⟨r, rfl⟩ := hy' x
    exact ⟨r * ↑u⁻¹, by dsimp only; rw [smul_smul, mul_assoc, Units.inv_mul, mul_one]⟩

omit [IsDomain R] hmid htop

omit [ConnectedSpace P] in
/-- **The powers `xᵏ`, `n ≤ k < 2n`, are `q` times a generator** of `Ȟ²ᵏ(P/S¹; R) ≅ R`; the
generator is `xᵏ⁻ⁿ y`. -/
theorem exists_eulerPow_eq_smul {y : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * n)}
    (hy : eulerPow R hfree n = q • y) (hy' : Function.Bijective fun r : R => r • y) {k : ℕ}
    (hk : n ≤ k) (hk' : k < 2 * n) :
    ∃ z : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * k),
      eulerPow R hfree k = q • z ∧ (Function.Bijective fun r : R => r • z) ∧
      DirectSum.of (CohomologyGroup R (orbitRel.Quotient Circle P)) 2 (euler R hfree) ^ (k - n) *
        DirectSum.of _ (2 * n) y = DirectSum.of _ (2 * k) z := by
  obtain ⟨L, hL, hL'⟩ := exists_eulerPow_mul (P := P) R hfree (i := 2 * n) (k - n) (m := 2 * k)
    (by omega)
  have h := (hL' fun j h1 h2 => hP j (by omega) (by omega) (by omega)).comp hy'
  refine ⟨L y, DirectSum.of_injective (2 * k) ?_, ?_, hL y⟩
  · rw [← map_smul, ← hy, ← hL, ← of_euler_pow, ← of_euler_pow, ← pow_add]
    congr 1
    omega
  · refine (congrArg Function.Bijective (funext fun r => ?_)).mp h
    exact map_smul L r y

/-- **The cohomology ring `R[x, y]/(xⁿ - q y, y²)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 392). Let the circle act freely on the compact connected space `P` with
`Ȟⁱ(P; R) = 0` for `i ≠ 0, 2n, 4n - 1`, and let `y` be a basis of `Ȟ²ⁿ(P/S¹; R)` with `xⁿ = q y`
for the Euler class `x`. Then the ring `Ȟ^*(P/S¹; R)` is `R[x, y]/(xⁿ - q y, y²)`. -/
theorem exists_algEquiv {y : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * n)}
    (hy : eulerPow R hfree n = q • y) (hy' : Function.Bijective fun r : R => r • y) :
    ∃ Φ : (MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q) ≃ₐ[R]
        CohomologyRing R (orbitRel.Quotient Circle P),
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = DirectSum.of _ 2 (euler R hfree) ∧
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = DirectSum.of _ (2 * n) y := by
  let V := CohomologyGroup R (orbitRel.Quotient Circle P)
  let x : CohomologyRing R (orbitRel.Quotient Circle P) := DirectSum.of V 2 (euler R hfree)
  let b : CohomologyRing R (orbitRel.Quotient Circle P) := DirectSum.of V (2 * n) y
  have hxb : x ^ n = q • b := by
    refine (of_euler_pow R hfree n).trans ?_
    rw [hy]
    exact (DirectSum.lof R ℕ V (2 * n)).map_smul q y
  have hbb : b * b = 0 := by
    have := subsingleton_of_gt hfree hn hP (i := 2 * n + 2 * n) (by omega)
    exact (of_mul_of_eq rfl y y).trans (by rw [Subsingleton.elim (ringCup _ y y) 0, map_zero])
  -- the classes `1, x, …, xⁿ⁻¹, y, x y, …, xⁿ⁻¹ y`
  have hβ : ∀ k, ∃ β : V (2 * k), k < 2 * n → (Function.Bijective fun r : R => r • β) ∧
      DirectSum.of V (2 * k) β = if k < n then x ^ k else x ^ (k - n) * b := fun k => by
    rcases lt_or_ge k (2 * n) with h | h
    · rcases lt_or_ge k n with h1 | h1
      · refine ⟨eulerPow R hfree k, fun _ => ⟨bijective_eulerPow_of_lt R hfree (m := 2 * n)
          (fun i h0 hi => hP i h0 hi.ne (by omega)) (by omega), ?_⟩⟩
        rw [ite_eq_left h1]
        exact (of_euler_pow R hfree k).symm
      · obtain ⟨z, -, hz, hz'⟩ := exists_eulerPow_eq_smul hfree hn hP hy hy' h1 h
        exact ⟨z, fun _ => ⟨hz, by rw [ite_eq_right (by omega)]; exact hz'.symm⟩⟩
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
  choose β hβ using hβ
  have hbij := bijective_sum_of_bijective_smul (R := R) (h := 2 * n - 1) one_le_two β
    (fun k hk => (hβ k (by omega)).1) fun i hi => by
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | h2
      · by_cases hk : k < 2 * n
        · exact absurd (two_mul k).symm (hi k (by omega))
        · exact subsingleton_of_gt hfree hn hP (by omega)
      · exact subsingleton_odd hfree hn hP h2
  let σ : Fin n ⊕ Fin n ≃ Fin (2 * n - 1 + 1) := finSumFinEquiv.trans (finCongr (by omega))
  refine exists_algEquiv_brieskornIdeal hn ?_ hxb hbb ?_
  · exact of_mul_comm even_two _ _
  · have h := hbij.comp (Equiv.arrowCongr σ (Equiv.refl R)).bijective
    refine (congrArg Function.Bijective (funext fun c => ?_)).mp h
    dsimp only [Function.comp_apply]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := (hβ (σ i) (by have := (σ i).2; omega)).2
    refine congrArg₂ (· • ·) (congrArg c (σ.symm_apply_apply i)) (h2.trans ?_)
    rcases i with j | j
    · have hj : ((σ (Sum.inl j) : Fin _) : ℕ) = j := rfl
      rw [hj, ite_eq_left j.2]
      rfl
    · have hj : ((σ (Sum.inr j) : Fin _) : ℕ) = n + j := rfl
      rw [hj, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rfl

end Torsion

end Cech.CircleQuotient

end TopComb
