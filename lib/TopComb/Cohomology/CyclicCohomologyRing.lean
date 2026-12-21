module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TopComb.Cohomology.CyclicClassifyingSpace
public import TopComb.Volovikov.Periodicity
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The cohomology ring of `B(ℤ/p)` with coefficients `𝔽_p`

For a prime `p`, the singular cohomology `H*(Bℤ/p; 𝔽_p)` of Milnor's classifying space is one
dimensional in every degree (`TopComb.finrank_classifyingSpace_singularCohomology_zmod`), and
cup product with a nonzero class of degree `2` (or of degree `1` when `p = 2`) is injective
(`TopComb.Volovikov.exists_injective_singularCup`). This file deduces the ring structure:

* `TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_two`: `t ⌣ − : Hⁱ → Hⁱ⁺²` is bijective
  for every nonzero `t ∈ H²`;
* `TopComb.CyclicCohomologyRing.tPow`: the powers `tⁱ ∈ H²ⁱ`, with `t⁰ = 1`;
* `TopComb.CyclicCohomologyRing.exists_smul_tPow` and `exists_smul_tPow_cup`: for `p` odd and
  nonzero `t ∈ H²`, `s ∈ H¹`, every class of degree `2i` is a multiple of `tⁱ` and every class of
  degree `2i + 1` a multiple of `tⁱ ⌣ s`, and these are nonzero; `cup_self_eq_zero_of_odd`:
  `s ⌣ s = 0`;
* `TopComb.CyclicCohomologyRing.exists_smul_sPow`: for `p = 2` and nonzero `s ∈ H¹`, every class
  of degree `n` is a multiple of `sⁿ ≠ 0`.

This is the computation of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(2.5),
p. 187: `H*(Bℤ/p; ℤ/p) ≅ ℤ/p[t] ⊗ Λ[s]` for `p ≠ 2` and `H*(Bℤ/2; ℤ/2) ≅ ℤ/2[s]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace TopComb.CyclicCohomologyRing

variable (p : ℕ)

/-- `B(ℤ/p)`, Milnor's classifying space of `ℤ/p = Multiplicative (ZMod p)`. -/
abbrev BZ : TopCat.{0} := TopCat.of (classifyingSpace (Multiplicative (ZMod p)))

/-- `Hⁱ(Bℤ/p; 𝔽_p)`, with the coefficient object `𝟙_ (ModuleCat 𝔽_p)`. -/
abbrev Coh (i : ℕ) : Type :=
  (BZ p).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i

/-- The cup product `Hᵃ(Bℤ/p; 𝔽_p) × Hᵇ(Bℤ/p; 𝔽_p) → Hⁿ(Bℤ/p; 𝔽_p)`, `a + b = n`. -/
abbrev cup (a b n : ℕ) (h : a + b = n) : Coh p a →ₗ[ZMod p] Coh p b →ₗ[ZMod p] Coh p n :=
  (BZ p).singularCup (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom a b n h

/-- The unit `1 ∈ H⁰(Bℤ/p; 𝔽_p)`, the class of the constant cocycle `1`. -/
def one : Coh p 0 :=
  ((BZ p).singularCochainComplex (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p)
    (𝟙_ (ModuleCat.{0} (ZMod p)))).homologyπ 0
    ((BZ p).constSingularCocycle (ZMod p) (𝟙 (𝟙_ (ModuleCat.{0} (ZMod p)))))

theorem one_cup {n : ℕ} (h : 0 + n = n) (x : Coh p n) : cup p 0 n n h (one p) x = x :=
  (BZ p).singularCup_constSingularCocycle_left (ZMod p) (η := 𝟙 _) (by simp) (by simp) h x

theorem cup_one {n : ℕ} (h : n + 0 = n) (x : Coh p n) : cup p n 0 n h x (one p) = x :=
  (BZ p).singularCup_constSingularCocycle_right (ZMod p) (η := 𝟙 _)
    (by simp [unitors_inv_equal]) (by simp [unitors_equal]) h x

theorem cup_assoc {a b c m m' n : ℕ} (h₁₂ : a + b = m) (h : m + c = n) (h₂₃ : b + c = m')
    (h' : a + m' = n) (x : Coh p a) (y : Coh p b) (z : Coh p c) :
    cup p m c n h (cup p a b m h₁₂ x y) z = cup p a m' n h' x (cup p b c m' h₂₃ y z) :=
  (BZ p).singularCup_assoc_unit (ZMod p) h₁₂ h h₂₃ h' x y z

/-- Graded commutativity: `y ⌣ x = (-1)^(ab) x ⌣ y`. -/
theorem cup_comm {a b n : ℕ} (h : a + b = n) (h' : b + a = n) (x : Coh p a) (y : Coh p b) :
    cup p b a n h' y x = ((-1 : ℤ) ^ (a * b)) • cup p a b n h x y :=
  (BZ p).singularCup_gradedComm_tensorUnit (ZMod p) (μ := (λ_ _).hom)
    (IsCommMonObj.mul_comm _) h x y

/-- Classes of even degree commute with all classes. -/
theorem cup_comm_of_even {a b n : ℕ} (ha : Even a) (h : a + b = n) (h' : b + a = n) (x : Coh p a)
    (y : Coh p b) : cup p b a n h' y x = cup p a b n h x y := by
  rw [cup_comm p h h', (ha.mul_right b).neg_one_pow, one_zsmul]

variable [Fact p.Prime]

theorem finrank_coh (i : ℕ) : Module.finrank (ZMod p) (Coh p i) = 1 :=
  finrank_classifyingSpace_singularCohomology_zmod p i

instance (i : ℕ) : FiniteDimensional (ZMod p) (Coh p i) :=
  Module.finite_of_finrank_pos (by rw [finrank_coh]; exact one_pos)

theorem one_ne_zero : one p ≠ 0 :=
  Volovikov.Periodicity.homologyπ_constSingularCocycle_ne_zero p

/-- In a one-dimensional space, a nonzero vector spans. -/
theorem exists_smul_eq_of_ne_zero {i : ℕ} {v : Coh p i} (hv : v ≠ 0) (w : Coh p i) :
    ∃ c : ZMod p, c • v = w :=
  (finrank_eq_one_iff_of_ne_zero' v hv).mp (finrank_coh p i) w

/-- A nonzero class `t` of degree `d` whose cup product `e ⌣ −` with some class `e` is injective in
every degree gives injective `t ⌣ −`. -/
theorem injective_cup_of_ne_zero {d : ℕ} (e t : Coh p d)
    (he : ∀ (i m : ℕ) (h : d + i = m), Function.Injective (cup p d i m h e)) (ht : t ≠ 0)
    {i m : ℕ} (h : d + i = m) : Function.Injective (cup p d i m h t) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    exact one_ne_zero p (he 0 d (add_zero d) (by simp))
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_ne_zero p he0 t
  have hc : c ≠ 0 := by
    rintro rfl
    exact ht (zero_smul _ e)
  intro x y hxy
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at hxy
  exact he i m h (smul_right_injective _ hc hxy)

/-- An injective linear map between one-dimensional spaces is bijective. -/
theorem bijective_of_injective {i j : ℕ} (f : Coh p i →ₗ[ZMod p] Coh p j)
    (hf : Function.Injective f) : Function.Bijective f :=
  ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_coh p i).trans (finrank_coh p j).symm)).mp hf⟩

/-- **Periodicity**: `t ⌣ − : Hⁱ(Bℤ/p; 𝔽_p) → Hⁱ⁺²(Bℤ/p; 𝔽_p)` is bijective for every nonzero
`t ∈ H²(Bℤ/p; 𝔽_p)` (tom Dieck III.(2.4)). -/
theorem bijective_cup_of_ne_zero_two {t : Coh p 2} (ht : t ≠ 0) {i m : ℕ} (h : 2 + i = m) :
    Function.Bijective (cup p 2 i m h t) := by
  obtain ⟨e, he⟩ := Volovikov.exists_injective_singularCup_two p
  exact bijective_of_injective p _ (injective_cup_of_ne_zero p e t he ht h)

/-- For `p = 2`, `s ⌣ − : Hⁱ(Bℤ/2; 𝔽₂) → Hⁱ⁺¹(Bℤ/2; 𝔽₂)` is bijective for every nonzero
`s ∈ H¹(Bℤ/2; 𝔽₂)`. -/
theorem bijective_cup_of_ne_zero_one {s : Coh 2 1} (hs : s ≠ 0) {i m : ℕ}
    (h : 1 + i = m) : Function.Bijective (cup 2 1 i m h s) := by
  obtain ⟨e, he⟩ := Volovikov.exists_injective_singularCup_one
  exact bijective_of_injective 2 _ (injective_cup_of_ne_zero 2 e s he hs h)

/-- The powers `tⁱ ∈ H²ⁱ(Bℤ/p; 𝔽_p)`: `t⁰ = 1`, `tⁱ⁺¹ = t ⌣ tⁱ`. -/
def tPow (t : Coh p 2) : (i : ℕ) → Coh p (2 * i)
  | 0 => one p
  | i + 1 => cup p 2 (2 * i) (2 * (i + 1)) (by ring) t (tPow t i)

/-- The powers `sⁿ ∈ Hⁿ(Bℤ/p; 𝔽_p)` of a class of degree one: `s⁰ = 1`, `sⁿ⁺¹ = s ⌣ sⁿ`. -/
def sPow (s : Coh p 1) : (n : ℕ) → Coh p n
  | 0 => one p
  | n + 1 => cup p 1 n (n + 1) (by ring) s (sPow s n)

theorem tPow_ne_zero {t : Coh p 2} (ht : t ≠ 0) : ∀ i, tPow p t i ≠ 0
  | 0 => one_ne_zero p
  | i + 1 => fun h0 => tPow_ne_zero ht i
      ((bijective_cup_of_ne_zero_two p ht _).1 (h0.trans (map_zero _).symm))

/-- `H²ⁱ(Bℤ/p; 𝔽_p)` is spanned by `tⁱ` for every nonzero `t ∈ H²`. -/
theorem exists_smul_tPow {t : Coh p 2} (ht : t ≠ 0) (i : ℕ) (x : Coh p (2 * i)) :
    ∃ c : ZMod p, c • tPow p t i = x :=
  exists_smul_eq_of_ne_zero p (tPow_ne_zero p ht i) x

/-- `tⁱ ⌣ s ≠ 0` for nonzero `t ∈ H²`, `s ∈ H¹`. -/
theorem tPow_cup_ne_zero {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0) :
    ∀ i, cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s ≠ 0
  | 0 => by
    change cup p 0 1 1 rfl (one p) s ≠ 0
    rwa [one_cup]
  | i + 1 => by
    intro h0
    change cup p (2 * (i + 1)) 1 (2 * (i + 1) + 1) rfl
      (cup p 2 (2 * i) (2 * (i + 1)) (by ring) t (tPow p t i)) s = 0 at h0
    rw [cup_assoc p _ _ (show 2 * i + 1 = 2 * i + 1 from rfl) (by ring)] at h0
    exact tPow_cup_ne_zero ht hs i
      ((bijective_cup_of_ne_zero_two p ht _).1 (h0.trans (map_zero _).symm))

/-- `H²ⁱ⁺¹(Bℤ/p; 𝔽_p)` is spanned by `tⁱ ⌣ s` for nonzero `t ∈ H²`, `s ∈ H¹`. -/
theorem exists_smul_tPow_cup {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0) (i : ℕ)
    (x : Coh p (2 * i + 1)) :
    ∃ c : ZMod p, c • cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s = x :=
  exists_smul_eq_of_ne_zero p (tPow_cup_ne_zero p ht hs i) x

/-- For odd `p`, `s ⌣ s = 0` for every `s ∈ H¹(Bℤ/p; 𝔽_p)`. -/
theorem cup_self_eq_zero_of_odd (hp : p ≠ 2) (s : Coh p 1) : cup p 1 1 2 rfl s s = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h1
    · exact (Fact.out : p.Prime).one_lt.ne' h1
    · exact hp h1
  have := (BZ p).two_smul_singularCup_self_eq_zero_of_odd (ZMod p)
    (u := (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv) (by simp [unitors_inv_equal])
    (IsCommMonObj.mul_comm _) odd_one rfl s
  exact (smul_eq_zero.mp this).resolve_left h2

theorem sPow_ne_zero {s : Coh 2 1} (hs : s ≠ 0) : ∀ n, sPow 2 s n ≠ 0
  | 0 => one_ne_zero 2
  | n + 1 => fun h0 => sPow_ne_zero hs n
      ((bijective_cup_of_ne_zero_one hs _).1 (h0.trans (map_zero _).symm))

/-- For `p = 2`, `Hⁿ(Bℤ/2; 𝔽₂)` is spanned by `sⁿ` for every nonzero `s ∈ H¹`. -/
theorem exists_smul_sPow {s : Coh 2 1} (hs : s ≠ 0) (n : ℕ)
    (x : Coh 2 n) : ∃ c : ZMod 2, c • sPow 2 s n = x :=
  exists_smul_eq_of_ne_zero 2 (sPow_ne_zero hs n) x

end TopComb.CyclicCohomologyRing
