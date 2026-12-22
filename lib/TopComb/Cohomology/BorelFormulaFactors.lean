module

public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Linear factors for Borel localization

We allow an infinite family of pairwise nonassociate linear forms, one for each
codimension-one subgroup. The global multiplicative system consists of products
of these forms and units. The system at one subgroup omits its defining form.
Both systems are closed under taking divisors.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open MvPolynomial

variable {ι σ K : Type*} [Field K]

/-- The defining linear forms for distinct hyperplanes, up to nonzero scalar. -/
structure Forms (ι σ K : Type*) [Field K] where
  s : ι → MvPolynomial σ K
  hom : ∀ i, (s i).IsHomogeneous 1
  ne : ∀ i, s i ≠ 0
  distinct : ∀ ⦃i j⦄, Associated (s i) (s j) → i = j

lemma totalDegree_associated {a b : MvPolynomial σ K} (ha : a ≠ 0) (hab : Associated a b) :
    a.totalDegree = b.totalDegree := by
  obtain ⟨u, rfl⟩ := hab
  have h : IsUnit (↑u : MvPolynomial σ K) := u.isUnit
  have hu : (↑u : MvPolynomial σ K).totalDegree = 0 :=
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2
  rw [totalDegree_mul_of_isDomain ha h.ne_zero, hu, add_zero]

namespace Forms

variable (L : Forms ι σ K)

theorem prime (i : ι) : Prime (L.s i) := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one ((L.hom i).totalDegree (L.ne i))
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  apply L.ne i
  ext d
  exact (zero_dvd_iff.mp (hx d)).trans (by simp)

/-- The global denominator system `S`. -/
def global : Submonoid (MvPolynomial σ K) :=
  Submonoid.closure {x | IsUnit x ∨ ∃ i, Associated x (L.s i)}

/-- The denominator system `S_H` with all factors that restrict nontrivially to `H`. -/
def away (i : ι) : Submonoid (MvPolynomial σ K) where
  carrier := {x | x ∈ L.global ∧ ¬ L.s i ∣ x}
  one_mem' := ⟨L.global.one_mem, (L.prime i).not_dvd_one⟩
  mul_mem' hx hy := ⟨L.global.mul_mem hx.1 hy.1, fun h =>
    ((L.prime i).dvd_or_dvd h).elim hx.2 hy.2⟩

theorem mem_away (i : ι) (z : MvPolynomial σ K) :
    z ∈ L.away i ↔ z ∈ L.global ∧ ¬ L.s i ∣ z := Iff.rfl

theorem mem_global (i : ι) : L.s i ∈ L.global :=
  Submonoid.subset_closure (Or.inr ⟨i, Associated.refl _⟩)

theorem form_mem_away_iff (i j : ι) : L.s j ∈ L.away i ↔ i ≠ j := by
  rw [mem_away, and_iff_right (L.mem_global j)]
  exact ⟨fun h he => h (he ▸ dvd_refl _),
    fun h hd => h (L.distinct ((L.prime i).associated_of_dvd (L.prime j) hd))⟩

theorem global_of_dvd {z x : MvPolynomial σ K} (hz : z ∈ L.global) (hd : x ∣ z) :
    x ∈ L.global := by
  induction hz using Submonoid.closure_induction generalizing x with
  | one => exact Submonoid.subset_closure (Or.inl (isUnit_of_dvd_one hd))
  | mem y hy =>
      apply Submonoid.subset_closure
      rcases hy with h | ⟨i, h⟩
      · exact Or.inl (isUnit_of_dvd_unit hd h)
      rcases (L.prime i).irreducible.dvd_iff.mp (hd.trans h.dvd) with hu | ha
      · exact Or.inl hu
      exact Or.inr ⟨i, ha.symm⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      exact L.global.mul_mem (iha hx) (ihb hy)

theorem away_of_dvd {i : ι} {z x : MvPolynomial σ K} (hz : z ∈ L.away i) (hd : x ∣ z) :
    x ∈ L.away i :=
  ⟨L.global_of_dvd hz.1 hd, fun h => hz.2 (h.trans hd)⟩

/-- A product written with its finite family of multiplicities. -/
def product (m : ι →₀ ℕ) : MvPolynomial σ K :=
  m.prod fun i n => L.s i ^ n

theorem product_add (m n : ι →₀ ℕ) : L.product (m + n) = L.product m * L.product n :=
  Finsupp.prod_add_index' (fun i => pow_zero (L.s i)) (fun i => pow_add (L.s i))

theorem product_single (i : ι) (n : ℕ) : L.product (Finsupp.single i n) = L.s i ^ n :=
  Finsupp.prod_single_index (pow_zero (L.s i))

theorem product_ne (m : ι →₀ ℕ) : L.product m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (L.ne i)

theorem product_degree (m : ι →₀ ℕ) :
    (L.product m).totalDegree = ∑ i ∈ m.support, m i := by
  have h : (L.product m).IsHomogeneous (∑ i ∈ m.support, m i) :=
    IsHomogeneous.prod _ (fun i => L.s i ^ m i) (fun i => m i) fun i _ => by
      simpa only [one_mul] using (L.hom i).pow (m i)
  exact h.totalDegree (L.product_ne m)

/-- The denominator system consists exactly of finite products of the linear
forms up to a unit. -/
theorem mem_global_iff (z : MvPolynomial σ K) :
    z ∈ L.global ↔ ∃ m : ι →₀ ℕ, Associated z (L.product m) := by
  constructor
  · intro hz
    induction hz using Submonoid.closure_induction with
    | one => exact ⟨0, by simp [product]⟩
    | mem x hx =>
        rcases hx with h | ⟨i, h⟩
        · exact ⟨0, by simpa [product] using associated_one_iff_isUnit.mpr h⟩
        exact ⟨Finsupp.single i 1, by rwa [product_single, pow_one]⟩
    | mul a b _ _ iha ihb =>
        obtain ⟨m, hm⟩ := iha
        obtain ⟨n, hn⟩ := ihb
        exact ⟨m + n, by rw [product_add]; exact hm.mul_mul hn⟩
  · rintro ⟨m, hm⟩
    apply L.global_of_dvd _ hm.dvd
    exact L.global.prod_mem fun i _ => L.global.pow_mem (L.mem_global i) _

theorem product_away {m : ι →₀ ℕ} {i : ι} (hi : m i = 0) : L.product m ∈ L.away i := by
  apply (L.away i).prod_mem
  intro j hj
  have hne : i ≠ j := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) hi
  exact (L.away i).pow_mem ((L.form_mem_away_iff i j).mpr hne) _

/-- The multiplicity at a defining form is read off from divisibility by its powers. -/
theorem pow_dvd_product_iff (m : ι →₀ ℕ) (i : ι) (b : ℕ) :
    L.s i ^ b ∣ L.product m ↔ b ≤ m i := by
  have hm : L.product m = L.s i ^ m i * L.product (m.erase i) := by
    rw [← product_single, ← product_add, Finsupp.single_add_erase]
  rw [hm, ← pow_dvd_pow_iff (L.ne i) (L.prime i).not_isUnit]
  exact ⟨(L.prime i).pow_dvd_of_dvd_mul_right b
    (L.product_away (m := m.erase i) Finsupp.erase_same).2, fun h => dvd_mul_of_dvd_left h _⟩

theorem distinct_multiplicities {m n : ι →₀ ℕ} (h : Associated (L.product m) (L.product n)) :
    m = n := by
  ext i
  apply le_antisymm
  · exact (L.pow_dvd_product_iff _ _ _).mp
      (((L.pow_dvd_product_iff _ i _).mpr le_rfl).trans h.dvd)
  · exact (L.pow_dvd_product_iff _ _ _).mp
      (((L.pow_dvd_product_iff _ i _).mpr le_rfl).trans h.symm.dvd)

end Forms

end TopComb.BorelFormula
