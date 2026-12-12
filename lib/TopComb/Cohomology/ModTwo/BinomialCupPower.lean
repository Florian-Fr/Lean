module

public import TopComb.Cohomology.ModTwo.CupAction
public import TopComb.Cohomology.Powers
public import TauCeti.Data.Nat.Choose.Lucas
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopComb.Cohomology.Singular

public section

/-!
# Heights of sums of pulled-back classes

If mod-two classes on two factors have heights p and q, the sum of
their pullbacks has height p+q whenever the corresponding binomial coefficient
is odd. The surviving term is detected by the Kronecker pairing.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/BinomialCupPower.lean`.
-/

noncomputable section
namespace TopComb.Height
open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti
open TopComb.Postnikov (pull)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Over `F₂` a nonzero cohomology class pairs nontrivially with some homology class. -/
theorem exists_kronecker_ne_zero {p : ℕ} (a : H X p) (ha : a ≠ 0) :
    ∃ x, (TopCat.of X).singularKronecker F p a x ≠ 0 := by
  by_contra! hz
  apply ha
  apply ((TopCat.of X).singularKroneckerEquivOfProjectiveHomology R R p).injective
  rw [map_zero, TopCat.singularKroneckerEquivOfProjectiveHomology_apply]
  ext x
  exact hz x

/-- Over F₂ the external product of two nonzero singular cohomology classes is nonzero. -/
theorem external_cup_ne_zero {p q n : ℕ} (h : p+q=n) (a : H X p) (b : H Y q) (ha : a ≠ 0) (hb : b ≠ 0) :
    cup h (pull (ContinuousMap.fst : C(X×Y,X)) R p a) (pull (ContinuousMap.snd : C(X×Y,Y)) R q b) ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_kronecker_ne_zero a ha
  obtain ⟨y,hy⟩ := exists_kronecker_ne_zero b hb
  obtain ⟨z,hz⟩ := TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := F)
    (TopCat.of X) (TopCat.of Y) h a b x y
  intro he
  change (TopCat.of (X×Y)).singularKronecker F n (cup h (pull ContinuousMap.fst R p a)
    (pull ContinuousMap.snd R q b)) z = _ at hz
  rw [he, map_zero] at hz
  exact (mul_ne_zero hx hy) hz.symm

private theorem odd_cast_end {m : ℕ} (hm : Odd m) :
    (m : AddMonoid.End (Total X)) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have two : (2 : AddMonoid.End (Total X)) = 0 := by
    apply DFunLike.ext
    intro t
    rw [AddMonoid.End.ofNat_apply, two_nsmul]
    change t+t=0
    rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, two, zero_mul, zero_add]

/-- The top power on a product when the binomial coefficient is odd. Positive
powers p and q are indexed by i=p−1 and j=q−1 in `power`. -/
theorem binomial_product_power (a : H X 1) (b : H Y 1) (i j : ℕ)
    (ha : power a i ≠ 0) (ha' : power a (i+1) = 0)
    (hb : power b j ≠ 0) (hb' : power b (j+1) = 0)
    (odd : Odd ((i+1+(j+1)).choose (i+1))) :
    power (pull (ContinuousMap.fst : C(X×Y,X)) R 1 a + pull (ContinuousMap.snd : C(X×Y,Y)) R 1 b)
      (i+1+j) ≠ 0 := by
  let A := pull (ContinuousMap.fst : C(X×Y,X)) R 1 a
  let B := pull (ContinuousMap.snd : C(X×Y,Y)) R 1 b
  let P := cupAction A
  let Q := cupAction B
  let n := i+1+(j+1)
  have nilP : P^(i+2) = 0 := by
    change cupAction A^(i+2) = _
    rw [← cupAction_power, ← Geometry.height_map, ha', map_zero, cupAction_zero]
  have nilQ : Q^(j+2) = 0 := by
    change cupAction B^(j+2) = _
    rw [← cupAction_power, ← Geometry.height_map, hb', map_zero, cupAction_zero]
  have mixed : P^(i+1) * Q^(j+1) ≠ 0 := by
    change cupAction A^_ * cupAction B^_ ≠ _
    rw [← cupAction_power, ← cupAction_power, ← cupAction_product (n := n) rfl,
      ← cupAction_zero n]
    apply (cupAction_injective n).ne
    rw [← Geometry.height_map, ← Geometry.height_map]
    exact external_cup_ne_zero rfl _ _ ha hb
  have top : (P+Q)^n = P^(i+1) * Q^(j+1) := by
    rw [(cupAction_commute A B).add_pow]
    rw [Finset.sum_eq_single (i+1)]
    · rw [show n-(i+1)=j+1 by dsimp [n]; omega, odd_cast_end odd, mul_one]
    · intro k hk hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [pow_eq_zero_of_le (by dsimp [n]; omega : j+2 ≤ n-k) nilQ, mul_zero, zero_mul]
      · rw [pow_eq_zero_of_le (by omega : i+2 ≤ k) nilP, zero_mul, zero_mul]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by dsimp [n]; omega)))
  intro hz
  apply mixed
  rw [← top]
  change (cupAction A + cupAction B)^n = 0
  rw [← cupAction_add]
  have eq : n = (i+1+j)+1 := by dsimp [n]; omega
  rw [eq, ← cupAction_power, hz, cupAction_zero]

end TopComb.Height
