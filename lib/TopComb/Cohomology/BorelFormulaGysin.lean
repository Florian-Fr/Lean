module

public import TopComb.Cohomology.BorelFormulaCharacters
public import TopComb.Cohomology.ElementaryFixed
public import Mathlib.GroupTheory.IndexNormal

/-!
# The polynomial projection and the dimension formula of Borel

Suppose an elementary abelian group acts without a common fixed point.
On each hyperplane fixed set, a power of the defining character vanishes,
and any class vanishing there can be killed on the whole space after
multiplication by a denominator. These are consequences of geometric
localization, independent of any presentation of the cohomology ring.

A graded polynomial projection on the homogeneous classes of `BG` (Exercise III.2.7.4) and three
divisibilities determine the exponents of the hyperplane forms in an Euler class
(`PolynomialPart.local_factor`), and with them the dimension formula
(`PolynomialPart.dimension_formula`). Both are applied to cohomology spheres in
`TopComb.BorelDimension`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology MulAction

namespace TopComb.BorelFormula

open ElementaryLocalization Volovikov MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] {σ : Type*} [Fintype σ]
  {X : Type} [TopologicalSpace X] [MulAction G X]

local notation "Cₚ" => Multiplicative (ZMod p)
local notation "F" => ModuleCat.of (ZMod p) (ZMod p)
local notation "P" => MvPolynomial σ (ZMod p)

/-- Cup product with the degree retained. -/
def cup (a c : BorelClass G (ZMod p)) : BorelClass G (ZMod p) :=
  ⟨a.1 + c.1, (TopCat.of (classifyingSpace G)).singularCup (ZMod p)
    (R := F) (M := F) (λ_ F).inv (λ_ F).hom a.1 c.1 _ rfl a.2 c.2⟩

/-- The properties of the polynomial quotient of `H*(BG)` needed below.
The grading is the total degree multiplied by one at two and by two otherwise. -/
structure PolynomialPart (b : G ≃* Multiplicative (σ → ZMod p)) where
  val : BorelClass G (ZMod p) → P
  one : val ⟨0, (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne⟩ = 1
  character : ∀ χ : G →* Cₚ, val (linear χ) = form b χ
  mul : ∀ a c, val (cup a c) = val a * val c
  degree : ∀ a, val a ≠ 0 → a.1 = periodicityDegree p * (val a).totalDegree

variable {b : G ≃* Multiplicative (σ → ZMod p)} (π : PolynomialPart b)

theorem PolynomialPart.of_product {a : BorelClass G (ZMod p)} {z : P}
    (h : CharacterProduct b z a) : π.val a = z := by
  induction h with
  | one => exact π.one
  | factor χ => exact π.character χ
  | mul a c n h _ _ iha ihc =>
    subst n
    exact (π.mul a c).trans (congrArg₂ (· * ·) iha ihc)

theorem PolynomialPart.of_powers {x a : BorelClass G (ZMod p)}
    (h : BorelClass.Powers x a) : ∃ m : ℕ, π.val a = π.val x ^ m := by
  induction h with
  | one => exact ⟨0, π.one.trans (pow_zero _).symm⟩
  | self => exact ⟨1, (pow_one _).symm⟩
  | mul a c n h _ _ iha ihc =>
    subst n
    obtain ⟨i, hi⟩ := iha
    obtain ⟨j, hj⟩ := ihc
    exact ⟨i + j, (π.mul a c).trans (by rw [hi, hj, pow_add])⟩

/-- The three divisibilities supplied by localization recover each exponent. -/
theorem PolynomialPart.local_factor (H : Hyperplane p G)
    {e u : BorelClass G (ZMod p)} {m : Hyperplane p G →₀ ℕ}
    (hm : Associated (π.val e) ((hyperplaneForms b).product m))
    (hpow : ∃ a, BorelClass.Powers (linear H.character) a ∧ π.val u ∣ π.val a)
    (hfor : π.val u ∣ π.val e)
    (hback : ∃ s ∈ denominators p H.val, π.val e ∣ π.val (cup s u)) :
    Associated (π.val u) ((hyperplaneForms b).s H ^ m H) := by
  let L := hyperplaneForms b
  obtain ⟨a, ha, hz⟩ := hpow
  obtain ⟨i, hi⟩ := π.of_powers ha
  rw [π.character] at hi
  have hd : π.val u ∣ L.s H ^ i := hz.trans (dvd_of_eq hi)
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow (L.prime H) i).mp hd
  have hle : j ≤ m H := (L.pow_dvd_product_iff m H j).mp
    (hj.symm.dvd.trans (hfor.trans hm.dvd))
  obtain ⟨s, hs, hsu⟩ := hback
  obtain ⟨z, hz⟩ := exists_characterProduct b hs
  have haway := (hz.mem_away_iff H).mpr hs
  have hdiv := ((L.pow_dvd_product_iff m H _).mpr le_rfl).trans (hm.symm.dvd.trans
    hsu)
  rw [π.mul, π.of_product hz] at hdiv
  have hge : m H ≤ j := (pow_dvd_pow_iff (L.ne H) (L.prime H).not_isUnit).mp
    (((L.prime H).pow_dvd_of_dvd_mul_left _ haway.2 hdiv).trans hj.dvd)
  exact (le_antisymm hle hge) ▸ hj

/-- Both the support and the sum in III.(4.40), expressed in terms of the
degrees of the Euler classes. -/
def DimensionFormula (e : BorelClass G (ZMod p)) (u : Hyperplane p G → BorelClass G (ZMod p)) :
    Prop :=
  ∃ m : Hyperplane p G →₀ ℕ, Associated (π.val e) ((hyperplaneForms b).product m) ∧
    (∀ H, Associated (π.val (u H)) ((hyperplaneForms b).s H ^ m H)) ∧
    (∀ H, (u H).1 = periodicityDegree p * m H) ∧
    (∀ H, 0 < (u H).1 ↔ (hyperplaneForms b).s H ∣ π.val e) ∧
    e.1 = ∑ H ∈ m.support, (u H).1

theorem PolynomialPart.dimension_formula {e : BorelClass G (ZMod p)}
    {u : Hyperplane p G → BorelClass G (ZMod p)}
    {m : Hyperplane p G →₀ ℕ} (hm : Associated (π.val e) ((hyperplaneForms b).product m))
    (hu : ∀ H, Associated (π.val (u H)) ((hyperplaneForms b).s H ^ m H)) :
    DimensionFormula π e u := by
  let L := hyperplaneForms b
  have hd (H : Hyperplane p G) : (u H).1 = periodicityDegree p * m H := by
    have hn := pow_ne_zero (m H) (L.ne H)
    rw [π.degree _ ((hu H).ne_zero_iff.mpr hn),
      ← totalDegree_associated hn (hu H).symm, ((L.hom H).pow _).totalDegree hn, one_mul]
  refine ⟨m, hm, hu, hd, ?_, ?_⟩
  · intro H
    have hw : 0 < periodicityDegree p := by unfold periodicityDegree; split <;> decide
    rw [hd, Nat.mul_pos_iff_of_pos_left hw, hm.dvd_iff_dvd_right,
      ← pow_one ((hyperplaneForms b).s H), Forms.pow_dvd_product_iff]
    exact Nat.succ_le_iff.symm
  · have hn := L.product_ne m
    rw [π.degree _ (hm.ne_zero_iff.mpr hn), ← totalDegree_associated hn hm.symm,
      Forms.product_degree, Finset.mul_sum]
    exact Finset.sum_congr rfl fun H _ => (hd H).symm

theorem DimensionFormula.sum [Fintype (Hyperplane p G)]
    {e : BorelClass G (ZMod p)} {u : Hyperplane p G → BorelClass G (ZMod p)}
    (h : DimensionFormula π e u) : e.1 = ∑ H, (u H).1 := by
  obtain ⟨m, _, _, hd, _, hs⟩ := h
  rw [hs]
  exact Finset.sum_subset (Finset.subset_univ _) fun H _ hH => by
    rw [hd, Finsupp.notMem_support_iff.mp hH, mul_zero]

section Geometry

variable [T2Space X] [ContinuousConstSMul G X] [ParacompactSpace X]

/-- If there are no global fixed points then a power of the character with
kernel `H` vanishes on `X^H`. This includes the case of an empty `X^H`. -/
theorem exists_power_vanishesOn_fixed [Finite G] (hX : Cech.Finitistic X)
    (hfree : fixedPoints G X = ∅) (H : Hyperplane p G) :
    ∃ a, BorelClass.Powers (linear H.character) a ∧ a.VanishesOn (fixed H.val X) := by
  have hc := isClosed_fixed (X := X) H.val
  have : ParacompactSpace (fixed H.val X) := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  apply exists_mem_vanishesOn (BorelClass.isMultiplicative_powers (linear H.character))
  apply OrbitCover.finiteType (hX.subtype_of_isClosed hc)
  intro x
  refine ⟨_, BorelClass.Powers.self, linear_vanishesOn _ _ ?_⟩
  rw [H.ker_character]
  have hle : H.val ≤ stabilizer G x := fun g hg => Subtype.ext
    (show (g : G) • x.val = x.val from x.property ⟨g, hg⟩)
  by_contra h
  have htop := (Subgroup.isCoatom_of_index_prime
    (show H.val.index.Prime by rw [H.property]; exact hp.out)).2 _ (lt_of_le_not_ge hle h)
  have hx : x.val ∈ fixedPoints G X := fun g =>
    congrArg Subtype.val (show g • x = x from
      (show g ∈ stabilizer G x by rw [htop]; trivial))
  rw [hfree] at hx
  exact hx

/-- Geometric localization on `X^H → X` transports a vanishing class to a
vanishing product on `X`. -/
theorem vanishes_after_denominator [Finite G] (hexp : ∀ g : G, g ^ p = 1)
    (hX : Cech.Finitistic X) (H : Subgroup G) (htaut : IsBorelTaut F (fixed H X))
    (a : BorelClass G (ZMod p)) (ha : a.VanishesOn (fixed H X)) :
    ∃ s ∈ denominators p H, (cup s a).VanishesOn X := by
  let f := subMulActionIncl (fixed H X)
  have h : borelCohomologyMap f a.1
      (borelBaseCohomologyPullback G X F (ZMod p) F a.1 a.2) = 0 := by
    unfold BorelClass.VanishesOn at ha
    rw [← borelBaseProj_comp_borelMap f, singularCohomologyMap_ofHom_comp_apply] at ha
    exact ha
  obtain ⟨s, hs, hsa⟩ := (localization hexp hX F H htaut).1 a.1 _ h
  refine ⟨s, hs, ?_⟩
  rw [borelCupAction_apply] at hsa
  unfold BorelClass.VanishesOn cup
  rw [← TopCat.singularCup_naturality]
  exact hsa

end Geometry

end TopComb.BorelFormula
