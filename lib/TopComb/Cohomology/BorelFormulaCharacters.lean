module

public import TopComb.Cohomology.BorelFormulaHyperplanes
public import TopComb.Cohomology.ElementaryCharacters

/-!
# Comparing the polynomial and cohomological denominator systems

A product of characters gives both a polynomial and an actual cup product of
pullbacks of the cyclic periodicity class. For the whole group and for every
hyperplane, the two products satisfy the same test for membership in the
corresponding multiplicative systems. This does not require a presentation
theorem for the entire cohomology ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelFormula

open ElementaryLocalization Volovikov MvPolynomial

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] {σ : Type*} [Fintype σ]
  (b : G ≃* Multiplicative (σ → ZMod p))

local notation "Cₚ" => Multiplicative (ZMod p)

/-- Evaluate the same character expression as a product of defining polynomials
and as a cup product in the actual singular cohomology of `BG`. -/
inductive CharacterProduct : MvPolynomial σ (ZMod p) → BorelClass G (ZMod p) → Prop
  | one : CharacterProduct 1 ⟨0, (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne⟩
  | factor (χ : G →* Cₚ) : CharacterProduct (form b χ) (linear χ)
  | mul {x y : MvPolynomial σ (ZMod p)} (a c : BorelClass G (ZMod p)) (n : ℕ)
      (h : a.1 + c.1 = n) : CharacterProduct x a → CharacterProduct y c →
      CharacterProduct (x * y) ⟨n, (TopCat.of (classifyingSpace G)).singularCup (ZMod p)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom
        a.1 c.1 n h a.2 c.2⟩

include b in
omit [Fintype σ] in
theorem pow_eq_one (g : G) : g ^ p = 1 := by
  apply b.injective
  rw [map_pow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext i
  simp

/-- Every actual denominator has a character expression. -/
theorem exists_characterProduct {H : Subgroup G} {a : BorelClass G (ZMod p)}
    (ha : a ∈ denominators p H) :
    ∃ z, CharacterProduct b z a := by
  change Factors p H a at ha
  induction ha with
  | one => exact ⟨_, .one⟩
  | linear χ _ => exact ⟨_, .factor χ⟩
  | mul a c n h _ _ ihx ihy =>
      obtain ⟨_, hx⟩ := ihx
      obtain ⟨_, hy⟩ := ihy
      exact ⟨_, .mul a c n h hx hy⟩

/-- Conversely every polynomial denominator is obtained in this way up to a unit. -/
theorem exists_characterProduct_of_global {z : MvPolynomial σ (ZMod p)}
    (hz : z ∈ (hyperplaneForms b).global) :
    ∃ x a, Associated z x ∧ CharacterProduct b x a := by
  induction hz using Submonoid.closure_induction with
  | one => exact ⟨_, _, Associated.refl _, .one⟩
  | mem x hx =>
      rcases hx with h | ⟨H, h⟩
      · exact ⟨_, _, associated_one_iff_isUnit.mpr h, .one⟩
      exact ⟨_, _, h, .factor H.character⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨x', a, hx', ha⟩ := ihx
      obtain ⟨y', c, hy', hc⟩ := ihy
      exact ⟨_, _, hx'.mul_mul hy', .mul a c _ rfl ha hc⟩

namespace CharacterProduct

variable {b} {z : MvPolynomial σ (ZMod p)} {a : BorelClass G (ZMod p)}
  (ha : CharacterProduct b z a)

include ha

/-- On the orbit `G/H` the cup product survives precisely when each character
in it is nontrivial on `H`. -/
theorem denominator_iff_not_vanishes (H : Subgroup G) :
    a ∈ denominators p H ↔ ¬ a.VanishesOn (DiscreteOrbit H) := by
  constructor
  · exact fun h hz =>
      (mem_family (pow_eq_one b) H H).mp ⟨a, h, hz⟩ le_rfl
  induction ha with
  | one => exact fun _ => Factors.one
  | factor χ => exact fun h => Factors.linear _ (fun he => h (linear_vanishesOn H χ he))
  | mul a c n h _ _ iha ihc =>
    intro hne
    exact Factors.mul a c n h
      (iha fun hz => hne (BorelClass.vanishesOn_mul a c n h (.inl hz)))
      (ihc fun hz => hne (BorelClass.vanishesOn_mul a c n h (.inr hz)))

/-- The polynomial and cup-product criteria agree for any divisor-closed
denominator system with the stated test on individual factors. -/
private theorem mem_iff (H : Subgroup G) (S : Submonoid (MvPolynomial σ (ZMod p)))
    (hd : ∀ ⦃x y⦄, y ∈ S → x ∣ y → x ∈ S)
    (hc : ∀ χ : G →* Cₚ, form b χ ∈ S ↔ ¬ H ≤ χ.ker) :
    z ∈ S ↔ a ∈ denominators p H := by
  induction ha with
  | one => exact iff_of_true S.one_mem Factors.one
  | factor χ =>
      rw [hc]
      refine ⟨fun h => Factors.linear _ h, ?_⟩
      intro h he
      exact (CharacterProduct.factor (b := b) χ).denominator_iff_not_vanishes H |>.mp h
        (linear_vanishesOn H χ he)
  | mul a c n h ha hc' iha ihc =>
      constructor
      · intro hxy
        exact Factors.mul a c n h (iha.mp (hd hxy (dvd_mul_right _ _)))
          (ihc.mp (hd hxy (dvd_mul_left _ _)))
      intro hmem
      have hne := ((ha.mul a c n h hc').denominator_iff_not_vanishes H).mp hmem
      exact S.mul_mem
        (iha.mpr ((ha.denominator_iff_not_vanishes H).mpr
          fun hz => hne (BorelClass.vanishesOn_mul a c n h (.inl hz))))
        (ihc.mpr ((hc'.denominator_iff_not_vanishes H).mpr
          fun hz => hne (BorelClass.vanishesOn_mul a c n h (.inr hz))))

/-- The two global systems `S` agree on all products of characters. -/
theorem mem_global_iff :
    z ∈ (hyperplaneForms b).global ↔ a ∈ denominators p ⊤ := by
  apply ha.mem_iff _ _ (fun _ _ => (hyperplaneForms b).global_of_dvd)
  intro χ
  rw [form_mem_global_iff, top_le_iff, MonoidHom.ker_eq_top_iff]

/-- The two systems `S_H` agree on all products of characters. -/
theorem mem_away_iff (H : Hyperplane p G) :
    z ∈ (hyperplaneForms b).away H ↔ a ∈ denominators p H.val :=
  ha.mem_iff _ _ (fun _ _ => (hyperplaneForms b).away_of_dvd) (form_mem_away_iff b H)

/-- Nonzero polynomial products have the expected cohomological grading. -/
theorem degree (hz : z ≠ 0) : a.1 = periodicityDegree p * z.totalDegree := by
  induction ha with
  | one => simp
  | factor χ =>
    rw [(form_homogeneous b χ).totalDegree hz, mul_one]
    rfl
  | mul a c n h _ _ iha ihc =>
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hz
    change n = _
    rw [← h, iha hx, ihc hy, totalDegree_mul_of_isDomain hx hy, mul_add]

end CharacterProduct

end TopComb.BorelFormula
