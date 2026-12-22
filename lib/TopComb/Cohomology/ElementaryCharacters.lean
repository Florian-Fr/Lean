module

public import TopComb.Cohomology.BorelLocalizationCyclic
public import TopComb.Cohomology.BorelBasics
public import TopComb.Volovikov.Kunneth

/-!
# Character classes for localization at a subgroup

For a finite elementary abelian group and a subgroup `H`, invert the Euler classes
of the characters nontrivial on `H` (tom Dieck, *Transformation Groups*, III.3, III.4).
Their products remain regular on every subgroup containing `H`. On any other
orbit a single factor already vanishes.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.ElementaryLocalization

open Volovikov

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]

/-- The cyclic periodicity generator, in degree one at two and degree two otherwise. -/
def generator (p : ℕ) [Fact p.Prime] : CyclicCohomologyRing.Coh p (periodicityDegree p) :=
  Classical.choose (exists_injective_singularCup p)

/-- The class of a one-dimensional character. -/
def linear (χ : G →* Multiplicative (ZMod p)) : BorelClass G (ZMod p) :=
  ⟨periodicityDegree p, TopCat.singularCohomologyMap
    (TopCat.ofHom χ.classifyingSpaceMap) _ (generator p)⟩

/-- The multiplicative set `S_H` of products of linear forms whose restriction
to `H` is nonzero. -/
inductive Factors (p : ℕ) [Fact p.Prime] (H : Subgroup G) : BorelClass G (ZMod p) → Prop
  | one : Factors p H ⟨0, (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne⟩
  | linear (χ : G →* Multiplicative (ZMod p)) (hχ : ¬ H ≤ χ.ker) :
      Factors p H (linear χ)
  | mul (a b : BorelClass G (ZMod p)) (n : ℕ) (h : a.1 + b.1 = n) :
      Factors p H a → Factors p H b →
      Factors p H ⟨n, (TopCat.of (classifyingSpace G)).singularCup (ZMod p)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom
        a.1 b.1 n h a.2 b.2⟩

/-- The set of denominators for localization at `H`. -/
def denominators (p : ℕ) [Fact p.Prime] (H : Subgroup G) : Set (BorelClass G (ZMod p)) :=
  {s | Factors p H s}

theorem multiplicative (p : ℕ) [Fact p.Prime] (H : Subgroup G) :
    IsMultiplicative (denominators p H) :=
  ⟨.one, fun a ha b hb n h => .mul a b n h ha hb⟩

/-- A homogeneous class is regular if left multiplication is injective in every degree. -/
def Regular {K : Type} [Group K] {d : ℕ}
    (c : (TopCat.of (classifyingSpace K)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) d) : Prop :=
  ∀ (i m : ℕ) (h : d + i = m), Function.Injective
    ((TopCat.of (classifyingSpace K)).singularCup (ZMod p)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom d i m h c)

section Regular

variable {K : Type} [Group K]

local notation "BK" => (TopCat.of (classifyingSpace K))
local notation "coeff" => (𝟙_ (ModuleCat (ZMod p)))

/-- Regularity is preserved by taking cup products. -/
theorem Regular.mul {d e n : ℕ} (h : d + e = n)
    {a : (BK).singularCohomology coeff (ZMod p) coeff d} {b : (BK).singularCohomology coeff (ZMod p) coeff e}
    (ha : Regular a) (hb : Regular b) :
    Regular ((BK).singularCup (ZMod p) (λ_ coeff).inv (λ_ coeff).hom d e n h a b) := by
  intro i m hi x y hxy
  have he : d + (e + i) = m := by omega
  rw [(BK).singularCup_assoc_unit (ZMod p) h hi rfl he,
    (BK).singularCup_assoc_unit (ZMod p) h hi rfl he] at hxy
  exact hb i _ rfl (ha _ _ he hxy)

/-- In particular no denominator restricts to the zero class. -/
theorem Regular.ne_zero {d : ℕ} {a : (BK).singularCohomology coeff (ZMod p) coeff d}
    (ha : Regular a) : a ≠ 0 := by
  intro hz
  apply singularCohomologyZeroOne_ne_zero (F := ZMod p) (X := BK) (classifyingSpaceBasepoint K)
  apply ha 0 d (add_zero d)
  rw [map_zero]
  exact ((BK).singularCup_singularCohomologyZeroOne_right (add_zero _) a).trans hz

/-- Denominators are regular after pullback along any homomorphism of elementary
abelian groups whose image contains `H`. -/
theorem regular_map (hcomm : ∀ g h : K, g * h = h * g) (hexp : ∀ g : K, g ^ p = 1)
    {H : Subgroup G} (φ : K →* G) (hφ : H ≤ φ.range)
    {a : BorelClass G (ZMod p)} (ha : a ∈ denominators p H) :
    Regular (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) a.1 a.2) := by
  change Factors p H a at ha
  induction ha with
  | one =>
    simp only [singularCohomologyMap_singularCohomologyZeroOne]
    intro i m h
    obtain rfl : m = i := by simpa using h.symm
    exact fun x y hxy => ((BK).singularCup_singularCohomologyZeroOne_left h x).symm.trans
      (hxy.trans ((BK).singularCup_singularCohomologyZeroOne_left h y))
  | linear χ hχ =>
    have hne : χ.comp φ ≠ 1 := by
      intro heq
      apply hχ
      intro g hg
      obtain ⟨k, rfl⟩ := hφ hg
      exact DFunLike.congr_fun heq k
    have hr := injective_singularCup_classifyingSpaceMap hcomm hexp (χ.comp φ) hne
      (generator p) (Classical.choose_spec (exists_injective_singularCup p))
    rw [MonoidHom.classifyingSpaceMap_comp, Volovikov.singularCohomologyMap_ofHom_comp_apply] at hr
    exact hr
  | mul a b n h _ _ iha ihb =>
    exact (TopCat.singularCup_naturality (TopCat.ofHom φ.classifyingSpaceMap) (ZMod p)
      (λ_ coeff).inv (λ_ coeff).hom _ _ n h a.2 b.2) ▸ Regular.mul h iha ihb

end Regular

/-- Every denominator is a non-zero-divisor in the cohomology of the group. -/
theorem regular (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G}
    {a : BorelClass G (ZMod p)} (ha : a ∈ denominators p H) : Regular a.2 := by
  have h := regular_map mul_comm hexp (MonoidHom.id G) (fun g _ => ⟨g, rfl⟩) ha
  rw [MonoidHom.classifyingSpaceMap_id, TopCat.ofHom_id, TopCat.singularCohomologyMap_id] at h
  exact h

/-- An `H`-fixed point prevents any denominator from vanishing on the space.
The action can have a nontrivial quotient by `H`. -/
theorem not_vanishesOn {X : Type} [TopologicalSpace X] [MulAction G X]
    (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G}
    (hx : (MulAction.fixedPoints H X).Nonempty) {a : BorelClass G (ZMod p)}
    (ha : a ∈ denominators p H) : ¬ a.VanishesOn X := by
  intro hz
  have hr := regular_map (@mul_comm H _) (fun g : H => Subtype.ext
    (show (g : G) ^ p = 1 from hexp g)) H.subtype (fun g hg => ⟨⟨g, hg⟩, rfl⟩) ha
  apply hr.ne_zero
  apply borelBaseCohomologyPullback_injective hx
  rw [map_zero]
  exact singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero
    H.subtype (ContinuousMap.id X) (fun _ _ => rfl) a.2 hz

/-- A character trivial on `K` pulls back to zero on the orbit `G/K`. -/
theorem linear_vanishesOn (K : Subgroup G) (χ : G →* Multiplicative (ZMod p))
    (hk : K ≤ χ.ker) : (linear χ).VanishesOn (DiscreteOrbit K) := by
  let C := Multiplicative (ZMod p)
  let B := DiscreteOrbit (⊥ : Subgroup C)
  let f : C(DiscreteOrbit K, B) :=
    ⟨fun x => QuotientGroup.mk (QuotientGroup.lift K χ hk x), continuous_of_discreteTopology⟩
  have heq (g : G) (y : DiscreteOrbit K) : f (g • y) = χ g • f y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    change QuotientGroup.mk (s := (⊥ : Subgroup C)) (χ (g * x)) =
      χ g • QuotientGroup.mk (χ x)
    exact congrArg (QuotientGroup.mk (s := (⊥ : Subgroup C))) (map_mul χ g x)
  have hZ : Subsingleton ((TopCat.of (Quotient (MulAction.orbitRel C B))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p)))
      (periodicityDegree p)) :=
    ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_point
      _ _ _ _ (n := periodicityDegree p) (by unfold periodicityDegree; split <;> decide))
  exact singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero χ f heq (generator p)
    (singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap
      isQuotientCoveringMap_discreteOrbit_bot hZ _)

/-- Separation by a character of the quotient. -/
theorem exists_linear (hexp : ∀ g : G, g ^ p = 1) {H K : Subgroup G} (h : ¬ H ≤ K) :
    ∃ χ : G →* Multiplicative (ZMod p), ¬ H ≤ χ.ker ∧ K ≤ χ.ker := by
  obtain ⟨g, hg, hg'⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ K from h)
  have hq (x : G ⧸ K) : x ^ p = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_pow, hexp, map_one]
  obtain ⟨ψ, hψ⟩ := exists_hom_ne_one hq (g := QuotientGroup.mk' K g)
    (fun he => hg' (QuotientGroup.eq_one_iff g |>.mp he))
  refine ⟨ψ.comp (QuotientGroup.mk' K), fun hle => hψ (hle hg), fun x hx => ?_⟩
  change ψ (QuotientGroup.mk x : G ⧸ K) = 1
  rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]

/-- The family of orbits killed by localization at `H` consists precisely of
the subgroups not containing `H` (tom Dieck, III.4, p. 205). -/
theorem mem_family (hexp : ∀ g : G, g ^ p = 1) (H K : Subgroup G) :
    K ∈ borelFamily (ZMod p) (denominators p H) ↔ ¬ H ≤ K := by
  constructor
  · rintro ⟨a, ha, hz⟩ h
    refine not_vanishesOn (X := DiscreteOrbit K) hexp ⟨QuotientGroup.mk 1, ?_⟩ ha hz
    intro g
    change (g : G) • QuotientGroup.mk (s := K) 1 = QuotientGroup.mk 1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact (QuotientGroup.eq_one_iff (g : G)).mpr (h g.property) |>.trans (map_one
      (QuotientGroup.mk' K)).symm
  · intro h
    obtain ⟨χ, hχ, hk⟩ := exists_linear hexp h
    exact ⟨_, Factors.linear χ hχ, linear_vanishesOn K χ hk⟩

end TopComb.ElementaryLocalization
