module

public import TopComb.Cohomology.BorelFormulaGysin

/-!
# Borel's formula with a nonempty fixed sphere

Let `z` be a class on the global fixed space. For a space containing it,
consider the base classes whose products with `z` extend over that space.
A principal generator for these classes is the Euler input. Localization on
the spaces themselves then gives the factorization and dimension formula,
without assuming localization of a pair or a relative Thom comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology MulAction

namespace TopComb.BorelFormula

open ElementaryLocalization Volovikov

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] {r : ℕ}
  {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [MulAction G X] [MulAction G Y] [MulAction G W]

local notation "F" => ModuleCat.of (ZMod p) (ZMod p)
local notation "B" => BorelClass G (ZMod p)
local notation "Z" => fixedSetSubMulAction G X

/-- The base multiple of `z` by `a` extends along `j`. -/
def Extends (j : EquivariantMap G Y X) (z : borelCohomology G Y F (ZMod p) F r) (a : B) :
    Prop :=
  ∃ (n : ℕ) (h : a.1 + r = n) (x : borelCohomology G X F (ZMod p) F n),
    borelCohomologyMap j n x = borelCupAction (ZMod p) F a.1 r n h a.2 z

/-- The principal image condition for an Euler class. -/
structure EulerImage (j : EquivariantMap G Y X)
    (z : borelCohomology G Y F (ZMod p) F r) (e : B) : Prop where
  lift : Extends j z e
  exact : ∀ a : B, Extends j z a → ∃ c, a = cup e c

theorem EulerImage.dvd {σ : Type*} [Fintype σ] {b : G ≃* Multiplicative (σ → ZMod p)}
    (π : PolynomialPart b) {j : EquivariantMap G Y X}
    {z : borelCohomology G Y F (ZMod p) F r} {e a : B} (he : EulerImage j z e)
    (h : Extends j z a) : π.val e ∣ π.val a := by
  obtain ⟨c, rfl⟩ := he.exact a h
  exact ⟨_, π.mul _ _⟩

theorem Extends.restrict {j : EquivariantMap G Y W} {f : EquivariantMap G W X}
    {z : borelCohomology G Y F (ZMod p) F r} {a : B} (h : Extends (f.comp j) z a) :
    Extends j z a := by
  obtain ⟨n, hn, x, hx⟩ := h
  rw [borelCohomologyMap_comp] at hx
  exact ⟨n, hn, borelCohomologyMap f n x, hx⟩

private theorem cup_assoc (a c : B) (z : borelCohomology G Y F (ZMod p) F r)
    {n : ℕ} (h : c.1 + r = n) (h' : (cup a c).1 + r = a.1 + n) :
    borelCupAction (ZMod p) F a.1 n (a.1 + n) rfl a.2
      (borelCupAction (ZMod p) F c.1 r n h c.2 z) =
    borelCupAction (ZMod p) F (cup a c).1 r _ h' (cup a c).2 z := by
  rw [borelCupAction_apply, borelCupAction_apply, borelCupAction_apply]
  unfold borelBaseCohomologyPullback borelCohomology cup
  rw [← TopCat.singularCup_naturality]
  exact ((TopCat.of (borelSpace G Y)).singularCup_assoc_unit (ZMod p) rfl h' h rfl _ _ z).symm

/-- A class extending over the smaller space extends over the larger one
after multiplying by a denominator. -/
theorem Extends.after_denominator {j : EquivariantMap G Y W} {f : EquivariantMap G W X}
    {z : borelCohomology G Y F (ZMod p) F r} {a : B} (h : Extends j z a)
    {S : Set B} (hf : IsBorelLocalIso F S f) : ∃ s ∈ S, Extends (f.comp j) z (cup s a) := by
  obtain ⟨n, hn, x, hx⟩ := h
  obtain ⟨s, hs, y, hy⟩ := hf.2 n x
  have he : (cup s a).1 + r = s.1 + n := (Nat.add_assoc s.1 a.1 r).trans (congrArg _ hn)
  refine ⟨s, hs, _, he, y, ?_⟩
  rw [borelCohomologyMap_comp, ConcreteCategory.comp_apply, hy,
    ← borelCupAction_borelCohomologyMap, hx]
  exact cup_assoc s a z hn he

/-- Inclusion of the global fixed set into the subgroup fixed set. -/
def fixedInclusion (X : Type) [TopologicalSpace X] [MulAction G X] (H : Subgroup G) :
    EquivariantMap G (fixedSetSubMulAction G X) (fixed H X) :=
  subMulActionInclOfLE (fun _ hx h => hx h.val)

variable [T2Space X] [ContinuousConstSMul G X] [ParacompactSpace X]

/-- On a hyperplane fixed set the complement of the global fixed set has
constant stabilizer `H`. Localizing there only needs the defining character. -/
theorem exists_fixed_power_extension [Finite G] (hX : Cech.Finitistic X) (H : Hyperplane p G)
    (ht : IsBorelTaut F (fixedSetSubMulAction G (fixed H.val X)))
    (z : borelCohomology G Z F (ZMod p) F r) :
    ∃ a, BorelClass.Powers (linear H.character) a ∧ Extends (fixedInclusion X H.val) z a := by
  let A := fixed H.val X
  let D := fixedSetSubMulAction G A
  have hc := isClosed_fixed (X := X) H.val
  have : ParacompactSpace A := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hl := borelLocalization_of_finitistic (hX.subtype_of_isClosed hc)
    (BorelClass.isMultiplicative_powers (linear H.character)) F
    (isClosed_fixedSetSubMulAction G A) ht (by
      intro x hx
      refine ⟨_, BorelClass.Powers.self, linear_vanishesOn _ _ ?_⟩
      rw [H.ker_character]
      have hle : H.val ≤ stabilizer G x := fun g hg => Subtype.ext
        (show (g : G) • x.val = x.val from x.property ⟨g, hg⟩)
      by_contra h
      have htop := (Subgroup.isCoatom_of_index_prime
        (show H.val.index.Prime by rw [H.property]; exact hp.out)).2 _ (lt_of_le_not_ge hle h)
      exact hx fun g => show g ∈ stabilizer G x by rw [htop]; trivial)
  let j : EquivariantMap G Z D := {
    toFun x := ⟨fixedInclusion X H.val x, fun g => Subtype.ext (x.property g)⟩
    continuous_toFun := (fixedInclusion X H.val).continuous_toFun.subtype_mk _
    map_smul' _ _ := rfl }
  let q : EquivariantMap G D Z := {
    toFun x := ⟨x.val.val, fun g => congrArg Subtype.val (x.property g)⟩
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    map_smul' _ _ := rfl }
  obtain ⟨a, ha, x, hx⟩ := hl.2 r (borelCohomologyMap q r z)
  refine ⟨a, ha, _, rfl, x, ?_⟩
  rw [show fixedInclusion X H.val = (subMulActionIncl D).comp j from rfl,
    borelCohomologyMap_comp, ConcreteCategory.comp_apply, hx,
    ← borelCupAction_borelCohomologyMap, ← ConcreteCategory.comp_apply,
    ← borelCohomologyMap_comp, show q.comp j = EquivariantMap.id G Z from rfl,
    borelCohomologyMap_id]
  rfl

/-- The factorization and degree formula with a nonempty fixed sphere.
For its top Borel class `z`, the Euler classes are taken to generate the ideals
of extendible multiples on `X` and on each `X^H`. -/
theorem formula_of_restriction {σ : Type*} [Fintype σ]
    {b : G ≃* Multiplicative (σ → ZMod p)} (π : PolynomialPart b)
    (hX : Cech.Finitistic X) (z : borelCohomology G Z F (ZMod p) F r)
    (ht : IsBorelTaut F Z) (htH : ∀ H : Hyperplane p G, IsBorelTaut F (fixed H.val X))
    (htG : ∀ H : Hyperplane p G, IsBorelTaut F (fixedSetSubMulAction G (fixed H.val X)))
    {e : B} (he : EulerImage (subMulActionIncl Z) z e)
    {u : Hyperplane p G → B} (hu : ∀ H, EulerImage (fixedInclusion X H.val) z (u H)) :
    DimensionFormula π e u := by
  have : Finite G := Finite.of_injective _ b.injective
  obtain ⟨s, hs, x, hx⟩ := (localization_top (pow_eq_one b) hX F ht).2 r z
  have hd := he.dvd π (a := s) ⟨_, rfl, x, hx⟩
  obtain ⟨w, hw⟩ := exists_characterProduct b hs
  rw [π.of_product hw] at hd
  obtain ⟨m, hm⟩ := ((hyperplaneForms b).mem_global_iff _).mp
    ((hyperplaneForms b).global_of_dvd (hw.mem_global_iff.mpr hs) hd)
  refine π.dimension_formula hm fun H => π.local_factor H hm ?_ ?_ ?_
  · obtain ⟨a, ha, hz⟩ := exists_fixed_power_extension hX H (htG H) z
    exact ⟨a, ha, (hu H).dvd π hz⟩
  · exact (hu H).dvd π (Extends.restrict (f := subMulActionIncl (fixed H.val X)) he.lift)
  · obtain ⟨a, ha, hz⟩ := (hu H).lift.after_denominator
      (localization (pow_eq_one b) hX F H.val (htH H))
    exact ⟨a, ha, he.dvd π hz⟩

end TopComb.BorelFormula
