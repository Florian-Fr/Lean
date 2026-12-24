module

public import TopComb.PeriodicCupProducts.ClassifyingSpace
public import TomDieck.ChapterIII.Section4Orders

/-!
# Chapter III, Section 4. Periodicity generators

T. tom Dieck, *Transformation Groups*, III (4.44), pp. 207–208. The definitions of periodic
cohomology and of periodicity generators are those of p. 207, with the cup product in the integral
singular cohomology of `BG`. We require the period to be positive: in degree zero the unit is a
class of this kind for every group.

As in `TomDieck.ChapterIII.Section4Orders` the finite-dimensional free `G`-complex `X` has the
integral cohomology of a sphere of dimension `n > 0`, on which `G` preserves the orientation, and
the period is `d = n + 1`. The complex may have infinitely many cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.SpherePeriod TopComb.IntegralCohomologySpheres
  TopComb.PeriodicCup

namespace TomDieck

section Definition

variable (G : Type) [Group G]

/-- The integral singular cohomology `Hⁱ(BG; ℤ)` of the classifying space. -/
abbrev BaseCoh_III_4 (i : ℕ) : Type :=
  Postnikov.H (TauCeti.classifyingSpace G) Postnikov.integers i

variable {G}

/-- The cup product `Hᵖ(BG; ℤ) × H^q(BG; ℤ) → Hᵖ⁺q(BG; ℤ)` of singular cohomology. -/
def baseCup_III_4 {p q d : ℕ} (h : p + q = d) (x : BaseCoh_III_4 G p) (y : BaseCoh_III_4 G q) :
    BaseCoh_III_4 G d :=
  Postnikov.cup (Postnikov.multiplication ℤ) h x y

/-- **III, p. 207.** A class `e ∈ Hᵈ(BG; ℤ)` is a **periodicity generator** if for `i > 0`
multiplication with `e` is an isomorphism `Hⁱ(BG; ℤ) → Hⁱ⁺ᵈ(BG; ℤ)`. -/
def IsPeriodicityGenerator_III_4 {d : ℕ} (e : BaseCoh_III_4 G d) : Prop :=
  ∀ i > 0, Function.Bijective fun x : BaseCoh_III_4 G i ↦ baseCup_III_4 (add_comm d i) e x

variable (G) in
/-- **III, p. 207.** The group `G` has **periodic cohomology** if it has a periodicity generator of
positive degree. -/
def HasPeriodicCohomology_III_4 : Prop :=
  ∃ d > 0, ∃ e : BaseCoh_III_4 G d, IsPeriodicityGenerator_III_4 e

end Definition

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X))
  (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hb : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i))
  {n : ℕ} (s : CohSphere G X n)

/-- **Proposition III (4.44).** The Euler class `e(X)` is a periodicity generator: for `i > 0` the
cup product `x ↦ e(X) ∪ x` is an isomorphism `Hⁱ(BG; ℤ) → Hⁱ⁺ⁿ⁺¹(BG; ℤ)`. -/
theorem proposition_III_4_44_periodicity_generator :
    IsPeriodicityGenerator_III_4 (eulerClass_III_4_44 K hfree hb s) := fun _ hi ↦
  bijective_cup_left (resolution K hfree hb (homologySphere s)) (Nat.pos_iff_ne_zero.1 hi)

/-- **III (4.44)**, multiplication from the right: for `i > 0` the cup product `x ↦ x ∪ e(X)` is an
isomorphism. -/
theorem proposition_III_4_44_periodicity_generator_right {i : ℕ} (hi : 0 < i) :
    Function.Bijective fun x : BaseCoh_III_4 G i ↦
      baseCup_III_4 rfl x (eulerClass_III_4_44 K hfree hb s) :=
  bijective_cup_right (resolution K hfree hb (homologySphere s)) (Nat.pos_iff_ne_zero.1 hi)

include K hfree hb s in
/-- **Proposition III (4.44).** A finite group which acts freely on a finite-dimensional complex
with the integral cohomology of a sphere, and preserves the orientation, has periodic
cohomology. -/
theorem proposition_III_4_44_periodic_cohomology : HasPeriodicCohomology_III_4 G :=
  ⟨n + 1, n.succ_pos, eulerClass_III_4_44 K hfree hb s,
    proposition_III_4_44_periodicity_generator K hfree hb s⟩

end TomDieck
