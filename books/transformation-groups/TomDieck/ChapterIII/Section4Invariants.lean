module

public import TomDieck.ChapterIII.Section4Specialization
public import TopComb.Cohomology.BorelGradedLerayHirsch
public import TopComb.Cohomology.BorelInvariantPageCohomology

/-!
# Chapter III, Section 4. Invariants and graded specialization

These results concern `G = ℤ/p`, `K = 𝔽_p` and absolute singular cohomology. At odd primes the
grading is cohomological degree modulo two. At two the relation `η(s) = 1` forces the grading
to be trivial. We express collapse in the periodic cyclic resolution of the cochains on
`EG × X`, using explicit page subquotients and their differentials.
-/

@[expose] public section

noncomputable section

open TopComb AlgebraicTopology
open TopComb.BorelCyclicDegrees TopComb.CyclicCohomologyRing
open TopComb.Volovikov.Periodicity (Cg Fp)

namespace TomDieck

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]
  {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y]

local notation "FX" => (fixedSetSubMulAction (Cg p) X)

/-- **Display (4.15)** (p. 200). Naturality of restriction followed by evaluation for
every continuous equivariant map. -/
theorem display_III_4_15_natural (f : EquivariantMap (Cg p) X Y) :
    (toFixed p ht hs X).comp (specializedPull p ht hs f) =
      (ordinaryTotalPull p (onFixed p f)).comp (toFixed p ht hs Y) :=
  toFixed_natural p ht hs f

/-- **Display (4.15)** (p. 200). The two complementary projections on the specialized tensor
product respect the map to the fixed set. -/
theorem display_III_4_15_projections :
    specializedGrade p ht hs X 0 + specializedGrade p ht hs X 1 = LinearMap.id ∧
    (∀ e d, (specializedGrade p ht hs X e).comp (specializedGrade p ht hs X d) =
      if e = d then specializedGrade p ht hs X e else 0) ∧
    ∀ e, (toFixed p ht hs X).comp (specializedGrade p ht hs X e) =
      (ordinaryGrade p FX e).comp (toFixed p ht hs X) :=
  ⟨specializedGrade_sum p ht hs X, specializedGrade_comp p ht hs X, toFixed_graded p ht hs X⟩

/-- **Proposition (4.20)** (p. 202). The comparison using chosen lifts is natural for
equivariant maps under which the two families of lifts correspond. -/
theorem proposition_III_4_20_natural (l : LiftFamily p X) (m : LiftFamily p Y)
    (f : EquivariantMap (Cg p) X Y)
    (hcomp : ∀ i x, borelPull p f i (m i x) = l i (ordinaryPull p f i x)) :
    (compareFixed p ht hs X l).comp (ordinaryTotalPull p f) =
      (ordinaryTotalPull p (onFixed p f)).comp (compareFixed p ht hs Y m) :=
  compareFixed_natural p ht hs X l m f hcomp

variable [ContinuousConstSMul (Cg p) X] {n : ℕ}
  (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
  (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))

/-- **Display (4.17)** (p. 201). The invariant subspace is fixed by the entire cyclic group. -/
theorem display_III_4_17_invariants (i : ℕ) (x : H p (TopCat.of X) i) :
    x ∈ invariants p (TopCat.of X) i ↔
      ∀ g : Cg p, coverPull (p := p) (shift (TopCat.of X) g) i x = x :=
  mem_invariants _ _ _

include hX hfd in
/-- **Display (4.17)** (p. 201). The two sums through degree `n` are the dimensions of total
invariant and ordinary cohomology respectively. The Borel degree is arbitrary. -/
theorem display_III_4_17 (r : ℕ) :
    Module.finrank (ZMod p) (H p (Base p X) r) ≤ invariantBettiSum p X n ∧
      invariantBettiSum p X n ≤ bettiSum p X n :=
  dimension_borel_total_invariants p X hX hfd r

/-- The column-zero comparison used in (4.16). In degree `i` the second-page edge
consists of invariant classes. The limiting edge is the image of pullback to `EG × X`.
The page indexing starts at `r = 0` for the first page. -/
theorem unnumbered_III_4_16_edge (i : ℕ) :
    LinearMap.range (edgeMap (p := p) (E := Total p X) 1 i) = invariants p (Total p X) i ∧
      LinearMap.range (edgeMap (p := p) (E := Total p X) (i + 1) i) =
        LinearMap.range (coverPull (p := p) (quotientMap p X) i) :=
  ⟨secondPage_edge i, stablePage_edge (isCovering p X) (normC_section p X) i⟩

variable [T2Space X] (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) X)))

/-- **Display (4.15)**. On a homogeneous class the specialization first restricts
to the fixed set and then evaluates the classifying-space factor at η. -/
theorem display_III_4_15_apply (i : ℕ) (x : H p (Base p X) i) :
    display_III_4_15 p ht hs X htaut hfin (specialize p ht hs X i x) =
      contract p («F» := FX)
        (fun g y => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp y.property g))
        (eta p ht hs) i (resF p X i x) := by
  change toFixed p ht hs X (specialize p ht hs X i x) = _
  rw [toFixed, LinearMap.comp_apply, restrictSpecialized_apply, evalTrivial, liftSpecialized_apply]

/-- **Display (4.15)** (p. 200), in each component of the grading. -/
def display_III_4_15_graded (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) (e : ZMod 2) :
    LinearMap.range (specializedGrade p ht hs X e) ≃ₗ[ZMod p]
      LinearMap.range (ordinaryGrade p FX e) :=
  fixedGradedEquiv p ht hs X htaut hfin e

include ht hX hfd htaut hfin

/-- **Proposition (4.16)(i)** (p. 200), sharpened by the invariant bound (4.17). -/
theorem proposition_III_4_16_invariants :
    bettiSum p FX n ≤ invariantBettiSum p X n :=
  dimension_fixed_invariants p X ht hX hfd htaut hfin

/-- **Proposition (4.16)** (p. 200). Equality is equivalent to trivial action on cohomology
and collapse at the second page of the periodic cyclic double complex. Here the index `r`
denotes the differential `d_{r+1}` from bidegree `(k,j+r)` to `(k+r+1,j)`. -/
theorem proposition_III_4_16_collapse :
    bettiSum p FX n = bettiSum p X n ↔ (∀ i, invariants p (TopCat.of X) i = ⊤) ∧
      ∀ r, 1 ≤ r → ∀ k j, cyclicDifferential (p := p) (E := Total p X) r k j = 0 :=
  betti_eq_iff_pages p X ht hX hfd htaut hfin

/-- **Proposition (4.20)** (p. 202). Under equality in the Betti number bound there exists
a cohomology extension of the fiber whose specialization gives a graded isomorphism from
ordinary cohomology to fixed point cohomology. -/
theorem proposition_III_4_20_graded (heq : bettiSum p FX n = bettiSum p X n) :
    ∃ l : LiftFamily p X, (∀ i x, fiberRestriction p X i (l i x) = x) ∧
      Function.Bijective (compareFixed p ht hs X l) ∧
      ∀ e, (compareFixed p ht hs X l).comp (ordinaryGrade p X e) =
        (ordinaryGrade p FX e).comp (compareFixed p ht hs X l) :=
  exists_graded_comparison p ht hs X htaut hfin hfd hX heq

end TomDieck
