module

public import TopComb.Arrangement.OrlikSolomonAlgebra.Arnold
public import TopComb.PolyhedralProducts.IntegralSplitting

/-!
# Arnold's theorem on the ordered configuration space of the plane

The space `F(ℂ, n)` of the ordered configurations of `n` points of the plane is the complement of
the braid arrangement. This module combines the theorem on the cohomology ring of the complement of
a complex hyperplane arrangement with the description of the Orlik–Solomon algebra of the braid
arrangement by the relations of triangles.

## Main results

* `finrank_cohomologyGroup_eq_bettiNumber`: the rank of the cohomology of the complement of an
  arrangement of complex hyperplanes over a commutative ring is the Betti number over any field.
* `pairClass R p`: the class of the map `x ↦ x_a - x_b` in the cohomology of `F(ℂ, n)`.
* `arnoldRingEquiv`: **the cohomology ring of `F(ℂ, n)` is the algebra of Arnold**, over every
  commutative ring; the generator `ω_{ab}` corresponds to the class of `x_a - x_b`.
* `free_cohomologyGroup_orderedConfiguration`, `finrank_cohomologyGroup_orderedConfiguration`: the
  cohomology is free, and its ranks are the absolute values of the coefficients of
  `t (t - 1) ⋯ (t - n + 1)`. This is consistent with
  `TopComb.bettiNumber_braidArrangement_eq_coeff`.

## References

* V. I. Arnold, *The cohomology ring of the colored braid group*, Mat. Zametki 5 (1969), 227–231.
-/

@[expose] public section

noncomputable section

open Set Matroid Module TopComb.PolyhedralProducts TauCeti
  TopComb.InverseBundle

namespace TopComb.OrlikSolomon

variable (R : Type) [CommRing R]

section Rank

variable {ι V : Type} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  {l : ι → V →ₗ[ℂ] ℂ}

/-- The rank of the cohomology of the complement does not depend on the commutative ring. -/
theorem finrank_cohomologyGroup_eq_bettiNumber [Nontrivial R] (hl : ∀ i, l i ≠ 0) (F : Type)
    [Field F] (k : ℕ) : finrank R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) k) =
        bettiNumber F (arrangementComplement fun i => LinearMap.ker (l i)) k := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  have := loopless_linearMatroid (k := ℂ) hl
  rw [← finrank_cohomologyGroup, ← (complementPieceEquiv R hl k).finrank_eq,
    ← (complementPieceEquiv F hl k).finrank_eq, ← (elementPieceEquiv _ R k).finrank_eq,
    ← (elementPieceEquiv _ F k).finrank_eq, finrank_elementPiece, finrank_elementPiece]

end Rank

section Configuration

variable (n : ℕ)

/-- The space of the ordered configurations is the complement of the braid arrangement. -/
def configurationHomeomorph : OrderedConfiguration ℂ n ≃ₜ
    arrangementComplement fun p : IndexPair n => LinearMap.ker (braidForm ℂ p) :=
  Homeomorph.setCongr (s := {x : Fin n → ℂ | Function.Injective x}) (by
    ext x
    rw [funext (ker_braidForm ℂ), mem_arrangementComplement_braidArrangement, mem_ofPred_eq])

variable {n}

/-- The map `x ↦ x_a - x_b` from the space of the ordered configurations to the punctured plane. -/
def pairDifference (p : IndexPair n) : C(OrderedConfiguration ℂ n, PuncturedPlane) where
  toFun x := ⟨x.point p.1.1 - x.point p.1.2, sub_ne_zero.2 (x.point_injective.ne p.2.ne)⟩
  continuous_toFun := ((OrderedConfiguration.continuous_point _).sub
    (OrderedConfiguration.continuous_point _)).subtype_mk _

/-- The class of the map `x ↦ x_a - x_b`: the pullback of the generator of `H¹(ℂ^×; R)`. -/
def pairClass (p : IndexPair n) : CohomologyRing R (TopCat.of (OrderedConfiguration ℂ n)) :=
  logClass R (pairDifference p)

/-- The generator `ω_{ab}` of the algebra of Arnold. -/
def arnoldGen (p : IndexPair n) : ArnoldAlgebra R n :=
  Ideal.Quotient.mkₐ R (arnoldIdeal R n) (ExteriorAlgebra.ι R (Finsupp.single p 1))

/-- The three-term relation in the form of Arnold. -/
theorem arnoldGen_relation {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    arnoldGen R ⟨(a, b), hab⟩ * arnoldGen R ⟨(b, c), hbc⟩ +
      arnoldGen R ⟨(b, c), hbc⟩ * arnoldGen R ⟨(a, c), hab.trans hbc⟩ +
        arnoldGen R ⟨(a, c), hab.trans hbc⟩ * arnoldGen R ⟨(a, b), hab⟩ = 0 := by
  have h := arnoldMono_relation R hab hbc
  simpa only [arnoldMono, arnoldGen, wedgeList_cons, wedgeList_nil, mul_one, map_mul] using h

variable (n) in
/-- **The cohomology ring of the ordered configuration space of the plane** (V. I. Arnold), over
every commutative ring: it is the quotient of the exterior algebra on the classes `ω_{ab}`, for
`a < b`, by the relations `ω_{ab} ω_{bc} + ω_{bc} ω_{ac} + ω_{ac} ω_{ab} = 0`. -/
def arnoldRingEquiv : ArnoldAlgebra R n ≃ₐ[R]
    CohomologyRing R (TopCat.of (OrderedConfiguration ℂ n)) :=
  (arnoldElementEquiv ℂ R n).trans ((AlgEquiv.ofBijective _
    (bijective_toComplementRing R (braidForm_ne_zero ℂ (n := n)))).trans (AlgEquiv.ofBijective _
      (bijective_ringPull R (configurationHomeomorph n).toHomotopyEquiv)))

/-- The generator `ω_{ab}` is mapped to the class of `x_a - x_b`. -/
@[simp] theorem arnoldRingEquiv_gen (p : IndexPair n) :
    arnoldRingEquiv R n (arnoldGen R p) = pairClass R p := by
  change ringPull R (configurationHomeomorph n).toHomotopyEquiv.toFun
    (toComplementRing R (braidForm_ne_zero ℂ (n := n)) (gen _ R p)) = _
  rw [toComplementRing_gen]
  exact (logClass_comp _ _).symm

/-- **The relation of Arnold** in the cohomology ring of the ordered configuration space. -/
theorem pairClass_relation {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    pairClass R ⟨(a, b), hab⟩ * pairClass R ⟨(b, c), hbc⟩ +
      pairClass R ⟨(b, c), hbc⟩ * pairClass R ⟨(a, c), hab.trans hbc⟩ +
        pairClass R ⟨(a, c), hab.trans hbc⟩ * pairClass R ⟨(a, b), hab⟩ = 0 := by
  have h := congrArg (arnoldRingEquiv R n) (arnoldGen_relation R hab hbc)
  simpa only [map_add, map_mul, map_zero, arnoldRingEquiv_gen] using h

variable (n)

/-- The cohomology groups of the ordered configuration space and of the complement of the braid
arrangement. -/
def configurationCohomologyEquiv (k : ℕ) : CohomologyGroup R (TopCat.of
    (arrangementComplement fun p : IndexPair n => LinearMap.ker (braidForm ℂ p))) k ≃ₗ[R]
      CohomologyGroup R (TopCat.of (OrderedConfiguration ℂ n)) k :=
  homotopyPullback (configurationHomeomorph n).toHomotopyEquiv (ModuleCat.of R R) k

/-- **The cohomology of the ordered configuration space of the plane is free** over every
commutative ring. -/
theorem free_cohomologyGroup_orderedConfiguration (k : ℕ) :
    Module.Free R (CohomologyGroup R (TopCat.of (OrderedConfiguration ℂ n)) k) :=
  have := free_cohomologyGroup_complement R (braidForm_ne_zero ℂ (n := n)) k
  Module.Free.of_equiv (configurationCohomologyEquiv R n k)

/-- **The ranks of the cohomology of the ordered configuration space of the plane** (V. I. Arnold):
for `i + j = n` the rank of `Hⁱ` is `(-1) ^ i` times the coefficient of `t ^ j` in
`t (t - 1) ⋯ (t - n + 1)`. -/
theorem finrank_cohomologyGroup_orderedConfiguration [Nontrivial R] {i j : ℕ} (hij : i + j = n) :
    (finrank R (CohomologyGroup R (TopCat.of (OrderedConfiguration ℂ n)) i) : ℤ) =
      (-1) ^ i * (descPochhammer ℤ n).coeff j := by
  rw [← (configurationCohomologyEquiv R n i).finrank_eq,
    finrank_cohomologyGroup_eq_bettiNumber R (braidForm_ne_zero ℂ (n := n)) ℚ i,
    ← bettiNumber_braidArrangement_eq_coeff ℚ hij, funext (ker_braidForm ℂ)]

end Configuration

end TopComb.OrlikSolomon
