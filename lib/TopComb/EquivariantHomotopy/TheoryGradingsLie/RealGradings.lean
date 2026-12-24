module

public import TopComb.EquivariantHomotopy.TheoryGradingsLie.GradingComparison
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.IntegerGradings
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.RealRepresentations
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.SingleGradings

/-!
# Theories graded over `RO(G)` for compact groups

Let `G` be a compact group, for example a compact Lie group, and let `h` be a stable equivariant
homology or cohomology theory over the continuous complex representations of `G` which is graded
over `R(G) × ℤ`. Let `RO(G)` be the Grothendieck group of the continuous real representations. Then
`h` determines a theory which is graded over `RO(G)` and whose groups are single groups of `h` (T.
tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6, p. 145).

* `CohomotopyRingOver.exists_isEvenUnit_of_mem_ker`: for a compact group an element of the kernel of
  `R(G) × ℤ → RO(G)` is the difference of the degrees of two isomorphic real representations; the
  isomorphism gives an even unit of the ring of stable maps of spheres.
* `CohomotopyRingOver.contRealUnitHom`: the units form a homomorphism on the kernel, since the
  kernel is a free abelian group.
* `StableHomologyTheoryOver.contRealTransitions`, `StableCohomologyTheoryOver.contRealTransitions`:
  the natural isomorphisms between the groups in degrees with the same image in `RO(G)`.
* `StableHomologyTheoryOver.exists_realGrading`, `StableCohomologyTheoryOver.exists_realGrading`:
  the theory graded over `RO(G)`.
* `contRealDimension_contGradingToReal`: the augmentation `R(G) × ℤ → ℤ` is the composite of
  `R(G) × ℤ → RO(G)` and the dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module

universe u w

namespace TopComb

open PointedGSpace AdmissibleReps CohomotopyRingOver

section Dimension

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The augmentation** `R(G) × ℤ → ℤ` is the composite of `R(G) × ℤ → RO(G)` and the dimension
`RO(G) → ℤ`. -/
theorem contRealDimension_contGradingToReal (a : (continuous G).RepGroup × ℤ) :
    contRealDimension G (contGradingToReal G a) = intGrading (continuous G) a := by
  obtain ⟨x, n⟩ := a
  have h0 : (x, n) = (x, 0) + ((0 : (continuous G).RepGroup), n) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  have h2 : contRealDimension G (contGradingToReal G (0, n)) = n := by
    rw [contGradingToReal_snd]
    refine (map_zsmul (contRealDimension G) n _).trans ?_
    rw [contRealDimension_contRealClass, finrank_trivialRep, Nat.cast_one, zsmul_one, Int.cast_id]
  rw [h0, map_add, map_add, map_add, h2, intGrading_int]
  refine congrArg (· + n) ?_
  rw [contGradingToReal_fst]
  refine DFunLike.congr_fun (f := (contRealDimension G).comp (contRealification G))
    (g := (intGrading (continuous G)).comp (.inl _ _)) (repGroup_hom_ext fun V hV ↦ ?_) x
  have : ContinuousSMul G V := mem_continuous_iff.1 hV
  refine (congrArg _ (contRealification_classOf hV)).trans
    ((contRealDimension_contRealClass V).trans ?_)
  exact (congrArg Nat.cast (finrank_real_of_complex V)).trans
    ((Nat.cast_mul _ _).trans (intGrading_classOf hV).symm)

/-- The kernel of `R(G) × ℤ → RO(G)` is contained in the kernel of the augmentation. -/
theorem ker_contGradingToReal_le :
    (contGradingToReal G).ker ≤ (intGrading (continuous G)).ker := fun a ha ↦ by
  rw [AddMonoidHom.mem_ker] at ha ⊢
  rw [← contRealDimension_contGradingToReal, ha, map_zero]

end Dimension

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace CohomotopyRingOver

/-- **Units over the kernel of `R(G) × ℤ → RO(G)`**: for a compact group each element of the kernel
is the degree of an even unit. -/
theorem exists_isEvenUnit_of_mem_ker (k : (continuous G).RepGroup × ℤ)
    (hk : k ∈ (contGradingToReal G).ker) :
    ∃ u : (CohomotopyRingOver (continuous G))ˣ, IsEvenUnit k u := by
  have h := StableOver.degree_pairOf k
  obtain ⟨e, he⟩ := exists_realIso_of_contDegree (P := StableOver.pairOf k) (by
    rw [h]
    exact hk)
  rw [← h]
  exact exists_isEvenUnit_of_realIso _ e he

variable (G) in
/-- **The homomorphism from the kernel of `R(G) × ℤ → RO(G)` to the even units** of the ring of
stable maps of spheres, for a compact group. -/
def contRealUnitHom : EvenUnitHom (contGradingToReal G).ker :=
  .ofFree _ exists_isEvenUnit_of_mem_ker

end CohomotopyRingOver

variable {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsGradedActionStable (continuous G) C)

/-- **Transition maps for the grading over `RO(G)`**, cohomology: natural isomorphisms `h^a ≅ h^b`
for degrees with the same image in `RO(G)`, compatible with the suspension isomorphisms. -/
def StableCohomologyTheoryOver.contRealTransitions
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C ((continuous G).RepGroup × ℤ))
    (hT : T.degreeHom = .id _) : T.Transitions (contGradingToReal G).ker :=
  T.unitTransitions hC (contRealUnitHom G) hT

/-- **Transition maps for the grading over `RO(G)`**, homology: natural isomorphisms `h_a ≅ h_b`
for degrees with the same image in `RO(G)`, compatible with the suspension isomorphisms. -/
def StableHomologyTheoryOver.contRealTransitions
    (T : StableHomologyTheoryOver.{u, u, w} (continuous G) C ((continuous G).RepGroup × ℤ))
    (hT : T.degreeHom = .id _) : T.Transitions (contGradingToReal G).ker :=
  T.unitTransitions hC (contRealUnitHom G) hT

include hC in
/-- **Theories graded over `RO(G)` with single groups**, cohomology, for a compact group: a theory
which is graded over `R(G) × ℤ` has the same groups as a theory which is graded over `RO(G)`. -/
theorem StableCohomologyTheoryOver.exists_realGrading
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C ((continuous G).RepGroup × ℤ))
    (hT : T.degreeHom = .id _) :
    ∃ T' : StableCohomologyTheoryOver.{u, u, w} (continuous G) C (contRepRing ℝ G),
      Nonempty (T.Comparison T' (contGradingToReal G)) :=
  T.exists_comparison_iff.2 ⟨T.contRealTransitions hC hT⟩

include hC in
/-- **Theories graded over `RO(G)` with single groups**, homology, for a compact group: a theory
which is graded over `R(G) × ℤ` has the same groups as a theory which is graded over `RO(G)`. -/
theorem StableHomologyTheoryOver.exists_realGrading
    (T : StableHomologyTheoryOver.{u, u, w} (continuous G) C ((continuous G).RepGroup × ℤ))
    (hT : T.degreeHom = .id _) :
    ∃ T' : StableHomologyTheoryOver.{u, u, w} (continuous G) C (contRepRing ℝ G),
      Nonempty (T.Comparison T' (contGradingToReal G)) :=
  T.exists_comparison_iff.2 ⟨T.contRealTransitions hC hT⟩

end TopComb
