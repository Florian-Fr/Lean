module

public import TopComb.AlgebraicHelly.ShatterGeometricRanks
public import TopComb.Nerve.OpenConvexNerve
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-! # Finite-dimensional support cohomology for the open approximation -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology HomologicalComplex Set
open TopComb.Nerve

namespace TopComb.AlgebraicHelly

universe u

variable {E ι : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Finite intersections of finite unions of open balls are finite unions
of open convex sets (choose one ball in each of the finitely many sets). -/
theorem intersection_finite_open_convex (U : ι → Set E)
    (hballs : ∀ i, ∃ c : Set E, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε)
    (S : Finset ι) :
    ∃ (J : Type u) (_ : Finite J) (V : J → Set E),
      (∀ j, IsOpen (V j)) ∧ (∀ j, Convex ℝ (V j)) ∧
        familyIntersection (TopCat.of E) U S = ⋃ j, V j := by
  classical
  choose c hc ε hε hU using hballs
  let J := ∀ i : S, c i.val
  have : ∀ i : S, Fintype (c i.val) := fun i => (hc i.val).fintype
  let V : J → Set E := fun j => ⋂ i : S, Metric.ball (j i).val (ε i.val)
  refine ⟨J,inferInstance,V,
    fun j => isOpen_iInter_of_finite (fun _ => Metric.isOpen_ball),
    fun j => convex_iInter (fun _ => convex_ball _ _),?_⟩
  ext x
  constructor
  · intro hx
    have h : ∀ i : S, ∃ z : c i.val, x ∈ Metric.ball z.val (ε i.val) := by
      intro i
      have hi := mem_iInter₂.mp hx i.val i.property
      rw [hU] at hi
      obtain ⟨y,hy⟩ := mem_iUnion.mp hi
      obtain ⟨hyc,hyb⟩ := mem_iUnion.mp hy
      exact ⟨⟨y,hyc⟩,hyb⟩
    choose j hj using h
    exact mem_iUnion.mpr ⟨j,mem_iInter.mpr hj⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    apply mem_iInter₂.mpr
    intro i hi
    rw [hU]
    exact mem_iUnion.mpr ⟨(j ⟨i,hi⟩).val, mem_iUnion.mpr
      ⟨(j ⟨i,hi⟩).property,mem_iInter.mp hj ⟨i,hi⟩⟩⟩

omit [DecidableEq ι] in
/-- The finite union of open convex sets has finite CW type, by
the open convex nerve theorem. -/
theorem finiteCWType_intersection_open_balls (U : ι → Set E)
    (hballs : ∀ i, ∃ c : Set E, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε)
    (S : Finset ι) :
    TauCeti.FiniteCWType (familyIntersection (TopCat.of E) U S) := by
  obtain ⟨J,hJ,V,hopen,hconv,he⟩ := intersection_finite_open_convex U hballs S
  have hU : ∀ j, ∃ O, IsOpen O ∧ V j = O ∩ ⋃ a, V a := by
    intro j
    exact ⟨V j,hopen j,(inter_eq_left.mpr (subset_iUnion V j)).symm⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex hU hconv
  have hfin : (PreAbstractSimplicialComplex.nerve (Set.univ : Set J) V).faces.Finite :=
    Set.toFinite _
  let P := PreAbstractSimplicialComplex.nerve (Set.univ : Set J) V
  have hf : (PreCx.toCx P).faces.Finite :=
    hfin.preimage (Finset.map_injective _).injOn
  have := AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces hf
  have : TauCeti.FiniteCWType (TopComb.Nerve.Poly P) :=
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top P)).symm.finiteCWType
  rw [he]
  exact e.finiteCWType

/-- All support cohomologies of the finite-ball approximation are
finite dimensional in all integer degrees. -/
theorem finite_open_supportCohomology (K : Type u) [Field K]
    (U : ι → Set E)
    (hballs : ∀ i, ∃ c : Set E, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε)
    (S : Finset ι) (q : ℤ) :
    Module.Finite K (((singularRestrictionCochains (TopCat.of E) K U).toInteger.supportComplex S).homology q) := by
  let D := singularIntersectionDiagram (TopCat.of E) K U
  have hdd := singularBoundary_comp (TopCat.of E) K
  change Module.Finite K ((D.supportDualComplex hdd S).homology q)
  by_cases hq : q < 0
  · have := D.subsingleton_supportDualHomology_negative hdd S q hq
    infer_instance
  · have hq' : (q.toNat:ℤ) = q := Int.toNat_of_nonneg (by omega)
    rw [← hq']
    by_cases hs : S = ∅
    · subst S
      have := D.subsingleton_supportDualHomology_empty hdd (q.toNat:ℤ)
      infer_instance
    · have := finiteCWType_intersection_open_balls U hballs S
      let _ : Module.Finite K (intersectionHomology (TopCat.of E) K U S q.toNat) :=
        TauCeti.finite_singularHomology_of_finiteCWType _ (ModuleCat.of K K) _
      let _ : Module.Finite K (D.homologySpace S q.toNat) :=
        (intersectionHomologyEquiv (TopCat.of E) K U S q.toNat).symm.finiteDimensional
      exact (D.supportDualHomologyEquiv hdd S hs q.toNat).symm.finiteDimensional

end TopComb.AlgebraicHelly
