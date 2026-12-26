module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TopComb.FiniteSpaces.McCord
public import TopComb.FiniteSpaces.WeakPoints
public import TopComb.SimplicialTopology.ConesAndSuspensions
public import TopComb.SimplicialTopology.GradedPosets
public import TopComb.SimplicialTopology.OrderComplexProducts
public import TopologicalMethods.Section9.SimplicialComplexes
import DifferentialGeometry.Topology.Homology.Spheres.SphereTopology
import TopComb.Spaces.SphereJoin

/-!
# Section 9: partially ordered sets

A. Björner, *Topological methods*, items 9.2 and 9.3, pp. 1843–1844. The rank of a poset, the
supremum of the lengths of its chains, is `Order.krullDim`, and `Order.height x` is the rank of
`P_{≤ x}`.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TauCeti.SetLike
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open TopComb TopComb.SimplicialTopology

namespace TopologicalMethods

section Rank

variable {P : Type*} [PartialOrder P]

/-- **9.2** (p. 1844), the rank function: let all maximal chains of `P` be finite of length `r`,
that is, with `r + 1` elements. Then the rank of `P` is `r`, and the function
`x ↦ rank P_{≤ x}` takes values in `{0, …, r}` and is bijective on each maximal chain. -/
theorem item_9_2_rank_function {r : ℕ}
    (h : ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = r + 1) :
    Order.krullDim P = r ∧ (∀ x : P, Order.krullDim (Set.Iic x) = Order.height x) ∧
      ∃ ρ : P → ℕ, (∀ x, Order.height x = ρ x) ∧ (∀ x, ρ x ≤ r) ∧
        ∀ C : Set P, IsMaxChain (· ≤ ·) C → Set.BijOn ρ C (Set.Iic r) := by
  have h' : IsPureOfRank P r := h
  have hρ (x : P) : ∃ n : ℕ, Order.height x = n := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
      ((h'.height_le x).trans_lt (ENat.natCast_lt_top r)).ne
    exact ⟨n, hn.symm⟩
  choose ρ hρ using hρ
  refine ⟨h'.krullDim_eq, fun x => (Order.height_eq_krullDim_Iic x).symm, ρ, hρ, fun x => ?_,
    fun C hC => ?_⟩
  · have := h'.height_le x
    rw [hρ] at this
    exact_mod_cast this
  · have hb := h'.bijOn_height hC
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => hb.injOn hx hy (by rw [hρ, hρ, hxy]),
      fun n hn => ?_⟩
    · obtain ⟨n, hn, he⟩ := hb.mapsTo hx
      rw [hρ] at he
      have : n = ρ x := by exact_mod_cast he
      exact this ▸ hn
    · obtain ⟨x, hx, he⟩ := hb.surjOn ⟨n, hn, rfl⟩
      rw [hρ] at he
      exact ⟨x, hx, by exact_mod_cast he⟩

end Rank

/-! ### Face posets and order complexes -/

section FacePosets

variable {V : Type*}

/-- **9.3** (p. 1844): the poset of the faces of a simplicial complex with an additional least and
an additional greatest element is a lattice: any two elements have a greatest lower bound and a
least upper bound. -/
theorem item_9_3_face_lattice (K : AbstractSimplicialComplex V)
    (a b : WithBot (WithTop (Face K.toPreAbstractSimplicialComplex))) :
    (∃ c, IsGLB {a, b} c) ∧ ∃ c, IsLUB {a, b} c :=
  ⟨exists_isGLB_faceLattice a b, exists_isLUB_faceLattice a b⟩

/-- **9.3** (p. 1844): the face poset is pure of rank `d` if and only if the complex is pure of
dimension `d`, that is, not empty and such that every face lies in a face with `d + 1` vertices and
no face has more vertices. -/
theorem item_9_3_pure (K : AbstractSimplicialComplex V) (d : ℕ) :
    (∀ C : Set (Face K.toPreAbstractSimplicialComplex), IsMaxChain (· ≤ ·) C → C.ncard = d + 1) ↔
      (∃ σ, σ ∈ K) ∧ ∀ σ ∈ K, ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = d + 1 := by
  refine isPureOfRank_face_iff.trans (and_congr_right fun _ => ?_)
  exact PreAbstractSimplicialComplex.isPure_iff

/-- **9.3** (p. 1844): the rank of the face poset is the dimension of the complex, the supremum of
the dimensions of the faces. -/
theorem item_9_3_rank (K : AbstractSimplicialComplex V) :
    (∀ σ : Face K.toPreAbstractSimplicialComplex, Order.height σ = ((σ.1.card - 1 : ℕ) : ℕ∞)) ∧
      ∀ d : ℕ, Order.krullDim (Face K.toPreAbstractSimplicialComplex) ≤ d ↔
        ∀ σ ∈ K, σ.card ≤ d + 1 :=
  ⟨height_face, fun _ => krullDim_face_le_iff⟩

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- **9.3** (p. 1844), the order complex: its faces are the nonempty finite chains. -/
theorem item_9_3_order_complex (σ : Finset P) :
    σ ∈ orderComplex P ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x := by
  rw [mem_orderComplex_iff]
  refine and_congr_right fun _ => ⟨fun h x hx y hy => h.total hx hy,
    fun h x hx y hy _ => h x hx y hy⟩

/-- **9.3** (p. 1844): a map of posets that preserves the order or reverses the order is
simplicial and induces a continuous map of the order complexes, the affine extension. -/
theorem item_9_3_poset_map [DecidableEq Q] (f : P → Q) (hf : Monotone f ∨ Antitone f) :
    (∀ σ ∈ orderComplex P, σ.image f ∈ orderComplex Q) ∧
      ∃ F : C((orderComplex P).Realization, (orderComplex Q).Realization), ∀ x,
        (F x).1 = x.1.sum fun p t => t • Finsupp.single (f p) 1 := by
  have h : ∀ σ ∈ orderComplex P, σ.image f ∈ orderComplex Q := by
    intro σ hσ
    rw [item_9_3_order_complex] at hσ ⊢
    refine ⟨hσ.1.image f, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rcases hf with hf | hf
    · exact (hσ.2 a ha b hb).imp (fun h => hf h) fun h => hf h
    · exact (hσ.2 a ha b hb).symm.imp (fun h => hf h) fun h => hf h
  exact ⟨h, item_9_1_simplicial_map f h⟩

/-- **9.3** (p. 1844): a simplicial complex and its barycentric subdivision, the order complex of
its face poset, are homeomorphic. -/
theorem item_9_3_subdivision (K : AbstractSimplicialComplex V) :
    Nonempty ((orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization ≃ₜ
      K.Realization) := by
  rw [← TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex]
  exact ⟨AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K⟩

end FacePosets

/-! ### The ideal topology -/

section IdealTopology

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- **9.3** (p. 1844), the ideal topology: for the topologies in which the open sets are the order
ideals, the continuous maps are the order-preserving maps. -/
theorem item_9_3_ideal_topology [TopologicalSpace P] [TopologicalSpace Q]
    (hP : ∀ A : Set P, IsOpen A ↔ ∀ x y, x ≤ y → y ∈ A → x ∈ A)
    (hQ : ∀ A : Set Q, IsOpen A ↔ ∀ x y, x ≤ y → y ∈ A → x ∈ A) (f : P → Q) :
    Continuous f ↔ Monotone f := by
  have h1 : Topology.IsLowerSet P := ⟨by
    ext A
    rw [hP]
    change _ ↔ IsLowerSet A
    exact ⟨fun h a b hab ha => h b a hab ha, fun h x y hxy hy => h hxy hy⟩⟩
  have h2 : Topology.IsLowerSet Q := ⟨by
    ext A
    rw [hQ]
    change _ ↔ IsLowerSet A
    exact ⟨fun h a b hab ha => h b a hab ha, fun h x y hxy hy => h hxy hy⟩⟩
  exact Topology.IsLowerSet.monotone_iff_continuous.symm

/-- **9.3** (p. 1844), theorem of Stong: a finite poset with the ideal topology is contractible if
and only if the poset is dismantlable, that is, reduces to a point by successive removal of
irreducible elements. -/
theorem item_9_3_stong [Finite P] [TopologicalSpace P] [Topology.IsLowerSet P] :
    ContractibleSpace P ↔ FiniteSpaces.IsDismantlable (Set.univ : Set P) := by
  rw [FiniteSpaces.isDismantlable_iff_contractibleSpace Set.finite_univ]
  exact (Homeomorph.Set.univ P).symm.contractibleSpace_iff

/-- **9.3** (p. 1844), theorem of McCord: the map from the space of the order complex to a finite
poset with the ideal topology that sends a point to the least element of its support is a weak
homotopy equivalence. -/
theorem item_9_3_mccord [Finite P] [TopologicalSpace P] [Topology.IsLowerSet P] :
    ∃ μ : C((orderComplex P).Realization, P),
      (∀ x, IsLeast (x.1.support : Set P) (μ x)) ∧ μ.IsWeakHomotopyEquivalence :=
  ⟨FiniteSpaces.mccordMap P, FiniteSpaces.isLeast_supportMin,
    FiniteSpaces.isWeakHomotopyEquivalence_mccordMap⟩

/-- The poset of the faces of the cell decomposition of the 2-sphere in figure 2 (p. 1861): three
antichains of two elements, each of them below the next one. -/
abbrev Figure2Poset : Type := TwoPointPoset ⊕ₗ (TwoPointPoset ⊕ₗ TwoPointPoset)

/-- **9.3** (p. 1844), an example: the poset on the right of figure 2 has exactly ten order ideals,
and the realization of its order complex is homeomorphic to the 2-sphere. -/
theorem item_9_3_figure_2 :
    Nat.card {A : Set Figure2Poset // ∀ x y, x ≤ y → y ∈ A → x ∈ A} = 10 ∧
      Nonempty ((orderComplex Figure2Poset).Realization ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  constructor
  · let D : DecidableRel ((· ≤ ·) : TwoPointPoset → TwoPointPoset → Prop) := fun a b =>
      inferInstanceAs (Decidable (a = b))
    let D' : DecidableRel ((· ≤ ·) : Figure2Poset → Figure2Poset → Prop) :=
      inferInstanceAs (DecidableRel (Sum.Lex (· ≤ ·) (Sum.Lex (· ≤ ·) (· ≤ ·))))
    let F : Fintype Figure2Poset :=
      inferInstanceAs (Fintype (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))
    let E : DecidableEq Figure2Poset :=
      inferInstanceAs (DecidableEq (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))
    have e : {A : Set Figure2Poset // ∀ x y, x ≤ y → y ∈ A → x ∈ A} ≃
        {A : Finset Figure2Poset // ∀ x y, x ≤ y → y ∈ A → x ∈ A} :=
      (Fintype.finsetEquivSet.subtypeEquiv fun A => by simp).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide +kernel
  · have e0 : (orderComplex TwoPointPoset).Realization ≃ₜ Examples.Sphere 0 :=
      (realizationHomeomorphOfEquiv twoPointEquiv map_mem_orderComplex_twoPointPoset_iff).symm.trans
        (realizationBotHomeomorph.trans
          DifferentialGeometry.Topology.Homology.Spheres.sphere0.symm)
    have : CompactSpace (orderComplex TwoPointPoset).Realization := e0.symm.compactSpace
    have : Nonempty TwoPointPoset := ⟨twoPointEquiv 0⟩
    have : Nonempty (TwoPointPoset ⊕ₗ TwoPointPoset) := ⟨Sum.inlₗ (twoPointEquiv 0)⟩
    have e1 : (orderComplex (TwoPointPoset ⊕ₗ TwoPointPoset)).Realization ≃ₜ Examples.Sphere 1 :=
      (sumLexJoinHomeomorph _ _).symm.trans ((joinRealizationHomeomorph _ _).symm.trans
        ((QuotientJoin.congr e0 e0).trans (QuotientJoin.sphereHomeomorph 0 0)))
    exact ⟨(sumLexJoinHomeomorph _ _).symm.trans ((joinRealizationHomeomorph _ _).symm.trans
      ((QuotientJoin.congr e0 e1).trans (QuotientJoin.sphereHomeomorph 0 1)))⟩

end IdealTopology

end TopologicalMethods
