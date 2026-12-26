module

public import TopComb.DavisComplex.Contractible
public import TopComb.DavisComplex.TorsionFree
public import TopComb.Arrangement.Deligne.PosetCovering
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology

import TauCeti.AlgebraicTopology.Cellular.Dimension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# Quotients of the Davis complex by torsion-free subgroups

Let `cs : CoxeterSystem M W` be a Coxeter system and let `Γ` be a subgroup of `W`. The orbits of `Γ`
on the poset of spherical cosets form a poset, and its order complex is the quotient of the Davis
complex by `Γ`.

* `TopComb.DavisComplex.OrbitPoset`: the poset of the orbits.
* `TopComb.DavisComplex.isQuotientCoveringMap_orbitMap`: for a torsion-free subgroup `Γ` the map to
  the quotient is a covering with the group `Γ`.
* `TopComb.DavisComplex.isEilenbergMacLaneSpaceOne_orbitPoset`: **for a torsion-free subgroup `Γ`
  the quotient is an Eilenberg–Mac Lane space of type `K(Γ, 1)`.** It is a finite simplicial complex
  if `Γ` has finite index (`TopComb.DavisComplex.finite_orbitPoset`), so `Γ` is a group of type F.
* `TopComb.DavisComplex.isZero_groupHomology`: the homology of a torsion-free subgroup vanishes in
  the degrees above the number of elements of the largest spherical sets.

## References

* J.-P. Serre, *Cohomologie des groupes discrets*, 1971.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open Set MulAction TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open TopComb.Coxeter
open scoped Topology.Homotopy

namespace TopComb.DavisComplex

universe u v

variable {B : Type v} {W : Type u} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open SphericalCoset

/-! ### Chains of cosets -/

/-- **The dimension of the Davis complex.** If all spherical sets have at most `d` elements, then
the faces of the Davis complex have at most `d + 1` vertices. -/
theorem card_le_of_mem_davisComplex {d : ℕ} (hd : ∀ T : Set B, IsSpherical cs T → T.ncard ≤ d)
    {σ : Finset (SphericalCoset cs)} (hσ : σ ∈ davisComplex cs) : σ.card ≤ d + 1 := by
  rw [← Finset.card_range (d + 1)]
  refine Finset.card_le_card_of_injOn (fun C => C.type.ncard)
    (fun C _ => by simpa using Nat.lt_succ_of_le (hd _ C.isSpherical_type)) fun C hC D hD h => ?_
  have key {C D : SphericalCoset cs} (h : C < D) : C.type.ncard < D.type.ncard :=
    Set.ncard_lt_ncard (type_ssubset h) D.isSpherical_type.finite
  rcases ((mem_orderComplex_iff.1 hσ).2.total hC hD).imp lt_or_eq_of_le lt_or_eq_of_le with
    (h' | h') | (h' | h')
  exacts [absurd h (key h').ne, h', absurd h (key h').ne', h'.symm]

/-- **The Davis complex is locally finite**, if there are finitely many simple reflections: every
vertex lies in only finitely many faces. -/
theorem finite_faces_of_mem [Finite B] (C : SphericalCoset cs) :
    {σ : Finset (SphericalCoset cs) | σ ∈ davisComplex cs ∧ C ∈ σ}.Finite := by
  refine (((finite_Iic C).union (finite_Ici C)).toFinset.powerset.finite_toSet).subset ?_
  rintro σ ⟨hσ, hC⟩
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Set.Finite.coe_toFinset]
  exact fun D hD => (mem_orderComplex_iff.1 hσ).2.total hD hC

/-- **The action on the Davis complex is cocompact**, if there are finitely many simple reflections:
the chamber of `1` consists of finitely many cosets, and it contains a translate of every face. -/
theorem finite_chamber [Finite B] (w : W) : (chamber cs w).Finite := by
  have : Finite {T : Set B // IsSpherical cs T} := inferInstance
  have : Finite (chamber cs w) := Finite.of_equiv _ (chamberIso cs w).toEquiv
  exact Set.toFinite _

theorem exists_smul_mem_chamber_one {σ : Finset (SphericalCoset cs)} (hσ : σ ∈ davisComplex cs) :
    ∃ x : W, ∀ C ∈ σ, x • C ∈ chamber cs 1 := by
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hσ
  obtain ⟨C, hC, hmin⟩ := σ.exists_minimal hne
  obtain ⟨w, hw⟩ := C.nonempty
  refine ⟨w⁻¹, fun D hD => ?_⟩
  have hCD : C ≤ D := (hch.total hC hD).elim id fun h => hmin hD h
  rw [mem_chamber, mem_smul_iff, inv_inv, mul_one]
  exact hCD hw

/-! ### The poset of orbits -/

variable (Γ : Subgroup W)

/-- The poset of the orbits of a subgroup of a Coxeter group on the spherical cosets. The orbit of
`C` is below the orbit of `D` if `C ≤ x D` for some `x` in the subgroup. -/
abbrev OrbitPoset : Type _ := orbitRel.Quotient Γ (SphericalCoset cs)

variable {cs}

theorem eq_of_le_of_type_eq {C D : SphericalCoset cs} (h : C ≤ D) (ht : C.type = D.type) :
    C = D := by
  obtain ⟨w, hw⟩ := C.nonempty
  exact le_antisymm h ((le_iff_type_subset (h hw) hw).mpr ht.ge)

instance : PartialOrder (OrbitPoset cs Γ) where
  le a b := ∃ C D : SphericalCoset cs, Quotient.mk _ C = a ∧ Quotient.mk _ D = b ∧ C ≤ D
  le_refl a := by
    induction a using Quotient.inductionOn with
    | h C => exact ⟨C, C, rfl, rfl, le_rfl⟩
  le_trans := by
    rintro a b c ⟨C, D, rfl, rfl, hCD⟩ ⟨D', E, hD, rfl, hDE⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hD
    exact ⟨g • C, E, Quotient.sound ⟨g, rfl⟩, rfl,
      (smul_le_smul_iff (x := g.1).mpr hCD).trans hDE⟩
  le_antisymm := by
    rintro a b ⟨C, D, rfl, rfl, hCD⟩ ⟨D', E, hD, hE, hDE⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hD
    obtain ⟨k, rfl⟩ := Quotient.exact hE
    have h₁ : D.type ⊆ C.type := by
      simpa [Subgroup.smul_def] using type_mono hDE
    rw [eq_of_le_of_type_eq hCD ((type_mono hCD).antisymm h₁)]

variable (cs) in
/-- The map that sends a spherical coset to its orbit. -/
def orbitMap : SphericalCoset cs →o OrbitPoset cs Γ where
  toFun C := Quotient.mk _ C
  monotone' C D h := ⟨C, D, rfl, rfl, h⟩

variable {Γ}

theorem orbitMap_surjective : Function.Surjective (orbitMap cs Γ) := Quotient.mk_surjective

theorem orbitMap_eq_iff {C D : SphericalCoset cs} :
    orbitMap cs Γ C = orbitMap cs Γ D ↔ C ∈ orbit Γ D := by
  rw [← orbitRel_apply]
  exact Quotient.eq

theorem orbitMap_le_iff {C D : SphericalCoset cs} :
    orbitMap cs Γ C ≤ orbitMap cs Γ D ↔ ∃ x ∈ Γ, C ≤ x • D := by
  constructor
  · rintro ⟨C', D', hC, hD, h⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hC
    obtain ⟨k, rfl⟩ := Quotient.exact hD
    refine ⟨g.1⁻¹ * k.1, mul_mem (inv_mem g.2) k.2, ?_⟩
    rw [mul_smul]
    have h₁ : g.1⁻¹ • g.1 • C ≤ g.1⁻¹ • k.1 • D := smul_le_smul_iff.mpr h
    rwa [inv_smul_smul] at h₁
  · rintro ⟨x, hx, h⟩
    exact ⟨C, x • D, rfl, Quotient.sound ⟨⟨x, hx⟩, rfl⟩, h⟩

/-- The type of an orbit. -/
def orbitType : OrbitPoset cs Γ → Set B :=
  Quotient.lift type fun _ _ ⟨g, h⟩ => h ▸ type_smul g.1 _

@[simp]
theorem orbitType_orbitMap (C : SphericalCoset cs) : orbitType (orbitMap cs Γ C) = C.type := rfl

/-- Two cosets that contain a common coset and lie in one orbit agree. -/
theorem eq_of_orbitMap_eq {C D₁ D₂ : SphericalCoset cs} (h₁ : C ≤ D₁) (h₂ : C ≤ D₂)
    (h : orbitMap cs Γ D₁ = orbitMap cs Γ D₂) : D₁ = D₂ := by
  obtain ⟨w, hw⟩ := C.nonempty
  have ht : D₁.type = D₂.type := congrArg orbitType h
  exact le_antisymm ((le_iff_type_subset (h₁ hw) (h₂ hw)).mpr ht.le)
    ((le_iff_type_subset (h₂ hw) (h₁ hw)).mpr ht.ge)

/-- For a subgroup of finite index the poset of orbits is finite, if there are finitely many simple
reflections. -/
instance finite_orbitPoset [Finite B] [Γ.FiniteIndex] : Finite (OrbitPoset cs Γ) := by
  have : Finite (Quotient (QuotientGroup.rightRel Γ)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ).symm
  have : Finite {T : Set B // IsSpherical cs T} := inferInstance
  refine Finite.of_surjective (fun p : Quotient (QuotientGroup.rightRel Γ) ×
    {T : Set B // IsSpherical cs T} => orbitMap cs Γ (mk p.1.out p.2.1 p.2.2)) fun a => ?_
  obtain ⟨C, rfl⟩ := orbitMap_surjective a
  obtain ⟨w, hw⟩ := C.nonempty
  refine ⟨⟨Quotient.mk _ w, C.type, C.isSpherical_type⟩, orbitMap_eq_iff.mpr ?_⟩
  have h : QuotientGroup.rightRel Γ (Quotient.mk (QuotientGroup.rightRel Γ) w).out w :=
    Quotient.exact (Quotient.out_eq _)
  rw [QuotientGroup.rightRel_apply] at h
  refine ⟨⟨_, inv_mem h⟩, ?_⟩
  change (w * _⁻¹)⁻¹ • C = _
  conv_lhs => rw [eq_mk_of_mem hw]
  simp

/-! ### The covering -/

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

instance : CovariantClass Γ (SphericalCoset cs) (· • ·) (· ≤ ·) :=
  ⟨fun g _ _ h => smul_le_smul_iff (x := g.1).mpr h⟩

/-- **The quotient of the Davis complex by a torsion-free subgroup is a covering.** -/
theorem isQuotientCoveringMap_orbitMap [DecidableEq (OrbitPoset cs Γ)]
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) :
    IsQuotientCoveringMap (orderComplexMap (orbitMap cs Γ)).realizationMap Γ := by
  refine isQuotientCoveringMap_realizationMap_orderComplexMap (orbitMap cs Γ)
    orbitMap_surjective (fun C a h => ?_) (fun C D₁ D₂ => eq_of_orbitMap_eq)
    (fun _ _ => orbitMap_eq_iff) fun g C h => Subtype.ext (eq_one_of_smul_eq (hΓ g g.2) h)
  obtain ⟨D, rfl⟩ := orbitMap_surjective a
  obtain ⟨x, hx, h⟩ := orbitMap_le_iff.mp h
  exact ⟨x • D, h, orbitMap_eq_iff.mpr ⟨⟨x, hx⟩, rfl⟩⟩

/-- **The quotient of the Davis complex by a torsion-free subgroup `Γ` is an Eilenberg–Mac Lane
space of type `K(Γ, 1)`** (M. W. Davis, *Groups generated by reflections and aspherical manifolds
not covered by Euclidean space*, 1983). -/
theorem isEilenbergMacLaneSpaceOne_orbitPoset (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1)
    (z : (orderComplex (OrbitPoset cs Γ)).Realization) :
    IsEilenbergMacLaneSpaceOne Γ (orderComplex (OrbitPoset cs Γ)).Realization z := by
  classical
  have h := isQuotientCoveringMap_orbitMap (cs := cs) hΓ
  have := contractibleSpace_davisComplex cs
  obtain ⟨x, hx⟩ := h.surjective z
  exact h.isEilenbergMacLaneSpaceOne hx fun n => inferInstance

variable (cs) in
/-- **Coxeter groups are virtually of type F**: a Coxeter group with finitely many simple
reflections has a normal subgroup of finite index with a finite simplicial complex as classifying
space. -/
theorem exists_finiteIndex_isEilenbergMacLaneSpaceOne [Finite B] :
    ∃ Γ : Subgroup W, Γ.Normal ∧ Γ.FiniteIndex ∧ Finite (OrbitPoset cs Γ) ∧
      ∀ z, IsEilenbergMacLaneSpaceOne Γ (orderComplex (OrbitPoset cs Γ)).Realization z := by
  obtain ⟨Γ, h₁, h₂, h₃⟩ := exists_torsionFree_finiteIndex cs
  exact ⟨Γ, h₁, h₂, inferInstance, isEilenbergMacLaneSpaceOne_orbitPoset h₃⟩

/-! ### Homology -/

/-- The faces of the quotient have at most `d + 1` vertices, if all spherical sets have at most `d`
elements. -/
theorem card_le_of_mem_orderComplex_orbitPoset {d : ℕ}
    (hd : ∀ T : Set B, IsSpherical cs T → T.ncard ≤ d) {σ : Finset (OrbitPoset cs Γ)}
    (hσ : σ ∈ orderComplex (OrbitPoset cs Γ)) : σ.card ≤ d + 1 := by
  rw [← Finset.card_range (d + 1)]
  have hs (a : OrbitPoset cs Γ) : IsSpherical cs (orbitType a) := by
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    exact C.isSpherical_type
  refine Finset.card_le_card_of_injOn (fun a => (orbitType a).ncard)
    (fun a _ => by simpa using Nat.lt_succ_of_le (hd _ (hs a))) fun a ha b hb h => ?_
  have key {a b : OrbitPoset cs Γ} (hab : a ≤ b) (h : (orbitType a).ncard = (orbitType b).ncard) :
      a = b := by
    obtain ⟨C, D, rfl, rfl, hCD⟩ := hab
    exact congrArg _ (eq_of_le_of_type_eq hCD
      (Set.eq_of_subset_of_ncard_le (type_mono hCD) h.ge D.isSpherical_type.finite))
  exact ((mem_orderComplex_iff.1 hσ).2.total ha hb).elim (fun h' => key h' h)
    fun h' => (key h' h.symm).symm

/-- **The homology of a torsion-free subgroup of a Coxeter group vanishes** in the degrees above
`d`, if all spherical sets have at most `d` elements. This is the homological form of the bound of
the virtual cohomological dimension of a Coxeter group by the dimension of the Davis complex. -/
theorem isZero_groupHomology (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) {d : ℕ}
    (hd : ∀ T : Set B, IsSpherical cs T → T.ncard ≤ d) (k : Type u) [CommRing k] {i : ℕ}
    (hi : d < i) : CategoryTheory.Limits.IsZero (groupHomology (Rep.trivial k Γ k) i) := by
  have hne : Nonempty (orderComplex (OrbitPoset cs Γ)).Realization :=
    ⟨vertex _ (orbitMap cs Γ (mk 1 ∅ (isSpherical_empty cs)))⟩
  obtain ⟨z⟩ := hne
  have h := (isEilenbergMacLaneSpaceOne_orbitPoset hΓ z).nonempty_singularHomologyIsoGroupHomology
    k i
  let K := orderComplex (OrbitPoset cs Γ)
  let : LinearOrder (OrbitPoset cs Γ) := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  refine CategoryTheory.Limits.IsZero.of_iso ?_ h.some.symm
  refine (Homeomorph.Set.univ K.Realization).symm.toHomotopyEquiv
    |>.isZero_singularHomology_of_isEmpty_cell_gt (ModuleCat.of k k) (fun m hm => ⟨fun c => ?_⟩) hi
  have h1 := (realizationCellEquiv K m c).2
  have h2 := card_le_of_mem_orderComplex_orbitPoset hd (realizationCellEquiv K m c).1.2
  omega

end TopComb.DavisComplex
