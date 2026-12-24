module

public import TopComb.BorelCech.CircleProjectiveValues
public import TopComb.BorelCech.TrivialActions
public import TopComb.Cech.FixedSetHomologous

/-!
# Equivariant classes of spaces with trivial circle action

* `BorelCech.eq_zero_of_restrict_subMulAction`: an equivariant class of a space that is the union
  of finitely many open and closed invariant subspaces is zero if its restrictions to these
  subspaces are zero.
* `BorelCech.sub_aeval_valueAt_pow_eq_zero`: let the circle act trivially on `Y` and let
  `1, b, …, bᵐ` generate the module `Ȟ^*(Y; ℤ)`, `deg b ≥ 1`. An equivariant class `α` with the
  value `P(t)` at a point of `Y` satisfies `(α - P(t))ᵐ⁺¹ = 0` (compare Bredon, *Introduction to
  Compact Transformation Groups*, proof of Proposition VII.5.4, p. 396).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages DirectSum

universe v

namespace TopComb.BorelCech

section Clopen

variable {R : Type v} [CommRing R] {T : Type} [TopologicalSpace T] {n : ℕ}

/-- A class whose restriction to a subspace is zero has zero image under every map into the
subspace. -/
theorem groupMap_eq_zero_of_range_subset {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    {i : S → T} (hi : IsEmbedding i) {f : Z → T} (hf : Continuous f) (hfi : range f ⊆ range i)
    {x : Cech.CohomologyGroup R T n} (hx : groupMap hi.continuous n x = 0) :
    groupMap hf n x = 0 := by
  choose g hg using fun z => hfi (mem_range_self z)
  have hgc : Continuous g := hi.continuous_iff.2 (hf.congr fun z => (hg z).symm)
  obtain rfl : i ∘ g = f := funext hg
  exact (groupMap_comp hgc hi.continuous hf x).trans ((congrArg _ hx).trans (map_zero _))

variable [ParacompactSpace T] [T2Space T]

/-- **Classes on the union of two open and closed sets**: a class whose restrictions to `U` and `V`
are zero restricts to zero on `U ∪ V`. -/
theorem groupMap_union_eq_zero {U V : Set T} (hU : IsClopen U) (hV : IsClopen V)
    {x : Cech.CohomologyGroup R T n}
    (hxU : groupMap (continuous_subtype_val : Continuous (Subtype.val : U → T)) n x = 0)
    (hxV : groupMap (continuous_subtype_val : Continuous (Subtype.val : V → T)) n x = 0) :
    groupMap (continuous_subtype_val : Continuous (Subtype.val : ↥(U ∪ V) → T)) n x = 0 := by
  have : ParacompactSpace ↥(U ∪ V) :=
    (hU.union hV).isClosed.isClosedEmbedding_subtypeVal.paracompactSpace
  have hC : IsClopen (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) := hU.preimage continuous_subtype_val
  refine eq_zero_of_cohomologyRestriction_eq_zero (Smith.fieldCoeff.{v, 0} R) n hC ?_ ?_
  · refine (groupMap_comp continuous_subtype_val continuous_subtype_val
      (continuous_subtype_val.comp continuous_subtype_val) x).symm.trans ?_
    refine groupMap_eq_zero_of_range_subset IsEmbedding.subtypeVal _ ?_ hxU
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, z.2⟩, rfl⟩
  · refine (groupMap_comp continuous_subtype_val continuous_subtype_val
      (continuous_subtype_val.comp continuous_subtype_val) x).symm.trans ?_
    refine groupMap_eq_zero_of_range_subset IsEmbedding.subtypeVal _ ?_ hxV
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, z.1.2.resolve_left z.2⟩, rfl⟩

/-- **Classes on a finite union of open and closed sets**: a class of `T = ⋃ Uᵢ`, `Uᵢ` finitely many
open and closed sets, is zero if its restrictions to the sets `Uᵢ` are zero. -/
theorem eq_zero_of_groupMap_iUnion {ι : Type*} [Finite ι] {U : ι → Set T} (hU : ∀ i, IsClopen (U i))
    (hcov : ⋃ i, U i = univ) {x : Cech.CohomologyGroup R T n} (hx : ∀ i,
      groupMap (continuous_subtype_val : Continuous (Subtype.val : U i → T)) n x = 0) : x = 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, groupMap (continuous_subtype_val :
      Continuous (Subtype.val : ↥(⋃ i ∈ s, U i) → T)) n x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), U i) := by simp
      have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
        (∅ : Set ↥(⋃ i ∈ (∅ : Finset ι), U i)) .rel (Smith.fieldCoeff.{v, 0} R) n
      exact Subsingleton.elim _ _
    | insert i s _ ih =>
      have h := groupMap_union_eq_zero (hU i) (isClopen_biUnion_finset fun j _ => hU j) (hx i) ih
      refine groupMap_eq_zero_of_range_subset IsEmbedding.subtypeVal _ ?_ h
      rw [Subtype.range_coe, Subtype.range_coe, Finset.set_biUnion_insert]
  have h := groupMap_eq_zero_of_range_subset IsEmbedding.subtypeVal continuous_id
    (by rw [Subtype.range_coe]; exact fun z _ => by simpa using hcov.ge (mem_univ z))
    (key Finset.univ)
  exact (groupMap_id continuous_id x).symm.trans h

end Clopen

section Equivariant

variable (R : Type v) [CommRing R] {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]

/-- **The restriction of equivariant classes to an invariant subspace.** -/
def subRestriction (A : SubMulAction Circle Y) :
    EquivariantRing R Circle Y →ₐ[R] EquivariantRing R Circle A :=
  equivariantRingMap R (ContinuousMonoidHom.id Circle) ⟨Subtype.val, continuous_subtype_val⟩
    fun _ _ => rfl

variable {R}

/-- **Classes on a finite union of open and closed invariant subspaces**: an equivariant class is
zero if its restrictions to the subspaces are zero. -/
theorem eq_zero_of_restrict_subMulAction [ContinuousSMul Circle Y] [T2Space Y] [ParacompactSpace Y]
    {ι : Type*} [Finite ι] {A : ι → SubMulAction Circle Y} (hA : ∀ i, IsClopen (A i : Set Y))
    (hcov : ∀ y, ∃ i, y ∈ A i) {z : EquivariantRing R Circle Y}
    (hz : ∀ i, subRestriction R (A i) z = 0) : z = 0 := by
  have h₁ : T2Space (AssocSpace Circle (MilnorJoin Circle) Y) := Lashof.borel_t2 Circle Y
  have h₂ : ParacompactSpace (AssocSpace Circle (MilnorJoin Circle) Y) :=
    Lashof.borel_paracompact Circle Y
  refine DFinsupp.ext fun n => ?_
  have hU : ∀ i, IsClopen (orbitSet Circle (MilnorJoin Circle) (A i : Set Y)) := by
    intro i
    refine ⟨isClosed_orbitSet (hA i).isClosed (smul_coe_subset _), ?_⟩
    exact isOpenMap_quotient_mk'_mul _ ((hA i).isOpen.preimage continuous_snd)
  refine eq_zero_of_groupMap_iUnion hU ?_ fun i => ?_
  · refine eq_univ_of_forall fun q => Quotient.inductionOn q fun p => ?_
    obtain ⟨i, hi⟩ := hcov p.2
    exact mem_iUnion.2 ⟨i, mk_mem_orbitSet_of_mem hi⟩
  · have hi := isClosedEmbedding_assocIncl (E := MilnorJoin Circle) (hA i).isClosed
    refine groupMap_eq_zero_of_range_subset hi.isEmbedding _
      (by rw [Subtype.range_coe, range_assocIncl]) ?_
    have h := DFunLike.congr_fun (hz i) n
    exact (Cech.cohomologyRingMap_apply _ z n).symm.trans h

end Equivariant

section Trivial

variable {R : Type v} [CommRing R] {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
  (hY : ∀ (g : Circle) (y : Y), g • y = y)

/-- **The class of the fibre as an equivariant class**, for a trivial action. -/
def trivialClass : Cech.CohomologyRing R Y →ₐ[R] EquivariantRing R Circle Y :=
  Cech.cohomologyRingMap (trivialProj (MilnorJoin Circle) hY).continuous

theorem fibreRestriction_trivialClass (x : Cech.CohomologyRing R Y) :
    fibreRestriction R Circle Y (trivialClass hY x) = x :=
  have h₁ := (fibreIncl Circle Y (vertexPoint 0 (1 : Circle))).continuous
  have e : ∀ y, trivialProj (MilnorJoin Circle) hY
      (fibreIncl Circle Y (vertexPoint 0 (1 : Circle)) y) = id y :=
    fun _ => rfl
  (cohomologyRingMap_comp_eq h₁ (trivialProj (MilnorJoin Circle) hY).continuous
    continuous_id e x).trans
    (cohomologyRingMap_eq_self continuous_id (fun _ => rfl) x)

/-- The value of a class of positive degree of the fibre is zero. -/
theorem valueAt_trivialClass {n : ℕ} (hn : 1 ≤ n) (b : Cech.CohomologyGroup R Y n) (y : Y) :
    valueAt R y (hY · y) (trivialClass hY (of (Cech.CohomologyGroup R Y) n b)) = 0 := by
  rw [valueAt_eq_iff, map_zero]
  have h₀ := subsingleton_cohomologyGroup_point.{0, v} R (n := n) (by omega)
  have h₁ : Cech.cohomologyRingMap (R := R) (continuous_const : Continuous fun _ : PUnit.{1} => y)
      (of (Cech.CohomologyGroup R Y) n b) = 0 := by
    rw [Cech.cohomologyRingMap_of]
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)
  have h₂ := (assocHom (ContinuousMonoidHom.id Circle) (.const PUnit.{1} y)
    fun g _ => (hY g y).symm).continuous
  have e : ∀ q, trivialProj (MilnorJoin Circle) hY
      (assocHom (ContinuousMonoidHom.id Circle) (.const PUnit.{1} y)
      (fun g _ => (hY g y).symm) q) = y := fun q => Quotient.inductionOn q fun _ => rfl
  refine (cohomologyRingMap_comp_eq h₂ (trivialProj (MilnorJoin Circle) hY).continuous
      continuous_const e _).trans ?_
  refine (cohomologyRingMap_comp_eq (continuous_const : Continuous fun _ :
    AssocSpace Circle (MilnorJoin Circle) PUnit.{1} => PUnit.unit.{1}) continuous_const
      continuous_const (fun _ => rfl) _).symm.trans ?_
  rw [h₁, map_zero]

variable [ContinuousSMul Circle Y] [T2Space Y] [ParacompactSpace Y]

/-- **Equivariant classes of a space with trivial action** (compare Bredon, *Introduction to
Compact Transformation Groups*, proof of Proposition VII.5.4, p. 396). Let the powers
`1, b, …, bᵐ` generate the module `Ȟ^*(Y; R)`, let `deg b ≥ 1` and `bᵐ⁺¹ = 0`. An equivariant class
`α` with the value `P(t)` at a point of `Y` satisfies `(α - P(t))ᵐ⁺¹ = 0`. -/
theorem sub_aeval_valueAt_pow_eq_zero {n m : ℕ} (hn : 1 ≤ n) (b : Cech.CohomologyGroup R Y n)
    (hb : ∀ y : Cech.CohomologyRing R Y, ∃ r : Fin (m + 1) → R,
      ∑ j, r j • of (Cech.CohomologyGroup R _) n b ^ (j : ℕ) = y)
    (hbm : of (Cech.CohomologyGroup R _) n b ^ (m + 1) = 0) (y : Y)
    (α : EquivariantRing R Circle Y) :
    (α - Polynomial.aeval (circleElement R Y) (valueAt R y (hY · y) α)) ^ (m + 1) = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ, trivialClass hY (of (Cech.CohomologyGroup R Y) n b) =
      of (Cech.CohomologyGroup R _) n γ := ⟨_, Cech.cohomologyRingMap_of _ n b⟩
  have h₁ : fibreRestriction R Circle Y (of (Cech.CohomologyGroup R _) n γ) =
      of (Cech.CohomologyGroup R Y) n b := by rw [← hγ, fibreRestriction_trivialClass]
  have h₂ : of (Cech.CohomologyGroup R _) n γ ^ (m + 1) = 0 := by
    rw [← hγ, ← map_pow, hbm, map_zero]
  have h₃ : valueAt R y (hY · y) (of (Cech.CohomologyGroup R _) n γ) = 0 := by
    rw [← hγ, valueAt_trivialClass hY hn]
  obtain ⟨P, rfl⟩ := exists_sum_aeval_mul_pow (h := m) γ (by rw [h₁]; exact hb) α
  generalize of (Cech.CohomologyGroup R _) n γ = c at h₂ h₃ ⊢
  have h₄ : ∑ j, Polynomial.aeval (circleElement R Y) (P j) * c ^ (j : ℕ) =
      Polynomial.aeval (circleElement R Y) (P 0) +
        c * ∑ j : Fin m, Polynomial.aeval (circleElement R Y) (P j.succ) * c ^ (j : ℕ) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Fin.val_succ, pow_succ', ← mul_assoc, ← mul_assoc, aeval_circleElement_mul_comm]
  have h₅ : valueAt R y (hY · y) (∑ j, Polynomial.aeval (circleElement R Y) (P j) *
      c ^ (j : ℕ)) = P 0 := by
    rw [h₄, map_add, map_mul, h₃, zero_mul, add_zero, valueAt_aeval]
  rw [h₅, h₄, add_sub_cancel_left, Commute.mul_pow, h₂, zero_mul]
  refine Commute.sum_right _ _ _ fun j _ => ?_
  exact Commute.mul_right (aeval_circleElement_mul_comm (P j.succ) c).symm
    (Commute.pow_right (Commute.refl c) _)

end Trivial

end TopComb.BorelCech
