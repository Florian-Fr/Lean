module

public import TopComb.FiniteSpaces.McCord
public import TopComb.FiniteSpaces.SimpleTypes
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Weak points of spaces of faces, and homotopically trivial finite spaces

Let `K` be a finite simplicial complex and `𝒳(K)` the finite space of its faces.

* `TopComb.FiniteSpaces.exists_isWeakPoint_faces_iff`: **`𝒳(K)` has a weak point if and only if `K`
  has a free face**, that is, if and only if there is an elementary collapse of `K`.
* `TopComb.FiniteSpaces.not_contractibleSpace_face`: if `K` has at least two faces and no free face,
  then `𝒳(K)` is not contractible.
* `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_const`: if the order complex `K(X)` of a finite
  `T₀` space `X` has a contractible realization, the map from `X` to a point is a weak homotopy
  equivalence: `X` is *homotopically trivial*.
* `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_const_face`: if the realization of `K` is
  contractible, then `𝒳(K)` is homotopically trivial.

So the spaces of faces of contractible complexes without free faces are homotopically trivial finite
spaces that are not contractible, and that do not have weak points.

## References

* J. A. Barmak and E. G. Minian, *Simple homotopy types and finite spaces*, arXiv:math/0611158,
  Section 3.
-/

@[expose] public section

open Set TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
  AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.FiniteSpaces

section FreeFaces

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- An open interval in the lattice of finite sets has no greatest element. -/
theorem not_isGreatest_ssubset {σ ρ a : Finset ι} :
    ¬ IsGreatest {τ : Finset ι | σ ⊂ τ ∧ τ ⊂ ρ} a := by
  classical
  rintro ⟨⟨hσa, haρ⟩, h⟩
  obtain ⟨x, hxρ, hxa⟩ := Finset.exists_of_ssubset haρ
  obtain ⟨y, hya, hyσ⟩ := Finset.exists_of_ssubset hσa
  have hxy : x ≠ y := fun e => hxa (e ▸ hya)
  refine hxa (h ⟨Finset.ssubset_iff_of_subset (fun z hz => Finset.mem_erase.2
    ⟨fun (e : z = y) => hyσ (e ▸ hz), haρ.subset (hσa.subset hz)⟩) |>.2
    ⟨x, Finset.mem_erase.2 ⟨hxy, hxρ⟩, fun hx => hxa (hσa.subset hx)⟩,
    Finset.erase_ssubset (haρ.subset hya)⟩ (Finset.mem_erase.2 ⟨hxy, hxρ⟩))

/-- An open interval in the lattice of finite sets has no least element. -/
theorem not_isLeast_ssubset {σ ρ a : Finset ι} :
    ¬ IsLeast {τ : Finset ι | σ ⊂ τ ∧ τ ⊂ ρ} a := by
  classical
  rintro ⟨⟨hσa, haρ⟩, h⟩
  obtain ⟨x, hxρ, hxa⟩ := Finset.exists_of_ssubset haρ
  obtain ⟨y, hya, hyσ⟩ := Finset.exists_of_ssubset hσa
  have hxy : y ≠ x := fun e => hxa (e ▸ hya)
  have hy : y ∉ insert x σ := by simp [hxy, hyσ]
  exact hy (h ⟨Finset.ssubset_insert fun hx => hxa (hσa.subset hx),
    (Finset.ssubset_iff_of_subset (Finset.insert_subset hxρ (hσa.subset.trans haρ.subset))).2
      ⟨y, haρ.subset hya, hy⟩⟩ hya)

/-- The lower face of a free pair is an up beat point of the space of faces. -/
theorem isUpBeatPoint_faces_of_isFreePair {σ τ : Finset ι} (h : IsFreePair K σ τ) :
    IsUpBeatPoint K.faces σ :=
  ⟨h.lower_mem, τ, ⟨h.upper_mem, h.lower_ssubset_upper⟩, fun _ hρ =>
    ((h.eq_lower_or_eq_upper hρ.1 hρ.2.subset).resolve_left hρ.2.ne').ge⟩

/-- An up beat point of the space of faces gives a free pair, whose upper face is a maximal face. -/
theorem exists_isFreePair_of_isUpBeatPoint (hK : K.faces.Finite) {σ : Finset ι}
    (h : IsUpBeatPoint K.faces σ) : ∃ ρ τ, IsFreePair K ρ τ := by
  classical
  obtain ⟨hσ, a, ⟨haK, hσa⟩, ha⟩ := h
  obtain ⟨v, hva, hvσ⟩ := Finset.exists_of_ssubset hσa
  obtain ⟨τ, haτ, hτK, hτ⟩ := hK.exists_le_maximal haK
  have hσρ : σ ⊆ τ.erase v := fun x hx =>
    Finset.mem_erase.2 ⟨fun e => hvσ (e ▸ hx), haτ (hσa.subset hx)⟩
  refine ⟨τ.erase v, τ, (K.isRelLowerSet_faces hτK).2 (Finset.erase_subset v τ)
    ((K.isRelLowerSet_faces hσ).1.mono hσρ), hτK, Finset.erase_ssubset (haτ hva),
    fun ω hω hρω => ?_⟩
  rcases hρω.eq_or_ssubset with h | h
  · exact Or.inl h.symm
  · have hvω : v ∈ ω := ha ⟨hω, hσρ.trans_ssubset h⟩ hva
    have hτω : τ ⊆ ω := fun x hx => by
      by_cases hxv : x = v
      · exact hxv ▸ hvω
      · exact hρω (Finset.mem_erase.2 ⟨hxv, hx⟩)
    exact Or.inr (Finset.Subset.antisymm (hτ hω hτω) hτω)

/-- A dismantlable set is a point or has a beat point. -/
theorem IsDismantlable.eq_singleton_or_exists_isBeatPoint {X : Type*} [PartialOrder X] {S : Set X}
    (h : IsDismantlable S) : (∃ x, S = {x}) ∨ ∃ x, IsBeatPoint S x := by
  obtain ⟨x, hx⟩ := h
  rcases Relation.ReflTransGen.cases_head hx with h | ⟨_, ⟨y, hy, -⟩, -⟩
  · exact Or.inl ⟨x, h⟩
  · exact Or.inr ⟨y, hy⟩

/-- Every weak point of the space of faces of a finite complex is an up weak point: the set of the
proper faces of a simplex is not contractible. -/
theorem not_isDownWeakPoint_faces (σ : Finset ι) : ¬ IsDownWeakPoint K.faces σ := by
  rintro ⟨hσ, h⟩
  have hset : {τ | τ ∈ K.faces ∧ τ < σ} = {τ | ∅ ⊂ τ ∧ τ ⊂ σ} := by
    ext τ
    refine and_congr_left fun h => ⟨fun hτ =>
      Finset.empty_ssubset.2 (K.isRelLowerSet_faces hτ).1, fun hτ => ?_⟩
    exact (K.isRelLowerSet_faces hσ).2 h.subset (Finset.empty_ssubset.1 hτ)
  rw [hset] at h
  rcases h.eq_singleton_or_exists_isBeatPoint with
    ⟨a, ha⟩ | ⟨ρ, ⟨hρ, a, ha⟩ | ⟨hρ, a, ha⟩⟩
  · exact not_isGreatest_ssubset (a := a) (ha ▸ isGreatest_singleton)
  · refine not_isGreatest_ssubset (σ := ∅) (ρ := ρ) (a := a) ?_
    convert ha using 1
    ext τ
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hρ.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · refine not_isLeast_ssubset (σ := ρ) (ρ := σ) (a := a) ?_
    convert ha using 1
    ext τ
    exact ⟨fun h => ⟨⟨hρ.1.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- A weak point of the space of faces gives a free pair. -/
theorem exists_isFreePair_of_isWeakPoint (hK : K.faces.Finite) {σ : Finset ι}
    (h : IsWeakPoint K.faces σ) : ∃ ρ τ, IsFreePair K ρ τ := by
  obtain ⟨hσ, h⟩ := h.resolve_left (not_isDownWeakPoint_faces σ)
  rcases h.eq_singleton_or_exists_isBeatPoint with
    ⟨a, ha⟩ | ⟨ρ, ⟨hρ, a, ha⟩ | ⟨hρ, a, ha⟩⟩
  · exact exists_isFreePair_of_isUpBeatPoint hK ⟨hσ, a, ha ▸ isLeast_singleton⟩
  · refine (not_isGreatest_ssubset (σ := σ) (ρ := ρ) (a := a) ?_).elim
    convert ha using 1
    ext τ
    exact ⟨fun h => ⟨⟨(K.isRelLowerSet_faces hρ.1).2 h.2.subset
      ((K.isRelLowerSet_faces hσ).1.mono h.1.subset), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · refine exists_isFreePair_of_isUpBeatPoint (σ := ρ) hK ⟨hρ.1, a, ?_⟩
    convert ha using 1
    ext τ
    exact ⟨fun h => ⟨⟨h.1, hρ.2.trans h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- **The space of faces of a finite complex `K` has a weak point if and only if `K` has a free
face.** -/
theorem exists_isWeakPoint_faces_iff (hK : K.faces.Finite) :
    (∃ σ, IsWeakPoint K.faces σ) ↔ ∃ σ τ, IsFreePair K σ τ := by
  refine ⟨fun ⟨_, h⟩ => exists_isFreePair_of_isWeakPoint hK h, fun ⟨σ, _, h⟩ => ⟨σ, ?_⟩⟩
  have h' : IsBeatPoint K.faces σ := Or.inr (isUpBeatPoint_faces_of_isFreePair h)
  exact h'.isWeakPoint hK

/-- **The space of faces of a finite complex `K` has a beat point if and only if `K` has a free
face.** -/
theorem exists_isBeatPoint_faces_iff (hK : K.faces.Finite) :
    (∃ σ, IsBeatPoint K.faces σ) ↔ ∃ σ τ, IsFreePair K σ τ :=
  ⟨fun ⟨_, h⟩ => exists_isFreePair_of_isWeakPoint hK (h.isWeakPoint hK),
    fun ⟨σ, _, h⟩ => ⟨σ, Or.inr (isUpBeatPoint_faces_of_isFreePair h)⟩⟩

/-- **The space of faces of a finite complex without free faces is not contractible**, unless the
complex is a point. -/
theorem not_contractibleSpace_face [TopologicalSpace (Face K)] [Topology.IsLowerSet (Face K)]
    (hK : K.faces.Finite) (hfree : ∀ σ τ, ¬ IsFreePair K σ τ) [Nontrivial (Face K)] :
    ¬ ContractibleSpace (Face K) := by
  intro hc
  have := finite_face hK
  have h : ContractibleSpace (univ : Set (Face K)) := (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨x, hx⟩ := exists_isBeatPoint_of_contractibleSpace (toFinite univ) h nontrivial_univ
  have hx' : IsBeatPoint K.faces x.1 := (isBeatPoint_subtype (S := K.faces)).1 hx
  obtain ⟨σ, τ, hστ⟩ := (exists_isBeatPoint_faces_iff hK).1 ⟨_, hx'⟩
  exact hfree σ τ hστ

end FreeFaces

section Trivial

/-- **A finite `T₀` space whose order complex has a contractible realization is homotopically
trivial**: the map to a point is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_const {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [Topology.IsLowerSet X] [Finite X] (h : ContractibleSpace (orderComplex X).Realization) :
    (ContinuousMap.const X PUnit.unit.{1}).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_mccordMap.of_precomp
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)

/-- If the realization of the finite complex `K` is contractible, its space of faces is
homotopically trivial. -/
theorem isWeakHomotopyEquivalence_const_face {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    [TopologicalSpace (Face K.toPreAbstractSimplicialComplex)]
    [Topology.IsLowerSet (Face K.toPreAbstractSimplicialComplex)]
    [ContractibleSpace K.Realization] :
    (ContinuousMap.const (Face K.toPreAbstractSimplicialComplex)
      PUnit.unit.{1}).IsWeakHomotopyEquivalence := by
  have := finite_face hK
  exact isWeakHomotopyEquivalence_const
    ((orderComplexFaceHomeomorph K.toPreAbstractSimplicialComplex).trans
      (realizationHomeomorph K).symm).contractibleSpace

/-- **Collapsible finite spaces are homotopically trivial.** -/
theorem WeakCollapsesTo.isWeakHomotopyEquivalence_const {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [Topology.IsLowerSet X] [Finite X] {x : X}
    (h : WeakCollapsesTo univ {x}) :
    (ContinuousMap.const X PUnit.unit.{1}).IsWeakHomotopyEquivalence := by
  classical
  have hred := h.neReducesTo (toFinite _)
  rw [fullSub_univ] at hred
  have hcol := (hred.isNonevasive
    (isNonevasive_fullSub_of_comparable (finite_singleton x) (mem_singleton x)
      fun y hy => Or.inl (mem_singleton_iff.1 hy).le)).collapsible
  exact FiniteSpaces.isWeakHomotopyEquivalence_const
    (Collapsible.contractibleSpace_realization hcol)

end Trivial

end TopComb.FiniteSpaces
