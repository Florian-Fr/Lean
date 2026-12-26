module

public import TopComb.DavisComplex.MirrorCohomology
public import TopComb.Nerve.UpperFiber

/-!
# The unions of mirrors and the nerve

For a set `D` of simple reflections let `K^D` be the order complex of the poset of the spherical
sets that are not contained in `D`. This is the union of the mirrors of the simple reflections that
are not in `D`.

* `TopComb.DavisComplex.nonempty_homotopyEquiv_mirrors`: **`K^D` is homotopy equivalent to the full
  subcomplex of the nerve on the complement of `D`**, by the map `T ↦ T \ D`.

For the descent set `D` of an element `w` of the Coxeter group this describes the complexes in
Davis's formula for the cohomology with coefficients in the group ring.

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open TauCeti AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.DavisComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

variable {cs} in
theorem mem_nerve_restrict_iff {A : Set B} {σ : Finset A} :
    σ ∈ (nerve cs).restrict A ↔ σ.Nonempty ∧ IsSpherical cs (Subtype.val '' (σ : Set A)) := by
  classical
  rw [AbstractSimplicialComplex.mem_restrict_iff, mem_nerve_iff, Finset.image_nonempty,
    Finset.coe_image]

/-- The map `T ↦ T \ D` from the spherical sets that are not contained in `D` to the faces of the
nerve with vertices outside of `D`. -/
noncomputable def mirrorToNerve [Finite B] (D : Set B) :
    {T : {T : Set B // IsSpherical cs T} // ¬ T.1 ⊆ D} →o
      TauCeti.SetLike.Face ((nerve cs).restrict Dᶜ) where
  toFun T := ⟨(Set.toFinite {i : (Dᶜ : Set B) | i.1 ∈ T.1.1}).toFinset, by
    obtain ⟨i, hi, hiD⟩ := Set.not_subset.mp T.2
    refine mem_nerve_restrict_iff.mpr ⟨⟨⟨i, hiD⟩, by simpa using hi⟩, T.1.2.mono ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    simpa using hj⟩
  monotone' S T h := by
    change Set.Finite.toFinset _ ⊆ Set.Finite.toFinset _
    rw [Set.Finite.toFinset_subset_toFinset]
    exact fun i hi => h hi

theorem le_mirrorToNerve_iff [Finite B] {D : Set B}
    {σ : TauCeti.SetLike.Face ((nerve cs).restrict Dᶜ)}
    {T : {T : {T : Set B // IsSpherical cs T} // ¬ T.1 ⊆ D}} :
    σ ≤ mirrorToNerve cs D T ↔ Subtype.val '' (σ.1 : Set (Dᶜ : Set B)) ⊆ T.1.1 := by
  change σ.1 ⊆ Set.Finite.toFinset _ ↔ _
  rw [Set.Finite.subset_toFinset, Set.image_subset_iff]
  rfl

/-- **The union of the mirrors is homotopy equivalent to a full subcomplex of the nerve** (M. W.
Davis): the order complex of the poset of the spherical sets that are not contained in `D` is
homotopy equivalent to the full subcomplex of the nerve on the complement of `D`. -/
theorem nonempty_homotopyEquiv_mirrors [Finite B] (D : Set B) :
    Nonempty ((orderComplex {T : {T : Set B // IsSpherical cs T} // ¬ T.1 ⊆ D}).Realization ≃ₕ
      ((nerve cs).restrict Dᶜ).Realization) := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_ge (mirrorToNerve cs D) fun σ => by
    obtain ⟨hne, hsph⟩ := mem_nerve_restrict_iff.mp σ.2
    let T₀ : {T : {T : {T : Set B // IsSpherical cs T} // ¬ T.1 ⊆ D} // σ ≤ mirrorToNerve cs D T} :=
      ⟨⟨⟨_, hsph⟩, fun h => by
        obtain ⟨i, hi⟩ := hne
        exact i.2 (h ⟨i, hi, rfl⟩)⟩, (le_mirrorToNerve_iff cs).mpr subset_rfl⟩
    let _ : OrderBot {T : {T : {T : Set B // IsSpherical cs T} // ¬ T.1 ⊆ D} //
        σ ≤ mirrorToNerve cs D T} :=
      { bot := T₀, bot_le := fun T => (le_mirrorToNerve_iff cs).mp T.2 }
    exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
  exact ⟨e.trans (barycentricSubdivisionRealizationHomeomorph
    ((nerve cs).restrict Dᶜ)).toHomotopyEquiv⟩

end TopComb.DavisComplex
