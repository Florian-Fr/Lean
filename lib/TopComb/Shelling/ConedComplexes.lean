module

public import TopComb.Shelling.ComplexExtension
public import TopComb.Shelling.Coning

/-!
# Coned complexes

Let `Γ` be a complex and `A` a finite set of vertices that do not occur in `Γ`. The *coning* of `Γ`
by `A` in dimension `d` is the `d`-skeleton of the join of `Γ` with the simplex on `A`. For one
vertex `a` it is obtained from the pure `d`-dimensional complex `Γ` by attaching `a` to all faces of
dimension `d - 1`.

* `TopComb.joinVertices`, `TopComb.coning`, `TopComb.baseComplex`, `TopComb.IsConed`: Definition 2.7
  of arXiv:2609.32721.
* `TopComb.IsFull`: Definition 2.11 of arXiv:2609.32721.
* `TopComb.IsDecomposable.extendsTo_coning`: **a `k`-decomposable complex can be extended to its
  coning one facet at a time while maintaining `k`-decomposability** (Lemma 2.9 of
  arXiv:2609.32721).
* `TopComb.IsConed.isDecomposable_zero`: **coned `k`-full complexes with at least `d - k` cone
  vertices are vertex decomposable** (Lemma 2.12 of arXiv:2609.32721).

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 2.3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {V : Type*} [DecidableEq V]

/-- The join of the complex `Γ` with the simplex on `A`: the faces are the nonempty sets `T ∪ S`,
where `T` is a face of `Γ` or empty and `S ⊆ A`. In arXiv:2609.32721 this is `Γ * A`, where `A` is
disjoint from the vertices of `Γ`. -/
def joinVertices (Γ : PreAbstractSimplicialComplex V) (A : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {R | R.Nonempty ∧ ∃ T ∈ augFaces Γ, ∃ S ⊆ A, T ∪ S = R}
  isRelLowerSet_faces := by
    rintro R ⟨h1, T, hT, S, hS, rfl⟩
    refine ⟨h1, fun Q hQ hne => ⟨hne, Q ∩ T, augFaces_down _ hT _ inter_subset_right, Q ∩ S,
      inter_subset_right.trans hS, ?_⟩⟩
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 hQ

/-- **The coning of `Γ` by `A`** in dimension `d` (Definition 2.7 of arXiv:2609.32721): the
`d`-skeleton of the join of `Γ` with the simplex on `A`. -/
def coning (d : ℕ) (Γ : PreAbstractSimplicialComplex V) (A : Finset V) :
    PreAbstractSimplicialComplex V := (joinVertices Γ A).skeleton d

/-- The faces of `K` that are disjoint from `A`. For a coned complex this is the base. -/
def baseComplex (K : PreAbstractSimplicialComplex V) (A : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {T | T ∈ K ∧ Disjoint T A}
  isRelLowerSet_faces := fun _ hT => ⟨(K.isRelLowerSet_faces hT.1).1, fun _ hS hne =>
    ⟨(K.isRelLowerSet_faces hT.1).2 hS hne, hT.2.mono_left hS⟩⟩

/-- The `d`-dimensional complex `K` is **coned with respect to `A`** if it is the coning of its base
by `A` (Definition 2.7 of arXiv:2609.32721). -/
def IsConed (d : ℕ) (K : PreAbstractSimplicialComplex V) (A : Finset V) : Prop :=
  K = coning d (baseComplex K A) A

/-- The complex `K` on the ground set `U` is **`k`-full** for `k = j - 1` if every nonempty subset
of `U` with at most `j` elements is a face (Definition 2.11 of arXiv:2609.32721). -/
def IsFull (j : ℕ) (U : Finset V) (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ T ⊆ U, T.Nonempty → #T ≤ j → T ∈ K

variable {K Γ : PreAbstractSimplicialComplex V} {A W T : Finset V} {𝓕 G : Finset (Finset V)}
  {k d j n : ℕ}

theorem mem_joinVertices (hA : ∀ T ∈ Γ, Disjoint T A) :
    T ∈ joinVertices Γ A ↔ T.Nonempty ∧ T \ A ∈ augFaces Γ := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨T \ A, h, T ∩ A, inter_subset_right,
    sdiff_union_inter T A⟩⟩
  rintro ⟨R, hR, S, hS, rfl⟩
  have hRA : Disjoint R A := by
    rcases hR with rfl | hR
    exacts [disjoint_empty_left A, hA R hR]
  rwa [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hS, union_empty,
    sdiff_eq_self_of_disjoint hRA]

theorem mem_coning (hA : ∀ T ∈ Γ, Disjoint T A) :
    T ∈ coning d Γ A ↔ (T.Nonempty ∧ T \ A ∈ augFaces Γ) ∧ #T ≤ d + 1 := by
  rw [coning, mem_skeleton, mem_joinVertices hA]

omit [DecidableEq V] in
theorem mem_baseComplex : T ∈ baseComplex K A ↔ T ∈ K ∧ Disjoint T A := Iff.rfl

omit [DecidableEq V] in
theorem disjoint_of_mem_baseComplex : ∀ T ∈ baseComplex K A, Disjoint T A := fun _ h => h.2

/-- The base of a coning. -/
theorem baseComplex_coning (hA : ∀ T ∈ Γ, Disjoint T A) (hΓ : ∀ T ∈ Γ, #T ≤ d + 1) :
    baseComplex (coning d Γ A) A = Γ := by
  refine SetLike.ext fun T => ?_
  rw [mem_baseComplex, mem_coning hA]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3⟩
    rw [sdiff_eq_self_of_disjoint h3] at h2
    exact (mem_augFaces_of_nonempty h1).1 h2
  · intro hT
    refine ⟨⟨⟨(Γ.isRelLowerSet_faces hT).1, ?_⟩, hΓ T hT⟩, hA T hT⟩
    rw [sdiff_eq_self_of_disjoint (hA T hT)]
    exact .inr hT

/-- Conings are coned. -/
theorem isConed_coning (hA : ∀ T ∈ Γ, Disjoint T A) (hΓ : ∀ T ∈ Γ, #T ≤ d + 1) :
    IsConed d (coning d Γ A) A := by
  rw [IsConed, baseComplex_coning hA hΓ]

/-! ### The translation to families of faces -/

/-- The faces of a finite complex, with the empty face. -/
theorem exists_faceFamily (hfin : K.faces.Finite) : ∃ G : Finset (Finset V),
    (∀ T, T ∈ G ↔ T ∈ augFaces K) ∧ IsLowerSet (G : Set (Finset V)) := by
  have h : ∀ T, T ∈ insert ∅ hfin.toFinset ↔ T ∈ augFaces K := fun T => by
    rw [mem_insert, Set.Finite.mem_toFinset]
    rfl
  exact ⟨_, h, fun S T hTS hS =>
    mem_coe.2 ((h T).2 (augFaces_down S ((h S).1 (mem_coe.1 hS)) T hTS))⟩

/-- A pure coning is generated by the family of its facets. -/
theorem coning_eq_facetComplex (hA : ∀ T ∈ Γ, Disjoint T A) (hG : ∀ T, T ∈ G ↔ T ∈ augFaces Γ)
    (hpure : (coning d Γ A).IsPure d) :
    coning d Γ A = facetComplex (coneFacets (d + 1) G A) := by
  have hA' : ∀ T ∈ G, Disjoint T A := fun T hT => by
    rcases (hG T).1 hT with rfl | h
    exacts [disjoint_empty_left A, hA T h]
  refine SetLike.ext fun T => ⟨fun hT => ?_, ?_⟩
  · obtain ⟨H, h1, h2, h3⟩ := hpure.exists_coface hT
    obtain ⟨⟨h4, h5⟩, -⟩ := (mem_coning hA).1 h1
    exact ⟨((mem_coning hA).1 hT).1.1, H, (mem_coneFacets hA').2 ⟨(hG _).2 h5, h3⟩, h2⟩
  · rintro ⟨h1, H, h2, h3⟩
    obtain ⟨h4, h5⟩ := (mem_coneFacets hA').1 h2
    refine (mem_coning hA).2 ⟨⟨h1, augFaces_down _ ((hG _).1 h4) _
      (sdiff_subset_sdiff h3 Subset.rfl)⟩, h5 ▸ card_le_card h3⟩

/-- The coning of a pure `d`-dimensional complex is pure of dimension `d`. -/
theorem isPure_coning (hΓ : Γ.IsPure d) (hne : Γ ≠ ⊥) (hA : ∀ T ∈ Γ, Disjoint T A) :
    (coning d Γ A).IsPure d := by
  refine isPure_iff.2 fun T hT => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_coning hA).1 hT
  obtain ⟨τ, h4, h5, h6⟩ : ∃ τ ∈ Γ, T \ A ⊆ τ ∧ #τ = d + 1 := by
    rcases h2 with h2 | h2
    · obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
      obtain ⟨τ, h4, -, h6⟩ := hΓ.exists_coface hσ
      exact ⟨τ, h4, h2 ▸ empty_subset τ, h6⟩
    · exact hΓ.exists_coface h2
  have h7 : T ⊆ T ∪ τ := subset_union_left
  obtain ⟨H, h8, h9, h10⟩ := exists_subsuperset_card_eq h7 h3
    (h6 ▸ card_le_card subset_union_right)
  refine ⟨H, (mem_coning hA).2 ⟨⟨h1.mono h8, ?_⟩, h10.le⟩, h8, h10⟩
  refine augFaces_down τ (.inr h4) _ fun x hx => ?_
  obtain ⟨hxH, hxA⟩ := mem_sdiff.1 hx
  exact (mem_union.1 (h9 hxH)).elim (fun h => h5 (mem_sdiff.2 ⟨h, hxA⟩)) id

/-! ### Coning preserves decomposability -/

/-- **Extending a complex to its coning** (Lemma 2.9 of arXiv:2609.32721). Let `Γ` be a pure
`d`-dimensional `k`-decomposable complex and `A` a finite set that is disjoint from the faces of
`Γ`. Then `Γ` can be extended to its coning by `A` one facet at a time while maintaining
`k`-decomposability. In particular the coning is `k`-decomposable. -/
theorem IsDecomposable.extendsTo_coning (h : IsDecomposable k Γ) (hΓ : Γ.IsPure d) (hne : Γ ≠ ⊥)
    (hA : ∀ T ∈ Γ, Disjoint T A) :
    ExtendsTo (IsDecomposable k) Γ (coning d Γ A) ∧ IsDecomposable k (coning d Γ A) := by
  have hpure := isPure_coning hΓ hne hA
  obtain ⟨𝓕, h𝓕, rfl⟩ := h.exists_facetDecomposable hΓ hne
  have h1 : ∀ T, T ∈ facetClosure 𝓕 ↔ T ∈ augFaces (facetComplex 𝓕) := fun T => by
    rw [mem_facetClosure, mem_augFaces_facetComplex h𝓕.nonempty]
  have h2 := h𝓕.extends_coneFacets (A := A) fun T hT => hA T
    ((mem_iff_mem_facetComplex h𝓕.card_eq).1 hT).1
  rw [coning_eq_facetComplex hA h1 hpure]
  exact ⟨h2.extendsTo (fun X hX => hX.isDecomposable) h𝓕.card_eq (h2.prop h𝓕).card_eq,
    (h2.prop h𝓕).isDecomposable⟩

/-! ### Coned complexes with a full skeleton -/

/-- **Coned `k`-full complexes with enough cone vertices are vertex decomposable** (Lemma 2.12 of
arXiv:2609.32721). Let `K` be a pure `d`-dimensional complex on `W ⊔ A` that is coned with respect
to `A` and `k`-full, where `k = j - 1 ≥ -1`. If `A` has at least `d - k` elements, that is,
`d + 1 ≤ #A + j`, then `K` is vertex decomposable. -/
theorem IsConed.isDecomposable_zero (hcon : IsConed d K A) (hK : K.IsPure d) (hne : K ≠ ⊥)
    (hWA : Disjoint W A) (hW : ∀ T ∈ K, T ⊆ W ∪ A) (hfull : IsFull j (W ∪ A) K)
    (hA : d + 1 ≤ #A + j) : IsDecomposable 0 K := by
  have hB : ∀ T ∈ baseComplex K A, T ⊆ W := fun T hT x hx =>
    (mem_union.1 (hW T hT.1 hx)).resolve_right (disjoint_left.1 hT.2 hx)
  have hfin : (baseComplex K A).faces.Finite :=
    W.powerset.finite_toSet.subset fun T hT => mem_coe.2 (mem_powerset.2 (hB T hT))
  obtain ⟨G, hG, hG'⟩ := exists_faceFamily hfin
  have heq : K = facetComplex (coneFacets (d + 1) G A) :=
    hcon.trans (coning_eq_facetComplex disjoint_of_mem_baseComplex hG (by rwa [← hcon]))
  have hGne : (coneFacets (d + 1) G A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h] at heq
    exact hne (heq.trans (eq_bot_iff.2 fun T hT => by simpa using hT.2))
  rw [heq]
  refine (facetDecomposable_coneFacets hG' hWA (fun T hT => ?_) (j := j) (fun T hT hTj => ?_) hA
    hGne).isDecomposable
  · rcases (hG T).1 hT with rfl | h
    exacts [empty_subset W, hB T h]
  · refine (hG T).2 (T.eq_empty_or_nonempty.imp id fun h => ?_)
    exact ⟨hfull T (hT.trans subset_union_left) h hTj, hWA.mono_left hT⟩

end TopComb
