module

public import TopComb.Buildings.Shelling
public import TopComb.Nerve.FacetWedge
public import TopComb.Nerve.FiniteSubcomplexes

/-!
# The Solomon–Tits theorem for buildings

Let `b` be a building of type `(W, S)`, where `S` has `n + 1` elements, and `c₀` a chamber. The set
of the chambers may be infinite.

* `TopComb.Building.contractibleSpace_nonOppositeComplex`: the complex of the building is
  contractible after the removal of the open facets of the chambers `c` for which every simple
  reflection is a descent of `δ(c₀, c)`.
* `TopComb.Building.nonempty_homotopyEquiv_sphereWedge`: the complex of the building is homotopy
  equivalent to the wedge of `n`-dimensional spheres, one for each of these chambers `c`.
* `TopComb.Building.nonempty_homotopyEquiv_sphereWedge_of_isLongest`: **the Solomon–Tits theorem.**
  If `W` is finite with the longest element `w₀`, these chambers are the chambers opposite to `c₀`,
  that is, with `δ(c₀, c) = w₀`.
* `TopComb.Building.contractibleSpace_realization`: if `W` is infinite, then the complex of the
  building is contractible.

**Proof.** Every finite set of chambers other than those opposite to `c₀` is contained in a finite
geodesic family without opposite chambers: add minimal galleries to `c₀`. The facets of this family
form a shelling without spanning facets, so they generate a collapsible complex. Hence the complex
without the facets of the opposite chambers is contractible.

## References

* L. Solomon, *The Steinberg character of a finite group with BN-pair*, in: Theory of Finite Groups
  (Harvard, 1968), Benjamin, 1969, 213–221.
* A. Björner, *Some combinatorial and algebraic properties of Coxeter complexes and Tits buildings*,
  Adv. Math. 52 (1984), 173–212.
* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset
open scoped ContinuousMap

universe u v w

namespace TopComb

open Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

namespace Building

variable {cs : CoxeterSystem M W} {C : Type*} (b : Building cs C)

/-- The chambers for which every simple reflection is a descent of the distance from `c₀`. For
finite `W` they are the chambers opposite to `c₀`; for infinite `W` there are none. -/
def Opposite (c₀ c : C) : Prop := descentSet cs (b.dist c₀ c) = Set.univ

/-- Two chambers are opposite if and only if their Weyl distance is the longest element. -/
theorem opposite_iff_isLongest {c₀ c : C} : b.Opposite c₀ c ↔ cs.IsLongest (b.dist c₀ c) :=
  descentSet_eq_univ_iff cs

theorem opposite_iff_eq {w₀ : W} (hw : cs.IsLongest w₀) {c₀ c : C} :
    b.Opposite c₀ c ↔ b.dist c₀ c = w₀ :=
  b.opposite_iff_isLongest.trans ⟨fun h => h.unique hw, fun h => h ▸ hw⟩

/-- No chamber lies strictly above an opposite chamber in the weak order. -/
theorem Opposite.eq_of_weakLE {c₀ c d : C} (hc : b.Opposite c₀ c) (h : b.WeakLE c₀ c d) :
    c = d := by
  have := (b.opposite_iff_isLongest.mp hc).length_le (b.dist c₀ d)
  rw [h] at this
  exact b.dist_eq_one_iff.mp (cs.length_eq_zero_iff.mp (by omega))

/-- Every chamber lies in a finite set of chambers below it in the weak order that contains with a
chamber `d` and a descent `i` of `δ(c₀, d)` also a chamber adjacent to `d` and closer to `c₀`. -/
theorem exists_finset_closed [Finite B] (c₀ c : C) : ∃ T : Finset C, c ∈ T ∧
    (∀ d ∈ T, b.WeakLE c₀ d c) ∧ ∀ d ∈ T, ∀ i ∈ descentSet cs (b.dist c₀ d), ∃ e ∈ T,
      b.dist d e = cs.simple i ∧ b.WeakLE c₀ e d := by
  classical
  have := Fintype.ofFinite B
  have htrans {x y z : C} (h₁ : b.WeakLE c₀ x y) (h₂ : b.WeakLE c₀ y z) : b.WeakLE c₀ x z :=
    (b.weakOrder c₀).le_trans x y z h₁ h₂
  obtain ⟨m, hm⟩ : ∃ m, cs.length (b.dist c₀ c) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    have key (i : B) : ∃ T : Finset C, (∀ d ∈ T, b.WeakLE c₀ d c) ∧
        (i ∈ descentSet cs (b.dist c₀ c) → ∃ e ∈ T, b.dist c e = cs.simple i) ∧
        ∀ d ∈ T, ∀ i ∈ descentSet cs (b.dist c₀ d), ∃ e ∈ T,
          b.dist d e = cs.simple i ∧ b.WeakLE c₀ e d := by
      by_cases hi : i ∈ descentSet cs (b.dist c₀ c)
      · obtain ⟨e, h₁, -, h₂, h₃⟩ := b.exists_weakLE_of_mem_descentSet hi
        obtain ⟨T, he, hT, hT'⟩ := ih _ (by omega) e rfl
        exact ⟨T, fun d hd => htrans (hT d hd) h₂, fun _ => ⟨e, he, h₁⟩, hT'⟩
      · exact ⟨∅, by simp, fun h => (hi h).elim, by simp⟩
    choose T h₁ h₂ h₃ using key
    refine ⟨insert c (univ.biUnion T), mem_insert_self _ _, fun d hd => ?_, fun d hd i hi => ?_⟩
    · rcases mem_insert.mp hd with rfl | hd
      · exact (b.weakOrder c₀).le_refl d
      · obtain ⟨i, -, hd⟩ := mem_biUnion.mp hd
        exact h₁ i d hd
    · rcases mem_insert.mp hd with rfl | hd
      · obtain ⟨e, he, h⟩ := h₂ i hi
        exact ⟨e, mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ i, he⟩), h, h₁ i e he⟩
      · obtain ⟨k, -, hd⟩ := mem_biUnion.mp hd
        obtain ⟨e, he, h⟩ := h₃ k d hd i hi
        exact ⟨e, mem_insert_of_mem (mem_biUnion.mpr ⟨k, mem_univ k, he⟩), h⟩

/-- A finite set of chambers that is closed in the sense of `exists_finset_closed` can be listed as
a geodesic family. -/
theorem exists_isGeodesicFamily {c₀ : C} {T : Finset C}
    (hT : ∀ d ∈ T, ∀ i ∈ descentSet cs (b.dist c₀ d), ∃ e ∈ T,
      b.dist d e = cs.simple i ∧ b.WeakLE c₀ e d) :
    ∃ F : Fin T.card → C, b.IsGeodesicFamily c₀ F ∧ ∀ c, c ∈ T ↔ ∃ j, F j = c := by
  obtain ⟨F, h₁, h₂, h₃⟩ := b.exists_enumeration c₀ T
  refine ⟨F, ⟨h₁, h₃, fun j i hi => ?_⟩, h₂⟩
  obtain ⟨e, he, h⟩ := hT (F j) ((h₂ _).mpr ⟨j, rfl⟩) i hi
  obtain ⟨k, rfl⟩ := (h₂ e).mp he
  exact ⟨k, h⟩

section Fintype

variable [Fintype B]

/-- Facets of chambers are maximal faces. -/
theorem eq_facet_of_subset {c : C} {σ : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)}
    (hσ : σ ∈ b.complex.toPreAbstractSimplicialComplex) (h : b.facet c ⊆ σ) : σ = b.facet c :=
  ChamberSystem.eq_face_univ_of_subset hσ h

/-- The complex of a building without the open facets of the chambers opposite to `c₀`. -/
def nonOppositeComplex (c₀ : C) :
    PreAbstractSimplicialComplex (ChamberSystem.Vertex fun i => b.residue {i}ᶜ) :=
  Nerve.removeFacets b.complex.toPreAbstractSimplicialComplex
    (fun c : {c // b.Opposite c₀ c} => b.facet c) fun _ _ hσ h => b.eq_facet_of_subset hσ h

/-- The faces of the complex without the open opposite facets are the nonempty sets of vertices of
chambers that are not opposite to `c₀`. -/
theorem mem_nonOppositeComplex_iff {c₀ : C}
    {σ : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)} :
    σ ∈ b.nonOppositeComplex c₀ ↔ σ.Nonempty ∧ ∃ c, ¬ b.Opposite c₀ c ∧ σ ⊆ b.facet c := by
  rw [nonOppositeComplex, Nerve.mem_removeFacets]
  constructor
  · rintro ⟨hσ, h⟩
    obtain ⟨hne, c, hc⟩ := b.mem_complex_iff.mp hσ
    refine ⟨hne, ?_⟩
    by_cases hcc : b.Opposite c₀ c
    · obtain ⟨v, hv, hvσ⟩ := not_subset.mp fun h' => h ⟨c, hcc⟩ (hc.antisymm h')
      obtain ⟨-, e⟩ := ChamberSystem.mem_face.mp hv
      obtain ⟨d, h₁, -, h₂, h₃⟩ := b.exists_weakLE_of_mem_descentSet (c₀ := c₀) (c := c) (i := v.1)
        (hcc.superset trivial)
      refine ⟨d, fun hd => ?_, fun w hw => facet_diff_subset h₁
        ⟨hc hw, fun hwv => hvσ ?_⟩⟩
      · rw [hd.eq_of_weakLE b h₂] at h₃
        omega
      · rwa [e, ← Set.mem_singleton_iff.mp hwv]
    · exact ⟨c, hcc, hc⟩
  · rintro ⟨hne, c, hc, hσ⟩
    refine ⟨b.mem_complex_iff.mpr ⟨hne, c, hσ⟩, fun d hd => hc ?_⟩
    have := b.facet_injective (eq_of_subset_of_card_le (hd ▸ hσ) (by simp))
    exact this ▸ d.2

/-- **The complex of a building without the open facets of the chambers opposite to `c₀` is
contractible.** -/
theorem contractibleSpace_nonOppositeComplex [Nonempty B] (c₀ : C) :
    ContractibleSpace (Nerve.Poly (b.nonOppositeComplex c₀)) := by
  classical
  obtain ⟨n, hB⟩ : ∃ n, Fintype.card B = n + 1 :=
    ⟨Fintype.card B - 1, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  have h₀ : ¬ b.Opposite c₀ c₀ := fun h => by
    rw [Opposite, b.dist_self, descentSet_one] at h
    exact Set.empty_ne_univ h
  refine Nerve.contractibleSpace_poly_of_finite_faces ⟨b.facet c₀, b.mem_nonOppositeComplex_iff.mpr
    ⟨ChamberSystem.face_nonempty.mpr univ_nonempty, c₀, h₀, subset_rfl⟩⟩ fun V hV hVK => ?_
  have : Nonempty C := ⟨c₀⟩
  choose! c hc hσ using fun σ hσ => (b.mem_nonOppositeComplex_iff.mp (hVK σ hσ)).2
  choose T h₁ h₂ h₃ using b.exists_finset_closed c₀
  let T' := insert c₀ (hV.toFinset.biUnion fun σ => T (c σ))
  have hT' {d : C} (hd : d ∈ T') : ¬ b.Opposite c₀ d := by
    rcases mem_insert.mp hd with rfl | hd
    · exact h₀
    · obtain ⟨σ, hσ, hd⟩ := mem_biUnion.mp hd
      intro ho
      exact hc σ (hV.mem_toFinset.mp hσ) (ho.eq_of_weakLE b (h₂ _ d hd) ▸ ho)
  obtain ⟨F, hF, hFT⟩ := b.exists_isGeodesicFamily (c₀ := c₀) (T := T') fun d hd i hi => by
    rcases mem_insert.mp hd with rfl | hd
    · rw [b.dist_self, descentSet_one] at hi
      exact hi.elim
    · obtain ⟨σ, hσ, hd⟩ := mem_biUnion.mp hd
      obtain ⟨e, he, h⟩ := h₃ _ d hd i hi
      exact ⟨e, mem_insert_of_mem (mem_biUnion.mpr ⟨σ, hσ, he⟩), h⟩
  refine ⟨ofFacets fun j => b.facet (F j), fun σ hσ => ?_, fun σ hσV => ?_, ?_⟩
  · obtain ⟨hne, j, hj⟩ := mem_ofFacets_iff.mp hσ
    exact b.mem_nonOppositeComplex_iff.mpr ⟨hne, F j, hT' ((hFT _).mpr ⟨j, rfl⟩), hj⟩
  · obtain ⟨j, hj⟩ := (hFT (c σ)).mp (mem_insert_of_mem
      (mem_biUnion.mpr ⟨σ, hV.mem_toFinset.mpr hσV, h₁ _⟩))
    exact mem_ofFacets_iff.mpr ⟨(b.mem_nonOppositeComplex_iff.mp (hVK σ hσV)).1, j,
      hj ▸ hσ σ hσV⟩
  · refine Nerve.contractibleSpace_poly_of_collapsible
      ((hF.isShellingOrder hB).collapsible_ofFacets (card_pos.mpr ⟨c₀, mem_insert_self _ _⟩)
        fun j hj => hT' ((hFT _).mpr ⟨j, rfl⟩) (hF.restrictionSet_eq_facet_iff.mp hj))

/-- **The homotopy type of a building with an infinite Coxeter group.** If `S` is finite and
nonempty and `W` is infinite, then the complex of a building of type `(W, S)` with at least one
chamber is contractible. -/
theorem contractibleSpace_realization [Infinite W] [Nonempty C] :
    ContractibleSpace b.complex.Realization := by
  have : Nonempty B := by
    by_contra hB
    have := not_nonempty_iff.mp hB
    have := cs.subsingleton_of_isEmpty
    exact not_finite W
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have h := b.contractibleSpace_nonOppositeComplex c₀
  have e : b.nonOppositeComplex c₀ = b.complex.toPreAbstractSimplicialComplex :=
    SetLike.ext fun σ => b.mem_nonOppositeComplex_iff.trans (Iff.trans (and_congr_right fun _ =>
      exists_congr fun c => and_iff_right (descentSet_ne_univ cs _)) b.mem_complex_iff.symm)
  rw [e] at h
  exact (Nerve.realizationHomeomorph _).contractibleSpace

end Fintype

section Wedge

variable {B : Type v} {W : Type w} {C : Type (max u v)} [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (b : Building cs C) [Fintype B]

/-- **The homotopy type of a building.** Let `b` be a building of type `(W, S)` with
`|S| = n + 1` and `c₀` a chamber. Then the complex of `b` is homotopy equivalent to a wedge of
`n`-dimensional spheres, one for every chamber `c` such that each simple reflection is a descent of
`δ(c₀, c)`. -/
theorem nonempty_homotopyEquiv_sphereWedge {n : ℕ} (hB : Fintype.card B = n + 1) (c₀ : C) :
    Nonempty (b.complex.Realization ≃ₕ
      TopCat.sphereWedge.{max u v} fun _ : {c // b.Opposite c₀ c} => n) := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have : ContractibleSpace (Nerve.Poly (Nerve.removeFacets b.complex.toPreAbstractSimplicialComplex
      (fun c : {c // b.Opposite c₀ c} => b.facet c) fun _ _ hσ h => b.eq_facet_of_subset hσ h)) :=
    b.contractibleSpace_nonOppositeComplex c₀
  have h := Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets
    (K := b.complex.toPreAbstractSimplicialComplex) (fun c : {c // b.Opposite c₀ c} => b.facet c)
    (fun _ _ h => Subtype.ext (b.facet_injective h))
    (fun c => ChamberSystem.face_mem_complex univ_nonempty)
    (fun _ _ hσ h => b.eq_facet_of_subset hσ h)
  have hd : (fun c : {c // b.Opposite c₀ c} => (b.facet c.1).card - 1) = fun _ => n :=
    funext fun c => by rw [ChamberSystem.card_face, card_univ, hB, Nat.add_sub_cancel]
  rw [hd] at h
  obtain ⟨e⟩ := h
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans e⟩

/-- **The Solomon–Tits theorem.** Let `(W, S)` be a finite Coxeter system with `|S| = n + 1` and
longest element `w₀`, and let `c₀` be a chamber of a building of type `(W, S)`. Then the complex of
the building is homotopy equivalent to a wedge of `n`-dimensional spheres, one for every chamber
opposite to `c₀`, that is, with Weyl distance `w₀` from `c₀`. The building may have infinitely many
chambers. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_isLongest {n : ℕ} (hB : Fintype.card B = n + 1)
    {w₀ : W} (hw : cs.IsLongest w₀) (c₀ : C) :
    Nonempty (b.complex.Realization ≃ₕ
      TopCat.sphereWedge.{max u v} fun _ : {c // b.dist c₀ c = w₀} => n) := by
  have e : b.Opposite c₀ = fun c => b.dist c₀ c = w₀ :=
    funext fun c => propext (b.opposite_iff_eq hw)
  have h := b.nonempty_homotopyEquiv_sphereWedge hB c₀
  rwa [e] at h

end Wedge

end Building

end TopComb
