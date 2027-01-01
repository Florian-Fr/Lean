module

public import TopComb.Polytopes.ComplexConstructions
public import TopComb.PolytopeTverberg.Affine.Joins

/-!
# Deleted joins of face families

A *face family* (`IsFaceFamily`) is a finite set `𝓕` of polytopes that contains the empty set and
the faces of its members and in which two members meet in a face of both. Examples are the set of
all faces of a polytope `P`, with `∅` and `P` (`isFaceFamily_faces`), and the cells of a finite
polyhedral complex, for instance of a simplicial complex, together with the empty set
(`isFaceFamily_insert_cells`).

* `TopComb.PolytopeTverberg.joinPower ι P`: the join `P^{*r}` of copies of `P`, one for every
  element of the index set `ι` with `r` elements.
* `TopComb.PolytopeTverberg.joinFaces ι 𝓕`: the joins `F₁ * ⋯ * F_r` of members of `𝓕`; for the
  faces of a polytope `P` these are the faces of `P^{*r}` (`joinFaces_faces`).
* `TopComb.PolytopeTverberg.deletedJoinFaces ι 𝓕` and `deletedJoin ι 𝓕`: **the deleted join**, the
  joins of pairwise disjoint members of `𝓕` and their union. Both sets of joins are face families
  (`IsFaceFamily.joinFaces`, `IsFaceFamily.deletedJoinFaces`), so that the deleted join is a
  polyhedral complex (`IsFaceFamily.toComplex`).
* `TopComb.PolytopeTverberg.projDim G`: the number `m(G)`, the dimension of the image of `G` under
  the projection `joinProj`. For `G = F₁ * ⋯ * F_r` it is the dimension of the affine hull of
  `F₁ ∪ ⋯ ∪ F_r` (`projDim_joinHull`). For faces of a simplex, `m(G) + 1` is the number of the
  different vertices (`projDim_joinHull_simplices`).
* `TopComb.PolytopeTverberg.faceRank_joinHull`: the dimensions, increased by one, add up under
  joins; `affineDim_joinPower`: `dim P^{*r} + 1 = r (dim P + 1)`.

For a polytope `P` and `𝓕` the set of its faces this gives the deleted join `D = P^{*r}_Δ` in the
polytopal case of arXiv:2609.12483. For a simplicial complex, realized by faces of a simplex, it
gives the deleted join `(∂P)^{*r}_Δ` in the simplicial-ball case; then `projDim G + 1` is the number
of the different vertices in `F₁ ∪ ⋯ ∪ F_r`, the number `m(G) + 1` of Section 6.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Sections 2
  and 6.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes

namespace TopComb.PolytopeTverberg

/-! ### Face families -/

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **face family**: a finite set of polytopes with the empty set that contains the faces of its
members and in which the intersection of two members is a face of each of them. -/
structure IsFaceFamily (𝓕 : Set (Set E)) : Prop where
  finite : 𝓕.Finite
  empty_mem : ∅ ∈ 𝓕
  isPolytope : ∀ F ∈ 𝓕, IsPolytope F
  mem_of_isFace : ∀ F ∈ 𝓕, ∀ G, IsFace F G → G ∈ 𝓕
  isFace_inter : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, IsFace F (F ∩ G)

/-- The faces of a polytope, with the empty set and the polytope, form a face family. -/
theorem isFaceFamily_faces [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) :
    IsFaceFamily {F | IsFace P F} where
  finite := hP.finite_faces
  empty_mem := isFace_empty P
  isPolytope _ hF := hP.of_isFace hF
  mem_of_isFace _ hF _ hG := hF.trans hP hG
  isFace_inter _ hF _ hG := isFace_of_subset (hF.inter hG) hF inter_subset_left

/-- The cells of a finite polyhedral complex and the empty set form a face family. -/
theorem isFaceFamily_insert_cells {Γ : GeometricPolyhedralComplex E} (hΓ : Γ.cells.Finite) :
    IsFaceFamily (insert ∅ Γ.cells) where
  finite := hΓ.insert ∅
  empty_mem := mem_insert _ _
  isPolytope F hF := by
    rcases hF with rfl | hF
    exacts [isPolytope_empty, Γ.isPolytope hF]
  mem_of_isFace F hF G hG := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert _ _
    rcases hF with rfl | hF
    · exact absurd (hG.subset hne.some_mem) (notMem_empty _)
    · exact Or.inr (Γ.mem_of_isFace hF hG hne)
  isFace_inter F hF G hG := by
    rcases hF with rfl | hF
    · rw [empty_inter]
      exact isFace_empty _
    rcases hG with rfl | hG
    · rw [inter_empty]
      exact isFace_empty _
    · exact Γ.isFace_inter hF hG

namespace IsFaceFamily

variable {𝓕 : Set (Set E)}

/-- The polyhedral complex of the nonempty members of a face family. -/
def toComplex (h : IsFaceFamily 𝓕) : GeometricPolyhedralComplex E where
  cells := {F ∈ 𝓕 | F.Nonempty}
  nonempty hF := hF.2
  isPolytope hF := h.isPolytope _ hF.1
  mem_of_isFace hF hG hne := ⟨h.mem_of_isFace _ hF.1 _ hG, hne⟩
  isFace_inter hF hG := h.isFace_inter _ hF.1 _ hG.1

@[simp] theorem cells_toComplex (h : IsFaceFamily 𝓕) :
    h.toComplex.cells = {F ∈ 𝓕 | F.Nonempty} := rfl

theorem sUnion_cells_toComplex (h : IsFaceFamily 𝓕) : ⋃₀ h.toComplex.cells = ⋃₀ 𝓕 :=
  Subset.antisymm (sUnion_subset_sUnion (sep_subset _ _))
    fun _ ⟨F, hF, hx⟩ => ⟨F, ⟨hF, _, hx⟩, hx⟩

theorem convex (h : IsFaceFamily 𝓕) {F : Set E} (hF : F ∈ 𝓕) : Convex ℝ F :=
  (h.isPolytope F hF).convex

/-- The union of a face family is compact. -/
theorem isCompact_sUnion (h : IsFaceFamily 𝓕) : IsCompact (⋃₀ 𝓕) :=
  h.finite.isCompact_sUnion fun F hF => (h.isPolytope F hF).isCompact

/-- **The minimal face containing a point** of the union of a face family. -/
theorem exists_minimal (h : IsFaceFamily 𝓕) {x : E} (hx : x ∈ ⋃₀ 𝓕) :
    ∃ F ∈ 𝓕, x ∈ F ∧ ∀ G ∈ 𝓕, x ∈ G → F ⊆ G := by
  obtain ⟨F, hF, hxF⟩ := hx
  exact ⟨minimalFace F x, h.mem_of_isFace F hF _ (isFace_minimalFace (h.isPolytope F hF) hxF),
    mem_minimalFace F x, fun G hG hxG =>
      (minimalFace_subset (h.isFace_inter F hF G hG) ⟨hxF, hxG⟩).trans inter_subset_right⟩

/-- A subset of a face family that contains the empty set and the faces of its members. -/
theorem of_subset (h : IsFaceFamily 𝓕) {𝓖 : Set (Set E)} (h𝓖 : 𝓖 ⊆ 𝓕) (h0 : ∅ ∈ 𝓖)
    (hf : ∀ F ∈ 𝓖, ∀ G, IsFace F G → G ∈ 𝓖) : IsFaceFamily 𝓖 where
  finite := h.finite.subset h𝓖
  empty_mem := h0
  isPolytope F hF := h.isPolytope F (h𝓖 hF)
  mem_of_isFace := hf
  isFace_inter F hF G hG := h.isFace_inter F (h𝓖 hF) G (h𝓖 hG)

end IsFaceFamily

end Families

/-! ### Joins of the members of a face family -/

section Definitions

variable (ι : Type*) [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The join `P^{*r}`** of `r` copies of a set `P`, where `r` is the number of elements of `ι`. -/
abbrev joinPower (P : Set E) : Set (JoinSpace ι E) := joinHull fun _ : ι => P

/-- **The joins `F₁ * ⋯ * F_r`** of members of a set `𝓕` of sets. -/
def joinFaces (𝓕 : Set (Set E)) : Set (Set (JoinSpace ι E)) :=
  {G | ∃ F : ι → Set E, (∀ i, F i ∈ 𝓕) ∧ G = joinHull F}

/-- **The faces of the deleted join**: the joins `F₁ * ⋯ * F_r` of pairwise disjoint members of a
set `𝓕` of sets. -/
def deletedJoinFaces (𝓕 : Set (Set E)) : Set (Set (JoinSpace ι E)) :=
  {G | ∃ F : ι → Set E, (∀ i, F i ∈ 𝓕) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ G = joinHull F}

/-- **The `r`-fold deleted join**: the union of the joins `F₁ * ⋯ * F_r` of pairwise disjoint
members of `𝓕`. For the set `𝓕` of the faces of a polytope `P` this is `P^{*r}_Δ`. -/
def deletedJoin (𝓕 : Set (Set E)) : Set (JoinSpace ι E) := ⋃₀ deletedJoinFaces ι 𝓕

variable {ι}

omit [DecidableEq ι] in
/-- **The number `m(G)`** for a face `G` of the join: the dimension of its projection. For
`G = F₁ * ⋯ * F_r` it is the dimension of the affine hull of `F₁ ∪ ⋯ ∪ F_r`, see `projDim_joinHull`.
-/
noncomputable def projDim [Fintype ι] (G : Set (JoinSpace ι E)) : ℕ := affineDim (joinProj ι E '' G)

theorem deletedJoinFaces_subset (𝓕 : Set (Set E)) : deletedJoinFaces ι 𝓕 ⊆ joinFaces ι 𝓕 :=
  fun _ ⟨F, hF, _, hG⟩ => ⟨F, hF, hG⟩

theorem mem_deletedJoin_iff {𝓕 : Set (Set E)} {z : JoinSpace ι E} :
    z ∈ deletedJoin ι 𝓕 ↔ ∃ F : ι → Set E, (∀ i, F i ∈ 𝓕) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ z ∈ joinHull F := by
  constructor
  · rintro ⟨_, ⟨F, hF, hd, rfl⟩, hz⟩
    exact ⟨F, hF, hd, hz⟩
  · rintro ⟨F, hF, hd, hz⟩
    exact ⟨_, ⟨F, hF, hd, rfl⟩, hz⟩

theorem deletedJoin_mono {𝓕 𝓖 : Set (Set E)} (h : 𝓕 ⊆ 𝓖) : deletedJoin ι 𝓕 ⊆ deletedJoin ι 𝓖 :=
  sUnion_subset_sUnion fun _ ⟨F, hF, hd, hG⟩ => ⟨F, fun i => h (hF i), hd, hG⟩

/-- The deleted join lies in the join `P^{*r}` if the members of `𝓕` lie in `P`. -/
theorem deletedJoin_subset_joinPower {𝓕 : Set (Set E)} {P : Set E} (h : ∀ F ∈ 𝓕, F ⊆ P) :
    deletedJoin ι 𝓕 ⊆ joinPower ι P := by
  rintro z ⟨_, ⟨F, hF, -, rfl⟩, hz⟩
  exact joinHull_mono (fun i => h _ (hF i)) hz

/-- The copies of the members of `𝓕` lie in the deleted join, if `𝓕` contains the empty set. -/
theorem joinIncl_mem_deletedJoin {𝓕 : Set (Set E)} (h0 : ∅ ∈ 𝓕) {F : Set E} (hF : F ∈ 𝓕) {x : E}
    (hx : x ∈ F) (i : ι) : joinIncl i x ∈ deletedJoin ι 𝓕 := by
  refine mem_deletedJoin_iff.2 ⟨fun j => if j = i then F else ∅, fun j => ?_, fun j k hjk => ?_,
    joinIncl_mem_joinHull (by simpa using hx)⟩
  · dsimp only
    split_ifs
    exacts [hF, h0]
  · by_cases hj : j = i
    · have hk : k ≠ i := fun hk => hjk (hj.trans hk.symm)
      simp [hk]
    · simp [hj]

end Definitions

section Joins

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {𝓕 : Set (Set E)}

/-- **The faces of `P^{*r}`** are the joins of the faces of `P`. -/
theorem joinFaces_faces (P : Set E) :
    joinFaces ι {F | IsFace P F} = {G | IsFace (joinPower ι P) G} :=
  ext fun _ => isFace_joinHull_iff.symm

/-- **The joins of the members of a face family form a face family.** -/
theorem IsFaceFamily.joinFaces (h : IsFaceFamily 𝓕) : IsFaceFamily (joinFaces ι 𝓕) where
  finite := by
    refine ((Set.Finite.pi fun _ : ι => h.finite).image joinHull).subset ?_
    rintro _ ⟨F, hF, rfl⟩
    exact ⟨F, fun i _ => hF i, rfl⟩
  empty_mem := ⟨fun _ => ∅, fun _ => h.empty_mem, (joinHull_eq_empty_iff.2 fun _ => rfl).symm⟩
  isPolytope := by
    rintro _ ⟨F, hF, rfl⟩
    exact isPolytope_joinHull fun i => h.isPolytope _ (hF i)
  mem_of_isFace := by
    rintro _ ⟨F, hF, rfl⟩ G hG
    obtain ⟨F', hF', rfl⟩ := isFace_joinHull_iff.1 hG
    exact ⟨F', fun i => h.mem_of_isFace _ (hF i) _ (hF' i), rfl⟩
  isFace_inter := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    rw [joinHull_inter (fun i => h.convex (hF i)) fun i => h.convex (hG i)]
    exact isFace_joinHull fun i => h.isFace_inter _ (hF i) _ (hG i)

/-- **The faces of the deleted join form a face family**, so the deleted join is a polyhedral
complex (`IsFaceFamily.toComplex`). -/
theorem IsFaceFamily.deletedJoinFaces (h : IsFaceFamily 𝓕) :
    IsFaceFamily (deletedJoinFaces ι 𝓕) := by
  refine h.joinFaces.of_subset (deletedJoinFaces_subset 𝓕) ⟨fun _ => ∅, fun _ => h.empty_mem,
    fun _ _ _ => disjoint_empty _, (joinHull_eq_empty_iff.2 fun _ => rfl).symm⟩ ?_
  rintro _ ⟨F, hF, hd, rfl⟩ G hG
  obtain ⟨F', hF', rfl⟩ := isFace_joinHull_iff.1 hG
  exact ⟨F', fun i => h.mem_of_isFace _ (hF i) _ (hF' i),
    fun i j hij => (hd i j hij).mono (hF' i).subset (hF' j).subset, rfl⟩

theorem IsFaceFamily.isCompact_deletedJoin (h : IsFaceFamily 𝓕) : IsCompact (deletedJoin ι 𝓕) :=
  h.deletedJoinFaces.isCompact_sUnion

/-- A join of members of a face family is a face of the deleted join if and only if the members are
pairwise disjoint. -/
theorem joinHull_mem_deletedJoinFaces_iff (h : IsFaceFamily 𝓕) {F : ι → Set E}
    (hF : ∀ i, F i ∈ 𝓕) : joinHull F ∈ TopComb.PolytopeTverberg.deletedJoinFaces ι 𝓕 ↔
      ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
  refine ⟨?_, fun hd => ⟨F, hF, hd, rfl⟩⟩
  rintro ⟨F', hF', hd, he⟩
  rwa [joinHull_injective (fun i => h.convex (hF i)) (fun i => h.convex (hF' i)) he]

/-- **The vertices of a join** of polytopes are the copies of the vertices. -/
theorem extremePoints_joinHull [FiniteDimensional ℝ E] {F : ι → Set E}
    (hF : ∀ i, IsPolytope (F i)) :
    (joinHull F).extremePoints ℝ = ⋃ i, joinIncl i '' (F i).extremePoints ℝ := by
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (extremePoints_convexHull_subset hz)
    refine ⟨i, x, ⟨hx, fun a ha b hb hab => joinIncl_injective i ?_⟩, rfl⟩
    refine hz.2 (joinIncl_mem_joinHull ha) (joinIncl_mem_joinHull hb) ?_
    rw [← image_openSegment]
    exact mem_image_of_mem _ hab
  · rintro ⟨i, x, hx, rfl⟩
    have h1 : IsFace (joinHull F) (joinHull fun j => if j = i then {x} else ∅) :=
      isFace_joinHull fun j => by
        split_ifs with h
        · subst h
          exact (isFace_singleton_iff (hF j)).2 hx
        · exact isFace_empty _
    have h2 : (joinHull fun j => if j = i then {x} else ∅) = {joinIncl i x} := by
      have h3 : (⋃ j, joinIncl j '' (if j = i then {x} else ∅)) = {joinIncl i x} := by
        ext z
        simp only [mem_iUnion, mem_singleton_iff]
        constructor
        · rintro ⟨j, y, hy, rfl⟩
          split_ifs at hy with h
          · rw [h, mem_singleton_iff.1 hy]
          · exact hy.elim
        · rintro rfl
          exact ⟨i, x, by simp, rfl⟩
      rw [joinHull, h3, convexHull_singleton]
    rw [h2] at h1
    have h4 : IsPolytope (joinHull F) := isPolytope_joinHull hF
    exact (isFace_singleton_iff h4).1 h1

/-! ### Dimensions -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- For a set in an affine hyperplane that does not contain the origin, the dimension increased by
one is the dimension of the linear span. -/
theorem faceRank_eq_finrank_span [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (h : E →ₗ[ℝ] ℝ) (hS : ∀ x ∈ S, h x = 1) :
    faceRank S = finrank ℝ (Submodule.span ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [faceRank_empty, Submodule.span_empty, finrank_bot]
  have h0 : ∀ v ∈ vectorSpan ℝ S, h v = 0 := fun v hv => by
    refine Submodule.span_induction (p := fun v _ => h v = 0) ?_ (map_zero h) ?_ ?_ hv
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      simp [hS x hx, hS y hy]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  have hp0 : p ≠ 0 := fun h1 => by simpa [h1] using hS p hp
  have hdis : vectorSpan ℝ S ⊓ Submodule.span ℝ {p} = ⊥ := by
    rw [← disjoint_iff, Submodule.disjoint_span_singleton' hp0]
    exact fun h1 => one_ne_zero ((hS p hp).symm.trans (h0 p h1))
  have hsup : vectorSpan ℝ S ⊔ Submodule.span ℝ {p} = Submodule.span ℝ S := by
    refine le_antisymm (sup_le ?_ ?_) (Submodule.span_le.2 fun x hx => ?_)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
    · exact Submodule.span_mono (singleton_subset_iff.2 hp)
    · rw [← sub_add_cancel x p]
      exact add_mem (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hx hp))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ S) (Submodule.span ℝ {p})
  rw [hdis, hsup, finrank_bot, finrank_span_singleton hp0, add_zero] at h1
  rw [faceRank_of_nonempty ⟨p, hp⟩, h1, affineDim]

/-- **The dimensions, increased by one, add up under joins.** -/
theorem faceRank_joinHull [FiniteDimensional ℝ E] (F : ι → Set E) :
    faceRank (joinHull F) = ∑ i, faceRank (F i) := by
  let lift : E →ᵃ[ℝ] ℝ × E := (LinearMap.inr ℝ ℝ E).toAffineMap + AffineMap.const ℝ E ((1 : ℝ), 0)
  have hlift : ∀ x, lift x = (1, x) := fun x => by simp [lift]
  have h1 : ∀ i, faceRank (F i) = finrank ℝ (Submodule.span ℝ (lift '' F i)) := fun i => by
    rw [← faceRank_eq_finrank_span (LinearMap.fst ℝ ℝ E)]
    · rcases (F i).eq_empty_or_nonempty with h | h
      · simp [h]
      · rw [faceRank_of_nonempty h, faceRank_of_nonempty (h.image _), affineDim_image_of_injOn]
        intro x _ y _ hxy
        simpa [hlift] using hxy
    · rintro _ ⟨x, -, rfl⟩
      simp [hlift]
  let ψ : (∀ i, Submodule.span ℝ (lift '' F i)) →ₗ[ℝ] JoinSpace ι E :=
    LinearMap.pi fun i => Submodule.subtype _ ∘ₗ LinearMap.proj i
  have hψ : Function.Injective ψ := fun v w hvw => funext fun i => Subtype.ext (congrFun hvw i)
  have h2 : LinearMap.range ψ = Submodule.span ℝ (⋃ i, joinIncl i '' F i) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have h3 : ψ v = ∑ i, LinearMap.single ℝ (fun _ : ι => ℝ × E) i (v i) := by
        exact (Finset.univ_sum_single (ψ v)).symm
      rw [h3]
      refine Submodule.sum_mem _ fun i _ => ?_
      have h4 : (Submodule.span ℝ (lift '' F i)).map (LinearMap.single ℝ (fun _ : ι => ℝ × E) i) ≤
          Submodule.span ℝ (⋃ i, joinIncl i '' F i) := by
        rw [Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine mem_iUnion.2 ⟨i, x, hx, ?_⟩
        rw [joinIncl_apply, hlift]
        rfl
      exact h4 (Submodule.mem_map_of_mem (v i).2)
    · refine Submodule.span_le.2 (iUnion_subset fun i => ?_)
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Pi.single i ⟨lift x, Submodule.subset_span (mem_image_of_mem _ hx)⟩, ?_⟩
      funext j
      change ((Pi.single i _ : ∀ i, Submodule.span ℝ (lift '' F i)) j : ℝ × E) = _
      by_cases h : j = i
      · subst h
        simp [hlift]
      · simp [h, joinIncl_apply_of_ne h]
  have h5 : faceRank (joinHull F) = finrank ℝ (Submodule.span ℝ (⋃ i, joinIncl i '' F i)) := by
    rw [joinHull, faceRank_convexHull]
    refine faceRank_eq_finrank_span (∑ i, LinearMap.fst ℝ ℝ E ∘ₗ LinearMap.proj i) fun z hz => ?_
    obtain ⟨i, x, -, rfl⟩ := mem_iUnion.1 hz
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [joinIncl_apply_of_ne hji]
    · simp
  rw [h5, ← h2, LinearMap.finrank_range_of_inj hψ, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => (h1 i).symm

/-- **The dimension of `P^{*r}`**: `dim P^{*r} + 1 = r (dim P + 1)`. -/
theorem affineDim_joinPower [FiniteDimensional ℝ E] [Nonempty ι] {P : Set E} (hP : P.Nonempty) :
    affineDim (joinPower ι P) + 1 = Fintype.card ι * (affineDim P + 1) := by
  have h := faceRank_joinHull fun _ : ι => P
  rwa [faceRank_of_nonempty (joinHull_nonempty_iff.2 ⟨Classical.arbitrary ι, hP⟩),
    faceRank_of_nonempty hP, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h

/-- **The number `m(F₁ * ⋯ * F_r)`** is the dimension of the affine hull of `F₁ ∪ ⋯ ∪ F_r`. -/
theorem projDim_joinHull (F : ι → Set E) : projDim (joinHull F) = affineDim (⋃ i, F i) := by
  rw [projDim, joinProj_image_joinHull, Polytope.affineDim_convexHull]

/-- `m(P^{*r}) = dim P`. -/
theorem projDim_joinPower [Nonempty ι] (P : Set E) : projDim (joinPower ι P) = affineDim P := by
  rw [projDim_joinHull, iUnion_const]

/-- **The number `m(G)` for faces of a simplex.** If `F₁, …, F_r` are the simplices spanned by
subsets `s₁, …, s_r` of an affinely independent set, then `m(F₁ * ⋯ * F_r) + 1` is the number of the
different vertices in `s₁ ∪ ⋯ ∪ s_r`. -/
theorem projDim_joinHull_simplices [DecidableEq E] {V : Set E}
    (hV : AffineIndependent ℝ ((↑) : V → E)) {s : ι → Finset E} (hs : ∀ i, (s i : Set E) ⊆ V)
    (hne : ∃ i, (s i).Nonempty) :
    projDim (joinHull fun i => convexHull ℝ (s i : Set E)) + 1 =
      (Finset.univ.biUnion s).card := by
  have h1 : convexHull ℝ (⋃ i, convexHull ℝ (s i : Set E)) =
      convexHull ℝ (Finset.univ.biUnion s : Set E) := by
    refine Subset.antisymm (convexHull_min (iUnion_subset fun i => convexHull_mono ?_)
      (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem s (Finset.mem_univ i))
    · rw [Finset.coe_biUnion]
      exact iUnion₂_subset fun i _ => (subset_convexHull ℝ _).trans (subset_iUnion
        (fun i => convexHull ℝ (s i : Set E)) i)
  have h2 : ((Finset.univ.biUnion s : Finset E) : Set E) ⊆ V := by
    rw [Finset.coe_biUnion]
    exact iUnion₂_subset fun i _ => hs i
  have h3 : 0 < (Finset.univ.biUnion s).card := by
    obtain ⟨i, x, hx⟩ := hne
    exact Finset.card_pos.2 ⟨x, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩⟩
  have h4 := (hV.mono h2).finrank_vectorSpan (n := (Finset.univ.biUnion s).card - 1) (by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    omega)
  rw [projDim_joinHull, ← Polytope.affineDim_convexHull, h1, Polytope.affineDim_convexHull,
    affineDim]
  rw [Subtype.range_coe_subtype] at h4
  change finrank ℝ (vectorSpan ℝ ((Finset.univ.biUnion s : Finset E) : Set E)) = _ at h4
  omega

omit [DecidableEq ι] in
theorem projDim_mono [FiniteDimensional ℝ E] {G H : Set (JoinSpace ι E)} (h : G ⊆ H) :
    projDim G ≤ projDim H :=
  affineDim_mono (image_mono h)

end Joins

end TopComb.PolytopeTverberg
