module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TopComb.PolytopeTverberg.Affine.DeletedJoins
public import TopComb.Polytope.Triangulation
public import TopComb.Polytopes.BottomVertexTriangulations

/-!
# Triangulations of polyhedral complexes by coning from chosen points

Let `𝓕` be a face family, that is, a finite polyhedral complex with the empty face. A choice of a
point `a F ∈ F` for every nonempty member `F` of `𝓕` is an *apex choice* (`IsApexChoice`) if every
face `G` of `F` that contains the point `a F` has the same point `a G = a F`. An example is the
earliest point of `F` in a fixed order of some finite set of points that meets all members of `𝓕`
(`exists_isApexChoice`).

An apex choice gives a triangulation: the members of `𝓕` are triangulated in the order of their
dimensions, and `F` is triangulated by the cones with apex `a F` over the simplices of the faces of
`F` that do not contain `a F`. The bottom-vertex triangulation of a polytope is the case in which
`a F` is the lowest vertex of `F`.

* `TopComb.PolytopeTverberg.IsApexSimplex 𝓕 a F s`: the set `s` is a simplex, possibly empty, of the
  triangulation of `F`.
* `TopComb.PolytopeTverberg.apexComplex`: **the triangulation of the union of `𝓕`**, a geometric
  simplicial complex.
* `TopComb.PolytopeTverberg.mem_faces_apexComplex_and_subset_iff`: the simplices of the
  triangulation that lie in a member `F` of `𝓕` are the simplices of the triangulation of `F`, and
  `TopComb.PolytopeTverberg.space_restrict_apexComplex`: they triangulate `F`.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 6.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Set (Set E)} {a : Set E → E}

/-! ### Apex choices and simplices -/

/-- An **apex choice** for a set `𝓕` of sets: a point `a F ∈ F` for every nonempty `F ∈ 𝓕`, such
that `a G = a F` for all members `G ⊆ F` that contain `a F`. -/
structure IsApexChoice (𝓕 : Set (Set E)) (a : Set E → E) : Prop where
  mem : ∀ F ∈ 𝓕, F.Nonempty → a F ∈ F
  eq_of_subset : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, G ⊆ F → a F ∈ G → a G = a F

omit [NormedSpace ℝ E] in
/-- **Apex choices from ordered points.** Let `A` and `B` be sets of points such that every nonempty
member of `𝓕` contains a point of `A` or of `B`. Choose the earliest point of `B` in `F`, if there
is one, and otherwise the earliest point of `A` in `F`, for a fixed well-order of all points. This
is an apex choice. -/
theorem exists_isApexChoice (𝓕 : Set (Set E)) (A B : Set E)
    (h : ∀ F ∈ 𝓕, F.Nonempty → (B ∩ F).Nonempty ∨ (A ∩ F).Nonempty) :
    ∃ a : Set E → E, IsApexChoice 𝓕 a ∧ (∀ F ∈ 𝓕, (B ∩ F).Nonempty → a F ∈ B) ∧
      ∀ F ∈ 𝓕, F.Nonempty → ¬(B ∩ F).Nonempty → a F ∈ A := by
  classical
  let r : E → E → Prop := WellOrderingRel
  have hwf : WellFounded r := WellOrderingRel.isWellOrder.wf
  have htri : ∀ (S : Set E) (hS : S.Nonempty), ∀ x ∈ S, (∀ y ∈ S, ¬ r y x) → hwf.min S hS = x :=
    fun S hS x hx hxS => by
      rcases trichotomous_of r (hwf.min S hS) x with h1 | h1 | h1
      · exact absurd h1 (hxS _ (hwf.min_mem S hS))
      · exact h1
      · exact absurd h1 (hwf.not_lt_min S hx)
  let a : Set E → E := fun F => if hB : (B ∩ F).Nonempty then hwf.min _ hB else
    if hA : (A ∩ F).Nonempty then hwf.min _ hA else 0
  have h1 : ∀ F (hB : (B ∩ F).Nonempty), a F = hwf.min _ hB :=
    fun F hB => by simp only [a, hB, dite_true]
  have h2 : ∀ F (hB : ¬(B ∩ F).Nonempty) (hA : (A ∩ F).Nonempty), a F = hwf.min _ hA :=
    fun F hB hA => by simp only [a, hB, hA, dite_true, dite_false]
  refine ⟨a, ⟨fun F hF hne => ?_, fun F hF G hG hGF hGa => ?_⟩, fun F hF hB => ?_,
    fun F hF hne hB => ?_⟩
  · by_cases hB : (B ∩ F).Nonempty
    · rw [h1 F hB]
      exact (hwf.min_mem _ hB).2
    · have hA := (h F hF hne).resolve_left hB
      rw [h2 F hB hA]
      exact (hwf.min_mem _ hA).2
  · by_cases hB : (B ∩ F).Nonempty
    · rw [h1 F hB] at hGa ⊢
      have h3 : hwf.min _ hB ∈ B ∩ G := ⟨(hwf.min_mem _ hB).1, hGa⟩
      rw [h1 G ⟨_, h3⟩]
      exact htri _ _ _ h3 fun y hy =>
        hwf.not_lt_min (B ∩ F) (show y ∈ B ∩ F from ⟨hy.1, hGF hy.2⟩)
    · have hBG : ¬(B ∩ G).Nonempty := fun h => hB (h.mono (inter_subset_inter_right _ hGF))
      have hA := (h F hF ⟨_, hGF hGa⟩).resolve_left hB
      rw [h2 F hB hA] at hGa ⊢
      have h3 : hwf.min _ hA ∈ A ∩ G := ⟨(hwf.min_mem _ hA).1, hGa⟩
      rw [h2 G hBG ⟨_, h3⟩]
      exact htri _ _ _ h3 fun y hy =>
        hwf.not_lt_min (A ∩ F) (show y ∈ A ∩ F from ⟨hy.1, hGF hy.2⟩)
  · rw [h1 F hB]
    exact (hwf.min_mem _ hB).1
  · have hA := (h F hF hne).resolve_left hB
    rw [h2 F hB hA]
    exact (hwf.min_mem _ hA).1

open scoped Classical in
/-- **The simplices of the triangulation of `F`** given by an apex choice `a`, as sets of vertices:
the empty set, the cones with apex `a F` over the simplices of the members `G ⊆ F` of `𝓕` that do
not contain `a F`, and the simplices of the members `G ⊆ F`. -/
inductive IsApexSimplex (𝓕 : Set (Set E)) (a : Set E → E) : Set E → Finset E → Prop
  | empty {F : Set E} : F ∈ 𝓕 → IsApexSimplex 𝓕 a F ∅
  | cone {F G : Set E} {s : Finset E} : F ∈ 𝓕 → F.Nonempty → G ⊆ F → a F ∉ G →
      IsApexSimplex 𝓕 a G s → IsApexSimplex 𝓕 a F (insert (a F) s)
  | mono {F G : Set E} {s : Finset E} : F ∈ 𝓕 → G ⊆ F → IsApexSimplex 𝓕 a G s →
      IsApexSimplex 𝓕 a F s

namespace IsApexSimplex

variable {F G H : Set E} {s t : Finset E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem (h : IsApexSimplex 𝓕 a F s) : F ∈ 𝓕 := by
  cases h <;> assumption

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem subset (ha : IsApexChoice 𝓕 a) (h : IsApexSimplex 𝓕 a F s) : (s : Set E) ⊆ F := by
  classical
  induction h with
  | empty => simp
  | cone hF hne hG _ _ ih =>
    rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨ha.mem _ hF hne, ih.trans hG⟩
  | mono _ hG _ ih => exact ih.trans hG

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The vertices of the simplices are apexes of members of `𝓕`. -/
theorem exists_eq_apex (h : IsApexSimplex 𝓕 a F s) {x : E} (hx : x ∈ s) :
    ∃ G ∈ 𝓕, G.Nonempty ∧ G ⊆ F ∧ a G = x := by
  classical
  induction h with
  | empty => simp at hx
  | @cone F G s hF hne hG _ _ ih =>
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨F, hF, hne, Subset.rfl, rfl⟩
    · obtain ⟨G', hG', hne', h1, h2⟩ := ih hx
      exact ⟨G', hG', hne', h1.trans hG, h2⟩
  | mono _ hG _ ih =>
    obtain ⟨G', hG', hne', h1, h2⟩ := ih hx
    exact ⟨G', hG', hne', h1.trans hG, h2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Subsets of simplices are simplices. -/
theorem of_subset (h : IsApexSimplex 𝓕 a F s) (hts : t ⊆ s) : IsApexSimplex 𝓕 a F t := by
  classical
  induction h generalizing t with
  | empty hF => exact Finset.subset_empty.1 hts ▸ .empty hF
  | @cone F G s hF hne hG haG _ ih =>
    by_cases hat : a F ∈ t
    · rw [← Finset.insert_erase hat]
      exact .cone hF hne hG haG (ih (Finset.subset_insert_iff.1 hts))
    · exact .mono hF hG (ih ((Finset.subset_insert_iff_of_notMem hat).1 hts))
  | mono hF hG _ ih => exact .mono hF hG (ih hts)

/-- A simplex that lies in a member `H` of `𝓕` is a simplex of the triangulation of `F ∩ H`. -/
theorem inter (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) (h : IsApexSimplex 𝓕 a F s)
    (hH : H ∈ 𝓕) (hs : (s : Set E) ⊆ H) : IsApexSimplex 𝓕 a (F ∩ H) s := by
  classical
  have hmem : ∀ {F}, F ∈ 𝓕 → F ∩ H ∈ 𝓕 := fun hF =>
    h𝓕.mem_of_isFace _ hF _ (h𝓕.isFace_inter _ hF _ hH)
  induction h with
  | empty hF => exact .empty (hmem hF)
  | @cone F G s hF hne hG haG _ ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hs
    have h1 : a F ∈ F ∩ H := ⟨ha.mem F hF hne, hs.1⟩
    have h2 := ha.eq_of_subset F hF _ (hmem hF) inter_subset_left h1
    have h3 := IsApexSimplex.cone (a := a) (hmem hF) ⟨_, h1⟩ (inter_subset_inter_left H hG)
      (h2 ▸ fun h => haG h.1) (ih hs.2)
    rwa [h2] at h3
  | mono hF hG _ ih => exact .mono (hmem hF) (inter_subset_inter_left H hG) (ih hs)

/-- **Restriction**: a simplex that lies in a member `H` of `𝓕` belongs to the triangulation of `H`.
-/
theorem of_subset_mem (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) (h : IsApexSimplex 𝓕 a F s)
    (hH : H ∈ 𝓕) (hs : (s : Set E) ⊆ H) : IsApexSimplex 𝓕 a H s :=
  .mono hH inter_subset_right (h.inter h𝓕 ha hH hs)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A nonempty simplex is a cone: there is a member `G` of `𝓕` whose apex is a vertex of the simplex
and that contains the simplex. -/
theorem exists_apex_mem (ha : IsApexChoice 𝓕 a) (h : IsApexSimplex 𝓕 a F s) (hs : s.Nonempty) :
    ∃ G ∈ 𝓕, G ⊆ F ∧ (s : Set E) ⊆ G ∧ a G ∈ s := by
  classical
  induction h with
  | empty => simp at hs
  | @cone F G s hF hne hG haG h' ih =>
    exact ⟨F, hF, Subset.rfl, (IsApexSimplex.cone hF hne hG haG h').subset ha,
      Finset.mem_insert_self _ _⟩
  | mono _ hG _ ih =>
    obtain ⟨G', hG', h1, h2⟩ := ih hs
    exact ⟨G', hG', h1.trans hG, h2⟩

/-- **The simplices are nondegenerate.** -/
theorem affineIndependent (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a)
    (h : IsApexSimplex 𝓕 a F s) : AffineIndependent ℝ ((↑) : s → E) := by
  classical
  induction h with
  | empty =>
    have : Subsingleton (∅ : Finset E) := ⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩
    exact affineIndependent_of_subsingleton ℝ _
  | @cone F G s hF hne hG haG h' ih =>
    have h1 : a F ∉ affineSpan ℝ (s : Set E) := fun h1 => haG <| by
      have h2 := h𝓕.isFace_inter F hF G h'.mem
      rw [inter_eq_self_of_subset_right hG] at h2
      rw [← inter_affineSpan_eq h2]
      exact ⟨ha.mem F hF hne, affineSpan_mono ℝ (h'.subset ha) h1⟩
    have h2 := AffineIndepOn.id_insert (k := ℝ) (s := (s : Set E)) ih h1
    rwa [← Finset.coe_insert] at h2
  | mono _ _ _ ih => exact ih

end IsApexSimplex

/-! ### The simplices cover the members of the family -/

/-- **The simplices of the triangulation of `F` cover `F`.** -/
theorem exists_isApexSimplex [FiniteDimensional ℝ E] (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a)
    {F : Set E} (hF : F ∈ 𝓕) {x : E} (hx : x ∈ F) :
    ∃ s, IsApexSimplex 𝓕 a F s ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  induction hn : affineDim F using Nat.strong_induction_on generalizing F x with
  | _ n ih =>
    by_cases hxa : x = a F
    · refine ⟨insert (a F) ∅, .cone hF ⟨x, hx⟩ (empty_subset F) (notMem_empty _)
        (.empty h𝓕.empty_mem), ?_⟩
      simp [hxa]
    obtain ⟨G, hG, haG, z, hz, hxz⟩ :=
      exists_isFacet_mem_segment (h𝓕.isPolytope F hF) (ha.mem F hF ⟨x, hx⟩) hx hxa
    obtain ⟨s, hs, hzs⟩ := ih (affineDim G) (by have := hG.2.2.2; omega)
      (h𝓕.mem_of_isFace F hF G hG.1) hz rfl
    refine ⟨_, .cone hF ⟨x, hx⟩ hG.1.subset haG hs, ?_⟩
    rw [Finset.coe_insert]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (convexHull_mono (subset_insert _ _) hzs) hxz

/-! ### The simplices meet in common faces -/

/-- If a point is a combination with positive weights of points of `F` and lies in a face of `F`,
then the points lie in this face. -/
private theorem subset_of_centerMass_mem {F G : Set E} (hG : IsFace F G) {s : Finset E}
    (hs : (s : Set E) ⊆ F) {f : E → ℝ} (hf : ∀ x ∈ s, 0 < f x) (h : s.centerMass f id ∈ G) :
    (s : Set E) ⊆ G := by
  obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hG ⟨_, h⟩
  intro x hx
  refine ⟨hs hx, ?_⟩
  have hpos : 0 < ∑ x ∈ s, f x := Finset.sum_pos hf ⟨x, hx⟩
  have h2 := h.2
  simp only [Finset.centerMass, id_eq, map_smul, map_sum, smul_eq_mul] at h2
  rw [inv_mul_eq_iff_eq_mul₀ hpos.ne'] at h2
  have h3 : ∑ x ∈ s, f x * (c - l x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h2, ← Finset.sum_mul, sub_self]
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (hf i hi).le (sub_nonneg.2 (hl _ (hs hi)))).1 h3 x hx
  have := (mul_eq_zero.1 h5).resolve_left (hf x hx).ne'
  linarith

/-- **Uniqueness of the weights**: two representations of a point by simplices of the triangulation
give the same weight to every point. -/
theorem IsApexSimplex.weight_eq (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) {F G : Set E}
    {s t : Finset E} (hs : IsApexSimplex 𝓕 a F s) (ht : IsApexSimplex 𝓕 a G t) {f g : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hfs : ∀ x ∉ s, f x = 0) (hgt : ∀ x ∉ t, g x = 0)
    (h1 : ∑ x ∈ s, f x = ∑ x ∈ t, g x) (h2 : ∑ x ∈ s, f x • x = ∑ x ∈ t, g x • x) : f = g := by
  classical
  induction hn : s.card + t.card using Nat.strong_induction_on generalizing F G s t f g with
  | _ n ih =>
  -- removal of a point of weight zero on one side
  have key : ∀ {F G : Set E} {s t : Finset E}, IsApexSimplex 𝓕 a F s → IsApexSimplex 𝓕 a G t →
      ∀ {f g : E → ℝ}, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x ∉ s, f x = 0) → (∀ x ∉ t, g x = 0) →
      ∑ x ∈ s, f x = ∑ x ∈ t, g x → ∑ x ∈ s, f x • x = ∑ x ∈ t, g x • x → s.card + t.card = n →
      ∀ x ∈ s, f x = 0 → f = g := by
    intro F G s t hs ht f g hf hg hfs hgt h1 h2 hn x hx hx0
    refine ih _ ?_ (hs.of_subset (s.erase_subset x)) ht hf hg (fun y hy => ?_) hgt ?_ ?_ rfl
    · have := Finset.card_erase_lt_of_mem hx
      omega
    · by_cases hyx : y = x
      · rw [hyx, hx0]
      · exact hfs y fun h => hy (Finset.mem_erase.2 ⟨hyx, h⟩)
    · rw [Finset.sum_erase _ hx0, h1]
    · rw [Finset.sum_erase _ (by rw [hx0, zero_smul]), h2]
  by_cases hs0 : ∃ x ∈ s, f x = 0
  · obtain ⟨x, hx, hx0⟩ := hs0
    exact key hs ht hf hg hfs hgt h1 h2 hn x hx hx0
  by_cases ht0 : ∃ x ∈ t, g x = 0
  · obtain ⟨x, hx, hx0⟩ := ht0
    exact (key ht hs hg hf hgt hfs h1.symm h2.symm (by omega) x hx hx0).symm
  push Not at hs0 ht0
  have hfpos : ∀ x ∈ s, 0 < f x := fun x hx => (hf x).lt_of_ne' (hs0 x hx)
  have hgpos : ∀ x ∈ t, 0 < g x := fun x hx => (hg x).lt_of_ne' (ht0 x hx)
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · have : t = ∅ := by
      by_contra ht'
      have := Finset.sum_pos hgpos (Finset.nonempty_iff_ne_empty.2 ht')
      rw [← h1, Finset.sum_empty] at this
      exact this.false
    subst this
    exact funext fun x => (hfs x (Finset.notMem_empty x)).trans (hgt x (Finset.notMem_empty x)).symm
  have htne : t.Nonempty := by
    by_contra ht'
    rw [Finset.not_nonempty_iff_eq_empty] at ht'
    subst ht'
    have := Finset.sum_pos hfpos hsne
    rw [h1, Finset.sum_empty] at this
    exact this.false
  -- both simplices are cones with the same apex
  obtain ⟨F', hF', -, hsF', has⟩ := hs.exists_apex_mem ha hsne
  obtain ⟨G', hG', -, htG', hat⟩ := ht.exists_apex_mem ha htne
  have hx : s.centerMass f id = t.centerMass g id := by
    simp only [Finset.centerMass, id_eq, h1, h2]
  have hxF : s.centerMass f id ∈ F' := (h𝓕.convex hF').centerMass_mem (fun x _ => hf x)
    (Finset.sum_pos hfpos hsne) hsF'
  have hxG : t.centerMass g id ∈ G' := (h𝓕.convex hG').centerMass_mem (fun x _ => hg x)
    (Finset.sum_pos hgpos htne) htG'
  have hsG := subset_of_centerMass_mem (h𝓕.isFace_inter F' hF' G' hG') hsF' hfpos
    ⟨hxF, hx ▸ hxG⟩
  have htF := subset_of_centerMass_mem (h𝓕.isFace_inter G' hG' F' hF') htG' hgpos
    ⟨hxG, hx ▸ hxF⟩
  have hFG := h𝓕.mem_of_isFace F' hF' _ (h𝓕.isFace_inter F' hF' G' hG')
  have hv : a F' = a G' := (ha.eq_of_subset F' hF' _ hFG inter_subset_left (hsG has)).symm.trans
    (ha.eq_of_subset G' hG' _ hFG inter_subset_right (htF hat).symm)
  rw [← hv] at hat
  generalize a F' = v at has hat
  -- the common part of the weights of the apex is removed
  set c := min (f v) (g v) with hc
  let d : E → ℝ := fun x => if x = v then c else 0
  have hsum : ∀ {s : Finset E}, v ∈ s → ∑ x ∈ s, d x = c := fun hv => by
    simp [d, hv]
  have hsum' : ∀ {s : Finset E}, v ∈ s → ∑ x ∈ s, d x • x = c • v := fun hv => by
    simp [d, hv, ite_smul]
  have hd : ∀ {s : Finset E}, v ∈ s → ∀ x ∉ s, d x = 0 := fun hv x hx => by
    simp only [d]
    rw [ite_eq_right fun h : x = v => hx (h ▸ hv)]
  have hle : ∀ x, d x ≤ f x ∧ d x ≤ g x := fun x => by
    by_cases h : x = v
    · simp [d, h, hc]
    · simp [d, h, hf x, hg x]
  have hf' : ∀ x, 0 ≤ (f - d) x := fun x => sub_nonneg.2 (hle x).1
  have hg' : ∀ x, 0 ≤ (g - d) x := fun x => sub_nonneg.2 (hle x).2
  have hfs' : ∀ x ∉ s, (f - d) x = 0 := fun x hx => by simp [hfs x hx, hd has x hx]
  have hgt' : ∀ x ∉ t, (g - d) x = 0 := fun x hx => by simp [hgt x hx, hd hat x hx]
  have h1' : ∑ x ∈ s, (f - d) x = ∑ x ∈ t, (g - d) x := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum has, hsum hat, h1]
  have h2' : ∑ x ∈ s, (f - d) x • x = ∑ x ∈ t, (g - d) x • x := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsum' has, hsum' hat, h2]
  have h3 : f - d = g - d := by
    rcases min_choice (f v) (g v) with h | h
    · exact key hs ht hf' hg' hfs' hgt' h1' h2' hn v has (by simp [d, hc, h])
    · exact (key ht hs hg' hf' hgt' hfs' h1'.symm h2'.symm (by omega) v hat
        (by simp [d, hc, h])).symm
  exact sub_left_injective h3

/-- **The intersection property**: the hulls of two simplices of the triangulation meet in the hull
of the common vertices. -/
theorem IsApexSimplex.convexHull_inter (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) {F G : Set E}
    {s t : Finset E} (hs : IsApexSimplex 𝓕 a F s) (ht : IsApexSimplex 𝓕 a G t) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) = convexHull ℝ ((s : Set E) ∩ t) := by
  classical
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hxs, hxt⟩
  have key : ∀ {s : Finset E}, x ∈ convexHull ℝ (s : Set E) → ∃ f : E → ℝ, (∀ y, 0 ≤ f y) ∧
      (∀ y ∉ s, f y = 0) ∧ ∑ y ∈ s, f y = 1 ∧ ∑ y ∈ s, f y • y = x := fun {s} hx => by
    obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨fun y => if y ∈ s then w y else 0, fun y => ?_, fun y hy => ite_eq_right hy, ?_, ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hw y h, le_rfl]
    · rw [← hw1]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
    · rw [← hwx]
      exact Finset.sum_congr rfl fun y hy => by simp [hy]
  obtain ⟨f, hf, hfs, hf1, hfx⟩ := key hxs
  obtain ⟨g, hg, hgt, hg1, hgx⟩ := key hxt
  have hfg := hs.weight_eq h𝓕 ha ht hf hg hfs hgt (hf1.trans hg1.symm) (hfx.trans hgx.symm)
  rw [← Finset.coe_inter, Finset.mem_convexHull']
  have h0 : ∀ y ∈ s, y ∉ s ∩ t → f y = 0 := fun y hy hyt => by
    rw [hfg]
    exact hgt y fun h => hyt (Finset.mem_inter.2 ⟨hy, h⟩)
  refine ⟨f, fun y _ => hf y, ?_, ?_⟩
  · rw [Finset.sum_subset Finset.inter_subset_left h0, hf1]
  · rw [Finset.sum_subset Finset.inter_subset_left fun y hy hyt => by rw [h0 y hy hyt, zero_smul],
      hfx]

/-! ### The triangulation -/

/-- **The triangulation of a face family given by an apex choice**, a geometric simplicial complex:
its faces are the nonempty simplices of the triangulations of the members of the family. -/
def apexComplex (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ F, IsApexSimplex 𝓕 a F s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, F, hF⟩
    exact ⟨hs, fun t hts ht => ⟨ht, F, hF.of_subset hts⟩⟩
  indep := by
    rintro s ⟨-, F, hF⟩
    exact hF.affineIndependent h𝓕 ha
  inter_subset_convexHull := by
    rintro s t ⟨-, F, hF⟩ ⟨-, G, hG⟩
    exact (hF.convexHull_inter h𝓕 ha hG).subset

theorem mem_faces_apexComplex {h𝓕 : IsFaceFamily 𝓕} {ha : IsApexChoice 𝓕 a} {s : Finset E} :
    s ∈ (apexComplex h𝓕 ha).faces ↔ s.Nonempty ∧ ∃ F, IsApexSimplex 𝓕 a F s := Iff.rfl

/-- **The simplices in a member `F` of the family** are the simplices of the triangulation of `F`.
-/
theorem mem_faces_apexComplex_and_subset_iff {h𝓕 : IsFaceFamily 𝓕} {ha : IsApexChoice 𝓕 a}
    {F : Set E} (hF : F ∈ 𝓕) {s : Finset E} :
    s ∈ (apexComplex h𝓕 ha).faces ∧ (s : Set E) ⊆ F ↔ s.Nonempty ∧ IsApexSimplex 𝓕 a F s :=
  ⟨fun ⟨⟨hs, _, hG⟩, hsF⟩ => ⟨hs, hG.of_subset_mem h𝓕 ha hF hsF⟩,
    fun ⟨hs, h⟩ => ⟨⟨hs, F, h⟩, h.subset ha⟩⟩

/-- Every simplex lies in a member of the family. -/
theorem exists_mem_subset_of_mem_apexComplex {h𝓕 : IsFaceFamily 𝓕} {ha : IsApexChoice 𝓕 a}
    {s : Finset E} (hs : s ∈ (apexComplex h𝓕 ha).faces) : ∃ F ∈ 𝓕, (s : Set E) ⊆ F :=
  have ⟨_, F, hF⟩ := hs
  ⟨F, hF.mem, hF.subset ha⟩

/-- The triangulation is finite. -/
theorem finite_faces_apexComplex (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) :
    (apexComplex h𝓕 ha).faces.Finite := by
  classical
  refine ((h𝓕.finite.image a).toFinset.powerset.finite_toSet).subset ?_
  rintro s ⟨-, F, hF⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  obtain ⟨G, hG, -, -, h⟩ := hF.exists_eq_apex hx
  exact (h𝓕.finite.image a).mem_toFinset.2 ⟨G, hG, h⟩

/-- **The simplices in a member `F` of the family triangulate `F`.** -/
theorem space_restrict_apexComplex [FiniteDimensional ℝ E] (h𝓕 : IsFaceFamily 𝓕)
    (ha : IsApexChoice 𝓕 a) {F : Set E} (hF : F ∈ 𝓕) :
    (Polytope.Triangulation.restrict (apexComplex h𝓕 ha) F).space = F := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact convexHull_min hs.2 (h𝓕.convex hF) hx
  · intro hx
    obtain ⟨s, hs, hxs⟩ := exists_isApexSimplex h𝓕 ha hF hx
    exact ⟨s, (mem_faces_apexComplex_and_subset_iff hF).2
      ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxs⟩), hs⟩, hxs⟩

/-- **The space of the triangulation** is the union of the family. -/
theorem space_apexComplex [FiniteDimensional ℝ E] (h𝓕 : IsFaceFamily 𝓕) (ha : IsApexChoice 𝓕 a) :
    (apexComplex h𝓕 ha).space = ⋃₀ 𝓕 := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨F, hF, hsF⟩ := exists_mem_subset_of_mem_apexComplex hs
    exact ⟨F, hF, convexHull_min hsF (h𝓕.convex hF) hx⟩
  · rintro ⟨F, hF, hx⟩
    obtain ⟨s, hs, hxs⟩ := exists_isApexSimplex h𝓕 ha hF hx
    exact ⟨s, ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxs⟩), F, hs⟩, hxs⟩

end TopComb.PolytopeTverberg
