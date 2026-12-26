module

public import TopComb.LengthSpaces.Gluing
public import TopComb.MetricGluing.CommonSubset

/-!
# Families of CAT(κ) spaces glued along a common convex set

The gluing theorem of Yu. G. Reshetnyak for two spaces is in `TopComb.LengthSpaces.Gluing`. Here it
is extended to families with any index set: a space that is the union of closed CAT(κ) sets `W i`,
any two of which meet in the same complete convex set `C`, is a CAT(κ) space if the distance of
points of different sets is the infimum of the lengths of the paths through `C`
(`isCATSpace_iUnion`). Three points and a point between two of them lie in four of the sets, and
finite families follow from the theorem for two sets by induction.

`isCATSpace_metricQuotient_commonRel` is the version for the space that is obtained from a family of
spaces `X i` with isometric embeddings `Φ i : Z → X i` by gluing along the images of `Z`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 4.2.2 and 9.1.
* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, Chapter II.11.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricGluing
open scoped ENNReal

namespace TopComb.CurvatureOfGluings

section Sets

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- The gluing theorem for the union of two closed subsets of a metric space. -/
theorem isCATSpace_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hC : IsConvexBelow κ (A ∩ B)) (hC' : IsComplete (A ∩ B)) [IsCATSpace κ A] [IsCATSpace κ B]
    (hinf : ∀ x ∈ A, ∀ z ∈ B, ∀ ε > 0, ∃ c ∈ A ∩ B, dist x c + dist c z < dist x z + ε) :
    IsCATSpace κ ↥(A ∪ B) := by
  let i : ↥(A ∪ B) → X := Subtype.val
  have hi : Isometry i := isometry_subtype_coe
  have e {D : Set X} (hD : D ⊆ A ∪ B) : Nonempty (D ≃ᵢ ↥(i ⁻¹' D)) :=
    ⟨{ toFun := fun x => ⟨⟨x, hD x.2⟩, x.2⟩
       invFun := fun x => ⟨x.1.1, x.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       isometry_toFun := fun _ _ => rfl }⟩
  have : IsCATSpace κ ↥(i ⁻¹' A) := (e subset_union_left).elim fun f => .of_isometryEquiv f
  have : IsCATSpace κ ↥(i ⁻¹' B) := (e subset_union_right).elim fun f => .of_isometryEquiv f
  refine isCATSpace_of_isComplete_inter (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2)
    (fun x hx y hy hd m hm => hC x hx y hy hd m hm) ?_ fun x hx z hz ε hε => ?_
  · rw [← hi.isUniformInducing.isComplete_iff, ← preimage_inter, image_preimage_eq_of_subset]
    · exact hC'
    · rw [Subtype.range_coe]
      exact inter_subset_left.trans subset_union_left
  · obtain ⟨c, hc, h⟩ := hinf x hx z hz ε hε
    exact ⟨⟨c, .inl hc.1⟩, hc, h⟩

variable {ι : Type*} {W : ι → Set X} {C : Set X}

/-- Finite unions of closed CAT(κ) sets that meet in the same convex set. -/
private theorem isCATSpace_biUnion (hCW : ∀ i, C ⊆ W i) (hW : Pairwise fun i j => W i ∩ W j ⊆ C)
    (hcl : ∀ i, IsClosed (W i)) (hC : IsComplete C) (hconv : IsConvexBelow κ C)
    [∀ i, IsCATSpace κ (W i)]
    (hinf : Pairwise fun i j => ∀ x ∈ W i, ∀ z ∈ W j, ∀ ε > 0,
      ∃ c ∈ C, dist x c + dist c z < dist x z + ε) {s : Finset ι} (hs : s.Nonempty) :
    IsCATSpace κ ↥(⋃ i ∈ s, W i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => rw [Finset.set_biUnion_singleton]; infer_instance
  | cons a s ha hs ih =>
    rw [Finset.cons_eq_insert, Finset.set_biUnion_insert]
    have hI : W a ∩ ⋃ i ∈ s, W i = C := by
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx, hx'⟩
        obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 hx'
        exact hW (show a ≠ i from fun h => ha (h ▸ hi)) ⟨hx, hx'⟩
      · obtain ⟨b, hb⟩ := hs
        exact fun x hx => ⟨hCW a hx, mem_iUnion₂.2 ⟨b, hb, hCW b hx⟩⟩
    refine isCATSpace_union (hcl a) (s.finite_toSet.isClosed_biUnion fun i _ => hcl i)
      (by rwa [hI]) (by rwa [hI]) fun x hx z hz => ?_
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
    rw [hI]
    exact hinf (show a ≠ i from fun h => ha (h ▸ hi)) x hx z hz

/-- **The gluing theorem for families.** Let closed sets `W i` be CAT(κ) spaces for the distance
of `X`, let any two of them meet in the complete set `C`, which is convex below `π / √κ`, and let
the distance of points in different sets be the infimum of `d(x, c) + d(c, z)` for `c ∈ C`. Then
the union of the sets is a CAT(κ) space. -/
theorem isCATSpace_iUnion (hCW : ∀ i, C ⊆ W i) (hW : Pairwise fun i j => W i ∩ W j ⊆ C)
    (hcl : ∀ i, IsClosed (W i)) (hC : IsComplete C) (hconv : IsConvexBelow κ C)
    [∀ i, IsCATSpace κ (W i)]
    (hinf : Pairwise fun i j => ∀ x ∈ W i, ∀ z ∈ W j, ∀ ε > 0,
      ∃ c ∈ C, dist x c + dist c z < dist x z + ε) :
    IsCATSpace κ ↥(⋃ i, W i) := by
  classical
  have key {s : Finset ι} (hs : s.Nonempty) := isCATSpace_biUnion hCW hW hcl hC hconv hinf hs
  have hsub (s : Finset ι) : ⋃ i ∈ s, W i ⊆ ⋃ i, W i :=
    iUnion₂_subset fun i _ => subset_iUnion W i
  refine ⟨⟨fun {x y} _ _ hd => ?_, fun {x y z m} _ _ _ hm hp => ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    obtain ⟨j, hj⟩ := mem_iUnion.1 y.2
    have := key (Finset.insert_nonempty i ({j} : Finset ι))
    have hx : (x : X) ∈ ⋃ k ∈ ({i, j} : Finset ι), W k := mem_iUnion₂.2 ⟨i, by simp, hi⟩
    have hy : (y : X) ∈ ⋃ k ∈ ({i, j} : Finset ι), W k := mem_iUnion₂.2 ⟨j, by simp, hj⟩
    obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ)
      (univ : Set ↥(⋃ k ∈ ({i, j} : Finset ι), W k))).exists_isGeodesicSegment
      (x := ⟨(x : X), hx⟩) (y := ⟨(y : X), hy⟩) (mem_univ _) (mem_univ _) hd
    exact ⟨_, hγ.comp_isometry (f := inclusion (hsub {i, j})) fun _ _ => rfl⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    obtain ⟨j, hj⟩ := mem_iUnion.1 y.2
    obtain ⟨k, hk⟩ := mem_iUnion.1 z.2
    obtain ⟨l, hl⟩ := mem_iUnion.1 m.2
    have := key (Finset.insert_nonempty i ({j, k, l} : Finset ι))
    have h {a : ι} {w : X} (ha : a ∈ ({i, j, k, l} : Finset ι)) (hw : w ∈ W a) :
        w ∈ ⋃ b ∈ ({i, j, k, l} : Finset ι), W b := mem_iUnion₂.2 ⟨a, ha, hw⟩
    exact (IsCATSpace.isCATOn (κ := κ)
      (univ : Set ↥(⋃ b ∈ ({i, j, k, l} : Finset ι), W b))).dist_le (x := ⟨(x : X), h (by simp) hi⟩)
      (y := ⟨(y : X), h (by simp) hj⟩) (z := ⟨(z : X), h (by simp) hk⟩)
      (m := ⟨(m : X), h (by simp) hl⟩) (mem_univ _) (mem_univ _) (mem_univ _) hm hp

end Sets

/-! ### Glued spaces -/

section Glued

variable {ι Z : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {Φ : ∀ i, Z → X i} {κ : ℝ}

/-- The distances in a space glued along a nonempty common subset are finite. -/
theorem edist_metricQuotient_commonRel_ne_top [Nonempty Z] (p q : MetricQuotient (commonRel Φ)) :
    edist p q ≠ ∞ := by
  obtain ⟨p, rfl⟩ := MetricQuotient.mk_surjective p
  obtain ⟨q, rfl⟩ := MetricQuotient.mk_surjective q
  induction p using DisjointUnion.ind with | _ i x => ?_
  induction q using DisjointUnion.ind with | _ j y => ?_
  obtain ⟨z⟩ := ‹Nonempty Z›
  rw [MetricQuotient.edist_mk]
  have h1 : gluingEDist (commonRel Φ) (.mk i x) (.mk i (Φ i z)) ≠ ∞ :=
    ne_top_of_le_ne_top (edist_ne_top x (Φ i z))
      ((gluingEDist_le_edist _ _ _).trans_eq (DisjointUnion.edist_mk i _ _))
  have h2 : gluingEDist (commonRel Φ) (.mk j (Φ j z)) (.mk j y) ≠ ∞ :=
    ne_top_of_le_ne_top (edist_ne_top (Φ j z) y)
      ((gluingEDist_le_edist _ _ _).trans_eq (DisjointUnion.edist_mk j _ _))
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) ?_
  rw [← gluingEDist_congr_left (gluingEDist_eq_zero_of_rel (commonRel_mk Φ i j z))]
  exact gluingEDist_triangle _ _ _ _

/-- A space glued from metric spaces along a nonempty common subset, as a metric space. -/
@[instance_reducible]
noncomputable def commonMetricSpace [Nonempty Z] (Φ : ∀ i, Z → X i) :
    MetricSpace (MetricQuotient (commonRel Φ)) :=
  EMetricSpace.toMetricSpace edist_metricQuotient_commonRel_ne_top

/-- **Gluing a family of CAT(κ) spaces.** Let `Z` be a nonempty complete space with isometric
embeddings `Φ i` into CAT(κ) spaces `X i`, for any set of indices, and let the images be convex
below `π / √κ`. Then the space obtained by gluing all `X i` along the images of `Z` is a CAT(κ)
space. -/
theorem isCATSpace_metricQuotient_commonRel [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
    [∀ i, IsCATSpace κ (X i)] (hΦ : ∀ i, Isometry (Φ i))
    (hC : ∀ i, IsConvexBelow κ (range (Φ i))) :
    letI := commonMetricSpace Φ
    IsCATSpace κ (MetricQuotient (commonRel Φ)) := by
  let _ := commonMetricSpace Φ
  have hΦ' (i j : ι) (z z' : Z) : edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z') := by
    rw [(hΦ i).edist_eq, (hΦ j).edist_eq]
  let f (i : ι) (x : X i) : MetricQuotient (commonRel Φ) := .mk _ (.mk i x)
  have hf (i : ι) : Isometry (f i) := isometry_mk_commonRel hΦ' i
  have hz (i j : ι) (z : Z) : f i (Φ i z) = f j (Φ j z) :=
    MetricQuotient.mk_eq_of_rel (commonRel_mk Φ i j z)
  have hne {i j : ι} (h : i ≠ j) (x : X i) (y : X j) {ε : ℝ} (hε : 0 < ε) :
      ∃ z, dist (f i x) (f i (Φ i z)) + dist (f j (Φ j z)) (f j y) < dist (f i x) (f j y) + ε := by
    have h1 : edist (f i x) (f j y) = ⨅ z, edist x (Φ i z) + edist (Φ j z) y :=
      gluingEDist_commonRel_of_ne hΦ' h x y
    have h2 : ⨅ z, edist x (Φ i z) + edist (Φ j z) y < edist (f i x) (f j y) + .ofReal ε := by
      rw [← h1]
      exact ENNReal.lt_add_right (edist_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨z, h3⟩ := iInf_lt_iff.1 h2
    refine ⟨z, ?_⟩
    rw [(hf i).dist_eq, (hf j).dist_eq]
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add dist_nonneg hε.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h3
    exact h3
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hE (p : MetricQuotient (commonRel Φ)) : False := by
      obtain ⟨p, rfl⟩ := MetricQuotient.mk_surjective p
      exact hι.false p.1
    exact ⟨⟨fun {x} => (hE x).elim, fun {x} => (hE x).elim⟩⟩
  let C : Set (MetricQuotient (commonRel Φ)) := range fun z => f i₀ (Φ i₀ z)
  have hcomplete : IsComplete C := ((hf i₀).comp (hΦ i₀)).isUniformInducing.isComplete_range
  have hCW (i : ι) : C ⊆ range (f i) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨Φ i z, hz i i₀ z⟩
  have : ∀ i, IsCATSpace κ (range (f i)) := fun i =>
    .of_isometryEquiv (hf i).isometryEquivOnRange
  have hU : ⋃ i, range (f i) = univ := eq_univ_of_forall fun p => by
    obtain ⟨p, rfl⟩ := MetricQuotient.mk_surjective p
    exact mem_iUnion.2 ⟨p.1, p.2, rfl⟩
  have hW : Pairwise fun i j => range (f i) ∩ range (f j) ⊆ C := by
    rintro i j hij _ ⟨⟨x, rfl⟩, y, hy⟩
    refine hcomplete.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨z, h⟩ := hne hij x y hε
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    change dist _ (f i₀ (Φ i₀ z)) < ε
    rw [hz i₀ i]
    rw [hy, dist_self, zero_add] at h
    exact (le_add_of_nonneg_right dist_nonneg).trans_lt h
  have hclosed (i : ι) : IsClosed (range (f i)) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ p))
    by_cases hij : i = j
    · subst hij; exact ⟨y, rfl⟩
    refine hCW i (hcomplete.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_))
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (half_pos hε)
    obtain ⟨z, h⟩ := hne hij x y (half_pos hε)
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    rw [dist_comm] at hx
    change dist _ (f i₀ (Φ i₀ z)) < ε
    rw [hz i₀ j, dist_comm]
    linarith [dist_nonneg (x := f i x) (y := f i (Φ i z))]
  have hconv : IsConvexBelow κ C := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd m hm
    dsimp only at hd hm
    obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ m))
    rw [hz i₀ j, hz i₀ j, (hf j).dist_eq] at hd
    rw [hz i₀ j, hz i₀ j, (hf j).dist_eq, (hf j).dist_eq, (hf j).dist_eq] at hm
    obtain ⟨r, rfl⟩ := hC j _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd y hm
    exact ⟨r, hz i₀ j r⟩
  have key := isCATSpace_iUnion hCW hW hclosed hcomplete hconv (κ := κ) (by
    rintro i j hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ε hε
    obtain ⟨z, h⟩ := hne hij x y hε
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    dsimp only
    rw [hz i i₀, hz j i₀] at h
    exact h)
  rw [hU] at key
  exact .of_isometryEquiv ⟨Equiv.Set.univ _, isometry_subtype_coe⟩

end Glued

end TopComb.CurvatureOfGluings
