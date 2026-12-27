module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Refinement of a simplex by a cutting

A `d`-dimensional simplex in a real vector space `E` of dimension `d` is the convex hull of an
`AffineBasis (Fin (d + 1)) ℝ E`.

* `TopComb.Cuttings.encard_extremePoints_le`: a polyhedron given by the inequalities `0 ≤ g i x`,
  `i ∈ κ`, has at most `2 ^ |κ|` extreme points, since the active inequalities determine an
  extreme point.
* `exists_affineBasis_mem_convexHull`: a point of the convex hull of a finite set that spans `E`
  lies in a `d`-dimensional simplex with vertices in this set.
* `exists_simplices_of_isCompact`: a compact polyhedron with `m` inequalities and with interior
  points is a union of at most `C(2 ^ m, d + 1)` simplices.
* `exists_simplices_inter`: **if finitely many simplices cover the simplex `Δ`, then `Δ` is a union
  of simplices each of which lies in a member of the covering**; at most `refinementConstant d =
  C(4 ^ (d + 1), d + 1)` simplices are needed for each member.
* `exists_refinement_of_excess`: **the two-level refinement**. Let simplices `Δ` and `n`
  hyperplanes be given, and let `t_Δ r⁻¹ n` be the number of hyperplanes that meet the interior of
  `Δ`. If each `Δ` with `t_Δ > 1` is covered by simplices whose interiors meet at most the fraction
  `1 / t_Δ` of the hyperplanes that meet the interior of `Δ`, then the union of all `Δ` is a union
  of simplices whose interiors meet at most `n / r` hyperplanes. Each `Δ` contributes one simplex if
  `t_Δ ≤ 1`, and otherwise at most `refinementConstant d` simplices for each member of its covering.

Hyperplanes may be arbitrary sets here. The interiors of the simplices obtained may overlap.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 154–155.
-/

noncomputable section

open Set Module

namespace TopComb.Cuttings

/-! ### Extreme points of a polyhedron -/

section Extreme

variable {E κ : Type*} [AddCommGroup E] [Module ℝ E] [Finite κ]

/-- An extreme point of the polyhedron `0 ≤ g i x`, `i ∈ κ`, is determined by the active
inequalities. -/
theorem injOn_active_extremePoints (g : κ → E →ᵃ[ℝ] ℝ) :
    InjOn (fun x => {i | g i x = 0}) ({x | ∀ i, 0 ≤ g i x}.extremePoints ℝ) := by
  intro x hx y hy hxy
  by_contra hne
  have h1 : ∀ i, ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ g i (AffineMap.lineMap y x (1 + e)) := by
    intro i
    have h0 : ∀ e : ℝ, g i (AffineMap.lineMap y x (1 + e)) = g i y + (1 + e) * (g i x - g i y) := by
      intro e
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
      simp only [smul_eq_mul]
      ring
    simp only [h0]
    rcases (hx.1 i).eq_or_lt with h | h
    · have h2 : g i y = 0 := by
        have h3 : i ∈ {i | g i x = 0} := h.symm
        rw [show {i | g i x = 0} = {i | g i y = 0} from hxy] at h3
        exact h3
      simp [← h, h2]
    · have h2 : Continuous fun e : ℝ => g i y + (1 + e) * (g i x - g i y) := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h4 : g i y + (1 + (0 : ℝ)) * (g i x - g i y) = g i x := by ring
      rw [h4] at h3
      exact (h3.eventually (lt_mem_nhds h)).mono fun _ h => h.le
  obtain ⟨e, he, he0⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
  have he0' : (0 : ℝ) < e := he0
  have h2 : x ∈ openSegment ℝ y (AffineMap.lineMap y x (1 + e)) := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨(1 + e)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ (by positivity),
      AffineMap.lineMap_apply_one]
  exact hne (hx.2 hy.1 he h2).symm

/-- **A polyhedron with `m` inequalities has at most `2 ^ m` extreme points.** -/
theorem encard_extremePoints_le (g : κ → E →ᵃ[ℝ] ℝ) :
    ({x | ∀ i, 0 ≤ g i x}.extremePoints ℝ).encard ≤ (2 ^ Nat.card κ : ℕ) := by
  have := Fintype.ofFinite κ
  rw [← (injOn_active_extremePoints g).encard_image]
  refine (encard_le_encard (subset_univ _)).trans (le_of_eq ?_)
  rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

end Extreme

/-! ### Simplices with vertices in a finite set -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affineIndependent_insert_of_notMem {T : Finset E} [DecidableEq E]
    (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E} (ha : a ∉ affineSpan ℝ (T : Set E)) :
    AffineIndependent ℝ ((↑) : ↥(insert a T : Finset E) → E) := by
  refine AffineIndependent.affineIndependent_of_notMem_span
    (i := ⟨a, Finset.mem_insert_self a T⟩) ?_ fun h => ha (affineSpan_mono ℝ ?_ h)
  · refine hT.comp_embedding
      ⟨fun x : {y : ↥(insert a T : Finset E) // y ≠ ⟨a, Finset.mem_insert_self a T⟩} =>
      ⟨x.1.1, (Finset.mem_insert.1 x.1.2).resolve_left
        fun h => x.2 (Subtype.ext h)⟩, fun x y hxy => ?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
  · rintro _ ⟨x, hx, rfl⟩
    exact (Finset.mem_insert.1 x.2).resolve_left fun h => hx (Subtype.ext h)

variable [FiniteDimensional ℝ E]

/-- **Carathéodory's theorem with full-dimensional simplices**: a point of the convex hull of a
finite set that spans the space of dimension `d` lies in a `d`-dimensional simplex with vertices in
this set. -/
theorem exists_affineBasis_mem_convexHull {V : Finset E} (hV : affineSpan ℝ (V : Set E) = ⊤)
    {x : E} (hx : x ∈ convexHull ℝ (V : Set E)) :
    ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E,
      range b ⊆ V ∧ x ∈ convexHull ℝ (range b) := by
  classical
  let F : Finset (Finset E) := {T ∈ V.powerset | AffineIndependent ℝ ((↑) : T → E) ∧
    x ∈ convexHull ℝ (T : Set E)}
  have hF : F.Nonempty := by
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨T, hTV, hT, hxT⟩ := hx
    exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 hTV), hT, hxT⟩⟩
  obtain ⟨T, hTF, hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hTV, hT, hxT⟩ := Finset.mem_filter.1 hTF
  have hTV := Finset.mem_powerset.1 hTV
  have hspan : affineSpan ℝ (T : Set E) = ⊤ := by
    by_contra h
    have h1 : ¬ (V : Set E) ⊆ affineSpan ℝ (T : Set E) := fun h2 =>
      h (top_le_iff.1 (hV ▸ affineSpan_le.2 h2))
    obtain ⟨a, haV, ha⟩ := not_subset.1 h1
    have h2 := hmax (insert a T) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset (Finset.mem_coe.1 haV) hTV), affineIndependent_insert_of_notMem hT ha,
        convexHull_mono (by simp) hxT⟩)
    rw [Finset.card_insert_of_notMem fun h => ha (subset_affineSpan ℝ _ h)] at h2
    omega
  have hcard : Fintype.card T = finrank ℝ E + 1 := by
    refine (hT.affineSpan_eq_top_iff_card_eq_finrank_add_one).1 ?_
    simpa using hspan
  let b0 : AffineBasis T ℝ E := ⟨(↑), hT, by simpa using hspan⟩
  let e : T ≃ Fin (finrank ℝ E + 1) := Fintype.equivFinOfCardEq hcard
  have hr : range (b0.reindex e) = (T : Set E) := by
    rw [AffineBasis.coe_reindex, e.symm.surjective.range_comp]
    exact Subtype.range_coe
  exact ⟨b0.reindex e, hr ▸ Finset.coe_subset.2 hTV, hr ▸ hxT⟩

/-- **A compact polyhedron with interior points is a union of simplices**: `C(2 ^ m, d + 1)`
simplices suffice for `m` inequalities in dimension `d`. -/
theorem exists_simplices_of_isCompact {κ : Type*} [Finite κ] (g : κ → E →ᵃ[ℝ] ℝ)
    (hc : IsCompact {x | ∀ i, 0 ≤ g i x}) (hi : (interior {x | ∀ i, 0 ≤ g i x}).Nonempty) :
    ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℬ.card ≤ (2 ^ Nat.card κ).choose (finrank ℝ E + 1) ∧
        ⋃ b ∈ ℬ, convexHull ℝ (range b) = {x | ∀ i, 0 ≤ g i x} := by
  classical
  set P := {x | ∀ i, 0 ≤ g i x}
  have hconv : Convex ℝ P := by
    have h1 : P = ⋂ i, g i ⁻¹' Ici 0 := by ext; simp [P]
    rw [h1]
    exact convex_iInter fun i => (convex_Ici 0).affine_preimage (g i)
  have hfin : (P.extremePoints ℝ).Finite :=
    finite_of_encard_le_coe (encard_extremePoints_le g)
  set V := hfin.toFinset with hVdef
  have hVc : (V : Set E) = P.extremePoints ℝ := hfin.coe_toFinset
  have hVcard : V.card ≤ 2 ^ Nat.card κ := by
    have h1 := encard_extremePoints_le g
    rw [← hVc, encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1
  have hPV : convexHull ℝ (V : Set E) = P := by
    have h1 := closure_convexHull_extremePoints hc hconv
    rw [← hVc] at h1
    rwa [(V.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at h1
  have hspan : affineSpan ℝ (V : Set E) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.1 (hPV ▸ hi)
  let 𝒮 : Finset (Finset E) := {T ∈ V.powersetCard (finrank ℝ E + 1) |
    ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E, range b = (T : Set E)}
  have h𝒮 : ∀ T : 𝒮, ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E, range b = (T.1 : Set E) :=
    fun T => (Finset.mem_filter.1 T.2).2
  choose β hβ using h𝒮
  refine ⟨Finset.univ.image β, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_coe]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose _ hVcard
  · refine Subset.antisymm (iUnion₂_subset fun b hb => ?_) fun x hx => ?_
    · obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hb
      rw [hβ T, ← hPV]
      exact convexHull_mono (Finset.coe_subset.2
        (Finset.mem_powersetCard.1 (Finset.mem_filter.1 T.2).1).1)
    · obtain ⟨b, hbV, hxb⟩ := exists_affineBasis_mem_convexHull hspan (hPV.symm ▸ hx)
      have hT : (((finite_range b).toFinset : Finset E) : Set E) = range b :=
        (finite_range b).coe_toFinset
      have hmem : (finite_range b).toFinset ∈ 𝒮 := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
          ⟨Finset.coe_subset.1 (hT.symm ▸ hbV), ?_⟩, b, hT.symm⟩
        have h1 : (finite_range b).toFinset = Finset.univ.image b := by
          ext; simp
        rw [h1, Finset.card_image_of_injective _ b.ind.injective, Finset.card_univ,
          Fintype.card_fin]
      refine mem_iUnion₂.2 ⟨β ⟨_, hmem⟩, Finset.mem_image_of_mem β (Finset.mem_univ _), ?_⟩
      rwa [hβ ⟨_, hmem⟩, hT]

/-! ### Coverings by closed sets -/

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- In a finite covering of `X ⊆ closure (interior X)` by closed sets the members without interior
points are superfluous. -/
theorem subset_biUnion_of_interior_nonempty {ι : Type*} {X : Set E}
    (hX : X ⊆ closure (interior X)) (I : Finset ι) {F : ι → Set E} (hF : ∀ i ∈ I, IsClosed (F i))
    (h : X ⊆ ⋃ i ∈ I, F i) : X ⊆ ⋃ i ∈ {i | i ∈ I ∧ (interior (F i)).Nonempty}, F i := by
  classical
  set U := ⋃ i ∈ {i | i ∈ I ∧ (interior (F i)).Nonempty}, F i
  have hfin : {i | i ∈ I ∧ (interior (F i)).Nonempty}.Finite :=
    I.finite_toSet.subset fun i hi => hi.1
  have hU : IsClosed U := hfin.isClosed_biUnion fun i hi => hF i hi.1
  have hbad : ∀ J : Finset ι, J ⊆ {i ∈ I | ¬ (interior (F i)).Nonempty} →
      IsClosed (⋃ i ∈ J, F i) ∧ interior (⋃ i ∈ J, F i) = ∅ := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      intro hJ
      obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hJ)
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (hJ (Finset.mem_insert_self i J))
      rw [Finset.set_biUnion_insert]
      refine ⟨(hF i h3).union h1, ?_⟩
      rw [interior_union_isClosed_of_interior_empty (hF i h3) h2, not_nonempty_iff_eq_empty.1 h4]
  have h1 : interior X \ U ⊆ interior (⋃ i ∈ {i ∈ I | ¬ (interior (F i)).Nonempty}, F i) := by
    refine interior_maximal (fun x hx => ?_) (isOpen_interior.sdiff hU)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h (interior_subset hx.1))
    refine mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, fun h2 => hx.2 ?_⟩, hxi⟩
    exact mem_iUnion₂.2 ⟨i, ⟨hi, h2⟩, hxi⟩
  rw [(hbad _ subset_rfl).2, subset_empty_iff, sdiff_eq_empty] at h1
  exact hX.trans (closure_minimal h1 hU)

/-! ### Refinement of a simplex -/

/-- The number `C(4 ^ (d + 1), d + 1)` of simplices that suffice for the intersection of two
`d`-dimensional simplices. -/
def refinementConstant (d : ℕ) : ℕ :=
  (4 ^ (d + 1)).choose (d + 1)

omit [FiniteDimensional ℝ E] in
theorem isCompact_simplex {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E) :
    IsCompact (convexHull ℝ (range b)) :=
  (finite_range b).isCompact_convexHull ℝ

omit [FiniteDimensional ℝ E] in
theorem simplex_subset_closure_interior {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E) :
    convexHull ℝ (range b) ⊆ closure (interior (convexHull ℝ (range b))) := by
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, b.centroid_mem_interior_convexHull⟩]
  exact subset_closure

/-- **The intersection of two simplices** with a common interior point is a union of at most
`refinementConstant d` simplices. -/
theorem exists_simplices_inter_pair (b c : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)
    (h : (interior (convexHull ℝ (range b) ∩ convexHull ℝ (range c))).Nonempty) :
    ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℬ.card ≤ refinementConstant (finrank ℝ E) ∧
        ⋃ f ∈ ℬ, convexHull ℝ (range f) = convexHull ℝ (range b) ∩ convexHull ℝ (range c) := by
  have h1 : convexHull ℝ (range b) ∩ convexHull ℝ (range c) =
      {x | ∀ i, 0 ≤ (Sum.elim b.coord c.coord) i x} := by
    rw [b.convexHull_eq_nonneg_coord, c.convexHull_eq_nonneg_coord]
    ext x
    simp [Sum.forall]
  have hc := (isCompact_simplex b).inter (isCompact_simplex c)
  rw [h1] at h hc ⊢
  obtain ⟨ℬ, h2, h3⟩ := exists_simplices_of_isCompact _ hc h
  refine ⟨ℬ, h2.trans (le_of_eq ?_), h3⟩
  rw [Nat.card_sum, Nat.card_fin, refinementConstant, ← two_mul, pow_mul]
  norm_num

/-- **Refinement of a simplex.** If the simplices of a finite family `𝒢` cover the simplex `Δ`, then
`Δ` is the union of at most `refinementConstant d · |𝒢|` simplices, each of which is contained in a
member of `𝒢`. -/
theorem exists_simplices_inter (b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)
    (𝒢 : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E))
    (h : convexHull ℝ (range b) ⊆ ⋃ c ∈ 𝒢, convexHull ℝ (range c)) :
    ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℱ.card ≤ refinementConstant (finrank ℝ E) * 𝒢.card ∧
        ⋃ f ∈ ℱ, convexHull ℝ (range f) = convexHull ℝ (range b) ∧
          ∀ f ∈ ℱ, ∃ c ∈ 𝒢, convexHull ℝ (range f) ⊆ convexHull ℝ (range c) := by
  classical
  have h1 : ∀ c : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E,
      ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
        ℬ.card ≤ refinementConstant (finrank ℝ E) ∧
          (∀ f ∈ ℬ, convexHull ℝ (range f) ⊆ convexHull ℝ (range b) ∩ convexHull ℝ (range c)) ∧
            ((interior (convexHull ℝ (range b) ∩ convexHull ℝ (range c))).Nonempty →
              convexHull ℝ (range b) ∩ convexHull ℝ (range c) ⊆
                ⋃ f ∈ ℬ, convexHull ℝ (range f)) := by
    intro c
    by_cases hi : (interior (convexHull ℝ (range b) ∩ convexHull ℝ (range c))).Nonempty
    · obtain ⟨ℬ, h2, h3⟩ := exists_simplices_inter_pair b c hi
      exact ⟨ℬ, h2, fun f hf => h3 ▸ subset_biUnion_of_mem (u := fun f : AffineBasis _ ℝ E =>
        convexHull ℝ (range f)) hf, fun _ => h3.symm.subset⟩
    · exact ⟨∅, by simp, by simp, fun h => absurd h hi⟩
  choose ℬ h2 h3 h4 using h1
  refine ⟨𝒢.biUnion ℬ, ?_, Subset.antisymm (iUnion₂_subset fun f hf => ?_) fun x hx => ?_,
    fun f hf => ?_⟩
  · rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun c _ => h2 c
  · obtain ⟨c, -, hf⟩ := Finset.mem_biUnion.1 hf
    exact (h3 c f hf).trans inter_subset_left
  · have h5 : convexHull ℝ (range b) ⊆
        ⋃ c ∈ 𝒢, convexHull ℝ (range b) ∩ convexHull ℝ (range c) := by
      rw [← inter_iUnion₂]
      exact subset_inter subset_rfl h
    have h6 := subset_biUnion_of_interior_nonempty (simplex_subset_closure_interior b) 𝒢
      (fun c _ => ((isCompact_simplex b).inter (isCompact_simplex c)).isClosed) h5
    obtain ⟨c, ⟨hc, hi⟩, hxc⟩ := mem_iUnion₂.1 (h6 hx)
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 (h4 c hi hxc)
    exact mem_iUnion₂.2 ⟨f, Finset.mem_biUnion.2 ⟨c, hc, hf⟩, hxf⟩
  · obtain ⟨c, hc, hf⟩ := Finset.mem_biUnion.1 hf
    exact ⟨c, hc, (h3 c f hf).trans inter_subset_right⟩

/-! ### The two-level refinement -/

open scoped Classical in
/-- **The conflict list of a set** `X`: the indices `i ∈ V` for which `H i` meets the interior of
`X`, for a family `H` of sets, for example hyperplanes. -/
def meetingInterior {α : Type*} (H : α → Set E) (V : Finset α) (X : Set E) : Finset α :=
  {i ∈ V | (H i ∩ interior X).Nonempty}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
@[simp] theorem mem_meetingInterior {α : Type*} {H : α → Set E} {V : Finset α} {X : Set E}
    {i : α} : i ∈ meetingInterior H V X ↔ i ∈ V ∧ (H i ∩ interior X).Nonempty := by
  simp [meetingInterior]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem meetingInterior_mono {α : Type*} (H : α → Set E) (V : Finset α) {X Y : Set E}
    (h : X ⊆ Y) : meetingInterior H V X ⊆ meetingInterior H V Y := fun i hi => by
  rw [mem_meetingInterior] at hi ⊢
  exact ⟨hi.1, hi.2.mono (inter_subset_inter_right _ (interior_mono h))⟩

/-- **The two-level refinement**, pp. 154–155 of J. Matoušek, *Lectures on Discrete Geometry*. Let
`𝒯` be a finite family of simplices, let `H i`, `i ∈ V`, be hyperplanes (or arbitrary sets), let
`r > 0`, and let the excess `t_Δ = |I(Δ)| r / |V|` be given by the list `I(Δ)` of the `H i` that
meet the interior of `Δ`. Suppose that each `Δ ∈ 𝒯` with `t_Δ > 1` is covered by a family `𝒢 Δ` of
simplices whose interiors meet at most `|I(Δ)| / t_Δ` members of `I(Δ)`. Then the union of `𝒯` is
the union of a family of simplices whose interiors meet at most `|V| / r` of the `H i`. A simplex
with `t_Δ ≤ 1` contributes `1` to their number, and a simplex with `t_Δ > 1` at most
`refinementConstant d · |𝒢 Δ|`. -/
theorem exists_refinement_of_excess {α : Type*} (H : α → Set E) (V : Finset α) {r : ℝ}
    (hr : 0 < r) (𝒯 : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E))
    (t : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E → ℝ)
    (ht : ∀ Δ ∈ 𝒯, t Δ = (meetingInterior H V (convexHull ℝ (range Δ))).card * (r / V.card))
    (𝒢 : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E →
      Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E))
    (hcov : ∀ Δ ∈ 𝒯, 1 < t Δ → convexHull ℝ (range Δ) ⊆ ⋃ Γ ∈ 𝒢 Δ, convexHull ℝ (range Γ))
    (hcut : ∀ Δ ∈ 𝒯, 1 < t Δ → ∀ Γ ∈ 𝒢 Δ,
      ((meetingInterior H (meetingInterior H V (convexHull ℝ (range Δ)))
        (convexHull ℝ (range Γ))).card : ℝ) ≤
          (meetingInterior H V (convexHull ℝ (range Δ))).card / t Δ) :
    ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℱ.card ≤ ∑ Δ ∈ 𝒯, (if t Δ ≤ 1 then 1 else
        refinementConstant (finrank ℝ E) * (𝒢 Δ).card) ∧
      ⋃ f ∈ ℱ, convexHull ℝ (range f) = ⋃ Δ ∈ 𝒯, convexHull ℝ (range Δ) ∧
      ∀ f ∈ ℱ, ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤ V.card / r := by
  classical
  have h1 : ∀ Δ ∈ 𝒯, ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℱ.card ≤ (if t Δ ≤ 1 then 1 else refinementConstant (finrank ℝ E) * (𝒢 Δ).card) ∧
      ⋃ f ∈ ℱ, convexHull ℝ (range f) = convexHull ℝ (range Δ) ∧
      ∀ f ∈ ℱ, ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤ V.card / r := by
    intro Δ hΔ
    have h2 := ht Δ hΔ
    rcases le_or_gt (t Δ) 1 with h | h
    · refine ⟨{Δ}, by simp [h], by simp, fun f hf => ?_⟩
      rw [Finset.mem_singleton.1 hf]
      rcases Nat.eq_zero_or_pos V.card with hV | hV
      · have h3 : (meetingInterior H V (convexHull ℝ (range Δ))).card ≤ V.card :=
          Finset.card_le_card fun i hi => (mem_meetingInterior.1 hi).1
        rw [hV, Nat.le_zero] at h3
        rw [h3, hV]
        simp
      · have hV' : (0 : ℝ) < V.card := by exact_mod_cast hV
        rw [h2, ← mul_div_assoc, div_le_one hV'] at h
        rwa [le_div_iff₀ hr]
    · obtain ⟨ℱ, h3, h4, h5⟩ := exists_simplices_inter Δ (𝒢 Δ) (hcov Δ hΔ h)
      refine ⟨ℱ, by rwa [ite_eq_right h.not_ge], h4, fun f hf => ?_⟩
      obtain ⟨Γ, hΓ, hfΓ⟩ := h5 f hf
      have hfΔ : convexHull ℝ (range f) ⊆ convexHull ℝ (range Δ) :=
        h4 ▸ subset_biUnion_of_mem (u := fun f : AffineBasis _ ℝ E => convexHull ℝ (range f)) hf
      have h6 : meetingInterior H V (convexHull ℝ (range f)) ⊆
          meetingInterior H (meetingInterior H V (convexHull ℝ (range Δ)))
            (convexHull ℝ (range Γ)) := fun i hi =>
        mem_meetingInterior.2 ⟨meetingInterior_mono H V hfΔ hi,
          (mem_meetingInterior.1 (meetingInterior_mono H V hfΓ hi)).2⟩
      have h7 : ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤
          (meetingInterior H V (convexHull ℝ (range Δ))).card / t Δ :=
        le_trans (by exact_mod_cast Finset.card_le_card h6) (hcut Δ hΔ h Γ hΓ)
      refine h7.trans (le_of_eq ?_)
      have h8 : ((meetingInterior H V (convexHull ℝ (range Δ))).card : ℝ) ≠ 0 := fun h9 => by
        rw [h2, h9, zero_mul] at h
        linarith
      have h9 : (V.card : ℝ) ≠ 0 := fun h9 => by
        rw [h2, h9, div_zero, mul_zero] at h
        linarith
      rw [h2]
      field_simp
  choose! ℱ h2 h3 h4 using h1
  refine ⟨𝒯.biUnion ℱ, Finset.card_biUnion_le.trans (Finset.sum_le_sum h2), ?_, fun f hf => ?_⟩
  · rw [Finset.set_biUnion_biUnion]
    exact iUnion₂_congr h3
  · obtain ⟨Δ, hΔ, hf⟩ := Finset.mem_biUnion.1 hf
    exact h4 Δ hΔ f hf

end TopComb.Cuttings
