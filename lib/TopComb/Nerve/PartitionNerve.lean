module

public import TopComb.Simplicial.StraightLine
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import Mathlib.Topology.PartitionOfUnity

/-!
# The nerve of a partition of unity and its barycentric map

Let `ρ` be a partition of unity on a space `X` indexed by `ι` (Mathlib's `PartitionOfUnity`, whose
supports are locally finite) and let `A ⊆ X`.

* `TopComb.Nerve.partitionNerveOn ρ A`: the abstract simplicial complex (TauCeti) on `ι` whose
  faces are the nonempty finite sets `s` with `ρ i a ≠ 0` for all `i ∈ s` at one point `a ∈ A`,
  together with all singletons (TauCeti's complexes contain every vertex; a vertex `i` with
  `ρ i = 0` on `A` is an isolated vertex). `TopComb.Nerve.partitionNerve ρ` is the case `A = X`.
* `TopComb.Nerve.partitionNerveMapOn ρ A : C(A, |partitionNerveOn ρ A|)` and
  `TopComb.Nerve.partitionNerveMap ρ : C(X, |partitionNerve ρ|)`: the barycentric map
  `x ↦ ∑ ρ i x • e_i`, with coordinates `ρ i x`. Continuity into the weak topology holds since,
  near every point, only finitely many `ρ i` are nonzero.
* If `ρ` is subordinate to `U`, the map sends `x` into the open star of `i` only when `x ∈ U i`
  (`TopComb.Nerve.preimage_openStarRealization_subset`), and if every point lies in at most
  `n + 1` of the `U i`, the nerve has dimension at most `n`
  (`TopComb.Nerve.dimension_partitionNerveOn_le_of_isSubordinate`).
* On `A ⊆ B`, the map on `A` is the restriction of the map on `B` followed by the inclusion of
  realizations (`TopComb.Nerve.realizationMap_partitionNerveMapOn`).
* `TopComb.Nerve.vertexSimplicialMap`: for a map `φ : A → |L|` and a choice of vertices `v i`
  of `L` such that `ρ i a ≠ 0` puts `φ a` into the open star of `v i`, the vertex map `v` is a
  simplicial map `partitionNerveOn ρ A → L`, and its realization composed with the barycentric
  map is homotopic to `φ` by the straight-line homotopy
  (`TopComb.Nerve.homotopicRel_vertexSimplicialMap`).

This is the first part of the proof of Lemma II.9.1 in G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 104).
-/

@[expose] public section

noncomputable section

open Set Topology Filter AbstractSimplicialComplex TauCeti.SetLike
open scoped unitInterval

namespace TopComb.Nerve

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-! ### The nerve -/

/-- **The nerve of a partition of unity on a set.** The faces are the nonempty finite sets `s`
of indices such that `ρ i a ≠ 0` for every `i ∈ s` at some point `a ∈ A`, and the singletons. -/
def partitionNerveOn (ρ : PartitionOfUnity ι X) (A : Set X) : AbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ ((∃ a ∈ A, s ⊆ ρ.finsupport a) ∨ ∃ i, s = {i})}
  isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht => ⟨ht, by
    rcases hs.2 with ⟨a, ha, hs⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨a, ha, hts.trans hs⟩
    · refine Or.inr ⟨i, ?_⟩
      rcases Finset.subset_singleton_iff.1 hts with h | h
      · exact absurd h ht.ne_empty
      · exact h⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, Or.inr ⟨i, rfl⟩⟩

/-- **The nerve of a partition of unity**: `TopComb.Nerve.partitionNerveOn` for the whole
space. -/
abbrev partitionNerve (ρ : PartitionOfUnity ι X) : AbstractSimplicialComplex ι :=
  partitionNerveOn ρ univ

variable (ρ : PartitionOfUnity ι X)

theorem mem_partitionNerveOn_iff {A : Set X} {s : Finset ι} :
    s ∈ partitionNerveOn ρ A ↔ s.Nonempty ∧ ((∃ a ∈ A, s ⊆ ρ.finsupport a) ∨ ∃ i, s = {i}) :=
  Iff.rfl

/-- The support of `ρ` at a point of `A` is a face of the nerve on `A`. -/
theorem finsupport_mem_partitionNerveOn {A : Set X} {a : X} (ha : a ∈ A) :
    ρ.finsupport a ∈ partitionNerveOn ρ A := by
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ a)
  exact ⟨⟨i, (ρ.mem_finsupport a).2 hi.ne'⟩, Or.inl ⟨a, ha, subset_rfl⟩⟩

/-- The nerve on `A` is a subcomplex of the nerve on every larger set. -/
theorem partitionNerveOn_mono {A B : Set X} (hAB : A ⊆ B) :
    partitionNerveOn ρ A ≤ partitionNerveOn ρ B := fun _ hs =>
  ⟨hs.1, hs.2.imp (fun ⟨a, ha, h⟩ => ⟨a, hAB ha, h⟩) id⟩

/-- A face of the nerve with at least two vertices is a set of indices on which `ρ` is nonzero at
one point of `A`. -/
theorem exists_subset_finsupport_of_mem_partitionNerveOn {A : Set X} {s : Finset ι}
    (hs : s ∈ partitionNerveOn ρ A) : (∃ a ∈ A, s ⊆ ρ.finsupport a) ∨ s.card = 1 :=
  hs.2.imp id fun ⟨i, h⟩ => h ▸ Finset.card_singleton i

/-- **The dimension of the nerve.** If at every point of `A` at most `n + 1` of the functions
`ρ i` are nonzero, the nerve on `A` has dimension at most `n`. -/
theorem dimension_partitionNerveOn_le {A : Set X} {n : ℕ}
    (h : ∀ a ∈ A, (ρ.finsupport a).card ≤ n + 1) :
    (partitionNerveOn ρ A).dimension ≤ n := by
  rw [dimension_le_iff]
  intro s hs
  have : s.card ≤ n + 1 := by
    rcases exists_subset_finsupport_of_mem_partitionNerveOn ρ hs with ⟨a, ha, hsa⟩ | h1
    · exact (Finset.card_le_card hsa).trans (h a ha)
    · omega
  exact_mod_cast (by omega : s.card - 1 ≤ n)

/-- If `ρ` is subordinate to `U`, then `ρ i x ≠ 0` implies `x ∈ U i`. -/
theorem mem_of_isSubordinate {U : ι → Set X} (hρ : ρ.IsSubordinate U) {i : ι} {x : X}
    (h : ρ i x ≠ 0) : x ∈ U i :=
  hρ i (subset_tsupport _ h)

/-- If `ρ` is subordinate to `U`, the support of `ρ` at `x` lies in `{i | x ∈ U i}`. -/
theorem card_finsupport_le_of_isSubordinate {U : ι → Set X} (hρ : ρ.IsSubordinate U) {n : ℕ}
    {x : X} (hx : {i | x ∈ U i}.encard ≤ n + 1) : (ρ.finsupport x).card ≤ n + 1 := by
  have hsub : (ρ.finsupport x : Set ι) ⊆ {i | x ∈ U i} := fun i hi =>
    mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport x).1 hi)
  have := (encard_le_encard hsub).trans hx
  rw [encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

/-- **The dimension of the nerve of a partition subordinate to a cover of order `≤ n + 1`.** If
`ρ` is subordinate to `U` and every point of `A` lies in at most `n + 1` of the `U i`, the nerve
on `A` has dimension at most `n`. -/
theorem dimension_partitionNerveOn_le_of_isSubordinate {U : ι → Set X} (hρ : ρ.IsSubordinate U)
    {A : Set X} {n : ℕ} (hU : ∀ a ∈ A, {i | a ∈ U i}.encard ≤ n + 1) :
    (partitionNerveOn ρ A).dimension ≤ n :=
  dimension_partitionNerveOn_le ρ fun a ha => card_finsupport_le_of_isSubordinate ρ hρ (hU a ha)

/-! ### The barycentric map -/

/-- The barycentric coordinates `i ↦ ρ i x` of a point, as a finitely supported function. -/
def partitionCoords (x : X) : ι →₀ ℝ :=
  Finsupp.onFinset (ρ.finsupport x) (fun i => ρ i x) fun _ hi => (ρ.mem_finsupport x).2 hi

@[simp]
theorem partitionCoords_apply (x : X) (i : ι) : partitionCoords ρ x i = ρ i x := rfl

@[simp]
theorem support_partitionCoords (x : X) : (partitionCoords ρ x).support = ρ.finsupport x := by
  ext i
  rw [Finsupp.mem_support_iff, partitionCoords_apply, ρ.mem_finsupport]
  rfl

theorem sum_partitionCoords (x : X) : (partitionCoords ρ x).sum (fun _ r => r) = 1 := by
  rw [Finsupp.sum, support_partitionCoords]
  exact ρ.sum_finsupport (mem_univ x)

/-- The point `∑ ρ i a • e_i` of the realization of the nerve on `A`, for `a ∈ A`. -/
def partitionPoint (A : Set X) (a : X) (ha : a ∈ A) : (partitionNerveOn ρ A).Realization :=
  ⟨partitionCoords ρ a, mem_realization_iff.2 ⟨ρ.finsupport a,
    finsupport_mem_partitionNerveOn ρ ha, by
      classical
      rw [Finset.coe_image]
      exact mem_standardSimplex_iff.2 ⟨fun i => ρ.nonneg i a, sum_partitionCoords ρ a,
        (support_partitionCoords ρ a).subset⟩⟩⟩

/-- **The barycentric map of a partition of unity on a set** `A`: the map
`a ↦ ∑ ρ i a • e_i` from `A` to the realization of the nerve on `A`. -/
def partitionNerveMapOn (A : Set X) : C(A, (partitionNerveOn ρ A).Realization) where
  toFun a := partitionPoint ρ A a a.2
  continuous_toFun := by
    refine Simplicial.continuous_realization_of_eventually_support_subset
      (fun i => (ρ i).continuous.comp continuous_subtype_val) fun a => ⟨ρ.fintsupport a, ?_⟩
    refine (continuous_subtype_val.continuousAt.eventually
      (ρ.eventually_finsupport_subset (a : X))).mono fun y hy => ?_
    change (partitionCoords ρ y).support ⊆ _
    rw [support_partitionCoords]
    exact hy

/-- **The barycentric map of a partition of unity**: the map `x ↦ ∑ ρ i x • e_i` from `X` to the
realization of the nerve of `ρ`, with coordinates `ρ i x`. -/
def partitionNerveMap : C(X, (partitionNerve ρ).Realization) :=
  (partitionNerveMapOn ρ univ).comp ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩

@[simp]
theorem partitionNerveMapOn_apply {A : Set X} (a : A) (i : ι) :
    (partitionNerveMapOn ρ A a).1 i = ρ i a := rfl

@[simp]
theorem partitionNerveMap_apply (x : X) (i : ι) : (partitionNerveMap ρ x).1 i = ρ i x := rfl

@[simp]
theorem support_partitionNerveMapOn {A : Set X} (a : A) :
    (partitionNerveMapOn ρ A a).1.support = ρ.finsupport a :=
  support_partitionCoords ρ a

@[simp]
theorem support_partitionNerveMap (x : X) :
    (partitionNerveMap ρ x).1.support = ρ.finsupport x :=
  support_partitionCoords ρ x

/-- **The barycentric map lies in the closed simplex of the support.** -/
theorem partitionNerveMapOn_mem_range_faceInclusion {A : Set X} (a : A) :
    partitionNerveMapOn ρ A a ∈
      range (faceInclusion _ ⟨ρ.finsupport a, finsupport_mem_partitionNerveOn ρ a.2⟩) := by
  rw [Simplicial.mem_range_faceInclusion_iff, support_partitionNerveMapOn]

/-- **The barycentric map and open stars.** The barycentric map sends `x` into the open star of
the vertex `i` exactly when `ρ i x > 0`. -/
theorem preimage_partitionNerveMap_openStarRealization (i : ι) :
    partitionNerveMap ρ ⁻¹' (partitionNerve ρ).openStarRealization i = {x | 0 < ρ i x} := by
  ext x
  rw [mem_preimage, mem_openStarRealization, partitionNerveMap_apply]
  rfl

/-- **The barycentric map and open stars, for a subordinate partition.** If `ρ` is subordinate
to `U`, the barycentric map sends `x` into the open star of the vertex `i` only if `x ∈ U i`. -/
theorem preimage_openStarRealization_subset {U : ι → Set X} (hρ : ρ.IsSubordinate U) (i : ι) :
    partitionNerveMap ρ ⁻¹' (partitionNerve ρ).openStarRealization i ⊆ U i :=
  fun _ hx => mem_of_isSubordinate ρ hρ
    (ne_of_gt ((mem_openStarRealization (partitionNerve ρ)).1 hx))

/-- If `ρ` is subordinate to `U`, a nonzero coordinate `i` of the barycentric map at `x` gives
`x ∈ U i`. -/
theorem mem_of_partitionNerveMap_ne_zero {U : ι → Set X} (hρ : ρ.IsSubordinate U) {x : X}
    {i : ι} (h : (partitionNerveMap ρ x).1 i ≠ 0) : x ∈ U i :=
  mem_of_isSubordinate ρ hρ h

/-- **Restriction of the barycentric map.** For `A ⊆ B`, the barycentric map on `A` followed by
the inclusion of the nerve on `A` into the nerve on `B` is the barycentric map on `B` restricted
to `A`. -/
theorem realizationMap_partitionNerveMapOn {A B : Set X} (hAB : A ⊆ B) (a : A) :
    realizationMap (partitionNerveOn_mono ρ hAB) (partitionNerveMapOn ρ A a) =
      partitionNerveMapOn ρ B ⟨a, hAB a.2⟩ :=
  Subtype.ext (realizationMap_val _ _)

/-- **Restriction of the barycentric map to a subset.** The barycentric map on `A` followed by the
inclusion of the nerve on `A` into the nerve of `ρ` is the barycentric map of `ρ` on `A`. -/
theorem realizationMap_partitionNerveMapOn_univ {A : Set X} (a : A) :
    realizationMap (partitionNerveOn_mono ρ (subset_univ A)) (partitionNerveMapOn ρ A a) =
      partitionNerveMap ρ a :=
  Subtype.ext (realizationMap_val _ _)

/-! ### Vertex maps into a complex and the straight-line homotopy -/

variable {κ : Type*} [DecidableEq κ] {L : AbstractSimplicialComplex κ}

/-- **Vertex maps defined by open stars are simplicial.** Let `φ : A → |L|` and let `v : ι → κ`
be such that `ρ i a ≠ 0` puts `φ a` into the open star of `v i`. Then `v` is a simplicial map
from the nerve of `ρ` on `A` to `L`. -/
def vertexSimplicialMap {A : Set X} (φ : A → L.Realization) (v : ι → κ)
    (hv : ∀ i (a : A), ρ i a ≠ 0 → (φ a).1 (v i) ≠ 0) :
    PreAbstractSimplicialComplex.SimplicialMap (partitionNerveOn ρ A).toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex where
  toFun := v
  map_face' s hs := by
    rcases hs.2 with ⟨a, ha, hsa⟩ | ⟨i, rfl⟩
    · refine Simplicial.mem_of_subset_support (φ ⟨a, ha⟩) (hs.1.image v) fun k hk => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      exact Finsupp.mem_support_iff.2 (hv i ⟨a, ha⟩ ((ρ.mem_finsupport a).1 (hsa hi)))
    · rw [Finset.image_singleton]
      exact L.singleton_mem (v i)

@[simp]
theorem vertexSimplicialMap_apply {A : Set X} (φ : A → L.Realization) (v : ι → κ)
    (hv : ∀ i (a : A), ρ i a ≠ 0 → (φ a).1 (v i) ≠ 0) (i : ι) :
    vertexSimplicialMap ρ φ v hv i = v i := rfl

/-- Under the hypothesis of `TopComb.Nerve.vertexSimplicialMap`, the support of the composite of
the barycentric map and the realization of the vertex map at `a` lies in the support of
`φ a`. -/
theorem support_vertexSimplicialMap_subset {A : Set X} (φ : A → L.Realization) (v : ι → κ)
    (hv : ∀ i (a : A), ρ i a ≠ 0 → (φ a).1 (v i) ≠ 0) (a : A) :
    ((vertexSimplicialMap ρ φ v hv).realizationMap (partitionNerveMapOn ρ A a)).1.support ⊆
      (φ a).1.support := by
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    support_partitionNerveMapOn]
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  exact Finsupp.mem_support_iff.2 (hv i a ((ρ.mem_finsupport a).1 hi))

/-- **The straight-line homotopy to the vertex map.** Let `φ : C(A, |L|)` and let `v : ι → κ` be
such that `ρ i a ≠ 0` puts `φ a` into the open star of `v i`, and suppose that near every point
of `A` the values of `φ` are supported on one finite set of vertices. Then `φ` is homotopic, by
the straight-line homotopy, to the realization of the simplicial map `v` composed with the
barycentric map on `A`. -/
def vertexSimplicialMapHomotopy {A : Set X} (φ : C(A, L.Realization)) (v : ι → κ)
    (hv : ∀ i (a : A), ρ i a ≠ 0 → (φ a).1 (v i) ≠ 0)
    (hloc : ∀ a, ∃ τ : Finset κ, ∀ᶠ b in 𝓝 a, (φ b).1.support ⊆ τ) :
    φ.Homotopy ((vertexSimplicialMap ρ φ v hv).realizationMap.comp (partitionNerveMapOn ρ A)) :=
  (Simplicial.straightLineHomotopy φ _
    (fun a => ⟨(φ a).1.support, support_mem L (φ a), subset_rfl,
      support_vertexSimplicialMap_subset ρ φ v hv a⟩)
    (fun a => by
      obtain ⟨τ, hτ⟩ := hloc a
      exact ⟨τ, hτ.mono fun b hb => ⟨hb, (support_vertexSimplicialMap_subset ρ φ v hv b).trans
        hb⟩⟩) ∅ fun _ h => h.elim).toHomotopy

@[simp]
theorem vertexSimplicialMapHomotopy_apply {A : Set X} (φ : C(A, L.Realization)) (v : ι → κ)
    (hv : ∀ i (a : A), ρ i a ≠ 0 → (φ a).1 (v i) ≠ 0)
    (hloc : ∀ a, ∃ τ : Finset κ, ∀ᶠ b in 𝓝 a, (φ b).1.support ⊆ τ) (t : I) (a : A) (k : κ) :
    (vertexSimplicialMapHomotopy ρ φ v hv hloc (t, a)).1 k =
      (1 - (t : ℝ)) * (φ a).1 k + (t : ℝ) *
        ((vertexSimplicialMap ρ φ v hv).realizationMap (partitionNerveMapOn ρ A a)).1 k :=
  Simplicial.straightLineHomotopy_apply _ _ _ _ _ _ t a k

/-- **The straight-line homotopy to the vertex map, for a finite complex.** For a complex `L`
with finitely many faces, a map `φ : C(A, |L|)` and `v : ι → κ` such that `ρ i a ≠ 0` puts `φ a`
into the open star of `v i`, the map `φ` is homotopic to the realization of the simplicial map
`v` composed with the barycentric map on `A`. -/
theorem homotopic_vertexSimplicialMap (hL : L.faces.Finite) {A : Set X}
    (φ : C(A, L.Realization)) (v : ι → κ) (hv : ∀ i (a : A), ρ i a ≠ 0 → (φ a).1 (v i) ≠ 0) :
    φ.Homotopic
      ((vertexSimplicialMap ρ φ v hv).realizationMap.comp (partitionNerveMapOn ρ A)) := by
  obtain ⟨τ, hτ⟩ := Simplicial.exists_finset_support_subset_of_finite_faces hL
  exact ⟨vertexSimplicialMapHomotopy ρ φ v hv fun _ => ⟨τ, Eventually.of_forall fun b => hτ _⟩⟩

end TopComb.Nerve
