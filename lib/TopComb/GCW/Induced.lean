module

public import TopComb.GCW.Colimit
public import TopComb.TransformationGroups.TwistedProduct

/-!
# Induced `G`-CW complexes

T. tom Dieck, *Transformation Groups*, II(1.13): for a closed subgroup `H` of a locally compact
group `G` and an `H`-complex `Y`, the induced space `G ×_H Y` (`TopComb.TwistedProduct H Y`, the
quotient of `G × Y` by `(g h, y) ∼ (g, h y)`) is a `G`-complex with `n`-skeleton `G ×_H Y_n`; an
`n`-cell `E` of type `H/K` of `Y` gives the `n`-cell `G ×_H E` of type `G/K`.

For a subset `S ⊆ Y`, `TopComb.TwistedProduct.induced H S ⊆ G ×_H Y` is the set of classes `[g, s]`
with `s ∈ S`, the subspace `G ×_H S` for invariant `S`.

* `TopComb.GCellAttachment.induce`: attaching cells `H/K_j × Dⁿ` to `A` inside `Y` induces
  attaching the cells `G/K_j × Dⁿ` to `G ×_H A` inside `G ×_H Y`, with characteristic maps
  `x ↦ [e, φ_j x]`;
* `TopComb.RelGCWComplex.induce`: a relative `H`-complex `(C, D)` induces the relative `G`-complex
  `(G ×_H C, G ×_H D)` with skeleta `G ×_H X_n`.

The pushout property of the induced cells is checked on `G × Y`: the product of the pushout square
of the `H`-cells with the locally compact space `G` is a pushout
(`GCellAttachment.isClosed_prod_of`), and `G × Y → G ×_H Y` is an open quotient map. The book
argues instead with Exercise II.1.17.6 (induction preserves pushouts).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v w

namespace TwistedProduct

variable {G : Type v} [Group G] {H : Subgroup G} {Y : Type u} [MulAction H Y]

variable (H) in
/-- The subset `G ×_H S = {[g, s] | s ∈ S}` of `G ×_H Y`. -/
def induced (S : Set Y) : Set (TwistedProduct H Y) := {z | ∃ g, ∃ y ∈ S, mk g y = z}

theorem mk_mem_induced {S : Set Y} (g : G) {y : Y} (hy : y ∈ S) : mk g y ∈ induced H S :=
  ⟨g, y, hy, rfl⟩

/-- For an `H`-invariant set `S`, `[g, y] ∈ G ×_H S` exactly when `y ∈ S`. -/
theorem mk_mem_induced_iff {S : Set Y} (hS : ∀ (h : H), ∀ y ∈ S, h • y ∈ S) {g : G} {y : Y} :
    mk g y ∈ induced H S ↔ y ∈ S := by
  refine ⟨?_, mk_mem_induced g⟩
  rintro ⟨g', y', hy', he⟩
  obtain ⟨k, -, hk⟩ := mk_eq_mk_iff.1 he
  have := hS k⁻¹ y' hy'
  rwa [hk, inv_smul_smul] at this

theorem induced_mono {S T : Set Y} (h : S ⊆ T) : induced H S ⊆ induced H T := by
  rintro _ ⟨g, y, hy, rfl⟩
  exact ⟨g, y, h hy, rfl⟩

theorem smul_mem_induced {S : Set Y} (g : G) {z : TwistedProduct H Y} (hz : z ∈ induced H S) :
    g • z ∈ induced H S := by
  obtain ⟨g', y, hy, rfl⟩ := hz
  exact ⟨g * g', y, hy, (smul_mk g g' y).symm⟩

theorem induced_iUnion {ι : Sort*} (S : ι → Set Y) :
    induced H (⋃ i, S i) = ⋃ i, induced H (S i) := by
  ext z
  simp only [induced, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨g, y, ⟨i, hy⟩, rfl⟩
    exact ⟨i, g, y, hy, rfl⟩
  · rintro ⟨i, g, y, hy, rfl⟩
    exact ⟨g, y, ⟨i, hy⟩, rfl⟩

theorem induced_univ : induced H (univ : Set Y) = univ :=
  eq_univ_of_forall fun z ↦ by
    obtain ⟨g, a, rfl⟩ := mk_surjective z
    exact mk_mem_induced g (mem_univ a)

theorem induced_empty : induced H (∅ : Set Y) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, h, _⟩ ↦ h

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] in
/-- The preimage of `G ×_H S` in `G × Y` is `G × S`, for invariant `S`. -/
theorem mk'_preimage_induced {S : Set Y} (hS : ∀ (h : H), ∀ y ∈ S, h • y ∈ S) :
    mk' ⁻¹' induced H S = (univ : Set G) ×ˢ S := by
  ext p
  simp [mk', mk_mem_induced_iff hS]

/-- `G ×_H S` is closed for a closed invariant `S`. -/
theorem isClosed_induced [ContinuousConstSMul H Y] {S : Set Y}
    (hS : ∀ (h : H), ∀ y ∈ S, h • y ∈ S) (hSc : IsClosed S) : IsClosed (induced H S) := by
  rw [← isOpenQuotientMap_mk'.isQuotientMap.isClosed_preimage, mk'_preimage_induced hS]
  exact isClosed_univ.prod hSc

end TwistedProduct

open TwistedProduct

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {Y : Type u} [MulAction H Y] [TopologicalSpace Y] [ContinuousSMul H Y]

namespace GCellAttachment

variable {A B : Set Y} {n : ℕ} (c : GCellAttachment.{u, v, w} H A B n)

/-- The cells `G/K_j × Dⁿ` of `G ×_H B` over `G ×_H A` induced by the cells `H/K_j × Dⁿ` of `B`
over `A` (tom Dieck II(1.13)), for a closed subgroup `H` of a locally compact group `G` and a
closed `A`. -/
@[simps]
def induce [LocallyCompactSpace G] (hH : IsClosed (H : Set G)) (hA : IsClosed A) :
    GCellAttachment.{max u v, v, w} G (induced H A) (induced H B) n where
  ι := c.ι
  isotropy j := (c.isotropy j).map H.subtype
  isClosed_isotropy j := by
    rw [Subgroup.coe_map]
    exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ (c.isClosed_isotropy j)
  charMap j := ⟨fun x ↦ TwistedProduct.mk 1 (c.charMap j x),
    continuous_mk_one.comp (c.charMap j).continuous⟩
  smul_charMap j g hg x := by
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
    change (k : G) • TwistedProduct.mk 1 (c.charMap j x) = TwistedProduct.mk 1 (c.charMap j x)
    rw [← mk_one_smul, c.smul_charMap j k hk]
  subset := induced_mono c.subset
  smul_mem_base g _ hz := smul_mem_induced g hz
  smul_charMap_mem j g x := by
    change g • TwistedProduct.mk 1 (c.charMap j x) ∈ _
    rw [smul_mk, mul_one]
    exact mk_mem_induced g (c.charMap_mem j x)
  charMap_mem_base j x hx := mk_mem_induced 1 (c.charMap_mem_base j x hx)
  charMap_notMem_base j x hx h :=
    c.charMap_notMem_base j x hx ((mk_mem_induced_iff c.smul_mem_base).1 h)
  injective {j j' g g' x x'} hx hx' h := by
    change g • TwistedProduct.mk 1 (c.charMap j x) = g' • TwistedProduct.mk 1 (c.charMap j' x') at h
    rw [smul_mk, smul_mk, mul_one, mul_one, mk_eq_mk_iff] at h
    obtain ⟨k, rfl, hk⟩ := h
    obtain ⟨rfl, rfl, hk'⟩ := c.injective (g := 1) (g' := k) hx hx' (by rwa [one_smul])
    refine ⟨rfl, rfl, Subgroup.mem_map.2 ⟨k, by simpa using hk', ?_⟩⟩
    simp
  exists_eq z hz hzA := by
    obtain ⟨g, y, hy, rfl⟩ := hz
    have hyA : y ∉ A := fun h ↦ hzA (mk_mem_induced g h)
    obtain ⟨j, k, x, hx, rfl⟩ := c.exists_eq y hy hyA
    refine ⟨j, g * k, x, hx, ?_⟩
    change (g * k) • TwistedProduct.mk 1 (c.charMap j x) = _
    rw [smul_mk, mul_one, mk_mul_smul]
  isClosed_of S hS hSA hS' := by
    rw [← isOpenQuotientMap_mk'.isQuotientMap.isClosed_preimage]
    refine c.isClosed_prod_of hA (W := G) (fun p hp ↦ ⟨mem_univ _, ?_⟩) ?_ fun j ↦ ?_
    · exact (mk_mem_induced_iff (fun k _ hy ↦ c.smul_mem hy) (g := p.1)).1 (hS hp)
    · have : mk' ⁻¹' S ∩ (univ : Set G) ×ˢ A = mk' ⁻¹' (S ∩ induced H A) := by
        rw [preimage_inter, mk'_preimage_induced c.smul_mem_base]
      rw [this]
      exact hSA.preimage continuous_mk'
    · have : {q : G × (H × CubeDisk n) | (q.1, c.cellMap j q.2) ∈ mk' ⁻¹' S} =
          (fun q : G × (H × CubeDisk n) ↦ (q.1 * (q.2.1 : G), q.2.2)) ⁻¹'
            {p : G × CubeDisk n | p.1 • TwistedProduct.mk 1 (c.charMap j p.2) ∈ S} := by
        ext q
        simp only [mem_preimage, mem_ofPred_eq, mk', cellMap, smul_mk, mul_one, mk_mul_smul]
      rw [this]
      exact (hS' j).preimage ((continuous_fst.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

theorem induce_openCell [LocallyCompactSpace G] (hH : IsClosed (H : Set G)) (hA : IsClosed A)
    (j : c.ι) : (c.induce hH hA).openCell j = induced H (c.openCell j) := by
  ext z
  constructor
  · rintro ⟨g, x, hx, rfl⟩
    exact ⟨g, _, ⟨1, x, hx, one_smul _ _⟩, by simp [smul_mk]⟩
  · rintro ⟨g, _, ⟨k, x, hx, rfl⟩, rfl⟩
    exact ⟨g * k, x, hx, by simp [smul_mk, mk_mul_smul]⟩

theorem induce_closedCell [LocallyCompactSpace G] (hH : IsClosed (H : Set G)) (hA : IsClosed A)
    (j : c.ι) : (c.induce hH hA).closedCell j = induced H (c.closedCell j) := by
  ext z
  constructor
  · rintro ⟨⟨g, x⟩, rfl⟩
    exact ⟨g, _, ⟨(1, x), one_smul _ _⟩, by simp [cellMap, smul_mk]⟩
  · rintro ⟨g, _, ⟨⟨k, x⟩, rfl⟩, rfl⟩
    exact ⟨(g * k, x), by simp [cellMap, smul_mk, mk_mul_smul]⟩

end GCellAttachment

namespace RelGCWComplex

variable [LocallyCompactSpace G] {C D : Set Y} (K : RelGCWComplex H C D)

/-- **tom Dieck II(1.13).** For a closed subgroup `H` of a locally compact group `G`, a relative
`H`-complex `(C, D)` in `Y` induces the relative `G`-complex `(G ×_H C, G ×_H D)` in `G ×_H Y`,
with skeleta `G ×_H X_n`. -/
@[simps]
def induce (hH : IsClosed (H : Set G)) : RelGCWComplex G (induced H C) (induced H D) where
  skeletonLT n := induced H (K.skeletonLT n)
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment n := ((K.cells n).induce hH (K.isClosed_skeletonLT n)).isGCellAttachment
  isClosed_base := isClosed_induced (fun h _ hy ↦ K.smul_mem_base h hy) K.isClosed_base
  iUnion_skeletonLT := by rw [← induced_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter S hS h := by
    rw [← isOpenQuotientMap_mk'.isQuotientMap.isClosed_preimage]
    refine K.isClosed_prod_of_skeletonLT (W := G) (fun p hp ↦ ⟨mem_univ _, ?_⟩) fun n ↦ ?_
    · exact (mk_mem_induced_iff (fun h _ hy ↦ K.smul_mem h hy) (g := p.1)).1 (hS hp)
    · rw [← mk'_preimage_induced fun h _ hy ↦ K.smul_mem_skeletonLT h hy, ← preimage_inter]
      exact (h n).preimage continuous_mk'

end RelGCWComplex

end TopComb
