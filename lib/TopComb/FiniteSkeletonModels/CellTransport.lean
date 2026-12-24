module

public import TopComb.GCW.AttachCells
public import TopComb.GCW.CellAttachmentHomotopy

/-!
# Presentations of attached equivariant cells

Operations on the presentations `GCellAttachment G A B n` of a `G`-space `B` as obtained from `A`
by attaching equivariant `n`-cells.

* `GCellAttachment.mapEmbedding`: the image of a presentation under a closed equivariant
  embedding.
* `GCellAttachment.underlying`: for a discrete group `G` and free cells `G × Dⁿ`, the presentation
  without the action, with one cell `Dⁿ` for every pair of a cell and an element of `G`.
* `GCellAttachment.eq_one_of_smul_eq`: attaching free cells to a free `G`-space gives a free
  `G`-space.
* `GCellAttachment.finite_index_of_isCompact`: a compact space has finitely many attached cells.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.GCellAttachment

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {n : ℕ} (c : GCellAttachment G A B n)

/-- The image of a presentation of attached cells under a closed equivariant embedding. -/
def mapEmbedding {Z : Type*} [TopologicalSpace Z] [MulAction G Z] {e : X → Z}
    (he : IsClosedEmbedding e) (heq : ∀ (g : G) x, e (g • x) = g • e x) :
    GCellAttachment G (e '' A) (e '' B) n where
  ι := c.ι
  isotropy := c.isotropy
  isClosed_isotropy := c.isClosed_isotropy
  charMap j := ⟨fun x ↦ e (c.charMap j x), he.continuous.comp (c.charMap j).continuous⟩
  smul_charMap j h hh x := (heq h _).symm.trans (congrArg e (c.smul_charMap j h hh x))
  subset := image_mono c.subset
  smul_mem_base := by
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨g • a, c.smul_mem_base g a ha, heq g a⟩
  smul_charMap_mem j g x := ⟨_, c.smul_charMap_mem j g x, heq g _⟩
  charMap_mem_base j x hx := mem_image_of_mem e (c.charMap_mem_base j x hx)
  charMap_notMem_base j x hx h := c.charMap_notMem_base j x hx (he.injective.mem_set_image.1 h)
  injective hx hx' h := c.injective hx hx' (he.injective ((heq _ _).trans (h.trans (heq _ _).symm)))
  exists_eq := by
    rintro _ ⟨y, hy, rfl⟩ hyA
    obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy fun h ↦ hyA (mem_image_of_mem e h)
    exact ⟨j, g, x, hx, (heq _ _).symm⟩
  isClosed_of S hS hSA h := by
    have hS' : e '' (e ⁻¹' S) = S :=
      image_preimage_eq_of_subset (hS.trans (image_subset_range e B))
    rw [← hS']
    refine he.isClosedMap _ (c.isClosed_of _ (fun x hx ↦ he.injective.mem_set_image.1 (hS hx)) ?_
      fun j ↦ ?_)
    · convert hSA.preimage he.continuous using 1
      ext x
      exact and_congr_right fun _ ↦ he.injective.mem_set_image.symm
    · convert h j using 1
      ext p
      exact iff_of_eq (congrArg (· ∈ S) (heq p.1 _))

/-- For a discrete group and free cells, the presentation without the action: the cells are
indexed by the pairs `(j, g)`, with characteristic map `x ↦ g • φ_j x`. The trivial subgroup
acts. -/
def underlying [DiscreteTopology G] [ContinuousConstSMul G X] (hc : ∀ j, c.isotropy j = ⊥) :
    GCellAttachment (⊥ : Subgroup G) A B n where
  ι := c.ι × G
  isotropy _ := ⊥
  isClosed_isotropy _ := isClosed_discrete _
  charMap p := ⟨fun x ↦ p.2 • c.charMap p.1 x,
    (c.charMap p.1).continuous.const_smul p.2⟩
  smul_charMap p h hh x := by
    rw [Subsingleton.elim h 1, one_smul]
  subset := c.subset
  smul_mem_base g a ha := c.smul_mem_base g a ha
  smul_charMap_mem p g x := by
    change (g : G) • p.2 • c.charMap p.1 x ∈ B
    rw [smul_smul]
    exact c.smul_charMap_mem _ _ _
  charMap_mem_base p x hx := (c.smul_charMap_mem_base_iff p.1 p.2 x).2 hx
  charMap_notMem_base p x hx h := hx.ne ((c.smul_charMap_mem_base_iff p.1 p.2 x).1 h)
  injective {p p' g g' x x'} hx hx' h := by
    obtain ⟨j, a⟩ := p
    obtain ⟨j', a'⟩ := p'
    rw [Subsingleton.elim g 1, Subsingleton.elim g' 1, one_smul, one_smul] at h
    obtain ⟨rfl, rfl, h'⟩ := c.injective hx hx' h
    rw [hc, Subgroup.mem_bot, inv_mul_eq_one] at h'
    exact ⟨congrArg _ h', rfl, Subgroup.mem_bot.2 (Subsingleton.elim _ _)⟩
  exists_eq y hy hyA := by
    obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy hyA
    exact ⟨(j, g), 1, x, hx, one_smul _ _⟩
  isClosed_of S hS hSA h := by
    refine c.isClosed_of S hS hSA fun j ↦ ?_
    rw [← isOpen_compl_iff, isOpen_iff_continuous_mem]
    refine continuous_prod_of_discrete_left.2 fun g ↦
      (isOpen_iff_continuous_mem (s := {x : CubeDisk n | g • c.charMap j x ∉ S})).1 ?_
    have h' := (h (j, g)).preimage (Continuous.prodMk_right (1 : (⊥ : Subgroup G)))
    convert h'.isOpen_compl using 1
    ext x
    change g • c.charMap j x ∉ S ↔ ((1 : (⊥ : Subgroup G)) • g • c.charMap j x) ∉ S
    rw [one_smul]

include c in
/-- Attaching free cells to a free `G`-space gives a free `G`-space. -/
theorem eq_one_of_smul_eq (hc : ∀ j, c.isotropy j = ⊥)
    (hA : ∀ (g : G), ∀ x ∈ A, g • x = x → g = 1) (g : G) {x : X} (hx : x ∈ B) (h : g • x = x) :
    g = 1 := by
  by_cases hxA : x ∈ A
  · exact hA g x hxA h
  · obtain ⟨j, a, y, hy, rfl⟩ := c.exists_eq x hx hxA
    rw [smul_smul] at h
    have h' := ((c.smul_charMap_eq_iff hy hy).1 h).2.2
    rw [hc, Subgroup.mem_bot, inv_mul_eq_one, mul_eq_right] at h'
    exact h'

/-- If `B` is compact, finitely many cells are attached to `A`. -/
theorem finite_index_of_isCompact (hB : IsCompact B) : Finite c.ι := by
  let t : c.ι → X := fun j ↦ c.charMap j (CubeDisk.center n)
  have h0 : ‖((CubeDisk.center n : CubeDisk n) : Fin n → ℝ)‖ < 1 := by simp
  have ht : Function.Injective t := fun j j' h ↦
    (c.injective (g := 1) (g' := 1) h0 h0 (by rw [one_smul, one_smul]; exact h)).1
  have hcl : ∀ J : Set c.ι, IsClosed (t '' J) := fun J ↦ by
    refine c.isClosed_of _ (by rintro _ ⟨j, -, rfl⟩; exact c.charMap_mem j _) ?_ fun j ↦ ?_
    · convert isClosed_empty using 1
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨j, -, rfl⟩, h⟩
      exact c.charMap_notMem_base j _ h0 h
    · by_cases hj : j ∈ J
      · convert (c.isClosed_isotropy j).prod (isClosed_singleton (x := CubeDisk.center n)) using 1
        ext ⟨g, x⟩
        constructor
        · rintro ⟨j', -, h⟩
          rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
          · obtain ⟨rfl, hx', hg⟩ := c.injective (g := 1) h0 hx ((one_smul _ _).trans h)
            exact ⟨by simpa using hg, hx'.symm⟩
          · exact absurd (h ▸ (c.smul_charMap_mem_base_iff j g x).2 hx :
              t j' ∈ A) (c.charMap_notMem_base j' _ h0)
        · rintro ⟨hg, hx⟩
          obtain rfl : x = CubeDisk.center n := hx
          exact ⟨j, hj, (c.smul_charMap j g hg _).symm⟩
      · convert isClosed_empty using 1
        refine eq_empty_of_forall_notMem ?_
        rintro ⟨g, x⟩ ⟨j', hj', h⟩
        rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
        · obtain ⟨rfl, -, -⟩ := c.injective (g := 1) h0 hx ((one_smul _ _).trans h)
          exact hj hj'
        · exact c.charMap_notMem_base j' _ h0
            (h ▸ (c.smul_charMap_mem_base_iff j g x).2 hx : t j' ∈ A)
  have hd : DiscreteTopology (range t) := discreteTopology_iff_forall_isClosed.2 fun S ↦ by
    convert (hcl (t ⁻¹' ((↑) '' S))).preimage continuous_subtype_val using 1
    ext ⟨_, j, rfl⟩
    simp [ht.eq_iff]
  have hcpt : IsCompact (range t) := hB.of_isClosed_subset (by simpa using hcl univ) (by
    rintro _ ⟨j, rfl⟩
    exact c.charMap_mem j _)
  have := isCompact_iff_compactSpace.1 hcpt
  have := finite_of_compact_of_discrete (X := range t)
  exact Finite.of_injective _ (rangeFactorization_injective.2 ht)

end TopComb.GCellAttachment
