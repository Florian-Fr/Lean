module

public import TopComb.MatroidGeometry.FlatAxioms

/-!
# Geometric lattices by the separation property

A finite lattice is geometric if it is isomorphic to the lattice of flats of a matroid on a finite
set. A finite lattice whose elements are joins of atoms and meets of coatoms is geometric if and
only if Crapo's separation property holds for the elements `x` such that the longest chains above
`x` have length two.

## Main definitions

* `IsGeometricLattice L`: the lattice `L` is isomorphic to the lattice of flats of a matroid on a
  finite set.

## Main results

* `HasSeparation.orderIso`: the separation property is invariant under isomorphisms.
* `instIsCoatomisticFlats`: the lattice of flats of a matroid is coatomistic.
* `hasSeparation_flats`: all elements of the lattice of flats have the separation property.
* `isGeometricLattice_iff`: a finite lattice is geometric if and only if it is atomistic and
  coatomistic and the elements of coheight two have the separation property.
* `isGeometricLattice_iff_of_isAtomistic`: the same for atomistic and coatomistic lattices.

## References

* H. H. Crapo, *Structure theory for geometric lattices*, Rend. Sem. Mat. Univ. Padova 38 (1967),
  14–22.
* E. Delucchi, *Modular elimination in matroids and oriented matroids*, European J. Combin. 32
  (2011), 339–343, arXiv:1002.2357.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

universe u v

variable {α : Type*} {M : Matroid α}

/-- A lattice is **geometric** if it is isomorphic to the lattice of flats of a matroid on a finite
set. -/
def IsGeometricLattice (L : Type u) [Lattice L] : Prop :=
  ∃ (α : Type u) (M : Matroid α), M.Finite ∧ Nonempty (L ≃o Flats M)

/-- The separation property is invariant under isomorphisms. -/
theorem HasSeparation.orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q)
    {x : P} (h : HasSeparation x) : HasSeparation (f x) := by
  have hatom : ∀ {a : Q}, a ∈ posetAtoms Q → f.symm a ∈ posetAtoms P := by
    rintro a ⟨b, hb, hba⟩
    exact ⟨f.symm b, fun c => f.symm_apply_le.2 (hb _), (apply_covBy_apply_iff f.symm).2 hba⟩
  have hatom' : ∀ {a : P}, a ∈ posetAtoms P → f a ∈ posetAtoms Q := by
    rintro a ⟨b, hb, hba⟩
    exact ⟨f b, fun c => f.le_symm_apply.1 (hb _), (apply_covBy_apply_iff f).2 hba⟩
  have hcov : ∀ {y : Q}, f x ⋖ y → x ⋖ f.symm y := fun hy => by
    simpa using (apply_covBy_apply_iff f.symm).2 hy
  refine ⟨fun y => ?_, fun {y z a} hy hz => ?_, Subset.antisymm (iUnion_subset fun y =>
    sdiff_subset_sdiff_left (sep_subset _ _)) fun a ha => ?_⟩
  · obtain ⟨a, ha, hax⟩ := h.nonempty ⟨_, hcov y.2⟩
    exact ⟨f a, ⟨hatom' ha.1, f.le_symm_apply.1 ha.2⟩, fun h => hax (f.le_iff_le.1 h)⟩
  · have hax : ¬f.symm a ≤ x := fun h => hy.2 (f.symm_apply_le.1 h)
    have h1 := h.eq_of_mem (i := ⟨_, hcov y.2⟩) (j := ⟨_, hcov z.2⟩) (x := f.symm a)
      ⟨⟨hatom hy.1.1, f.symm.monotone hy.1.2⟩, hax⟩ ⟨⟨hatom hz.1.1, f.symm.monotone hz.1.2⟩, hax⟩
    exact Subtype.ext (f.symm.injective (congrArg Subtype.val h1))
  · obtain ⟨y, hy⟩ := h.exists_mem (x := f.symm a)
      ⟨hatom ha.1, fun h => ha.2 (f.symm_apply_le.1 h)⟩
    exact mem_iUnion.2 ⟨⟨f y, (apply_covBy_apply_iff f).2 y.2⟩,
      ⟨ha.1, f.symm_apply_le.1 hy.1.2⟩, ha.2⟩

/-! ### The lattice of flats -/

/-- The complement of a cocircuit is a coatom of the lattice of flats. -/
theorem isCoatom_ground_sdiff {K : Set α} (hK : M.IsCocircuit K) :
    IsCoatom (⟨M.E \ K, isFlat_ground_sdiff hK⟩ : Flats M) := by
  refine ⟨fun h => ?_, fun G hG => ?_⟩
  · obtain ⟨e, he⟩ := hK.nonempty
    have h1 : M.E ⊆ M.E \ K := h.symm.le
    exact (h1 (hK.subset_ground he)).2 he
  · refine top_le_iff.1 fun e he => ?_
    by_contra heG
    obtain ⟨K', hK', -, hd⟩ := exists_isCocircuit_of_notMem_isFlat G.2 he heG
    have hsub : K' ⊆ K := fun x hx => by
      by_contra hxK
      exact disjoint_left.1 hd (hG.le ⟨hK'.subset_ground hx, hxK⟩) hx
    have hKK' : K' = K := hK'.isCircuit.eq_of_subset_isCircuit hK.isCircuit hsub
    obtain ⟨x, hxG, hx⟩ := exists_of_ssubset (show M.E \ K ⊂ (G : Set α) from hG)
    exact disjoint_left.1 hd hxG (hKK' ▸ by_contra fun h => hx ⟨G.2.subset_ground hxG, h⟩)

/-- **The lattice of flats is coatomistic.** -/
instance instIsCoatomisticFlats : IsCoatomistic (Flats M) where
  isGLB_coatoms F := by
    refine ⟨{H | IsCoatom H ∧ F ≤ H}, ⟨fun H hH => hH.2, fun G hG x hx => ?_⟩, fun H hH => hH.1⟩
    by_contra hxF
    obtain ⟨K, hK, hxK, hd⟩ := exists_isCocircuit_of_notMem_isFlat F.2 (G.2.subset_ground hx) hxF
    have h1 : F ≤ ⟨M.E \ K, isFlat_ground_sdiff hK⟩ := fun y hy =>
      ⟨F.2.subset_ground hy, fun h => disjoint_left.1 hd hy h⟩
    exact (hG ⟨isCoatom_ground_sdiff hK, h1⟩ hx).2 hxK

/-- **Every flat has Crapo's separation property** in the lattice of flats. -/
theorem hasSeparation_flats (F : Flats M) : HasSeparation F := by
  have h : ∀ F, M.IsFlat F ↔ F ∈ {F | M.IsFlat F} := fun _ => Iff.rfl
  refine (hasSeparation_iff_hasFlatSeparation (E := M.E) (ℱ := {F | M.IsFlat F})
    (fun F hF => hF.subset_ground) (fun _ hF _ hG => isFlat_inter hF hG) (fun e he => ?_) F).2
      (hasFlatSeparation_of_isFlat h F)
  by_cases hl : M.IsLoop e
  · exact Or.inl fun F hF => hl.mem_of_isFlat hF
  · exact Or.inr ⟨⟨M.closure {e}, M.isFlat_closure _⟩,
      mem_posetAtoms_iff (P := Flats M).2 (isAtom_closure_singleton ⟨hl, he⟩),
      M.mem_closure_self e he⟩

/-! ### The characterization -/

section

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- The set of the atoms below an element. -/
private def belowAtoms (x : L) : Set L := {a | IsAtom a ∧ a ≤ x}

private theorem belowAtoms_subset_iff [IsAtomistic L] {x y : L} :
    belowAtoms x ⊆ belowAtoms y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h a ha => ⟨ha.1, ha.2.trans h⟩⟩
  obtain ⟨s, hs, hsa⟩ := IsAtomistic.isLUB_atoms x
  exact hs.2 fun a ha => (h ⟨hsa a ha, hs.1 ha⟩).2

/-- An atomistic lattice is isomorphic to the family of the sets of the atoms below its elements. -/
private noncomputable def isoRange [IsAtomistic L] :
    L ≃o (range (belowAtoms (L := L)) : Set (Set L)) where
  toEquiv := Equiv.ofInjective _ fun _ _ h =>
    le_antisymm (belowAtoms_subset_iff.1 h.subset) (belowAtoms_subset_iff.1 h.symm.subset)
  map_rel_iff' := belowAtoms_subset_iff

private theorem coe_isoRange [IsAtomistic L] (x : L) : (isoRange x : Set L) = belowAtoms x := rfl

/-- An atomistic and coatomistic finite lattice in which the elements of coheight two have the
separation property is geometric. -/
theorem isGeometricLattice_of_hasSeparation [Finite L] [IsAtomistic L] [IsCoatomistic L]
    (h : ∀ x : L, Order.coheight x = 2 → HasSeparation x) : IsGeometricLattice L := by
  have hinf : ∀ x y : L, belowAtoms x ∩ belowAtoms y = belowAtoms (x ⊓ y) := fun x y =>
    Set.ext fun a => ⟨fun ha => ⟨ha.1.1, le_inf ha.1.2 ha.2.2⟩, fun ha =>
      ⟨⟨ha.1, ha.2.trans inf_le_left⟩, ha.1, ha.2.trans inf_le_right⟩⟩
  have hsub : ∀ F ∈ range (belowAtoms (L := L)), F ⊆ belowAtoms ⊤ := by
    rintro _ ⟨x, rfl⟩
    exact belowAtoms_subset_iff.2 le_top
  have hinter : ∀ F ∈ range (belowAtoms (L := L)), ∀ G ∈ range (belowAtoms (L := L)),
      F ∩ G ∈ range (belowAtoms (L := L)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, (hinf x y).symm⟩
  have hgen : IsIntersectionGenerated (belowAtoms ⊤) (range (belowAtoms (L := L))) := by
    refine ⟨hsub, ⟨⊤, rfl⟩, hinter, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, hsc⟩ := IsCoatomistic.isGLB_coatoms x
    refine ⟨belowAtoms '' s, ?_, Subset.antisymm (subset_inter (belowAtoms_subset_iff.2 le_top) ?_)
      fun a ha => ⟨ha.1.1, hs.2 fun y hy => (ha.2 _ ⟨y, hy, rfl⟩).2⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨⟨⟨y, rfl⟩, fun h => (hsc y hy).1
        (top_le_iff.1 (belowAtoms_subset_iff.1 h.symm.subset))⟩, ?_⟩
      rintro _ ⟨⟨z, rfl⟩, hz⟩ hyz
      rcases (belowAtoms_subset_iff.1 hyz).eq_or_lt with rfl | hlt
      · exact subset_rfl
      · exact absurd (congrArg belowAtoms ((hsc y hy).2 z hlt)) hz
    · rintro a ha _ ⟨y, hy, rfl⟩
      exact ⟨ha.1, ha.2.trans (hs.1 hy)⟩
  have hatoms : ∀ a ∈ belowAtoms (⊤ : L), (∀ F ∈ range (belowAtoms (L := L)), a ∈ F) ∨
      ∃ A ∈ posetAtoms (range (belowAtoms (L := L))), a ∈ (A : Set L) := fun a ha => by
    obtain ⟨b, hb, hba⟩ := mem_posetAtoms_iff.2 ha.1
    exact Or.inr ⟨isoRange a, ⟨isoRange b, fun F => isoRange.le_symm_apply.1 (hb _),
      (apply_covBy_apply_iff isoRange).2 hba⟩, ha.1, le_rfl⟩
  obtain ⟨M, -, hM⟩ := (exists_matroid_isFlat_iff_atoms (toFinite _) hgen).2
    ⟨hatoms, fun X hX => by
      obtain ⟨x, rfl⟩ := isoRange.surjective X
      rw [Order.coheight_orderIso] at hX
      exact (h x hX).orderIso isoRange⟩
  have hM' : range (belowAtoms (L := L)) = {F | M.IsFlat F} := Set.ext fun F => (hM F).symm
  exact ⟨L, M, ⟨toFinite _⟩, ⟨isoRange.trans (Set.orderIsoOfEq _ _ hM')⟩⟩

/-- **Geometric lattices by the separation property.** A finite lattice is geometric if and only if
its elements are joins of atoms and meets of coatoms, and Crapo's separation property holds for all
elements `x` such that the longest chains above `x` have length two. Corollary 4 of
arXiv:1002.2357, there without the conditions on the atoms and the coatoms. -/
theorem isGeometricLattice_iff [Finite L] : IsGeometricLattice L ↔
    IsAtomistic L ∧ IsCoatomistic L ∧ ∀ x : L, Order.coheight x = 2 → HasSeparation x := by
  constructor
  · rintro ⟨α, M, -, ⟨f⟩⟩
    refine ⟨⟨fun x => ?_⟩, ⟨fun x => ?_⟩, fun x _ => ?_⟩
    · obtain ⟨s, hs, hsa⟩ := IsAtomistic.isLUB_atoms (f x)
      refine ⟨f.symm '' s, ?_, ?_⟩
      · simpa using f.symm.isLUB_image'.2 hs
      · rintro _ ⟨a, ha, rfl⟩
        exact (f.symm.isAtom_iff a).2 (hsa a ha)
    · obtain ⟨s, hs, hsa⟩ := IsCoatomistic.isGLB_coatoms (f x)
      refine ⟨f.symm '' s, ?_, ?_⟩
      · simpa using f.symm.isGLB_image'.2 hs
      · rintro _ ⟨a, ha, rfl⟩
        exact (f.symm.isCoatom_iff a).2 (hsa a ha)
    · simpa using (hasSeparation_flats (f x)).orderIso f.symm
  · rintro ⟨_, _, h⟩
    exact isGeometricLattice_of_hasSeparation h

/-- **Geometric lattices by the separation property.** Let `L` be a finite lattice whose elements
are joins of atoms and meets of coatoms. It is geometric if and only if Crapo's separation property
holds for all elements `x` such that the longest chains above `x` have length two. Corollary 4 of
arXiv:1002.2357, there without the conditions on the atoms and the coatoms. -/
theorem isGeometricLattice_iff_of_isAtomistic [Finite L] [IsAtomistic L] [IsCoatomistic L] :
    IsGeometricLattice L ↔ ∀ x : L, Order.coheight x = 2 → HasSeparation x :=
  ⟨fun h => (isGeometricLattice_iff.1 h).2.2, isGeometricLattice_of_hasSeparation⟩

end

end TopComb.MatroidGeometry
