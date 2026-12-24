module

public import TopComb.GCW.OpenCell
public import TopComb.HomotopyRepresentations.TorusJoins.EquivariantCells

/-!
# The cells of a complex of a compact group

A compact subset of a `G`-complex meets only finitely many open cells. So the cells of a
`G`-complex form a system of equivariant cells in the sense of `TopComb.GCellSystem`, and the
weak topology of this system is the given topology.
-/

@[expose] public section

noncomputable section

open Set Topology

universe u v

namespace TopComb

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X] (K : GCWComplex G (univ : Set X))

omit [ContinuousSMul G X] [T2Space X] in
theorem GCWComplex.exists_openCell (x : X) : ∃ c : Σ n, K.cell n, x ∈ K.openCell c.1 c.2 := by
  rcases K.mem_iff.mp (mem_univ x) with h | ⟨n, j, h⟩
  · exact h.elim
  · exact ⟨⟨n, j⟩, h⟩

/-- A set with at most one point in every open cell is closed. -/
theorem GCWComplex.isClosed_of_subsingleton {P : Set X}
    (hP : ∀ n (j : K.cell n), (P ∩ K.openCell n j).Subsingleton) : IsClosed P := by
  refine K.isClosed_of_inter P (subset_univ _) fun n => ?_
  induction n with
  | zero => rw [K.skeletonLT_zero, inter_empty]; exact isClosed_empty
  | succ n ih =>
    refine (K.cells n).isClosed_of _ inter_subset_right ?_ fun j => ?_
    · rwa [inter_assoc, inter_eq_right.mpr (K.skeletonLT_subset_succ n)]
    · have hc := (K.cells n).continuous_cellMap j
      convert (ih.preimage hc).union ((hP n j).finite.isClosed.preimage hc) using 1
      ext p
      constructor
      · rintro ⟨hp, -⟩
        rcases p.2.norm_lt_one_or_eq_one with hx | hx
        · exact .inr ⟨hp, p.1, p.2, hx, rfl⟩
        · exact .inl ⟨hp, ((K.cells n).cellMap_mem_base_iff j p).mpr hx⟩
      · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
        · exact ⟨hp, K.skeletonLT_subset_succ n h⟩
        · exact ⟨hp, K.openCell_subset_skeletonLT n j h⟩

/-- **A compact subset of a `G`-complex meets only finitely many open cells.** -/
theorem GCWComplex.finite_cells_of_isCompact {L : Set X} (hL : IsCompact L) :
    {c : Σ n, K.cell n | (L ∩ K.openCell c.1 c.2).Nonempty}.Finite := by
  let F := {c : Σ n, K.cell n | (L ∩ K.openCell c.1 c.2).Nonempty}
  choose f hf using fun c : F => c.2
  have hi : Function.Injective f := fun c d h => by
    by_contra hne
    exact disjoint_left.mp (K.disjoint_openCell (j := c.1.2) (j' := d.1.2)
      fun h => hne (Subtype.ext h)) (hf c).2 (h ▸ (hf d).2)
  have hcl (P : Set X) (hP : P ⊆ range f) : IsClosed P := by
    refine K.isClosed_of_subsingleton fun n j x hx y hy => ?_
    obtain ⟨c, rfl⟩ := hP hx.1
    obtain ⟨d, rfl⟩ := hP hy.1
    have key (e : F) (he : f e ∈ K.openCell n j) : e.1 = ⟨n, j⟩ := by
      by_contra hne
      exact disjoint_left.mp (K.disjoint_openCell hne) (hf e).2 he
    rw [Subtype.ext ((key c hx.2).trans (key d hy.2).symm)]
  have hd : DiscreteTopology (range f) := discreteTopology_iff_forall_isClosed.mpr fun P => by
    have := (hcl (Subtype.val '' P) (by rintro _ ⟨x, -, rfl⟩; exact x.2)).preimage
      (continuous_subtype_val (p := (· ∈ range f)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this
  have hc : IsCompact (range f) := hL.of_isClosed_subset (hcl _ subset_rfl) (by
    rintro _ ⟨c, rfl⟩
    exact (hf c).1)
  have hfin : (range f).Finite := hc.finite ⟨hd⟩
  have : Finite (range f) := hfin
  have : Finite F := Finite.of_injective (rangeFactorization f) fun c d h =>
    hi (congrArg Subtype.val h)
  exact toFinite F

namespace GCellSystem

/-- The cells of a `G`-complex. -/
def ofComplex : GCellSystem G X where
  Cell := Σ n, K.cell n
  dim := Sigma.fst
  rank := Sigma.fst
  iso c := K.isotropy c.1 c.2
  isClosed_iso c := (K.cells c.1).isClosed_isotropy c.2
  chr c := K.charMap c.1 c.2
  smul_chr c := (K.cells c.1).smul_charMap c.2
  eq_of_smul_eq {c d x y} g hx hy h := by
    by_contra hne
    exact disjoint_left.mp (K.disjoint_openCell (j := c.2) (j' := d.2) hne)
      ⟨g, x, hx, h⟩ ⟨1, y, hy, one_smul _ _⟩
  injective {c x y} g hx hy h := by
    obtain ⟨-, h₁, h₂⟩ := (K.cells c.1).injective (g := g) (g' := 1) hx hy
      (h.trans (one_smul G _).symm)
    refine ⟨h₁, ?_⟩
    rw [mul_one] at h₂
    simpa using (K.isotropy c.1 c.2).inv_mem h₂
  boundary c := by
    have hL : IsCompact (K.charMap c.1 c.2 '' {x | ‖x.1‖ = 1}) :=
      (isClosed_eq (by fun_prop) continuous_const).isCompact.image (K.charMap c.1 c.2).continuous
    refine ⟨_, GCWComplex.finite_cells_of_isCompact K hL, fun x hx => ?_⟩
    obtain ⟨d, g, y, hy, hd⟩ := GCWComplex.exists_openCell K (K.charMap c.1 c.2 x)
    refine ⟨d, ⟨_, ⟨x, hx, rfl⟩, g, y, hy, hd⟩, ?_, g, y, hd⟩
    exact (K.mem_skeletonLT_of_mem_openCell (j := d.2) ⟨g, y, hy, hd⟩).mp
      ((K.cells c.1).charMap_mem_base c.2 x hx)
  cover t := by
    obtain ⟨d, g, y, -, hd⟩ := GCWComplex.exists_openCell K t
    exact ⟨d, g, y, hd⟩

/-- Compact sets lie in finite unions of closed cells. -/
def CompactFinite {T : Type u} [TopologicalSpace T] [MulAction G T] (S : GCellSystem G T) : Prop :=
  ∀ L : Set T, IsCompact L → ∃ F : Set S.Cell, F.Finite ∧ ∀ x ∈ L, ∃ c ∈ F, x ∈ S.closedCell c

theorem compactFinite_ofComplex : (ofComplex K).CompactFinite := fun L hL => by
  refine ⟨_, GCWComplex.finite_cells_of_isCompact K hL, fun x hx => ?_⟩
  obtain ⟨d, g, y, hy, hd⟩ := GCWComplex.exists_openCell K x
  exact ⟨d, ⟨x, hx, g, y, hy, hd⟩, (g, y), hd⟩

/-- The weak topology of the cells of a `G`-complex is the given one. -/
def weakHomeomorph : (ofComplex K).Weak ≃ₜ X where
  toEquiv := .refl X
  continuous_toFun := (ofComplex K).forget.continuous
  continuous_invFun := by
    refine continuous_iff_isClosed.mpr fun A hA => ?_
    have hA' := (ofComplex K).isClosed_iff.mp hA
    let B : Set X := A
    change IsClosed B
    refine K.isClosed_of_inter B (subset_univ _) fun n => ?_
    induction n with
    | zero => rw [K.skeletonLT_zero, inter_empty]; exact isClosed_empty
    | succ n ih =>
      refine (K.cells n).isClosed_of _ inter_subset_right ?_ fun j => ?_
      · rwa [inter_assoc, inter_eq_right.mpr (K.skeletonLT_subset_succ n)]
      · have h : IsClosed {p : G × CubeDisk n | (K.cells n).cellMap j p ∈ B} := hA' ⟨n, j⟩
        convert h using 1
        exact Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, (K.cells n).cellMap_mem j p⟩⟩

end GCellSystem

end TopComb
