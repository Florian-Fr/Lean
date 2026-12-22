module

public import TopComb.Cohomology.BorelNumerable
public import TopComb.GCW.OpenCell
public import TopComb.GCW.Subcomplex

/-!
# Orbit covers from the skeletal filtration

For the localization theorem of tom Dieck, *Transformation Groups*, III.(3.8),
pull back the open cells along a neighborhood retraction onto each skeleton.
The pieces within one dimension are disjoint, so those with the same
isotropy can be combined. A finite dimension bound and finitely many
isotropy labels suffice even if a skeleton has infinitely many cells.
-/

@[expose] public section

noncomputable section

open Set AlgebraicTopology

namespace TopComb.OrbitCover

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- Transfer an open patch on an invariant open subset to an arbitrary
invariant subspace of the ambient space. -/
theorem transfer (Z : SubMulAction G X) {V : SubMulAction G X} (ho : IsOpen (V : Set X))
    {U : SubMulAction G V} (hU : IsOpen (U : Set V))
    {H : Subgroup G} (f : EquivariantMap G U (DiscreteOrbit H)) :
    ∃ W : SubMulAction G Z, IsOpen (W : Set Z) ∧ Nonempty (EquivariantMap G W (DiscreteOrbit H)) ∧
      ∀ (x : Z) (h : x.val ∈ V), (⟨x.val, h⟩ : V) ∈ U → x ∈ W := by
  let W : SubMulAction G Z := {
    carrier := Subtype.val ⁻¹' (Subtype.val '' (U : Set V))
    smul_mem' := by
      rintro g x ⟨v, hv, he⟩
      exact ⟨g • v, U.smul_mem g hv, congrArg (g • ·) he⟩ }
  have hV (x : W) : x.val.val ∈ V := by
    obtain ⟨v, _, he⟩ := x.property
    exact he ▸ v.property
  have h (x : W) : (⟨x.val.val, hV x⟩ : V) ∈ U := by
    obtain ⟨v, hv, he⟩ := x.property
    exact (show v = ⟨x.val.val, hV x⟩ from Subtype.ext he) ▸ hv
  let g : EquivariantMap G W U := {
    toFun x := ⟨⟨x.val.val, hV x⟩, h x⟩
    continuous_toFun := by fun_prop
    map_smul' _ _ := rfl }
  exact ⟨W, (ho.isOpenEmbedding_subtypeVal.isOpenMap _ hU).preimage continuous_subtype_val, ⟨f.comp g⟩,
    fun x hx hy => ⟨⟨x, hx⟩, hy, rfl⟩⟩

variable [TopologicalSpace G] {A : SubMulAction G X}
  (K : RelGCWComplex G univ (A : Set X))

/-- The `n`-skeleton as an invariant subset. -/
def stage (n : ℕ) : SubMulAction G X where
  carrier := K.skeletonLT (n + 1)
  smul_mem' g _ hx := K.smul_mem_skeletonLT g hx

variable {V : SubMulAction G X} {n : ℕ} (r : EquivariantMap G V (stage K n))

/-- Pull back a single open cell. -/
def patch (j : K.cell n) : SubMulAction G V where
  carrier := {x | (r x).val ∈ K.openCell n j}
  smul_mem' g x hx := by
    change (r (g • x)).val ∈ K.openCell n j
    rw [r.map_smul]
    exact (K.cells n).smul_mem_openCell_iff.mpr hx

theorem patch_open (j : K.cell n) : IsOpen (patch K r j : Set V) := by
  have hc := (K.cells n).isClosed_diff_openCell (K.isClosed_skeletonLT n) j
  have he : (patch K r j : Set V) =
      (fun x => (r x).val) ⁻¹' (K.skeletonLT (n + 1) \ K.openCell n j)ᶜ := by
    ext x
    change (r x).val ∈ K.openCell n j ↔ ¬ ((r x).val ∈ K.skeletonLT (n+1) ∧
      (r x).val ∉ K.openCell n j)
    simp only [show (r x).val ∈ K.skeletonLT (n + 1) from (r x).property, true_and, not_not]
  rw [he]
  exact hc.isOpen_compl.preimage (continuous_subtype_val.comp r.continuous)

theorem patch_disjoint (i j : K.cell n) (h : i ≠ j) :
    Disjoint (patch K r i : Set V) (patch K r j : Set V) :=
  disjoint_left.mpr fun x hx hy => disjoint_left.mp
    ((K.cells n).disjoint_openCell h) (show (r x).val ∈ K.openCell n i from hx) hy

/-- The orbit projection in the open cell coordinates. -/
def orbitMap [IsTopologicalGroup G] [DiscreteTopology G] (j : K.cell n) :
    EquivariantMap G (patch K r j) (DiscreteOrbit (K.isotropy n j)) where
  toFun x := ((K.cells n).openCellCoord j (r x).val).1
  continuous_toFun := by
    have hc := (K.cells n).continuousOn_openCellCoord (K.isClosed_skeletonLT n) j
    have h : Continuous (fun x : patch K r j => (r x).val) :=
      continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)
    let i : (G ⧸ K.isotropy n j) → DiscreteOrbit (K.isotropy n j) := fun q => q
    have he : Continuous i := QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
      continuous_of_discreteTopology
    exact he.comp (hc.comp_continuous h (fun x => x.property)).fst
  map_smul' g x := by
    change ((K.cells n).openCellCoord j (r (g • x.val)).val).1 =
      g • ((K.cells n).openCellCoord j (r x.val).val).1
    rw [r.map_smul]
    exact congrArg Prod.fst ((K.cells n).openCellCoord_smul
      (show (r x.val).val ∈ (K.cells n).openCell j from x.property) g)

end TopComb.OrbitCover
