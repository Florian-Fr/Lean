module

public import TopComb.BurnsideRing.UniversalInvariants.ComponentTypes

/-!
# Finite pointed `π(X)`-complexes

Let `X` be a `G`-space, `G` a compact group, and `π(X)` its component category. A finite pointed
`π(X)`-complex (T. tom Dieck, *Transformation Groups*, p. 236) is a `π(X)`-space which arises from
the base point by attaching finitely many `π(X)`-cells `((G/H, α) × Dⁿ)⁺`. Here it is described as
a `π(X)`-space `Z` with the structure of a relative `G`-complex `(Z, pt)` with finitely many cells
(`PointedComponentComplex X`). Then every cell has a type `α`, and its characteristic map is
compatible with the subspaces:

* `PointedComponentComplex.exists_cellObject`: for a cell `G/H × Dⁿ` with characteristic map `Φ`
  there is an object `α : G/H → X` with `Φ(Dⁿ) ⊆ Z_α`; `cellClass p` is the class of `α`, and all
  points of the open cell have this type (`hasType_of_mem_openCell`).
* `PointedComponentComplex.le_of_mem_closedCell`: the points of a closed cell of type `c` have types
  `≥ c`.
* `PointedComponentComplex.isSubcomplex_ofUpper`: the points with types in an upward closed set,
  together with the base point, form a subcomplex.
* `PointedComponentComplex.subcomplex`, `quot`: pointed subcomplexes and the quotients by them are
  `π(X)`-complexes in a canonical way.
* `PointedComponentComplex.cellSum w`: the sum of `(-1)ⁿ w(type)` over the cells, with its
  additivity `cellSum_eq_sub_add_quot`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction Metric
open scoped unitInterval

universe u v

namespace TopComb

/-- The interior of the cube `Dⁿ` is dense. -/
theorem CubeDisk.closure_norm_lt_one (n : ℕ) :
    closure {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} = univ := by
  refine eq_univ_of_forall fun x => ?_
  rw [closure_subtype]
  have : ((↑) '' {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} : Set (Fin n → ℝ)) = ball 0 1 := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_ball_zero_iff.2 hy
    · exact fun hy => ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩
  rw [this, closure_ball _ one_ne_zero]
  exact x.2

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The space of a pointed finite `G`-complex is a Hausdorff space. -/
theorem PointedFiniteGComplex.t2Space (Y : PointedFiniteGComplex G) : T2Space Y.space :=
  Y.forget.t2Space

/-- The space of a pointed finite `G`-complex is compact, for a compact group `G`. -/
theorem PointedFiniteGComplex.compactSpace [CompactSpace G] (Y : PointedFiniteGComplex G) :
    CompactSpace Y.space :=
  Y.forget.compactSpace

/-! ### Quotients of spaces over a `π(X)`-space -/

namespace ComponentSpace

variable {X : GSpaceCat.{u} G}

/-- **The `π(X)`-structure of a quotient**: let `E` be a closed `G`-subspace of `W` and `p : W → Z`
a `G`-map into a compact `π(X)`-space with `p(w) ≠ pt` and `G_w = G_{p(w)}` for `w ∉ E`. Then `W/E`
is a `π(X)`-space, `(W/E)_α` consisting of the base point and the images of the points `w ∉ E` with
`p(w) ∈ Z_α`. -/
def collapseSpace [CompactSpace G] (Z : ComponentSpace X) [T2Space Z.space] [CompactSpace Z.space]
    {W : GSpaceCat.{u} G} (E : SubMulAction G W) (hE : IsClosed (E : Set W))
    (p : W ⟶ Z.space) (hp0 : ∀ w ∉ E, p.toFun w ≠ Z.pt)
    (hpi : ∀ (g : G), ∀ w ∉ E, g • p.toFun w = p.toFun w → g • w = w) : ComponentSpace X := by
  classical
  let r : Collapse E → Z.space := fun q =>
    if h : ∃ w, w ∉ E ∧ Collapse.mk E w = q then p.toFun h.choose else Z.pt
  have hr : ∀ w ∉ E, r (Collapse.mk E w) = p.toFun w := fun w hw => by
    have h : ∃ w', w' ∉ E ∧ Collapse.mk E w' = Collapse.mk E w := ⟨w, hw, rfl⟩
    rw [show r (Collapse.mk E w) = p.toFun h.choose from dite_eq_left h]
    exact congrArg p.toFun ((Collapse.mk_eq_mk_iff h.choose_spec.1).1 h.choose_spec.2)
  have hq : ∀ q, q ≠ Collapse.pt E → ∃ w ∉ E, Collapse.mk E w = q := fun q hq => by
    obtain ⟨w, rfl⟩ := (Collapse.mk_or_pt q).resolve_right hq
    exact ⟨w, fun h => hq (Collapse.mk_of_mem h), rfl⟩
  have hE' : ∀ (g : G), ∀ w ∉ E, g • w ∉ E := fun g w hw h => hw (by
    simpa using E.smul_mem g⁻¹ h)
  exact Z.comap (W := ⟨Collapse E⟩) (w₀ := Collapse.pt E) (p := r)
    (fun _ => rfl) (Collapse.isClosed_iff.2 (by
      convert hE using 1
      ext w
      exact Collapse.mk_eq_pt_iff))
    (Collapse.continuousOn_of_comp_mk hE (p.toFun.continuous.continuousOn.congr hr))
    (fun g q hq0 => by
      obtain ⟨w, hw, rfl⟩ := hq q hq0
      change r (Collapse.mk E (g • w)) = _
      rw [hr _ (hE' g w hw), hr w hw, p.map_smul])
    (fun q hq0 => by
      obtain ⟨w, hw, rfl⟩ := hq q hq0
      rw [hr w hw]
      exact hp0 w hw)
    (fun g q hq0 h => by
      obtain ⟨w, hw, rfl⟩ := hq q hq0
      rw [hr w hw] at h
      exact congrArg (Collapse.mk E) (hpi g w hw h))

section CollapseSpace

variable [CompactSpace G] (Z : ComponentSpace X) [T2Space Z.space] [CompactSpace Z.space]
  {W : GSpaceCat.{u} G} (E : SubMulAction G W) (hE : IsClosed (E : Set W))
    (p : W ⟶ Z.space) (hp0 : ∀ w ∉ E, p.toFun w ≠ Z.pt)
    (hpi : ∀ (g : G), ∀ w ∉ E, g • p.toFun w = p.toFun w → g • w = w)

/-- The points of the subspaces of a quotient. -/
theorem mk_mem_collapseSpace_iff {α : OrbitComponent G X} {w : W} (hw : w ∉ E) :
    Collapse.mk E w ∈ (Z.collapseSpace E hE p hp0 hpi).sub α ↔ p.toFun w ∈ Z.sub α := by
  classical
  have h : ∃ w', w' ∉ E ∧ Collapse.mk E w' = Collapse.mk E w := ⟨w, hw, rfl⟩
  refine (or_iff_right fun h' => hw (Collapse.mk_eq_pt_iff.1 h')).trans ?_
  change (if h : ∃ w', w' ∉ E ∧ Collapse.mk E w' = Collapse.mk E w then p.toFun h.choose
    else Z.pt) ∈ _ ↔ _
  rw [dite_eq_left h, (Collapse.mk_eq_mk_iff h.choose_spec.1).1 h.choose_spec.2]

/-- The types of the points of a quotient. -/
theorem hasType_collapseSpace_iff {w : W} (hw : w ∉ E) {c : ComponentClass G X} :
    (Z.collapseSpace E hE p hp0 hpi).HasType (Collapse.mk E w) c ↔ Z.HasType (p.toFun w) c := by
  have h : stabilizer G (Collapse.mk E w) = stabilizer G (p.toFun w) := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    have hgw : g • w ∉ E := fun h => hw (by simpa using E.smul_mem g⁻¹ h)
    have h1 : g • Collapse.mk E w = Collapse.mk E w ↔ g • w = w :=
      ⟨fun h => (Collapse.mk_eq_mk_iff hgw).1 h, fun h => congrArg (Collapse.mk E) h⟩
    rw [h1]
    exact ⟨fun h => by rw [← p.map_smul, h], hpi g w hw⟩
  refine exists_congr fun α => and_congr_right fun _ => ?_
  exact and_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
    (Z.mk_mem_collapseSpace_iff E hE p hp0 hpi hw)

end CollapseSpace

end ComponentSpace

/-- **A finite pointed `π(X)`-complex** (tom Dieck, p. 236): a `π(X)`-space `Z` with the structure
of a relative `G`-complex `(Z, pt)` with finitely many cells. -/
structure PointedComponentComplex (X : GSpaceCat.{u} G) extends ComponentSpace X where
  /-- The filtration by skeleta. -/
  complex : RelGCWComplex G (univ : Set space) {pt}
  finite : Finite complex.Cells

namespace PointedComponentComplex

variable {X : GSpaceCat.{u} G}

/-- The underlying pointed finite `G`-complex. -/
def toPointed (Z : PointedComponentComplex X) : PointedFiniteGComplex G where
  space := Z.space
  pt := Z.pt
  complex := Z.complex
  finite := Z.finite

instance (Z : PointedComponentComplex X) : Finite Z.complex.Cells := Z.finite

instance (Z : PointedComponentComplex X) : T2Space Z.space := Z.toPointed.t2Space

instance [CompactSpace G] (Z : PointedComponentComplex X) : CompactSpace Z.space :=
  Z.toPointed.compactSpace

/-! ### The types of the cells -/

variable (Z : PointedComponentComplex X)

omit [IsTopologicalGroup G] in
/-- An open cell does not contain the base point. -/
theorem ne_pt_of_mem_openCell {p : Z.complex.Cells} {z : Z.space} (hz : z ∈ p.openCell) :
    z ≠ Z.pt := fun h =>
  disjoint_left.1 (Z.complex.disjoint_openCell_base p.1 p.2) hz h

omit [IsTopologicalGroup G] in
/-- For a cell `G/H × Dⁿ` attached in a `π(X)`-space `Z` outside the base point, with characteristic
map `Φ : Dⁿ → Z^H`, there is an object `α : G/H → X` with `Φ(Dⁿ) ⊆ Z_α`. -/
theorem _root_.TopComb.ComponentSpace.exists_attachmentObject {Z : ComponentSpace X}
    [T2Space Z.space] {A B : Set Z.space} {n : ℕ} (c : GCellAttachment.{u, u, v} G A B n)
    (hA : Z.pt ∈ A) (j : c.ι) :
    ∃ α : OrbitComponent G X, α.sub = c.isotropy j ∧ ∀ x, c.charMap j x ∈ Z.sub α := by
  have hint : ∀ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ < 1 → c.charMap j x ≠ Z.pt := fun x hx h =>
    c.charMap_notMem_base j x hx (h ▸ hA)
  have h0 : ‖(CubeDisk.center n : Fin n → ℝ)‖ < 1 := by simp
  obtain ⟨α, hα, hz⟩ := (Z.exists_mem (c.isotropy j) (c.isClosed_isotropy j)
    (c.charMap j (CubeDisk.center n)) fun h hh => c.smul_charMap j h hh _).resolve_left
      (hint _ h0)
  refine ⟨α, hα, ?_⟩
  have h1 : c.charMap j '' {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} ⊆ Z.sub α := by
    refine ComponentSpace.subset_sub_of_isPreconnected
      ((CubeDisk.isPreconnected_interior n).image _ (c.charMap j).continuous.continuousOn)
      ?_ ?_ ⟨_, h0, rfl⟩ hz
    · rintro _ ⟨x, -, rfl⟩ h hh
      exact c.smul_charMap j h (hα ▸ hh) x
    · rintro ⟨x, hx, h⟩
      exact hint x hx h
  have h2 : IsClosed (c.charMap j ⁻¹' Z.sub α) :=
    (ComponentSpace.isClosed_sub (Z := Z) α).preimage (c.charMap j).continuous
  intro x
  have h3 := h2.closure_subset_iff.2 (image_subset_iff.1 h1)
  rw [CubeDisk.closure_norm_lt_one] at h3
  exact h3 (mem_univ x)

/-- **The object of a cell**: for a cell `G/H × Dⁿ` of a `π(X)`-complex, with characteristic map
`Φ : Dⁿ → Z^H`, there is an object `α : G/H → X` with `Φ(Dⁿ) ⊆ Z_α`. -/
theorem exists_cellObject (p : Z.complex.Cells) : ∃ α : OrbitComponent G X,
    α.sub = Z.complex.isotropy p.1 p.2 ∧ ∀ x, Z.complex.charMap p.1 p.2 x ∈ Z.sub α :=
  ComponentSpace.exists_attachmentObject (Z.complex.cells p.1)
    (Z.complex.base_subset_skeletonLT p.1 rfl) p.2

/-- An object `α : G/H → X` with `Φ(Dⁿ) ⊆ Z_α`, for the cell `G/H × Dⁿ` with characteristic map
`Φ`. -/
def cellObject (p : Z.complex.Cells) : OrbitComponent G X := (Z.exists_cellObject p).choose

/-- The subgroup of the object of a cell `G/H × Dⁿ` is `H`. -/
theorem cellObject_sub (p : Z.complex.Cells) :
    (Z.cellObject p).sub = Z.complex.isotropy p.1 p.2 := (Z.exists_cellObject p).choose_spec.1

/-- The characteristic map of a cell of type `α` has values in `Z_α`. -/
theorem charMap_mem_sub (p : Z.complex.Cells) (x : CubeDisk p.1) :
    Z.complex.charMap p.1 p.2 x ∈ Z.sub (Z.cellObject p) := (Z.exists_cellObject p).choose_spec.2 x

/-- **The type of a cell**: the isomorphism class of its object `α : G/H → X`. -/
def cellClass (p : Z.complex.Cells) : ComponentClass G X := .mk (Z.cellObject p)

/-- The orbit type of the type of a cell is the orbit type of the cell. -/
theorem orbitType_cellClass (p : Z.complex.Cells) : (Z.cellClass p).orbitType = p.type :=
  congrArg OrbitType.mk (Z.cellObject_sub p)

/-- **All points of an open cell have the type of the cell.** -/
theorem hasType_of_mem_openCell {p : Z.complex.Cells} {z : Z.space} (hz : z ∈ p.openCell) :
    Z.HasType z (Z.cellClass p) := by
  obtain ⟨g, x, hx, rfl⟩ := hz
  refine ComponentSpace.HasType.smul ⟨Z.cellObject p, rfl, ?_, Z.charMap_mem_sub p x⟩ g
  rw [Z.cellObject_sub]
  ext a
  have := (Z.complex.cells p.1).smul_eq_self_iff p.2 (g := 1) (a := a) hx
  simpa using this.symm

/-- A type of a point of an open cell is the type of the cell. -/
theorem eq_cellClass {p : Z.complex.Cells} {z : Z.space} (hz : z ∈ p.openCell)
    {c : ComponentClass G X} (hc : Z.HasType z c) : c = Z.cellClass p :=
  hc.unique (Z.ne_pt_of_mem_openCell hz) (Z.hasType_of_mem_openCell hz)

/-- **The points of a closed cell of type `c` have types `≥ c`**, apart from the base point. -/
theorem le_of_mem_closedCell {p : Z.complex.Cells} {z : Z.space}
    (hz : z ∈ Z.complex.closedCell p.1 p.2) (hz0 : z ≠ Z.pt) {c : ComponentClass G X}
    (hc : Z.HasType z c) : Z.cellClass p ≤ c := by
  obtain ⟨⟨g, x⟩, rfl⟩ := hz
  refine ComponentSpace.HasType.mk_le (fun h => hz0 ?_)
    ((ComponentSpace.hasType_smul_iff g).1 hc) (Z.charMap_mem_sub p x)
  change g • Z.complex.charMap p.1 p.2 x = Z.pt
  rw [show Z.complex.charMap p.1 p.2 x = Z.pt from h, Z.smul_pt]

omit [IsTopologicalGroup G] in
/-- Every point different from the base point lies in an open cell. -/
theorem exists_mem_openCell {z : Z.space} (hz : z ≠ Z.pt) : ∃ p : Z.complex.Cells,
    z ∈ p.openCell := by
  obtain ⟨n, j, h⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left hz
  exact ⟨⟨n, j⟩, h⟩

/-- **The subcomplexes `Z_S`**: for an upward closed set `S` of types, the points with type in `S`
and the base point form a pointed subcomplex. -/
theorem isSubcomplex_ofUpper [CompactSpace G] {S : Set (ComponentClass G X)} (hS : IsUpperSet S) :
    Z.complex.IsSubcomplex {z | z = Z.pt ∨ ∃ c ∈ S, Z.HasType z c} {Z.pt} := by
  have hcell : ∀ p : Z.complex.Cells, (p.openCell ∩ {z | z = Z.pt ∨ ∃ c ∈ S,
      Z.HasType z c}).Nonempty → Z.cellClass p ∈ S := by
    rintro p ⟨z, hz, h⟩
    obtain ⟨c, hc, h⟩ := h.resolve_left (Z.ne_pt_of_mem_openCell hz)
    exact Z.eq_cellClass hz h ▸ hc
  refine .of_openCell (subset_univ _) ?_ ?_ ?_ fun p hp z hz =>
    Or.inr ⟨_, hcell p hp, Z.hasType_of_mem_openCell hz⟩
  · have h1 : {z | z = Z.pt ∨ ∃ c ∈ S, Z.HasType z c} =
        {Z.pt} ∪ ⋃ p : {p : Z.complex.Cells // Z.cellClass p ∈ S},
          Z.complex.closedCell p.1.1 p.1.2 := by
      ext z
      by_cases hz : z = Z.pt
      · exact ⟨fun _ => Or.inl hz, fun _ => Or.inl hz⟩
      constructor
      · intro h
        obtain ⟨p, hp⟩ := Z.exists_mem_openCell hz
        exact Or.inr (mem_iUnion.2 ⟨⟨p, hcell p ⟨z, hp, h⟩⟩,
          (Z.complex.cells p.1).openCell_subset_closedCell p.2 hp⟩)
      · intro h
        obtain ⟨p, hp⟩ := mem_iUnion.1 (h.resolve_left hz)
        obtain ⟨c, hc⟩ := ComponentSpace.exists_hasType hz
        exact Or.inr ⟨c, hS (Z.le_of_mem_closedCell hp hz hc) p.2, hc⟩
    rw [h1]
    refine Z.complex.isClosed_base.union (isClosed_iUnion_of_finite fun p => ?_)
    exact (isCompact_range ((Z.complex.cells p.1.1).continuous_cellMap p.1.2)).isClosed
  · exact inter_eq_right.2 (singleton_subset_iff.2 (Or.inl rfl))
  · rintro g z (rfl | ⟨c, hc, h⟩)
    · exact Or.inl (Z.smul_pt g)
    · exact Or.inr ⟨c, hc, h.smul g⟩

/-! ### Subcomplexes and quotients -/

variable [CompactSpace G]

variable {Z} {A : Set Z.space}

/-- A pointed subcomplex `A` as a `π(X)`-space, with `A_α = A ∩ Z_α`. -/
def subcomplexSpace (hA : Z.complex.IsSubcomplex A {Z.pt}) : ComponentSpace X :=
  Z.toComponentSpace.comap (W := .ofSub hA.toSubMulAction) (w₀ := ⟨Z.pt, hA.base_subset rfl⟩)
    (p := Subtype.val) (fun g => Subtype.ext (Z.smul_pt g)) isClosed_singleton
    continuous_subtype_val.continuousOn (fun _ _ _ => rfl)
    (fun _ hw h => hw (Subtype.ext h)) (fun _ _ _ h => Subtype.ext h)

/-- **A pointed subcomplex** `A` of a `π(X)`-complex as a `π(X)`-complex, with `A_α = A ∩ Z_α`. -/
def subcomplex (hA : Z.complex.IsSubcomplex A {Z.pt}) : PointedComponentComplex X :=
  { subcomplexSpace hA with
    complex := (PointedFiniteGComplex.sub (X := Z.toPointed) hA).complex
    finite := (PointedFiniteGComplex.sub (X := Z.toPointed) hA).finite }

/-- The underlying pointed complex of a subcomplex. -/
theorem toPointed_sub (hA : Z.complex.IsSubcomplex A {Z.pt}) :
    (subcomplex hA).toPointed = PointedFiniteGComplex.sub (X := Z.toPointed) hA := rfl

/-- `A_α = A ∩ Z_α` for a pointed subcomplex `A`. -/
theorem mem_sub_sub_iff (hA : Z.complex.IsSubcomplex A {Z.pt}) {α : OrbitComponent G X}
    (z : (subcomplex hA).space) :
    z ∈ (subcomplex hA).sub α ↔ (z : hA.toSubMulAction).1 ∈ Z.sub α := by
  refine ⟨fun h => ?_, Or.inr⟩
  rcases h with rfl | h
  exacts [Z.pt_mem α, h]

/-- The type of a point of a subcomplex is its type in the complex. -/
theorem hasType_sub_iff (hA : Z.complex.IsSubcomplex A {Z.pt}) {z : (subcomplex hA).space}
    (hz : z ≠ (subcomplex hA).pt) {c : ComponentClass G X} :
    (subcomplex hA).HasType z c ↔ Z.HasType (z : hA.toSubMulAction).1 c :=
  Z.toComponentSpace.hasType_comap_iff (W := .ofSub hA.toSubMulAction)
    (w₀ := ⟨Z.pt, hA.base_subset rfl⟩) (p := Subtype.val) (fun g => Subtype.ext (Z.smul_pt g))
    isClosed_singleton continuous_subtype_val.continuousOn (fun _ _ _ => rfl)
    (fun _ hw h => hw (Subtype.ext h)) (fun _ _ _ h => Subtype.ext h) hz

/-- The quotient `Z/A` by a pointed subcomplex as a `π(X)`-space: `(Z/A)_α` is the image of
`Z_α`. -/
def quotSpace (hA : Z.complex.IsSubcomplex A {Z.pt}) : ComponentSpace X :=
  Z.toComponentSpace.collapseSpace (W := Z.space) hA.toSubMulAction hA.isClosed (𝟙 _)
    (fun w hw h => hw (by rw [show w = Z.pt from h]; exact hA.base_subset rfl))
    (fun _ _ _ h => h)

/-- **The quotient `Z/A`** of a `π(X)`-complex by a pointed subcomplex as a `π(X)`-complex:
`(Z/A)_α` is the image of `Z_α`. -/
def quot (hA : Z.complex.IsSubcomplex A {Z.pt}) : PointedComponentComplex X :=
  { quotSpace hA with
    complex := (PointedFiniteGComplex.quot (X := Z.toPointed) hA).complex
    finite := (PointedFiniteGComplex.quot (X := Z.toPointed) hA).finite }

/-- The underlying pointed complex of a quotient. -/
theorem toPointed_quot (hA : Z.complex.IsSubcomplex A {Z.pt}) :
    (quot hA).toPointed = PointedFiniteGComplex.quot (X := Z.toPointed) hA := rfl

/-- The type of a point of a quotient is its type in the complex. -/
theorem hasType_quot_iff (hA : Z.complex.IsSubcomplex A {Z.pt}) {z : Z.space} (hz : z ∉ A)
    {c : ComponentClass G X} :
    (quot hA).HasType (Collapse.mk hA.toSubMulAction z) c ↔ Z.HasType z c :=
  Z.toComponentSpace.hasType_collapseSpace_iff (W := Z.space) hA.toSubMulAction hA.isClosed (𝟙 _)
    (fun w hw h => hw (by rw [show w = Z.pt from h]; exact hA.base_subset rfl))
    (fun _ _ _ h => h) hz

/-! ### Sums over cells -/

variable (Z) in
/-- The sum `∑ (-1)ⁿ w(type)` over the cells of a finite `π(X)`-complex. -/
def cellSum {M : Type v} [AddCommGroup M] (w : ComponentClass G X → M) : M :=
  ∑ᶠ p : Z.complex.Cells, (-1 : ℤ) ^ p.dim • w (Z.cellClass p)

omit [CompactSpace G] in
/-- Cell sums as finite sums. -/
theorem cellSum_eq_sum [Fintype Z.complex.Cells] {M : Type v} [AddCommGroup M]
    (w : ComponentClass G X → M) :
    Z.cellSum w = ∑ p : Z.complex.Cells, (-1 : ℤ) ^ p.dim • w (Z.cellClass p) := by
  rw [cellSum, finsum_eq_sum_of_fintype]

/-- The cells of a pointed subcomplex, with their dimensions and types. -/
theorem exists_cellsEquiv_sub (hA : Z.complex.IsSubcomplex A {Z.pt}) :
    ∃ e : (subcomplex hA).complex.Cells ≃ {p : Z.complex.Cells // p.openCell ⊆ A},
      ∀ p, (e p).1.dim = p.dim ∧ (e p).1.type = p.type ∧
        Z.cellClass (e p).1 = (subcomplex hA).cellClass p := by
  obtain ⟨e₁, he₁⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex
  obtain ⟨e₂, he₂⟩ := hA.exists_cellsEquiv
  refine ⟨e₁.trans e₂, fun p => ⟨(he₂ _).1.trans (he₁ p).1, (he₂ _).2.1.trans (he₁ p).2.1, ?_⟩⟩
  obtain ⟨z, hz⟩ := p.openCell_nonempty
  have h1 := (subcomplex hA).hasType_of_mem_openCell hz
  rw [hasType_sub_iff hA ((subcomplex hA).ne_pt_of_mem_openCell hz)] at h1
  have h2 : (z : hA.toSubMulAction).1 ∈ (e₂ (e₁ p)).1.openCell := by
    exact (((he₁ p).2.2).trans (he₂ (e₁ p)).2.2).subset ⟨z, hz, rfl⟩
  exact (Z.eq_cellClass h2 h1).symm

/-- The cells of a quotient, with their dimensions and types. -/
theorem exists_cellsEquiv_quot (hA : Z.complex.IsSubcomplex A {Z.pt}) :
    ∃ e : (quot hA).complex.Cells ≃ {p : Z.complex.Cells // p.openCell ⊆ Aᶜ},
      ∀ p, (e p).1.dim = p.dim ∧ (e p).1.type = p.type ∧
        Z.cellClass (e p).1 = (quot hA).cellClass p := by
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_quotient hA
  refine ⟨e, fun p => ⟨(he p).1, (he p).2.1, ?_⟩⟩
  obtain ⟨z, hz⟩ := (e p).1.openCell_nonempty
  have h1 := Z.hasType_of_mem_openCell hz
  rw [← hasType_quot_iff hA ((e p).2 hz)] at h1
  exact (quot hA).eq_cellClass ((he p).2.2.subset ⟨z, hz, rfl⟩) h1

/-- **Additivity of cell sums** for `A → Z → Z/A`. -/
theorem cellSum_eq_sub_add_quot (hA : Z.complex.IsSubcomplex A {Z.pt}) {M : Type v}
    [AddCommGroup M] (w : ComponentClass G X → M) :
    Z.cellSum w = (subcomplex hA).cellSum w + (quot hA).cellSum w := by
  obtain ⟨e₁, he₁⟩ := exists_cellsEquiv_sub hA
  obtain ⟨e₂, he₂⟩ := exists_cellsEquiv_quot hA
  have h1 : (subcomplex hA).cellSum w = ∑ᶠ p : {p : Z.complex.Cells // p.openCell ⊆ A},
      (-1 : ℤ) ^ p.1.dim • w (Z.cellClass p.1) :=
    finsum_eq_of_bijective e₁ e₁.bijective fun p => by rw [(he₁ p).1, (he₁ p).2.2]
  have h2 : (quot hA).cellSum w = ∑ᶠ p : {p : Z.complex.Cells // p.openCell ⊆ Aᶜ},
      (-1 : ℤ) ^ p.1.dim • w (Z.cellClass p.1) :=
    finsum_eq_of_bijective e₂ e₂.bijective fun p => by rw [(he₂ p).1, (he₂ p).2.2]
  have h3 : {p : Z.complex.Cells | p.openCell ⊆ Aᶜ} = {p | p.openCell ⊆ A}ᶜ := by
    ext p
    obtain ⟨x, hx⟩ := p.openCell_nonempty
    refine ⟨fun h h' => h hx (h' hx), fun h y hy hyE => h (hA.openCell_subset ⟨y, hy, hyE⟩)⟩
  rw [h1, h2, cellSum]
  rw [← finsum_mem_univ, ← union_compl_self {p : Z.complex.Cells | p.openCell ⊆ A},
    finsum_mem_union disjoint_compl_right (toFinite _) (toFinite _), ← h3]
  congr 1
  · exact (finsum_subtype_eq_finsum_cond (fun p : Z.complex.Cells => p.openCell ⊆ A)
      (f := fun p => (-1 : ℤ) ^ p.dim • w (Z.cellClass p))).symm
  · exact (finsum_subtype_eq_finsum_cond (fun p : Z.complex.Cells => p.openCell ⊆ Aᶜ)
      (f := fun p => (-1 : ℤ) ^ p.dim • w (Z.cellClass p))).symm

/-- The sum over the orbit types of the cells of a subcomplex `Z_S`. -/
theorem cellSum_sub_ofUpper {S : Set (ComponentClass G X)} (hS : IsUpperSet S) {M : Type v}
    [AddCommGroup M] (w : OrbitType G → M) :
    (PointedFiniteGComplex.sub (X := Z.toPointed) (Z.isSubcomplex_ofUpper hS)).cellSum w =
      Z.cellSum (S.indicator fun c => w c.orbitType) := by
  classical
  have hA := Z.isSubcomplex_ofUpper hS
  obtain ⟨e, he⟩ := exists_cellsEquiv_sub hA
  have h1 : ∀ p : Z.complex.Cells, p.openCell ⊆ {z | z = Z.pt ∨ ∃ c ∈ S, Z.HasType z c} ↔
      Z.cellClass p ∈ S := fun p => by
    refine ⟨fun h => ?_, fun h z hz => Or.inr ⟨_, h, Z.hasType_of_mem_openCell hz⟩⟩
    obtain ⟨z, hz⟩ := p.openCell_nonempty
    obtain ⟨c, hc, h⟩ := (h hz).resolve_left (Z.ne_pt_of_mem_openCell hz)
    exact Z.eq_cellClass hz h ▸ hc
  have h2 : (PointedFiniteGComplex.sub (X := Z.toPointed) hA).cellSum w =
      ∑ᶠ p : {p : Z.complex.Cells // p.openCell ⊆ {z | z = Z.pt ∨ ∃ c ∈ S, Z.HasType z c}},
        (-1 : ℤ) ^ p.1.dim • w p.1.type :=
    finsum_eq_of_bijective e e.bijective fun p => by
      rw [(he p).1, (he p).2.1]
      rfl
  rw [h2, cellSum, finsum_subtype_eq_finsum_cond (fun p : Z.complex.Cells => p.openCell ⊆ _)
    (f := fun p => (-1 : ℤ) ^ p.dim • w p.type)]
  refine finsum_congr fun p => ?_
  by_cases hp : Z.cellClass p ∈ S
  · rw [finsum_eq_if, ite_eq_left ((h1 p).2 hp), indicator_of_mem hp, orbitType_cellClass]
  · rw [finsum_eq_if, ite_eq_right fun h => hp ((h1 p).1 h), indicator_of_notMem hp, smul_zero]

end PointedComponentComplex

end TopComb
