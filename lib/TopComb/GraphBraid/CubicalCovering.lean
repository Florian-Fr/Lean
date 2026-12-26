module

public import TopComb.CubeComplexes.Chepoi
public import TopComb.CubeComplexes.FixedCube
public import TopComb.GraphBraid.PosetUniversalCover

/-!
# Coverings of cubical complexes

A monotone map `f : E → P` of posets is a covering of posets if every relation of `P` with one end
in the image of `f` lifts uniquely, for every lift of this end. If `P` is the poset of cells of a
cubical complex `K`, then `E` is the poset of cells of a cubical complex again, and this complex
has flag links if `K` has flag links. So coverings of cubical complexes are cubical complexes.

## Main definitions

* `TopComb.IsPosetCovering f`: the monotone map `f` is a covering of posets.
* `TopComb.CubeComplexes.CubicalComplex.covering`: the cubical complex of a covering of the poset
  of cells. Its vertices are the elements over the vertices.

## Main results

* `TopComb.CubeComplexes.CubicalComplex.coveringCellEquiv`: the poset of cells of the covering
  complex is the given poset.
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.covering`: **a covering of a cubical complex
  with flag links has flag links.**
* `TopComb.isPosetCovering_universalPoset`: the universal covering of a poset is a covering of
  posets.

## References

* M. R. Bridson, A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AbstractSimplicialComplex

namespace TopComb

/-! ### Coverings of posets -/

/-- A monotone map `f : E → P` is a **covering of posets** if every relation `p ≤ f e` and every
relation `f e ≤ p` lifts to a unique relation of `E` at `e`. -/
structure IsPosetCovering {E P : Type*} [PartialOrder E] [PartialOrder P] (f : E → P) : Prop where
  monotone : Monotone f
  /-- Relations below `f e` lift. -/
  exists_le : ∀ e p, p ≤ f e → ∃ e' ≤ e, f e' = p
  /-- Relations above `f e` lift. -/
  exists_ge : ∀ e p, f e ≤ p → ∃ e', e ≤ e' ∧ f e' = p
  /-- The lift of a relation below `f e` is unique. -/
  eq_of_le : ∀ {e e₁ e₂}, e₁ ≤ e → e₂ ≤ e → f e₁ = f e₂ → e₁ = e₂
  /-- The lift of a relation above `f e` is unique. -/
  eq_of_ge : ∀ {e e₁ e₂}, e ≤ e₁ → e ≤ e₂ → f e₁ = f e₂ → e₁ = e₂

namespace IsPosetCovering

variable {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- An element of a covering is minimal if and only if its image is minimal. -/
theorem isMin_iff {f : P → Q} (hf : IsPosetCovering f) {p : P} : IsMin p ↔ IsMin (f p) := by
  constructor
  · intro h q hq
    obtain ⟨p', hp', rfl⟩ := hf.exists_le p q hq
    exact hf.monotone (h hp')
  · intro h p' hp'
    have h1 := (h (hf.monotone hp')).antisymm (hf.monotone hp')
    exact (hf.eq_of_le hp' le_rfl h1.symm).ge

/-- Coverings of posets can be composed. -/
theorem comp {f : P → Q} {g : Q → R} (hg : IsPosetCovering g) (hf : IsPosetCovering f) :
    IsPosetCovering (g ∘ f) where
  monotone := hg.monotone.comp hf.monotone
  exists_le p r h := by
    obtain ⟨q, hq, rfl⟩ := hg.exists_le _ _ h
    obtain ⟨p', hp', rfl⟩ := hf.exists_le _ _ hq
    exact ⟨p', hp', rfl⟩
  exists_ge p r h := by
    obtain ⟨q, hq, rfl⟩ := hg.exists_ge _ _ h
    obtain ⟨p', hp', rfl⟩ := hf.exists_ge _ _ hq
    exact ⟨p', hp', rfl⟩
  eq_of_le h h' h'' := hf.eq_of_le h h' (hg.eq_of_le (hf.monotone h) (hf.monotone h') h'')
  eq_of_ge h h' h'' := hf.eq_of_ge h h' (hg.eq_of_ge (hf.monotone h) (hf.monotone h') h'')

/-- A monotone lift of a covering of posets to another covering is a covering. -/
theorem of_comp {f : P → Q} {g : Q → R} (hg : IsPosetCovering g) (hf : Monotone f)
    (h : IsPosetCovering (g ∘ f)) : IsPosetCovering f where
  monotone := hf
  exists_le p q hq := by
    obtain ⟨p', hp', h'⟩ := h.exists_le p (g q) (hg.monotone hq)
    exact ⟨p', hp', hg.eq_of_le (hf hp') hq h'⟩
  exists_ge p q hq := by
    obtain ⟨p', hp', h'⟩ := h.exists_ge p (g q) (hg.monotone hq)
    exact ⟨p', hp', hg.eq_of_ge (hf hp') hq h'⟩
  eq_of_le h₁ h₂ h₃ := h.eq_of_le h₁ h₂ (congrArg g h₃)
  eq_of_ge h₁ h₂ h₃ := h.eq_of_ge h₁ h₂ (congrArg g h₃)

/-- An isomorphism of posets is a covering. -/
theorem _root_.TopComb.isPosetCovering_orderIso (e : P ≃o Q) : IsPosetCovering e where
  monotone := e.monotone
  exists_le _ q h := ⟨e.symm q, e.symm_apply_le.2 h, e.apply_symm_apply q⟩
  exists_ge _ q h := ⟨e.symm q, e.le_symm_apply.2 h, e.apply_symm_apply q⟩
  eq_of_le _ _ h := e.injective h
  eq_of_ge _ _ h := e.injective h

end IsPosetCovering

/-- The universal covering of a poset is a covering of posets. -/
theorem isPosetCovering_universalPoset {P : Type*} [PartialOrder P] (p : P) :
    IsPosetCovering (ArrowPoset.base : UniversalPoset p → P) where
  monotone _ _ h := h.1
  exists_le := by
    rintro ⟨q, g⟩ r h
    refine ⟨⟨r, g ≫ edgeHom (isEdge_orderComplex_of_le h).symm⟩, ⟨h, ?_⟩, rfl⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (edgeHom_comp_symm _ _)).trans (Category.comp_id _))
  exists_ge := by
    rintro ⟨q, g⟩ r h
    exact ⟨⟨r, g ≫ edgeHom (isEdge_orderComplex_of_le h)⟩, ⟨h, rfl⟩, rfl⟩
  eq_of_le := by
    rintro ⟨q, g⟩ ⟨r, g₁⟩ ⟨_, g₂⟩ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ rfl
    congr 1
    exact (cancel_mono (edgeHom (isEdge_orderComplex_of_le h₁))).1 (h₁'.trans h₂'.symm)
  eq_of_ge := by
    rintro ⟨q, g⟩ ⟨r, g₁⟩ ⟨_, g₂⟩ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ rfl
    congr 1
    exact h₁'.symm.trans h₂'

/-- The inclusion of a set that is closed upwards and downwards is a covering of posets. -/
theorem isPosetCovering_subtypeVal {P : Type*} [PartialOrder P] {S : Set P} (hl : IsLowerSet S)
    (hu : IsUpperSet S) : IsPosetCovering (Subtype.val : S → P) where
  monotone _ _ h := h
  exists_le e p h := ⟨⟨p, hl h e.2⟩, h, rfl⟩
  exists_ge e p h := ⟨⟨p, hu h e.2⟩, h, rfl⟩
  eq_of_le _ _ h := Subtype.ext h
  eq_of_ge _ _ h := Subtype.ext h

namespace CubeComplexes.CubicalComplex

variable {V E : Type*} [PartialOrder E] {K : CubicalComplex V} {f : E → K.Cell}

/-! ### The vertices of a covering -/

/-- The vertices of a covering of a cubical complex: the elements over the vertices. -/
def CoveringVertex (f : E → K.Cell) : Type _ := {e : E // ∃ x, f e = K.vertexCell x}

namespace CoveringVertex

/-- The vertex below a vertex of a covering. -/
def base (v : CoveringVertex f) : V := v.2.choose

omit [PartialOrder E] in
theorem apply_eq (v : CoveringVertex f) : f v.1 = K.vertexCell v.base := v.2.choose_spec

omit [PartialOrder E] in
theorem apply_val (v : CoveringVertex f) : (f v.1).1 = {v.base} := congrArg Subtype.val v.apply_eq

omit [PartialOrder E] in
theorem base_eq_iff {v w : CoveringVertex f} : v.base = w.base ↔ f v.1 = f w.1 := by
  refine ⟨fun h => by rw [v.apply_eq, w.apply_eq, h], fun h => ?_⟩
  have := congrArg Subtype.val h
  rw [v.apply_val, w.apply_val] at this
  exact singleton_injective this

end CoveringVertex

/-- The vertices of an element `e` of a covering: the vertices below `e`. -/
def coveringCube (f : E → K.Cell) (e : E) : Set (CoveringVertex f) := {v | v.1 ≤ e}

theorem mem_coveringCube {e : E} {v : CoveringVertex f} : v ∈ coveringCube f e ↔ v.1 ≤ e := Iff.rfl

section

variable (hf : IsPosetCovering f)
include hf

theorem base_mem_of_le {v : CoveringVertex f} {e : E} (h : v.1 ≤ e) : v.base ∈ (f e).1 := by
  have h' : (f v.1).1 ⊆ (f e).1 := hf.monotone h
  rw [v.apply_val, singleton_subset_iff] at h'
  exact h'

theorem exists_le_base_eq {e : E} {x : V} (hx : x ∈ (f e).1) :
    ∃ v : CoveringVertex f, v.1 ≤ e ∧ v.base = x := by
  obtain ⟨e', he', h⟩ := hf.exists_le e (K.vertexCell x) (singleton_subset_iff.2 hx)
  refine ⟨⟨e', x, h⟩, he', ?_⟩
  exact (singleton_injective ((congrArg Subtype.val h).symm.trans
    (CoveringVertex.apply_val (f := f) ⟨e', x, h⟩))).symm

theorem eq_of_base_eq {e : E} {v w : CoveringVertex f} (hv : v.1 ≤ e) (hw : w.1 ≤ e)
    (h : v.base = w.base) : v = w :=
  Subtype.ext (hf.eq_of_le hv hw (CoveringVertex.base_eq_iff.1 h))

/-- Among the vertices of `e`, the vertices of a face `d` are the ones over the vertices of
`f d`. -/
theorem le_iff_base_mem {d e : E} (hde : d ≤ e) {v : CoveringVertex f} (hv : v.1 ≤ e) :
    v.1 ≤ d ↔ v.base ∈ (f d).1 := by
  refine ⟨base_mem_of_le hf, fun h => ?_⟩
  obtain ⟨w, hw, hwv⟩ := exists_le_base_eq hf h
  rw [← eq_of_base_eq hf (hw.trans hde) hv hwv]
  exact hw

theorem coveringCube_nonempty (e : E) : (coveringCube f e).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_of_mem (f e).2
  obtain ⟨v, hv, -⟩ := exists_le_base_eq hf hx
  exact ⟨v, hv⟩

theorem image_base_coveringCube (e : E) : CoveringVertex.base '' coveringCube f e = (f e).1 := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact base_mem_of_le hf hv
  · obtain ⟨v, hv, hvx⟩ := exists_le_base_eq hf hx
    exact ⟨v, hv, hvx⟩

/-- An element over `f d` with a vertex in common with `d` is `d`. -/
theorem eq_of_apply_eq {d d' : E} {v : CoveringVertex f} (hv : v.1 ≤ d) (hv' : v.1 ≤ d')
    (h : f d = f d') : d = d' := hf.eq_of_ge hv hv' h

theorem coveringCube_subset_iff {d e : E} : coveringCube f d ⊆ coveringCube f e ↔ d ≤ e := by
  refine ⟨fun h => ?_, fun h v hv => le_trans hv h⟩
  have hle : f d ≤ f e := by
    change (f d).1 ⊆ (f e).1
    rw [← image_base_coveringCube hf, ← image_base_coveringCube hf]
    exact image_mono h
  obtain ⟨d', hd', hdd⟩ := hf.exists_le e _ hle
  obtain ⟨v, hv⟩ := coveringCube_nonempty hf d
  have hv' : v.1 ≤ d' := by
    rw [le_iff_base_mem hf hd' (h hv), hdd]
    exact base_mem_of_le hf hv
  rwa [eq_of_apply_eq hf hv hv' hdd.symm]

theorem coveringCube_injective : Function.Injective (coveringCube f) := fun _ _ h =>
  ((coveringCube_subset_iff hf).1 h.subset).antisymm ((coveringCube_subset_iff hf).1 h.symm.subset)

theorem coveringCube_val (v : CoveringVertex f) : coveringCube f v.1 = {v} := by
  ext w
  refine ⟨fun hw => ?_, ?_⟩
  · refine eq_of_base_eq hf hw le_rfl ?_
    have := base_mem_of_le hf (show w.1 ≤ v.1 from hw)
    rwa [v.apply_val] at this
  · rintro rfl
    exact le_rfl

/-! ### The covering complex -/

/-- **A covering of a cubical complex.** The cubical complex of a covering `f : E → K.Cell` of the
poset of cells: the vertices are the elements over the vertices of `K`, and every element `e` of
`E` gives the cube of the vertices below `e`. -/
def covering : CubicalComplex (CoveringVertex f) where
  cubes := range (coveringCube f)
  singleton_mem v := ⟨v.1, coveringCube_val hf v⟩
  exists_param := by
    rintro _ ⟨e, rfl⟩
    obtain ⟨n, φ, hφ, hrange, hface⟩ := K.exists_param _ (f e).2
    have hmem : ∀ A, φ A ∈ (f e).1 := fun A => by rw [hrange]; exact mem_range_self A
    choose ψ hψ hbase using fun A => exists_le_base_eq hf (hmem A)
    have hψimage : ∀ d ≤ e, ∀ T : Set (Finset (Fin n)), (f d).1 = φ '' T →
        coveringCube f d = ψ '' T := by
      intro d hd T hT
      ext v
      constructor
      · intro hv
        have := base_mem_of_le hf (show v.1 ≤ d from hv)
        rw [hT] at this
        obtain ⟨A, hA, hAv⟩ := this
        exact ⟨A, hA, eq_of_base_eq hf (hψ A) (le_trans hv hd) ((hbase A).trans hAv)⟩
      · rintro ⟨A, hA, rfl⟩
        change (ψ A).1 ≤ d
        rw [le_iff_base_mem hf hd (hψ A), hbase, hT]
        exact mem_image_of_mem _ hA
    refine ⟨n, ψ, fun A B h => hφ ?_, ?_, fun D hD => ⟨?_, ?_⟩⟩
    · rw [← hbase, ← hbase, h]
    · rw [← image_univ]
      exact hψimage e le_rfl univ (by rw [hrange, image_univ])
    · rintro ⟨d, rfl⟩
      have hd := (coveringCube_subset_iff hf).1 hD
      obtain ⟨A, B, hAB, h⟩ := (hface _ (hf.monotone hd)).1 (f d).2
      exact ⟨A, B, hAB, hψimage d hd _ h⟩
    · rintro ⟨A, B, hAB, rfl⟩
      have hsub : φ '' Icc A B ⊆ (f e).1 := by
        rw [hrange]; exact image_subset_range _ _
      obtain ⟨d, hd, h⟩ := hf.exists_le e ⟨φ '' Icc A B, (hface _ hsub).2 ⟨A, B, hAB, rfl⟩⟩ hsub
      exact ⟨d, hψimage d hd _ (congrArg Subtype.val h)⟩
  inter_mem := by
    rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ ⟨v, hvd, hve⟩
    have hv : v.base ∈ (f d).1 ∩ (f e).1 := ⟨base_mem_of_le hf hvd, base_mem_of_le hf hve⟩
    let C : K.Cell := ⟨_, K.inter_mem _ (f d).2 _ (f e).2 ⟨_, hv⟩⟩
    obtain ⟨c, hc, hcC⟩ := hf.exists_le d C inter_subset_left
    obtain ⟨c', hc', hcC'⟩ := hf.exists_le e C inter_subset_right
    have hvc : v.1 ≤ c := (le_iff_base_mem hf hc hvd).2 (by rw [hcC]; exact hv)
    have hvc' : v.1 ≤ c' := (le_iff_base_mem hf hc' hve).2 (by rw [hcC']; exact hv)
    obtain rfl := eq_of_apply_eq hf hvc hvc' (hcC.trans hcC'.symm)
    refine ⟨c, ?_⟩
    ext w
    refine ⟨fun hw => ⟨le_trans hw hc, le_trans hw hc'⟩, fun hw => ?_⟩
    exact (le_iff_base_mem hf hc hw.1).2 (by
      rw [hcC]; exact ⟨base_mem_of_le hf hw.1, base_mem_of_le hf hw.2⟩)

/-- The poset of cells of a covering complex is the given poset. -/
def coveringCellEquiv : E ≃o (covering hf).Cell where
  toEquiv := Equiv.ofBijective (fun e => ⟨coveringCube f e, e, rfl⟩)
    ⟨fun _ _ h => coveringCube_injective hf (congrArg Subtype.val h), by
      rintro ⟨_, e, rfl⟩; exact ⟨e, rfl⟩⟩
  map_rel_iff' := coveringCube_subset_iff hf

theorem coveringCellEquiv_apply (e : E) : (coveringCellEquiv hf e).1 = coveringCube f e := rfl

theorem adj_covering_iff {v w : CoveringVertex f} : (covering hf).graph.Adj v w ↔
    v ≠ w ∧ ∃ e, coveringCube f e = {v, w} := Iff.rfl

theorem adj_base_of_adj {v w : CoveringVertex f} (h : (covering hf).graph.Adj v w) :
    K.graph.Adj v.base w.base := by
  obtain ⟨hne, e, he⟩ := h
  have hv : v.1 ≤ e := (he ▸ mem_insert v _ : v ∈ coveringCube f e)
  have hw : w.1 ≤ e := (he ▸ mem_insert_of_mem v rfl : w ∈ coveringCube f e)
  refine ⟨fun h => hne (eq_of_base_eq hf hv hw h), ?_⟩
  rw [← image_pair, ← he, image_base_coveringCube hf]
  exact (f e).2

/-- **A covering of a cubical complex with flag links has flag links.** -/
theorem HasFlagLinks.covering (hK : K.HasFlagLinks) : (covering hf).HasFlagLinks := by
  intro x N hN hadj hpair
  obtain ⟨C, hC, hxC, hNC⟩ := hK x.base (CoveringVertex.base '' N) (hN.image _)
    (by rintro _ ⟨y, hy, rfl⟩; exact adj_base_of_adj hf (hadj y hy)) (by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨e, rfl⟩, hx, hy, hz⟩ := hpair y hy z hz
      exact ⟨(f e).1, (f e).2, base_mem_of_le hf hx, base_mem_of_le hf hy, base_mem_of_le hf hz⟩)
  obtain ⟨e, hxe, he⟩ := hf.exists_ge x.1 ⟨C, hC⟩ (by
    change (f x.1).1 ⊆ C
    rw [x.apply_val]; exact singleton_subset_iff.2 hxC)
  refine ⟨_, ⟨e, rfl⟩, hxe, fun y hy => ?_⟩
  obtain ⟨-, d, hd⟩ := hadj y hy
  have hxd : x.1 ≤ d := (hd ▸ mem_insert x _ : x ∈ coveringCube f d)
  have hyd : y.1 ≤ d := (hd ▸ mem_insert_of_mem x rfl : y ∈ coveringCube f d)
  have hdC : f d ≤ ⟨C, hC⟩ := by
    change (f d).1 ⊆ C
    rw [← image_base_coveringCube hf, hd, image_pair]
    exact insert_subset hxC (singleton_subset_iff.2 (hNC (mem_image_of_mem _ hy)))
  obtain ⟨d', hdd', hd'⟩ := hf.exists_ge d _ hdC
  rw [← eq_of_apply_eq hf (hxd.trans hdd') hxe (hd'.trans he.symm)]
  exact hyd.trans hdd'

end

end CubeComplexes.CubicalComplex

end TopComb
