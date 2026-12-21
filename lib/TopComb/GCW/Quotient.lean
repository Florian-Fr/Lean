module

public import TopComb.GCW.Constructions
public import Mathlib.Algebra.Group.PUnit

/-!
# Quotients of relative `G`-CW complexes by subcomplexes

For an invariant subset `E` of a `G`-space `X` (a `SubMulAction`), `TopComb.Collapse E` is the
quotient `X/E` collapsing `E` to a point `pt` (with a new point if `E` is empty, as in tom Dieck's
convention `X/∅ = X⁺`), built as the adjunction space `pt ∪_E X`. It is a `G`-space, with
continuous action for locally compact `G`.

T. tom Dieck, *Transformation Groups*, II(1.11) and Exercise II.1.17.1: if `E` is a subcomplex of a
relative `G`-complex `(X, D)` with `D ⊆ E`, then `X/E` is a relative `G`-complex over the point,
whose skeleta are the images of the skeleta of `X` together with the point, and whose cells are the
cells of `X` outside `E` (`TopComb.RelGCWComplex.quotient`). For a `G`-complex `X` and a subcomplex
`A`, `TopComb.RelGCWComplex.ofPoint` applied to `quotient` then makes `X/A` a `G`-complex with
skeleta `X_n/A_n`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v

variable {G : Type v} {X : Type u} [Group G] [MulAction G X]

/-- The quotient `X/E` of a `G`-space by an invariant subset, collapsing `E` to a point. -/
def Collapse (E : SubMulAction G X) : Type u :=
  AdjunctionSpace (E : Set X) fun _ ↦ PUnit.unit.{u + 1}

namespace Collapse

variable (E : SubMulAction G X)

theorem isEquivariantGluing :
    AdjunctionSpace.IsEquivariantGluing G (E : Set X) fun _ ↦ PUnit.unit.{u + 1} :=
  ⟨fun g _ ha ↦ E.smul_mem g ha, fun _ _ ↦ rfl⟩

instance : MulAction G (Collapse E) := AdjunctionSpace.mulAction (isEquivariantGluing E)

/-- The quotient map `X → X/E`. -/
def mk (x : X) : Collapse E := AdjunctionSpace.inl x

/-- The base point `E/E` of `X/E`. -/
def pt : Collapse E := AdjunctionSpace.inr PUnit.unit

variable {E}

theorem mk_of_mem {x : X} (hx : x ∈ E) : mk E x = pt E :=
  AdjunctionSpace.inl_eq_inr_of_mem (f := fun _ ↦ PUnit.unit.{u + 1}) hx

theorem mk_eq_pt_iff {x : X} : mk E x = pt E ↔ x ∈ E := by
  refine ⟨fun h ↦ AdjunctionSpace.inl_mem_range_inr_iff.1 ⟨_, h.symm⟩, mk_of_mem⟩

theorem mk_eq_mk_iff {x x' : X} (hx : x ∉ E) : mk E x = mk E x' ↔ x = x' :=
  AdjunctionSpace.inl_eq_inl_iff hx

theorem mk_or_pt (z : Collapse E) : (∃ x, mk E x = z) ∨ z = pt E := by
  rcases AdjunctionSpace.inl_or_inr z with h | ⟨⟨⟩, rfl⟩
  exacts [.inl h, .inr rfl]

theorem smul_mk (g : G) (x : X) : g • mk E x = mk E (g • x) := rfl

theorem smul_pt (g : G) : g • pt E = pt E := rfl

variable [TopologicalSpace X]

variable (E) in
instance : TopologicalSpace (Collapse E) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace (E : Set X) fun _ ↦ PUnit.unit.{u + 1}))

theorem continuous_mk : Continuous (mk E) := AdjunctionSpace.continuous_inl

/-- A subset of `X/E` is closed when its preimage in `X` is. -/
theorem isClosed_iff {S : Set (Collapse E)} : IsClosed S ↔ IsClosed (mk E ⁻¹' S) := by
  refine AdjunctionSpace.isClosed_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  exact (Set.subsingleton_of_subsingleton).isClosed

variable (E) in
instance [TopologicalSpace G] [LocallyCompactSpace G] [ContinuousSMul G X] :
    ContinuousSMul G (Collapse E) := by
  have : ContinuousSMul G PUnit.{u + 1} := ⟨continuous_const⟩
  exact AdjunctionSpace.continuousSMul (isEquivariantGluing E)

end Collapse

namespace RelGCWComplex

variable [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] {D : Set X}
  (K : RelGCWComplex G (univ : Set X) D) {E : Set X}
  (hE : K.IsSubcomplex E D)

/-- A subcomplex as an invariant subset. -/
def IsSubcomplex.toSubMulAction : SubMulAction G X := ⟨E, fun g _ hx ↦ hE.smul_mem g _ hx⟩

variable {K}

/-- The skeleta of the quotient: the images of the skeleta of `X`, and the base point. -/
def quotientSkeletonLT (m : ℕ) : Set (Collapse hE.toSubMulAction) :=
  Collapse.mk _ '' K.skeletonLT m ∪ {Collapse.pt _}

/-- **tom Dieck II(1.11)** (and Exercise II.1.17.1, the case `E = D`). For a subcomplex `E ⊇ D`
of a relative `G`-complex `(X, D)`, the quotient `X/E` is a relative `G`-complex over its base
point, with skeleta `X_{n-1}/E_{n-1}` (the images of the skeleta, with the base point), and with
the cells of `X` not in `E`. -/
@[simps]
def quotient : RelGCWComplex G (univ : Set (Collapse hE.toSubMulAction))
    {Collapse.pt hE.toSubMulAction} where
  skeletonLT := quotientSkeletonLT hE
  skeletonLT_zero := by
    rw [quotientSkeletonLT, union_eq_right, K.skeletonLT_zero]
    rintro _ ⟨x, hx, rfl⟩
    exact Collapse.mk_of_mem (hE.base_subset hx)
  isGCellAttachment m := by
    let E' := hE.toSubMulAction
    let c := K.cells m
    have hEc : IsClosed E := hE.isClosed
    have hnotE : ∀ j, (c.openCell j ∩ E) = ∅ → ∀ (g : G) (x : CubeDisk m),
        ‖(x : Fin m → ℝ)‖ < 1 → g • c.charMap j x ∉ E := fun j hj g x hx h ↦
      (eq_empty_iff_forall_notMem.1 hj) _ ⟨c.smul_charMap_mem_openCell j g hx, h⟩
    refine GCellAttachment.isGCellAttachment
      { ι := {j : c.ι // c.openCell j ∩ E = ∅}
        isotropy := fun j ↦ c.isotropy j.1
        isClosed_isotropy := fun j ↦ c.isClosed_isotropy j.1
        charMap := fun j ↦ ⟨fun x ↦ Collapse.mk E' (c.charMap j.1 x),
          Collapse.continuous_mk.comp (c.charMap j.1).continuous⟩
        smul_charMap := fun j h hh x ↦ by
          change Collapse.mk E' (h • c.charMap j.1 x) = _
          rw [c.smul_charMap j.1 h hh]
          rfl
        subset := union_subset_union_left _ (image_mono (K.skeletonLT_subset_succ m))
        smul_mem_base := by
          rintro g _ (⟨x, hx, rfl⟩ | h)
          · exact .inl ⟨g • x, K.smul_mem_skeletonLT g hx, rfl⟩
          · rw [mem_singleton_iff.1 h]
            exact .inr rfl
        smul_charMap_mem := fun j g x ↦ .inl ⟨_, c.smul_charMap_mem j.1 g x, rfl⟩
        charMap_mem_base := fun j x hx ↦ .inl ⟨_, c.charMap_mem_base j.1 x hx, rfl⟩
        charMap_notMem_base := fun j x hx h ↦ by
          have hxE : c.charMap j.1 x ∉ E := by simpa using hnotE j.1 j.2 1 x hx
          rcases h with ⟨y, hy, hyx⟩ | h
          · change Collapse.mk E' y = Collapse.mk E' (c.charMap j.1 x) at hyx
            rw [eq_comm, Collapse.mk_eq_mk_iff hxE] at hyx
            exact c.charMap_notMem_base j.1 x hx (hyx ▸ hy)
          · exact hxE (Collapse.mk_eq_pt_iff.1 h)
        injective := fun {j j' g g' x x'} hx hx' h ↦ by
          change Collapse.mk E' (g • c.charMap j.1 x) = Collapse.mk E' (g' • c.charMap j'.1 x')
            at h
          rw [Collapse.mk_eq_mk_iff (hnotE j.1 j.2 g x hx)] at h
          obtain ⟨h1, h2, h3⟩ := c.injective hx hx' h
          exact ⟨Subtype.ext h1, h2, h3⟩
        exists_eq := fun z hz hz' ↦ by
          rcases hz with ⟨y, hy, rfl⟩ | hz
          · have hym : y ∉ K.skeletonLT m := fun h ↦ hz' (.inl ⟨y, h, rfl⟩)
            have hyE : y ∉ E := fun h ↦ hz' (.inr (Collapse.mk_of_mem h))
            obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy hym
            refine ⟨⟨j, ?_⟩, g, x, hx, rfl⟩
            by_contra hj
            exact hyE (hE.openCell_subset (nonempty_iff_ne_empty.2 hj)
              (c.smul_charMap_mem_openCell j g hx))
          · exact absurd (.inr hz) hz'
        isClosed_of := fun S hS hSb hcell ↦ by
          rw [Collapse.isClosed_iff]
          have hT1 : IsClosed (Collapse.mk E' ⁻¹' S ∩ K.skeletonLT (m + 1)) := by
            refine c.isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
            · have : Collapse.mk E' ⁻¹' S ∩ K.skeletonLT (m + 1) ∩ K.skeletonLT m =
                  Collapse.mk E' ⁻¹' (S ∩ quotientSkeletonLT hE m) ∩ K.skeletonLT m := by
                ext x
                simp only [mem_inter_iff, mem_preimage]
                exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, .inl ⟨x, h3, rfl⟩⟩, h3⟩,
                  fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, K.skeletonLT_subset_succ m h3⟩, h3⟩⟩
              rw [this]
              exact (hSb.preimage Collapse.continuous_mk).inter (K.isClosed_skeletonLT m)
            · by_cases hj : c.openCell j ∩ E = ∅
              · convert hcell ⟨j, hj⟩ using 1
                ext p
                simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, c.smul_charMap_mem j p.1 p.2⟩⟩
              · have hcl := hE.closedCell_subset m j (nonempty_iff_ne_empty.2 hj)
                by_cases hpt : Collapse.pt E' ∈ S
                · convert isClosed_univ using 1
                  ext p
                  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_univ, iff_true]
                  refine ⟨?_, c.smul_charMap_mem j p.1 p.2⟩
                  rw [Collapse.mk_of_mem (hcl ⟨p, rfl⟩)]
                  exact hpt
                · convert isClosed_empty using 1
                  ext p
                  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_empty_iff_false,
                    iff_false, not_and]
                  intro h
                  rw [Collapse.mk_of_mem (hcl ⟨p, rfl⟩)] at h
                  exact absurd h hpt
          have hTE : IsClosed (Collapse.mk E' ⁻¹' S ∩ E) := by
            by_cases hpt : Collapse.pt E' ∈ S
            · convert hEc using 1
              ext x
              refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
              change Collapse.mk E' x ∈ S
              rw [Collapse.mk_of_mem (E := E') h]
              exact hpt
            · convert isClosed_empty
              ext x
              simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
              intro h hx
              exact hpt (Collapse.mk_of_mem (E := E') hx ▸ h)
          have : Collapse.mk E' ⁻¹' S =
              (Collapse.mk E' ⁻¹' S ∩ K.skeletonLT (m + 1)) ∪ (Collapse.mk E' ⁻¹' S ∩ E) := by
            ext x
            refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (·.1) (·.1)⟩
            rcases hS hx with ⟨y, hy, hyx⟩ | h
            · by_cases hxE : x ∈ E
              · exact .inr ⟨hx, hxE⟩
              · have hxy := (Collapse.mk_eq_mk_iff hxE).1 hyx.symm
                refine .inl ⟨hx, ?_⟩
                rw [hxy]
                exact hy
            · exact .inr ⟨hx, Collapse.mk_eq_pt_iff.1 h⟩
          rw [this]
          exact hT1.union hTE }
  isClosed_base := by
    rw [Collapse.isClosed_iff]
    convert hE.isClosed using 1
    ext x
    exact Collapse.mk_eq_pt_iff
  iUnion_skeletonLT := by
    refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset (mem_univ x))
      exact ⟨m, .inl ⟨x, hm, rfl⟩⟩
    · exact ⟨0, .inr rfl⟩
  isClosed_of_inter S _ hSm := by
    rw [Collapse.isClosed_iff]
    refine K.isClosed_of_inter _ (subset_univ _) fun m ↦ ?_
    have : Collapse.mk _ ⁻¹' S ∩ K.skeletonLT m =
        Collapse.mk _ ⁻¹' (S ∩ quotientSkeletonLT hE m) ∩ K.skeletonLT m := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, .inl ⟨x, h2, rfl⟩⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [this]
    exact ((hSm m).preimage Collapse.continuous_mk).inter (K.isClosed_skeletonLT m)

end RelGCWComplex

end TopComb
