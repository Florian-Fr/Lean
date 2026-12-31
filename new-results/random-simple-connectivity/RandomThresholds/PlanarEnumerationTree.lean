import RandomThresholds.PlanarEnumerationLaminar
import RandomThresholds.EntropyCompression
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall

/-! Actual labelled rooted irreducible block tree using the same recursive
tree type as the entropy compression.  Attachment at a surviving face is
performed in the unique block containing it, not as an arbitrary split
certificate. -/

namespace RandomThresholds.PlanarEnumeration

open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb RandomThresholds.Pruning

variable {V : Type} [LinearOrder V]

/-- An actual irreducible labelled 2-sphere with a distinguished triangular
root face. Its vertex excess is the size used by the separator enumeration. -/
structure IrredBlock (V : Type) [LinearOrder V] where
  sphere : PC V
  root : Finset V
  sphere_isSphere : sphere.IsCombinatorialSphere 2
  root_mem : root ∈ sphere
  root_card : root.card = 3
  irreducible : ∀ t, ¬ MissingTriangle sphere t

abbrev BlockTree (V : Type) [LinearOrder V] :=
  SepTree (IrredBlock V) (Finset V)
abbrev BlockForest (V : Type) [LinearOrder V] :=
  SepForest (IrredBlock V) (Finset V)

noncomputable def IrredBlock.weight (b : IrredBlock V) : ℕ := b.sphere.vertices.ncard - 3

def treeRoot : BlockTree V → Finset V
  | .node b _ _ => b.root

noncomputable def faceIndicator (K : PC V) (f : Finset V) : ℕ := by
  classical
  exact if f ∈ K ∧ f.card = 3 then 1 else 0

noncomputable def missingIndicator (K : PC V) (f : Finset V) : ℕ := by
  classical
  exact if MissingTriangle K f then 1 else 0

mutual

noncomputable def treeFacetCount (f : Finset V) : BlockTree V → ℕ
  | .node b _ ch => faceIndicator b.sphere f + forestFacetCount f ch

noncomputable def forestFacetCount (f : Finset V) : BlockForest V → ℕ
  | .nil => 0
  | .cons _ t ch => treeFacetCount f t + forestFacetCount f ch

end

mutual

def treeExitCount (f : Finset V) : BlockTree V → ℕ
  | .node _ _ ch => forestExitCount f ch

def forestExitCount (f : Finset V) : BlockForest V → ℕ
  | .nil => 0
  | .cons x t ch => (if f = x then 1 else 0) + treeExitCount f t + forestExitCount f ch

end

mutual

def ValidTree : BlockTree V → Prop
  | .node b _ ch => ValidForest b ch

def ValidForest (b : IrredBlock V) : BlockForest V → Prop
  | .nil => True
  | .cons x t ch =>
    x ∈ b.sphere ∧ x.card = 3 ∧ x ≠ b.root ∧ treeRoot t = x ∧
      ValidTree t ∧ ValidForest b ch

end

/-- Exact data preserved by attachment, including the count of every
individual labelled triangle. -/
structure AttachedSummary (f : Finset V) (child old new : BlockTree V) : Prop where
  root : treeRoot new = treeRoot old
  valid : ValidTree new
  size : new.totalSize IrredBlock.weight =
    old.totalSize IrredBlock.weight + child.totalSize IrredBlock.weight
  facets : ∀ q, treeFacetCount q new = treeFacetCount q old + treeFacetCount q child
  exits : ∀ q, treeExitCount q new =
    treeExitCount q old + treeExitCount q child + if q = f then 1 else 0

structure AttachedForestSummary (b : IrredBlock V) (f : Finset V)
    (child : BlockTree V) (old new : BlockForest V) : Prop where
  valid : ValidForest b new
  size : new.totalSize IrredBlock.weight =
    old.totalSize IrredBlock.weight + child.totalSize IrredBlock.weight
  facets : ∀ q, forestFacetCount q new = forestFacetCount q old + treeFacetCount q child
  exits : ∀ q, forestExitCount q new =
    forestExitCount q old + treeExitCount q child + if q = f then 1 else 0

mutual

/-- Attach a new rooted component at a surviving nonroot facet of an
actual block tree. The target is not already an exit, so it can be used
as a new child slot. -/
theorem attach_tree (f : Finset V) (child : BlockTree V)
    (hchild : ValidTree child) (hroot : treeRoot child = f)
    (old : BlockTree V) (hv : ValidTree old) (hnroot : treeRoot old ≠ f)
    (hexit : treeExitCount f old = 0) (hfacet : 0 < treeFacetCount f old) :
    ∃ new, AttachedSummary f child old new := by
  classical
  cases old with
  | node b m ch =>
    by_cases hb : f ∈ b.sphere ∧ f.card = 3
    · refine ⟨.node b m (.cons f child ch),⟨rfl,?_,?_,?_,?_⟩⟩
      · exact ⟨hb.1,hb.2,hnroot.symm,hroot,hchild,hv⟩
      · simp only [SepTree.totalSize,SepForest.totalSize]; omega
      · intro q
        simp only [treeFacetCount,forestFacetCount]; omega
      · intro q
        simp only [treeExitCount,forestExitCount]; omega
    · have hzero : faceIndicator b.sphere f = 0 := by simp [faceIndicator,hb]
      have hpos : 0 < forestFacetCount f ch := by
        change 0 < faceIndicator b.sphere f + forestFacetCount f ch at hfacet
        omega
      obtain ⟨ch',hs⟩ := attach_forest f child hchild hroot b ch hv hexit hpos
      refine ⟨.node b m ch',⟨rfl,hs.valid,?_,?_,?_⟩⟩
      · simp only [SepTree.totalSize,hs.size]; omega
      · intro q; simp only [treeFacetCount,hs.facets]; omega
      · intro q; exact hs.exits q

theorem attach_forest (f : Finset V) (child : BlockTree V)
    (hchild : ValidTree child) (hroot : treeRoot child = f)
    (b : IrredBlock V) (old : BlockForest V) (hv : ValidForest b old)
    (hexit : forestExitCount f old = 0) (hfacet : 0 < forestFacetCount f old) :
    ∃ new, AttachedForestSummary b f child old new := by
  classical
  cases old with
  | nil => exact False.elim (Nat.not_lt_zero _ hfacet)
  | cons x t ch =>
    have hx : f ≠ x := by
      intro he
      change (if f=x then 1 else 0) + treeExitCount f t + forestExitCount f ch = 0 at hexit
      rw [ite_eq_left he] at hexit
      omega
    have ht0 : treeExitCount f t = 0 := by
      change (if f=x then 1 else 0) + treeExitCount f t + forestExitCount f ch = 0 at hexit
      omega
    have hch0 : forestExitCount f ch = 0 := by
      change (if f=x then 1 else 0) + treeExitCount f t + forestExitCount f ch = 0 at hexit
      omega
    change x ∈ b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot t=x ∧
      ValidTree t ∧ ValidForest b ch at hv
    obtain ⟨hxmem,hxcard,hxroot,htr,hvt,hvc⟩ := hv
    by_cases hpos : 0 < treeFacetCount f t
    · obtain ⟨t',hs⟩ := attach_tree f child hchild hroot t hvt
        (fun he => hx (he.symm.trans htr)) ht0 hpos
      refine ⟨.cons x t' ch,⟨⟨hxmem,hxcard,hxroot,hs.root.trans htr,hs.valid,hvc⟩,?_,?_,?_⟩⟩
      · simp only [SepForest.totalSize,hs.size]; omega
      · intro q; simp only [forestFacetCount,hs.facets]; omega
      · intro q; simp only [forestExitCount,hs.exits]; omega
    · have hcpos : 0 < forestFacetCount f ch := by
        change 0 < treeFacetCount f t + forestFacetCount f ch at hfacet
        omega
      obtain ⟨ch',hs⟩ := attach_forest f child hchild hroot b ch hvc hch0 hcpos
      refine ⟨.cons x t ch',⟨⟨hxmem,hxcard,hxroot,htr,hvt,hs.valid⟩,?_,?_,?_⟩⟩
      · simp only [SepForest.totalSize,hs.size]; omega
      · intro q; simp only [forestFacetCount,hs.facets]; omega
      · intro q; simp only [forestExitCount,hs.exits]; omega

end

#print axioms attach_tree



variable [Finite V]

/-- Actual finite set of missing triangular faces. -/
def missingSet (K : PC V) : Set (Finset V) := {f | MissingTriangle K f}

noncomputable def missingCount (K : PC V) : ℕ := (missingSet K).ncard

theorem split_missing_count {S : PC V} {t : Finset V} (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) :
    missingCount S = 1 + missingCount (C.cappedSide 0) + missingCount (C.cappedSide 1) := by
  classical
  have he : missingSet S = {t} ∪ (missingSet (C.cappedSide 0) ∪ missingSet (C.cappedSide 1)) := by
    ext f
    exact missing_partition C hS h
  have ht0 : t ∉ missingSet (C.cappedSide 0) := fun hm =>
    (missing_side_to_sphere C hS h 0 hm).2 rfl
  have ht1 : t ∉ missingSet (C.cappedSide 1) := fun hm =>
    (missing_side_to_sphere C hS h 1 hm).2 rfl
  have hd : Disjoint (missingSet (C.cappedSide 0)) (missingSet (C.cappedSide 1)) :=
    Set.disjoint_left.mpr (fun f h0 h1 => missing_partition_disjoint C hS h ⟨h0,h1⟩)
  have hdt : Disjoint ({t} : Set (Finset V))
      (missingSet (C.cappedSide 0) ∪ missingSet (C.cappedSide 1)) := by
    rw [Set.disjoint_singleton_left]
    exact fun hmem => hmem.elim ht0 ht1
  unfold missingCount
  rw [he,Set.ncard_union_eq hdt,Set.ncard_union_eq hd,Set.ncard_singleton]
  omega

omit [Finite V] in theorem split_missing_indicator {S : PC V} {t : Finset V}
    (C : TriangleColoring S t) (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) (f : Finset V) :
    missingIndicator S f = missingIndicator (C.cappedSide 0) f +
      missingIndicator (C.cappedSide 1) f + (if f=t then 1 else 0) := by
  classical
  have hp := missing_partition (u := f) C hS h
  have hd := missing_partition_disjoint (u := f) C hS h
  unfold missingIndicator
  by_cases he : f=t
  · subst f
    have hn0 : ¬ MissingTriangle (C.cappedSide 0) t := fun hm =>
      (missing_side_to_sphere C hS h 0 hm).2 rfl
    have hn1 : ¬ MissingTriangle (C.cappedSide 1) t := fun hm =>
      (missing_side_to_sphere C hS h 1 hm).2 rfl
    simp [h,hn0,hn1]
  · by_cases h0 : MissingTriangle (C.cappedSide 0) f
    · have h1 : ¬ MissingTriangle (C.cappedSide 1) f := fun hm => hd ⟨h0,hm⟩
      have hs := hp.mpr (Or.inr (Or.inl h0))
      simp [he,h0,h1,hs]
    · by_cases h1 : MissingTriangle (C.cappedSide 1) f
      · have hs := hp.mpr (Or.inr (Or.inr h1))
        simp [he,h0,h1,hs]
      · have hs : ¬ MissingTriangle S f := fun hm =>
          (hp.mp hm).elim he (fun hh => hh.elim h0 h1)
        simp [he,h0,h1,hs]

omit [Finite V] in theorem split_face_indicator {S : PC V} {t : Finset V}
    (C : TriangleColoring S t) (_hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) (f : Finset V) :
    faceIndicator (C.cappedSide 0) f + faceIndicator (C.cappedSide 1) f =
      faceIndicator S f + 2 * (if f=t then 1 else 0) := by
  classical
  have ht := h.1
  unfold faceIndicator
  by_cases he : f=t
  · subst f
    have h0 := (cappedSide_facet_iff C 0 ht ht).mpr (Or.inr rfl)
    have h1 := (cappedSide_facet_iff C 1 ht ht).mpr (Or.inr rfl)
    simp [h0,h1,h.2.2,ht]
  · by_cases hc : f.card = 3
    · by_cases hs : f ∈ S
      · rcases zmod2_one_or_zero (C.color f) with hzero | hone
        · have h0 := (cappedSide_facet_iff C 0 ht hc).mpr (Or.inl ⟨hs,hzero⟩)
          have h1 : f ∉ C.cappedSide 1 := by
            rw [cappedSide_facet_iff C 1 ht hc]
            simp [he,hzero]
          simp [he,hc,hs,h0,h1]
        · have h1 := (cappedSide_facet_iff C 1 ht hc).mpr (Or.inl ⟨hs,hone⟩)
          have h0 : f ∉ C.cappedSide 0 := by
            rw [cappedSide_facet_iff C 0 ht hc]
            simp [he,hone]
          simp [he,hc,hs,h0,h1]
      · have h0 : f ∉ C.cappedSide 0 := by
          rw [cappedSide_facet_iff C 0 ht hc]
          simp [he,hs]
        have h1 : f ∉ C.cappedSide 1 := by
          rw [cappedSide_facet_iff C 1 ht hc]
          simp [he,hs]
        simp [he,hc,hs,h0,h1]
    · simp [he,hc]

theorem split_vertex_excess {S : PC V} {t : Finset V}
    (C : TriangleColoring S t) (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) :
    S.vertices.ncard - 3 =
      ((C.cappedSide 0).vertices.ncard - 3) + ((C.cappedSide 1).vertices.ncard - 3) := by
  let P : CappedPair t := ⟨C.cappedSide 0,C.cappedSide 1,
    (cappedSide_spheres C hS h).1,(cappedSide_spheres C hS h).2,
    cappedSide_intersection C hS h⟩
  have he : (graftTriangle h.1 P).sphere = S := by
    change sdiffFacets (C.cappedSide 0) (PreAbstractSimplicialComplex.simplex t) 2 ⊔
      sdiffFacets (C.cappedSide 1) (PreAbstractSimplicialComplex.simplex t) 2 = S
    rw [erase_cappedSide C hS h,erase_cappedSide C hS h,side_union C hS]
  have hv := graft_excess_add h.1 P
  rw [he] at hv
  exact hv

/-- Full rooted block encoding: actual block labels are irreducible spheres,
the original rooted face belongs to the root block, every original facet
occurs exactly once and every missing separator occurs exactly twice. The
global exit count is exactly the indicator of missing triangular faces, so
no exit is reused. -/
structure Represents (S : PC V) (r : Finset V) (T : BlockTree V) : Prop where
  root : treeRoot T = r
  valid : ValidTree T
  size : T.totalSize IrredBlock.weight = S.vertices.ncard - 3
  facets : ∀ f, treeFacetCount f T = faceIndicator S f + 2 * missingIndicator S f
  exits : ∀ f, treeExitCount f T = missingIndicator S f

/-- Recursive separation, rooted at any actual triangular face. Attaching
a child at the unique surviving marked face is implemented in attach_tree,
not stipulated by the representation. -/
theorem exists_blockTree (S : PC V) (hS : S.IsCombinatorialSphere 2)
    (r : Finset V) (hr : r ∈ S) (hr3 : r.card = 3) :
    ∃ T : BlockTree V, Represents S r T := by
  classical
  by_cases hno : ∀ t, ¬ MissingTriangle S t
  · let b : IrredBlock V := ⟨S,r,hS,hr,hr3,hno⟩
    let T : BlockTree V := SepTree.node b false SepForest.nil
    refine ⟨T,⟨rfl,by trivial,?_,?_,?_⟩⟩
    · simp [T,b,SepTree.totalSize,SepForest.totalSize,IrredBlock.weight]
    · intro f
      simp [T,b,treeFacetCount,forestFacetCount,missingIndicator,hno f]
    · intro f
      simp [T,treeExitCount,forestExitCount,missingIndicator,hno f]
  · push Not at hno
    obtain ⟨t,ht⟩ := hno
    let C₀ := triangleColoringOfSphere hS ht
    let C := C₀.shift (C₀.color r)
    have hroot : C.color r = 0 := shifted_root_zero C₀ r
    have hc := cappedSide_spheres C hS ht
    have hr0 : r ∈ C.cappedSide 0 := (cappedSide_facet_iff C 0 ht.1 hr3).mpr
      (Or.inl ⟨hr,hroot⟩)
    have ht1 : t ∈ C.cappedSide 1 := (cappedSide_facet_iff C 1 ht.1 ht.1).mpr (Or.inr rfl)
    have hcount := split_missing_count C hS ht
    obtain ⟨T0,hT0⟩ := exists_blockTree (C.cappedSide 0) hc.1 r hr0 hr3
    obtain ⟨T1,hT1⟩ := exists_blockTree (C.cappedSide 1) hc.2 t ht1 ht.1
    have hrootne : treeRoot T0 ≠ t := by
      rw [hT0.root]
      exact fun he => ht.2.2 (he ▸ hr)
    have ht0 : t ∈ C.cappedSide 0 := (cappedSide_facet_iff C 0 ht.1 ht.1).mpr (Or.inr rfl)
    have hm0 : ¬ MissingTriangle (C.cappedSide 0) t := fun hm => hm.2.2 ht0
    have he0 : treeExitCount t T0 = 0 := by
      rw [hT0.exits]
      simp [missingIndicator,hm0]
    have hf0 : 0 < treeFacetCount t T0 := by
      rw [hT0.facets]
      simp [faceIndicator,missingIndicator,ht0,ht.1,hm0]
    obtain ⟨T,hT⟩ := attach_tree t T1 hT1.valid hT1.root T0 hT0.valid hrootne he0 hf0
    refine ⟨T,⟨hT.root.trans hT0.root,hT.valid,?_,?_,?_⟩⟩
    · rw [hT.size,hT0.size,hT1.size,split_vertex_excess C hS ht]
    · intro f
      rw [hT.facets,hT0.facets,hT1.facets]
      have hf := split_face_indicator C hS ht f
      have hm := split_missing_indicator C hS ht f
      omega
    · intro f
      rw [hT.exits,hT0.exits,hT1.exits,split_missing_indicator C hS ht]
termination_by missingCount S
decreasing_by
  all_goals dsimp [C,C₀] at hcount
  all_goals omega

structure RootedSphere (V : Type) [LinearOrder V] where
  sphere : PC V
  root : Finset V
  isSphere : sphere.IsCombinatorialSphere 2
  root_mem : root ∈ sphere
  root_card : root.card = 3

noncomputable def decompose (S : RootedSphere V) : BlockTree V :=
  Classical.choose (exists_blockTree S.sphere S.isSphere S.root S.root_mem S.root_card)

theorem decompose_represents (S : RootedSphere V) : Represents S.sphere S.root (decompose S) :=
  Classical.choose_spec (exists_blockTree S.sphere S.isSphere S.root S.root_mem S.root_card)

omit [Finite V] in
/-- The original sphere's triangular facets are recovered by the parity of
block multiplicity. Thus the labelled block tree encoding is injective. -/
theorem represented_facet_parity {S : PC V} {r : Finset V} {T : BlockTree V}
    (h : Represents S r T) (f : Finset V) (hc : f.card = 3) :
    f ∈ S ↔ treeFacetCount f T % 2 = 1 := by
  classical
  rw [h.facets]
  by_cases hf : f ∈ S <;> simp [faceIndicator,hf,hc,Nat.add_mod]

theorem decompose_injective : Function.Injective (decompose : RootedSphere V → BlockTree V) := by
  intro S U he
  have hS := decompose_represents S
  have hU := decompose_represents U
  have hroot : S.root = U.root := hS.root.symm.trans ((congrArg treeRoot he).trans hU.root)
  have hK : S.sphere = U.sphere := by
    apply S.isSphere.isPure.eq_of_facets_iff U.isSphere.isPure
    intro f hc
    have hc3 : f.card=3 := by omega
    rw [represented_facet_parity hS f hc3,represented_facet_parity hU f hc3,he]
  cases S
  cases U
  cases hK
  cases hroot
  rfl

#print axioms exists_blockTree
#print axioms decompose_represents
#print axioms decompose_injective

end RandomThresholds.PlanarEnumeration
