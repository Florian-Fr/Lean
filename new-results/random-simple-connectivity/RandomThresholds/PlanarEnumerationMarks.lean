import RandomThresholds.PlanarEnumerationTree
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall

namespace RandomThresholds.PlanarEnumeration

open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning

variable {V : Type} [LinearOrder V]

/-- Mark a block precisely when it contains an original marked triangular
face (the geometry of which faces are marked is a separate theorem). -/
noncomputable def blockMarked (M : Finset (Finset V)) (b : IrredBlock V) : Bool := by
  classical
  exact decide (∃ f ∈ M, f ∈ b.sphere ∧ f.card = 3)

mutual

noncomputable def markTree (M : Finset (Finset V)) : BlockTree V → BlockTree V
  | .node b _ ch => .node b (blockMarked M b) (markForest M ch)
noncomputable def markForest (M : Finset (Finset V)) : BlockForest V → BlockForest V
  | .nil => .nil
  | .cons x t ch => .cons x (markTree M t) (markForest M ch)

end

mutual

theorem mark_preserves_tree (M : Finset (Finset V)) (T : BlockTree V) (h : ValidTree T) :
    treeRoot (markTree M T) = treeRoot T ∧ ValidTree (markTree M T) ∧
      (markTree M T).totalSize IrredBlock.weight = T.totalSize IrredBlock.weight ∧
      (∀ q, treeFacetCount q (markTree M T) = treeFacetCount q T) ∧
      (∀ q, treeExitCount q (markTree M T) = treeExitCount q T) := by
  cases T with
  | node b m ch =>
    obtain ⟨hv,hs,hf,he⟩ := mark_preserves_forest M b ch h
    refine ⟨rfl,hv,?_,?_,?_⟩
    · simp [markTree,SepTree.totalSize,hs]
    · intro q; simp [markTree,treeFacetCount,hf q]
    · intro q; exact he q

theorem mark_preserves_forest (M : Finset (Finset V)) (b : IrredBlock V)
    (ch : BlockForest V) (h : ValidForest b ch) :
    ValidForest b (markForest M ch) ∧
      (markForest M ch).totalSize IrredBlock.weight = ch.totalSize IrredBlock.weight ∧
      (∀ q, forestFacetCount q (markForest M ch) = forestFacetCount q ch) ∧
      (∀ q, forestExitCount q (markForest M ch) = forestExitCount q ch) := by
  cases ch with
  | nil => simp [markForest,ValidForest,SepForest.totalSize,forestFacetCount,forestExitCount]
  | cons x T ch =>
    change x ∈ b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at h
    obtain ⟨hx,hc,hne,hr,ht,hch⟩ := h
    obtain ⟨hrt,hvt,hst,hft,het⟩ := mark_preserves_tree M T ht
    obtain ⟨hvc,hsc,hfc,hec⟩ := mark_preserves_forest M b ch hch
    refine ⟨⟨hx,hc,hne,hrt.trans hr,hvt,hvc⟩,?_,?_,?_⟩
    · simp [markForest,SepForest.totalSize,hst,hsc]
    · intro q; simp [markForest,forestFacetCount,hft q,hfc q]
    · intro q; simp [markForest,forestExitCount,het q,hec q]

end

theorem block_mark_le_sum (M : Finset (Finset V)) (b : IrredBlock V) :
    (if blockMarked M b then 1 else 0) ≤ ∑ f ∈ M, faceIndicator b.sphere f := by
  classical
  by_cases h : ∃ f ∈ M, f ∈ b.sphere ∧ f.card=3
  · obtain ⟨f,hf,hF⟩ := h
    have h1 : faceIndicator b.sphere f=1 := by simp [faceIndicator,hF]
    have hs := Finset.single_le_sum (s := M) (f := faceIndicator b.sphere)
      (fun x _ => Nat.zero_le _) hf
    apply le_trans _ hs
    rw [h1]
    split_ifs <;> decide
  · simp [blockMarked,h]

mutual

theorem tree_marks_le_sum (M : Finset (Finset V)) (T : BlockTree V) :
    (markTree M T).markCount ≤ ∑ f ∈ M, treeFacetCount f T := by
  classical
  cases T with
  | node b m ch =>
    simp only [markTree,SepTree.markCount,treeFacetCount,Finset.sum_add_distrib]
    exact Nat.add_le_add (block_mark_le_sum M b) (forest_marks_le_sum M ch)

theorem forest_marks_le_sum (M : Finset (Finset V)) (ch : BlockForest V) :
    (markForest M ch).markCount ≤ ∑ f ∈ M, forestFacetCount f ch := by
  classical
  cases ch with
  | nil => simp [markForest,SepForest.markCount,forestFacetCount]
  | cons x t ch =>
    simp only [markForest,SepForest.markCount,forestFacetCount,Finset.sum_add_distrib]
    exact Nat.add_le_add (tree_marks_le_sum M t) (forest_marks_le_sum M ch)

end

theorem markTree_represents {S : PC V} {r : Finset V} {T : BlockTree V}
    (M : Finset (Finset V)) (h : Represents S r T) : Represents S r (markTree M T) := by
  obtain ⟨hr,hv,hs,hf,he⟩ := mark_preserves_tree M T h.valid
  exact ⟨hr.trans h.root,hv,hs.trans h.size,fun q => (hf q).trans (h.facets q),
    fun q => (he q).trans (h.exits q)⟩

/-- The actual geometric mark transfer: #marked blocks ≤ #marked original
facets, because each original triangular face occurs in exactly one block. -/
theorem represented_mark_budget {S : PC V} {r : Finset V} {T : BlockTree V}
    (M : Finset (Finset V)) (h : Represents S r T)
    (hM : ∀ f ∈ M, f ∈ S ∧ f.card=3) : (markTree M T).markCount ≤ M.card := by
  classical
  have hsum := tree_marks_le_sum M T
  have he : ∑ f ∈ M, treeFacetCount f T = ∑ _f ∈ M, (1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro f hf
    obtain ⟨hF,hc⟩ := hM f hf
    have hn : ¬ MissingTriangle S f := fun hh => hh.2.2 hF
    rw [h.facets]
    simp [faceIndicator,missingIndicator,hF,hc,hn]
  rw [he,Finset.sum_const,smul_eq_mul,mul_one] at hsum
  exact hsum

mutual

/-- Every leaf block contains a prescribed marked original triangle. -/
def LeavesHit (M : Finset (Finset V)) : BlockTree V → Prop
  | .node b _ .nil => ∃ f ∈ M, f ∈ b.sphere ∧ f.card = 3
  | .node _ _ (.cons _ t ch) => LeavesHit M t ∧ ForestLeavesHit M ch
def ForestLeavesHit (M : Finset (Finset V)) : BlockForest V → Prop
  | .nil => True
  | .cons _ t ch => LeavesHit M t ∧ ForestLeavesHit M ch

end

mutual

theorem leavesHit_marked (M : Finset (Finset V)) (T : BlockTree V)
    (h : LeavesHit M T) : (markTree M T).leavesMarked := by
  classical
  cases T with
  | node b m ch =>
    cases ch with
    | nil => simpa [LeavesHit,markTree,markForest,blockMarked,SepTree.leavesMarked,SepForest.childCount,SepForest.leavesMarked] using h
    | cons x t ch =>
      exact ⟨Or.inr (by simp [markForest,SepForest.childCount]),
        leavesHit_marked M t h.1,forestLeavesHit_marked M ch h.2⟩

theorem forestLeavesHit_marked (M : Finset (Finset V)) (ch : BlockForest V)
    (h : ForestLeavesHit M ch) : (markForest M ch).leavesMarked := by
  cases ch with
  | nil => trivial
  | cons x t ch => exact ⟨leavesHit_marked M t h.1,forestLeavesHit_marked M ch h.2⟩

end

#print axioms markTree_represents
#print axioms represented_mark_budget
#print axioms leavesHit_marked



def rootIndicator (b : IrredBlock V) (f : Finset V) : ℕ := if f=b.root then 1 else 0

def localSlotCount (f : Finset V) : BlockForest V → ℕ
  | .nil => 0
  | .cons x _ ch => (if f=x then 1 else 0) + localSlotCount f ch

theorem localSlot_le_exits (f : Finset V) (ch : BlockForest V) :
    localSlotCount f ch ≤ forestExitCount f ch := by
  cases ch with
  | nil => rfl
  | cons x T ch =>
    have ih := localSlot_le_exits f ch
    simp only [localSlotCount,forestExitCount]
    omega

theorem localSlot_pos_valid {b : IrredBlock V} {f : Finset V} {ch : BlockForest V}
    (h : ValidForest b ch) (hp : 0 < localSlotCount f ch) :
    f ∈ b.sphere ∧ f.card=3 ∧ f≠b.root := by
  cases ch with
  | nil => exact False.elim (Nat.not_lt_zero _ hp)
  | cons x T ch =>
    change x ∈ b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at h
    by_cases he : f=x
    · subst f
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · have hp' : 0 < localSlotCount f ch := by simpa [localSlotCount,he] using hp
      exact localSlot_pos_valid h.2.2.2.2.2 hp'

theorem occupied_slot_le_face (b : IrredBlock V) (f : Finset V) (ch : BlockForest V)
    (hv : ValidForest b ch) (he : forestExitCount f ch ≤ 1) :
    rootIndicator b f + localSlotCount f ch ≤ faceIndicator b.sphere f := by
  classical
  have hslot := (localSlot_le_exits f ch).trans he
  by_cases hz : localSlotCount f ch = 0
  · rw [hz,add_zero]
    by_cases hr : f=b.root
    · subst f; simp [rootIndicator,faceIndicator,b.root_mem,b.root_card]
    · simp [rootIndicator,hr]
  · have hp : 0 < localSlotCount f ch := Nat.pos_of_ne_zero hz
    obtain ⟨hm,hc,hn⟩ := localSlot_pos_valid hv hp
    simpa [rootIndicator,hn,faceIndicator,hm,hc] using hslot

mutual

/-- Faces of the block not used by its incoming root or outgoing slots. -/
noncomputable def treeFreeCount (f : Finset V) : BlockTree V → ℕ
  | .node b _ ch =>
    (faceIndicator b.sphere f - (rootIndicator b f + localSlotCount f ch)) + forestFreeCount f ch

noncomputable def forestFreeCount (f : Finset V) : BlockForest V → ℕ
  | .nil => 0
  | .cons _ T ch => treeFreeCount f T + forestFreeCount f ch

end

mutual

theorem tree_facet_account (f : Finset V) (T : BlockTree V)
    (hv : ValidTree T) (he : treeExitCount f T ≤ 1) :
    treeFacetCount f T =
      treeFreeCount f T + (if f=treeRoot T then 1 else 0) + 2 * treeExitCount f T := by
  cases T with
  | node b m ch =>
    have hl := occupied_slot_le_face b f ch hv he
    have hh := forest_facet_account f b ch hv he
    change faceIndicator b.sphere f + forestFacetCount f ch =
      (faceIndicator b.sphere f - (rootIndicator b f + localSlotCount f ch)) +
      forestFreeCount f ch + rootIndicator b f + 2*forestExitCount f ch
    omega

theorem forest_facet_account (f : Finset V) (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch) (he : forestExitCount f ch ≤ 1) :
    forestFacetCount f ch + localSlotCount f ch =
      forestFreeCount f ch + 2*forestExitCount f ch := by
  cases ch with
  | nil => simp [forestFacetCount,localSlotCount,forestFreeCount,forestExitCount]
  | cons x T ch =>
    change x ∈ b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨_,_,_,hr,hT,hch⟩ := hv
    change (if f=x then 1 else 0) + treeExitCount f T + forestExitCount f ch ≤ 1 at he
    have hTe : treeExitCount f T ≤ 1 := by omega
    have hche : forestExitCount f ch ≤ 1 := by omega
    have ht := tree_facet_account f T hT hTe
    have hc := forest_facet_account f b ch hch hche
    rw [hr] at ht
    change (treeFacetCount f T + forestFacetCount f ch) + ((if f=x then 1 else 0) + localSlotCount f ch) =
      (treeFreeCount f T + forestFreeCount f ch) +
      2*((if f=x then 1 else 0) + treeExitCount f T + forestExitCount f ch)
    omega

end

theorem represented_free_account {S : PC V} {r : Finset V} {T : BlockTree V}
    (h : Represents S r T) (f : Finset V) :
    treeFreeCount f T + (if f=r then 1 else 0) = faceIndicator S f := by
  classical
  have he : treeExitCount f T ≤ 1 := by
    rw [h.exits]
    unfold missingIndicator
    split_ifs <;> decide
  have ha := tree_facet_account f T h.valid he
  rw [h.root,h.facets,h.exits] at ha
  omega

mutual

def LeafIn (b : IrredBlock V) : BlockTree V → Prop
  | .node c _ .nil => b=c
  | .node _ _ (.cons _ T ch) => LeafIn b T ∨ ForestLeafIn b ch
def ForestLeafIn (b : IrredBlock V) : BlockForest V → Prop
  | .nil => False
  | .cons _ T ch => LeafIn b T ∨ ForestLeafIn b ch

end

mutual

theorem leaf_facet_free_pos {b : IrredBlock V} {f : Finset V}
    (hF : f ∈ b.sphere) (hc : f.card=3) (hn : f≠b.root) (T : BlockTree V)
    (h : LeafIn b T) : 0 < treeFreeCount f T := by
  classical
  cases T with
  | node c m ch =>
    cases ch with
    | nil =>
      have he : b=c := h
      subst c
      simp [treeFreeCount,rootIndicator,localSlotCount,forestFreeCount,faceIndicator,hF,hc,hn]
    | cons x T ch =>
      have hp : 0 < forestFreeCount f (.cons x T ch) := forest_leaf_facet_free_pos hF hc hn _ h
      simp only [treeFreeCount]
      omega

theorem forest_leaf_facet_free_pos {b : IrredBlock V} {f : Finset V}
    (hF : f ∈ b.sphere) (hc : f.card=3) (hn : f≠b.root) (ch : BlockForest V)
    (h : ForestLeafIn b ch) : 0 < forestFreeCount f ch := by
  cases ch with
  | nil => exact False.elim h
  | cons x T ch =>
    change LeafIn b T ∨ ForestLeafIn b ch at h
    rcases h with h | h
    · have hp := leaf_facet_free_pos hF hc hn T h
      simp only [forestFreeCount]; omega
    · have hp := forest_leaf_facet_free_pos hF hc hn ch h
      simp only [forestFreeCount]; omega

end

/-- Every facet of a leaf block other than its incoming cap is an actual
original facet of the represented sphere. -/
theorem represented_leaf_facet {S : PC V} {r : Finset V} {T : BlockTree V}
    (h : Represents S r T) {b : IrredBlock V} (hleaf : LeafIn b T)
    {f : Finset V} (hf : f ∈ b.sphere) (hc : f.card=3) (hn : f≠b.root) : f ∈ S := by
  classical
  have hp := leaf_facet_free_pos hf hc hn T hleaf
  have ha := represented_free_account h f
  by_contra hnot
  have he : faceIndicator S f=0 := by simp [faceIndicator,hnot]
  omega

/-- The leaf disk obtained by deleting its incoming cap lies in the actual
original sphere. This is a genuine combinatorial 2-ball with prescribed
triangular boundary. -/
theorem represented_leaf_disk {S : PC V} {r : Finset V} {T : BlockTree V}
    (h : Represents S r T) {b : IrredBlock V} (hleaf : LeafIn b T) :
    let B := sdiffFacets b.sphere (simplex b.root) 2
    B.IsCombinatorialBall 2 ∧ B ≤ S ∧ B.pseudomanifoldBoundary 2 = simplexBoundary b.root := by
  dsimp
  refine ⟨b.sphere_isSphere.isCombinatorialBall_eraseFacets (by decide)
    (isCombinatorialBall_simplex b.root_card) (simplex_le_of_triangle b.root_mem),?_,
    erase_triangle_boundary b.root_card b.sphere_isSphere b.root_mem⟩
  intro s hs
  obtain ⟨hne,F,hF,hc,hn,hsub⟩ := mem_sdiffFacets_iff.mp hs
  have hrootne : F ≠ b.root := fun he => hn (mem_simplex.mpr
    ⟨hne.mono hsub, he.le⟩)
  have hm := represented_leaf_facet h hleaf hF hc hrootne
  exact (S.isRelLowerSet_faces hm).2 hsub hne

#print axioms represented_free_account
#print axioms represented_leaf_facet
#print axioms represented_leaf_disk

end RandomThresholds.PlanarEnumeration
