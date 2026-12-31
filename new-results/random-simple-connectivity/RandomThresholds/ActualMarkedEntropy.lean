import RandomThresholds.FlagUpperExact
import RandomThresholds.IrredAmbientStability
import RandomThresholds.PlanarEnumerationShape

open Finset
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.ActualMarkedEntropy
open PlanarEnumeration Pruning ActualCanonicalRoles IrredFormalSingularity

variable {V : Type} [LinearOrder V] [Fintype V] [Fintype (OrderedShape V)]

theorem actual_blockCount_le (n : ℕ) :
    (blockCount (shapeWeight (V:=V)) n:ℝ) ≤ classCoeff n := by
  have he : blockCount (shapeWeight (V:=V)) n =
      Nat.card {q : OrderedShape V // shapeWeight q=n+1} := by
    rw [Nat.card_eq_fintype_card]
    unfold blockCount
    exact (Fintype.card_subtype _).symm
  rw [he]
  unfold classCoeff
  by_cases h : n+4≤Nat.card V
  · rw [IrredAmbientStability.stable_count (V:=V) (n+1) (by omega) (by omega),Nat.add_sub_cancel]
  · have hk : IsEmpty {q : OrderedShape V // shapeWeight q=n+1} := by
      constructor
      intro q
      have hw := q.property
      change (shapeRepresentative q.val).block.sphere.vertices.ncard-3=n+1 at hw
      have hb := Set.ncard_le_card (shapeRepresentative q.val).block.sphere.vertices
      omega
    rw [Nat.card_of_isEmpty]
    positivity

theorem fuseZ_lt_critical {t : ℝ} (ht : 0<t) (ht' : t<1/2) :
    fuseZ t<4/27 := by
  unfold fuseZ
  apply (div_lt_iff₀ (show 0<(1+t)^3 by positivity)).mpr
  have hh := mul_pos (sq_pos_of_ne_zero (show 1-2*t≠0 by linarith)) (show 0<4+t by linarith)
  nlinarith

/-- Actual geometric marked rooted-sphere class entropy inequality:
the genuine irreducible alphabet and both Fusy series inputs are now
verified, with no external enumeration assumptions. -/
theorem actual_marked_class_bound {t : ℝ} (ht : 0<t) (ht' : t<1/2) (J : ℕ) :
    (Nat.card (MarkedClass V J):ℝ) ≤
      ((2*J+1:ℕ):ℝ) * ((64/27)^(2*J) / (fuseZ t)^(Nat.card V-3) *
        2^(2*J) * ((Fintype.card (Finset V):ℝ)+2)^(6*J)) := by
  have hsum := (actual_irred_series_values (t:=1/2) (by norm_num) (by norm_num)).1
  have hcrit : fuseZ (1/2) = (4/27:ℝ) := by norm_num [fuseZ]
  rw [hcrit] at hsum
  exact actual_marked_class_card_le_from_Fusy classCoeff (fun _ => by unfold classCoeff; positivity)
    actual_blockCount_le ht ht' (fuseZ_lt_critical ht ht') hsum
    (fun u hu hu' => (actual_irred_series_values hu hu'.le).2.1) J

end RandomThresholds.ActualMarkedEntropy

namespace RandomThresholds.ActualMarkedEntropy
open PlanarEnumeration Pruning ActualCanonicalRoles IrredFormalSingularity

variable {V : Type} [LinearOrder V]

abbrev TriangleSlot (V : Type) [LinearOrder V] := {f : Finset V // f.card=3}

def validTriangle (p : OrderedShape V × TriangleSlot V) : Prop :=
  shapeValidExit (p.1,p.2.val)

theorem validExit_card (q : OrderedShape V) {f : Finset V} (h : shapeValidExit (q,f)) :
    f.card=3 := h.2.1

mutual
def narrowTree (T : ShapeTree V) (h : T.validExits shapeValidExit) :
    SepTree (OrderedShape V) (TriangleSlot V) :=
  match T with
  | .node b m ch => .node b m (narrowForest b ch (by simpa only [SepTree.validExits] using h))
def narrowForest (b : OrderedShape V) (F : ShapeForest V)
    (h : F.validExits shapeValidExit b) : SepForest (OrderedShape V) (TriangleSlot V) :=
  match F with
  | .nil => .nil
  | .cons x t ch =>
    let hh : shapeValidExit (b,x) ∧ t.validExits shapeValidExit ∧ ch.validExits shapeValidExit b := by
      simpa only [SepForest.validExits] using h
    .cons ⟨x,validExit_card b hh.1⟩ (narrowTree t hh.2.1) (narrowForest b ch hh.2.2)
end

mutual
def widenTree (T : SepTree (OrderedShape V) (TriangleSlot V)) : ShapeTree V :=
  match T with
  | .node b m ch => .node b m (widenForest ch)
def widenForest (T : SepForest (OrderedShape V) (TriangleSlot V)) : ShapeForest V :=
  match T with
  | .nil => .nil
  | .cons x t ch => .cons x.val (widenTree t) (widenForest ch)
end

mutual
theorem widen_narrow_tree (T : ShapeTree V) (h : T.validExits shapeValidExit) :
    widenTree (narrowTree T h)=T := by
  cases T with
  | node b m ch =>
    have hh : ch.validExits shapeValidExit b := by simpa only [SepTree.validExits] using h
    simpa only [narrowTree,widenTree] using congrArg (SepTree.node b m) (widen_narrow_forest b ch hh)
theorem widen_narrow_forest (b : OrderedShape V) (F : ShapeForest V)
    (h : F.validExits shapeValidExit b) : widenForest (narrowForest b F h)=F := by
  cases F with
  | nil => rfl
  | cons x t ch =>
    have hh : shapeValidExit (b,x) ∧ t.validExits shapeValidExit ∧ ch.validExits shapeValidExit b := by
      simpa only [SepForest.validExits] using h
    simp only [narrowForest,widenForest,widen_narrow_tree t hh.2.1,widen_narrow_forest b ch hh.2.2]
end

mutual
theorem narrow_tree_valid (T : ShapeTree V) (h : T.validExits shapeValidExit) :
    (narrowTree T h).validExits validTriangle := by
  cases T with
  | node b m ch =>
    have hh : ch.validExits shapeValidExit b := by simpa only [SepTree.validExits] using h
    simpa only [narrowTree,SepTree.validExits] using narrow_forest_valid b ch hh
theorem narrow_forest_valid (b : OrderedShape V) (F : ShapeForest V)
    (h : F.validExits shapeValidExit b) :
    (narrowForest b F h).validExits validTriangle b := by
  cases F with
  | nil => simp [narrowForest,SepForest.validExits]
  | cons x t ch =>
    have hh : shapeValidExit (b,x) ∧ t.validExits shapeValidExit ∧ ch.validExits shapeValidExit b := by
      simpa only [SepForest.validExits] using h
    simp only [narrowForest,SepForest.validExits]
    exact ⟨hh.1,narrow_tree_valid t hh.2.1,narrow_forest_valid b ch hh.2.2⟩
end

mutual
theorem widen_tree_invariants (T : SepTree (OrderedShape V) (TriangleSlot V)) :
    (widenTree T).totalSize shapeWeight=T.totalSize shapeWeight ∧
    (widenTree T).markCount=T.markCount ∧ ((widenTree T).leavesMarked ↔ T.leavesMarked) := by
  cases T with
  | node b m ch =>
    obtain ⟨hs,hm,hc,hl⟩ := widen_forest_invariants ch
    simp [widenTree,SepTree.totalSize,SepTree.markCount,SepTree.leavesMarked,hs,hm,hc,hl]
theorem widen_forest_invariants (F : SepForest (OrderedShape V) (TriangleSlot V)) :
    (widenForest F).totalSize shapeWeight=F.totalSize shapeWeight ∧
    (widenForest F).markCount=F.markCount ∧ (widenForest F).childCount=F.childCount ∧
    ((widenForest F).leavesMarked ↔ F.leavesMarked) := by
  cases F with
  | nil => simp [widenForest,SepForest.totalSize,SepForest.markCount,SepForest.leavesMarked,SepForest.childCount]
  | cons x t ch =>
    obtain ⟨hs,hm,hl⟩ := widen_tree_invariants t
    obtain ⟨hs',hm',hc',hl'⟩ := widen_forest_invariants ch
    simp [widenForest,SepForest.totalSize,SepForest.markCount,SepForest.leavesMarked,SepForest.childCount,
      hs,hm,hl,hs',hm',hc',hl']
end

def narrowMarked {J N : ℕ} (T : MarkedSepTrees (shapeWeight (V:=V)) shapeValidExit J N) :
    MarkedSepTrees (shapeWeight (V:=V)) validTriangle J N := by
  let K := narrowTree T.val T.property.2.1
  have h := widen_tree_invariants K
  have he : widenTree K=T.val := widen_narrow_tree T.val T.property.2.1
  rw [he] at h
  exact ⟨K,h.1.symm.trans T.property.1,narrow_tree_valid _ _,h.2.2.mp T.property.2.2.1,
    h.2.1.symm ▸ T.property.2.2.2⟩

theorem narrowMarked_injective (J N : ℕ) :
    Function.Injective (@narrowMarked V _ J N) := by
  intro a b h
  apply Subtype.ext
  have he := congrArg (fun T : MarkedSepTrees (shapeWeight (V:=V)) validTriangle J N => widenTree T.val) h
  change widenTree (narrowTree a.val a.property.2.1) = widenTree (narrowTree b.val b.property.2.1) at he
  rwa [widen_narrow_tree,widen_narrow_tree] at he

variable [Fintype V] [Fintype (OrderedShape V)]

omit [Fintype (OrderedShape V)] in theorem narrowExit_count (q : OrderedShape V) :
    Fintype.card {f : TriangleSlot V // validTriangle (q,f)} ≤ 2*shapeWeight q+1 := by
  let f : {x : TriangleSlot V // validTriangle (q,x)} → {x : Finset V // shapeValidExit (q,x)} :=
    fun x => ⟨x.val.val,x.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : {x : Finset V // shapeValidExit (q,x)} => x.val) h
  have h := Fintype.card_le_of_injective f hf
  have hc := shapeValidExit_card q
  rw [Nat.card_eq_fintype_card] at hc
  exact h.trans hc.le

/-- Sharp marked-sphere entropy with only triangular exit labels.
The polynomial factor is in the actual number of vertices, rather than
the exponential number of all subsets of the ambient vertex labels. -/
theorem actual_marked_triangle_bound {t : ℝ} (ht : 0<t) (ht' : t<1/2) (J : ℕ) :
    (Nat.card (MarkedClass V J):ℝ) ≤
      ((2*J+1:ℕ):ℝ) * ((64/27)^(2*J) / (fuseZ t)^(Nat.card V-3) *
        2^(2*J) * (((Fintype.card V).choose 3:ℕ)+2:ℝ)^(6*J)) := by
  let size := shapeWeight (V:=V)
  let N := Nat.card V-3
  have hsum := (actual_irred_series_values (t:=1/2) (by norm_num) (by norm_num)).1
  have hcrit : fuseZ (1/2) = (4/27:ℝ) := by norm_num [fuseZ]
  rw [hcrit] at hsum
  have hfin (j : Fin (2*J+1)) : Finite (ExactCompressedTree size validTriangle j.val N) :=
    Finite.of_injective _ (encodeExactFullTree_injective size validTriangle shapeWeight_positive j.val N)
  let (j : Fin (2*J+1)) := Fintype.ofFinite (ExactCompressedTree size validTriangle j.val N)
  have hf : Finite (MarkedSepTrees size validTriangle J N) :=
    Finite.of_injective _ (compressMarkedTree_injective size validTriangle J N)
  let : Finite (MarkedSepTrees size validTriangle J N) := hf
  have hi := (narrowMarked_injective (V:=V) J N).comp (markedClassShape_injective (V:=V) J)
  have hc : Nat.card (MarkedClass V J) ≤ Nat.card (MarkedSepTrees size validTriangle J N) :=
    Nat.card_le_card_of_injective _ hi
  have hbound := markedSepTrees_card_le_from_Fusy size shapeWeight_positive validTriangle narrowExit_count
    classCoeff (fun _ => by unfold classCoeff; positivity) actual_blockCount_le ht ht'
    (fuseZ_lt_critical ht ht') hsum (fun u hu hu' => (actual_irred_series_values hu hu'.le).2.1) J N
  rw [Fintype.card_finset_len] at hbound
  have hc' : (Nat.card (MarkedClass V J):ℝ)≤(Nat.card (MarkedSepTrees size validTriangle J N):ℝ) := by exact_mod_cast hc
  exact hc'.trans hbound

end RandomThresholds.ActualMarkedEntropy
