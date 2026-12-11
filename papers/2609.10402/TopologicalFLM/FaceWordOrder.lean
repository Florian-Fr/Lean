module

public import TopologicalFLM.CanonicalHeightMachine
public import TopologicalFLM.BitMatrixCorrect

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FaceWords
open TopComb

variable {A : Type} [DecidableEq A]
def number (s : A → A) (vs : List A) (a : A) := min (vs.idxOf a) (vs.idxOf (s a))
def bucket (s : A → A) (vs w : List A) :=
  (List.range vs.length).flatMap fun i => w.filter (fun x => decide (number s vs x = i))

theorem mem_bucket (s : A → A) (vs w : List A) (h : ∀ v, v ∈ vs) (x : A) :
    x ∈ bucket s vs w ↔ x ∈ w := by
  simp only [bucket,List.mem_flatMap,List.mem_range,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨_,_,hx,_⟩ => hx,fun hx => ⟨_,(min_le_left ..).trans_lt (List.idxOf_lt_length_of_mem (h x)),hx,rfl⟩⟩

theorem nodup_bucket (s : A → A) (vs w : List A) (h : w.Nodup) : (bucket s vs w).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => h.filter _, List.pairwise_lt_range.imp ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_filter,decide_eq_true_eq] at hx hx'
  omega

theorem sorted_bucket (s : A → A) (vs w : List A) (h : w.Nodup) :
    (bucket s vs w).Pairwise (fun x y => number s vs x ≤ number s vs y) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply (h.filter _).pairwise_of_forall_ne
    intro x hx y hy _
    simp only [List.mem_filter,decide_eq_true_eq] at hx hy
    omega
  apply List.pairwise_lt_range.imp
  intro i j h x hx y hy
  simp only [List.mem_filter,decide_eq_true_eq] at hx hy
  omega

def alternating (bs : List Bool) :=
  ((List.range (bs.length-1)).filter fun i => decide (BinaryMatrix.atBit bs i = BinaryMatrix.atBit bs (i+1))).isEmpty

theorem alternating_cons (a b : Bool) (bs : List Bool) :
    alternating (a::b::bs) = (xor a b && alternating (b::bs)) := by
  unfold alternating
  simp only [List.length_cons,Nat.add_sub_cancel]
  rw [List.range_succ_eq_map]
  cases a <;> cases b <;> simp [BinaryMatrix.atBit,List.filter_map,Function.comp_def]

def value (s : A → A) (vs w : List A) :=
  alternating ((bucket s vs w).map fun a => decide (vs.idxOf a < vs.idxOf (s a)))

open Sheets
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)
variable (vs : List V) (contains : ∀ v, v ∈ vs) (order : StrictMono (fun x : V => vs.idxOf x))
include contains order in
theorem bucket_ordered (w : List V) (ha : w.toFinset ∈ K) (hn : w.Nodup) :
    bucket t.s vs w = ordered t.s w.toFinset := by
  have rank (v : V) : number t.s vs v = vs.idxOf (FaceOrder.rank t.s v) :=
    (order.monotone.map_min ..).symm
  apply List.Perm.eq_of_pairwise (le := fun x y => FaceOrder.rank t.s x ≤ FaceOrder.rank t.s y)
    (fun x y hx hy hxy hyx => FaceOrder.rank_inj t ha
      (List.mem_toFinset.mpr ((mem_bucket _ _ _ contains _).mp hx)) ((FaceOrder.mem ..).mp hy) (le_antisymm hxy hyx))
    ((sorted_bucket t.s vs w hn).imp (fun {x y} h => order.le_iff_le.mp (by simpa only [←rank] using h)))
    (FaceOrder.sorted _ _)
  apply (List.perm_ext_iff_of_nodup (nodup_bucket _ _ _ hn) (FaceOrder.nodup ..)).mpr
  simp [mem_bucket _ _ _ contains,FaceOrder.mem]

include contains order in
theorem value_changes (w : List V) (ha : w.toFinset ∈ K) (hn : w.Nodup) :
    value t.s vs w = changes t.s (ordered t.s w.toFinset) := by
  rw [value,bucket_ordered t vs contains order w ha hn]
  generalize ordered t.s w.toFinset = l
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b l _ ih =>
    simp only [List.map_cons,alternating_cons,changes,order.lt_iff_lt] at ih ⊢
    rw [←ih]

end TopologicalFLM.Algorithms.TapeMachine.FaceWords
