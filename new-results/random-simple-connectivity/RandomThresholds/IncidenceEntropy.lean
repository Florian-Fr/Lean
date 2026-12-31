import RandomThresholds.RootedCertificates
import Mathlib.Data.Sym.Card

/-!
# Polynomial-per-block encoding of incidence-tree preorder words

A preorder word records the two vertex types and the number of children at
each vertex. If there are J block vertices, and the total child count of the
original-label vertices is J, the entire word has polynomial cost per block,
not exponential cost per original label. We encode block positions with
their degrees, and encode the original-label outdegrees by a multiset of
J positions. No independent ordering of all s original labels is introduced.
-/

set_option autoImplicit false
noncomputable section
open Finset Fintype
open scoped BigOperators
namespace RandomThresholds

/-- A finite two-colour preorder word of N nodes with J block nodes (true)
and total original-label-node outdegree J. All individual outdegrees are ≤N. -/
def IncidenceWord (N J : ℕ) :=
  { w : Fin N → Bool × Fin (N+1) //
    (univ.filter fun i => (w i).1 = true).card = J ∧
    (∑ i, if (w i).1 = false then (w i).2.val else 0) = J }

instance (N J : ℕ) : Finite (IncidenceWord N J) := by
  unfold IncidenceWord
  infer_instance

noncomputable instance (N J : ℕ) : Fintype (IncidenceWord N J) := Fintype.ofFinite _

/-- Each block position carries its outdegree. -/
def incidenceBlockData {N J : ℕ} (w : IncidenceWord N J) : Multiset (Fin N × Fin (N+1)) :=
  ((univ.filter fun i => (w.1 i).1 = true).val).map (fun i => (i,(w.1 i).2))

theorem incidenceBlockData_card {N J : ℕ} (w : IncidenceWord N J) :
    (incidenceBlockData w).card = J := by
  rw [incidenceBlockData, Multiset.card_map]
  exact w.2.1

/-- For an original-label node with outdegree a, record its position a times.
There are exactly J slots in total. -/
def incidenceOriginalSlots {N J : ℕ} (w : IncidenceWord N J) : Multiset (Fin N) :=
  ∑ i : Fin N, Multiset.replicate (if (w.1 i).1 = false then (w.1 i).2.val else 0) i

theorem incidenceOriginalSlots_card {N J : ℕ} (w : IncidenceWord N J) :
    (incidenceOriginalSlots w).card = J := by
  rw [incidenceOriginalSlots, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  exact w.2.2

/-- The original-label outdegree is recovered by the multiplicity of its position. -/
theorem incidenceOriginalSlots_count {N J : ℕ} (w : IncidenceWord N J) (i : Fin N) :
    (incidenceOriginalSlots w).count i = if (w.1 i).1 = false then (w.1 i).2.val else 0 := by
  rw [incidenceOriginalSlots, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  simp

/-- Block-data membership recovers both block colour and outdegree. -/
theorem incidenceBlockData_mem {N J : ℕ} (w : IncidenceWord N J) (i : Fin N) (d : Fin (N+1)) :
    (i,d) ∈ incidenceBlockData w ↔ (w.1 i).1 = true ∧ (w.1 i).2 = d := by
  unfold incidenceBlockData
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨j,hj,h⟩
    have hi : j = i := congrArg Prod.fst h
    subst j
    have hj' : i ∈ (univ.filter fun j : Fin N => (w.1 j).1 = true) := Finset.mem_val.mp hj
    exact ⟨(mem_filter.mp hj').2,congrArg Prod.snd h⟩
  · rintro ⟨hi,hd⟩
    have hi' : i ∈ (univ.filter fun j : Fin N => (w.1 j).1 = true) :=
      mem_filter.mpr ⟨mem_univ _,hi⟩
    exact ⟨i,Finset.mem_val.mpr hi', by simp [hd]⟩

/-- A sparse code consisting of two multisets, each of length J. -/
def incidenceWordCode {N J : ℕ} (w : IncidenceWord N J) :
    Sym (Fin N × Fin (N+1)) J × Sym (Fin N) J :=
  (⟨incidenceBlockData w,incidenceBlockData_card w⟩,
   ⟨incidenceOriginalSlots w,incidenceOriginalSlots_card w⟩)

/-- Exact recovery of the entire preorder word, including colours and degrees. -/
theorem incidenceWordCode_injective (N J : ℕ) :
    Function.Injective (incidenceWordCode : IncidenceWord N J →
      Sym (Fin N × Fin (N+1)) J × Sym (Fin N) J) := by
  intro w u h
  have hB : incidenceBlockData w = incidenceBlockData u :=
    congrArg (fun x => (x.1 : Sym (Fin N × Fin (N+1)) J).val) h
  have hR : incidenceOriginalSlots w = incidenceOriginalSlots u :=
    congrArg (fun x => (x.2 : Sym (Fin N) J).val) h
  apply Subtype.ext
  funext i
  by_cases hw : (w.1 i).1 = true
  · have hm : (i,(w.1 i).2) ∈ incidenceBlockData w := (incidenceBlockData_mem w i _).mpr ⟨hw,rfl⟩
    rw [hB] at hm
    obtain ⟨hu,hd⟩ := (incidenceBlockData_mem u i _).mp hm
    exact Prod.ext (hw.trans hu.symm) hd.symm
  · have hw' : (w.1 i).1 = false := by cases h : (w.1 i).1 <;> simp_all
    have hu' : (u.1 i).1 = false := by
      by_contra! hu
      have huT : (u.1 i).1 = true := by cases h : (u.1 i).1 <;> simp_all
      have hm : (i,(u.1 i).2) ∈ incidenceBlockData u := (incidenceBlockData_mem u i _).mpr ⟨huT,rfl⟩
      rw [← hB] at hm
      exact hw ((incidenceBlockData_mem w i _).mp hm).1
    have hc := congrArg (Multiset.count i) hR
    rw [incidenceOriginalSlots_count,incidenceOriginalSlots_count,ite_eq_left hw',ite_eq_left hu'] at hc
    exact Prod.ext (hw'.trans hu'.symm) (Fin.ext hc)

/-- Exact finite upper bound on all valid preorder words. This is the polynomial
in N per block J needed in the positive-surplus incidence-tree entropy argument. -/
theorem incidenceWord_card_bound (N J : ℕ) (hN : 1 ≤ N) (hJ : J ≤ N) :
    Fintype.card (IncidenceWord N J) ≤ (6*N^3)^J := by
  have h := Fintype.card_le_of_injective incidenceWordCode (incidenceWordCode_injective N J)
  rw [Fintype.card_prod, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have h1 : N*(N+1)+J-1 ≤ 3*N^2 := by
    have hNN : N ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N hN
    calc
      _ ≤ N*(N+1)+N := by omega
      _ = N^2+2*N := by ring
      _ ≤ N^2+2*N^2 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hNN) _
      _ = _ := by ring
  have h2 : N+J-1 ≤ 2*N := by omega
  calc
    _ ≤ _ := h
    _ ≤ (3*N^2)^J*(2*N)^J :=
      Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h1 J))
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h2 J))
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- Replacing N=s+J by 2s produces a fixed polynomial cost per internal merger,
with no hidden exponential cost per original label. -/
theorem incidenceWord_card_bound_labels (s J : ℕ) (hs : 1 ≤ s) (hJ : J ≤ s) :
    Fintype.card (IncidenceWord (s+J) J) ≤ (48*s^3)^J := by
  refine (incidenceWord_card_bound (s+J) J (by omega) (by omega)).trans ?_
  apply Nat.pow_le_pow_left
  calc
    6*(s+J)^3 ≤ 6*(2*s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring


/-! Actual rooted ordered incidence trees and the injective preorder parser. -/
mutual
inductive IncTree
  | node : Bool → IncForest → IncTree

inductive IncForest
  | nil : IncForest
  | cons : IncTree → IncForest → IncForest
end

def IncTree.color : IncTree → Bool
  | .node b _ => b

def IncForest.childCount : IncForest → ℕ
  | .nil => 0
  | .cons _ ch => ch.childCount+1

mutual
def IncTree.alternating : IncTree → Prop
  | .node b ch => ch.alternatingFrom (!b)

def IncForest.alternatingFrom : IncForest → Bool → Prop
  | .nil, _ => True
  | .cons t ch, b => t.color=b ∧ t.alternating ∧ ch.alternatingFrom b
end

mutual
/-- Preorder word consisting of colour and true child-count at each node. -/
def IncTree.preorder : IncTree → List (Bool × ℕ)
  | .node b ch => (b,ch.childCount) :: ch.preorder

def IncForest.preorder : IncForest → List (Bool × ℕ)
  | .nil => []
  | .cons t ch => t.preorder ++ ch.preorder
end

theorem IncTree.preorder_length_pos (t : IncTree) : 0 < t.preorder.length := by
  cases t
  simp [IncTree.preorder]

/-- Block count, in a preorder word. -/
def wordBlocks (l : List (Bool × ℕ)) : ℕ := l.countP Prod.fst

/-- Sum of original-label outdegrees in a preorder word. -/
def wordOriginalDegree (l : List (Bool × ℕ)) : ℕ :=
  (l.map (fun x => if x.1 = false then x.2 else 0)).sum

theorem wordBlocks_append (a b : List (Bool × ℕ)) : wordBlocks (a++b) = wordBlocks a+wordBlocks b := by
  simp [wordBlocks]

theorem wordOriginalDegree_append (a b : List (Bool × ℕ)) :
    wordOriginalDegree (a++b) = wordOriginalDegree a+wordOriginalDegree b := by
  simp [wordOriginalDegree]

mutual
/-- In an alternating tree each block, except a block root, has one original
label parent. Thus the sum of original-label outdegrees is exactly the block
count minus one if the root is a block. -/
theorem IncTree.degree_balance : ∀ t : IncTree, t.alternating →
    wordOriginalDegree t.preorder + (if t.color then 1 else 0) = wordBlocks t.preorder
  | .node false ch, h => by
    have hh := IncForest.degree_balance ch true h
    simp [IncTree.preorder,IncTree.color,wordOriginalDegree,wordBlocks] at *
    omega
  | .node true ch, h => by
    have hh := IncForest.degree_balance ch false h
    simp [IncTree.preorder,IncTree.color,wordOriginalDegree,wordBlocks] at *
    omega

theorem IncForest.degree_balance : ∀ (ch : IncForest) (b : Bool), ch.alternatingFrom b →
    wordOriginalDegree ch.preorder + (if b then ch.childCount else 0) = wordBlocks ch.preorder
  | .nil, b, _ => by cases b <;> rfl
  | .cons t ch, b, h => by
    have ht := IncTree.degree_balance t h.2.1
    have hc := IncForest.degree_balance ch b h.2.2
    rw [h.1] at ht
    cases b <;> simp [IncForest.preorder,IncForest.childCount,wordOriginalDegree_append,wordBlocks_append] at * <;> omega
end

theorem IncForest.childCount_le_length : ∀ ch : IncForest, ch.childCount ≤ ch.preorder.length
  | .nil => by rfl
  | .cons t ch => by
    have h1 := IncTree.preorder_length_pos t
    have h2 := IncForest.childCount_le_length ch
    simp [IncForest.childCount,IncForest.preorder]
    omega

mutual
/-- All node degrees in the word are at most its total length. -/
theorem IncTree.degree_le_length : ∀ (t : IncTree) (x : Bool × ℕ), x ∈ t.preorder →
    x.2 ≤ t.preorder.length
  | .node b ch, x, h => by
    simp only [IncTree.preorder,List.mem_cons] at h
    rcases h with h | h
    · subst x
      simp [IncTree.preorder]
      exact (IncForest.childCount_le_length ch).trans (by omega)
    · have hc := IncForest.degree_le_length ch x h
      simp [IncTree.preorder]
      omega

theorem IncForest.degree_le_length : ∀ (ch : IncForest) (x : Bool × ℕ), x ∈ ch.preorder →
    x.2 ≤ ch.preorder.length
  | .nil, x, h => by simp [IncForest.preorder] at h
  | .cons t ch, x, h => by
    simp only [IncForest.preorder,List.mem_append] at h
    rcases h with h | h
    · have ht := IncTree.degree_le_length t x h
      simp [IncForest.preorder]
      omega
    · have hc := IncForest.degree_le_length ch x h
      simp [IncForest.preorder]
      omega
end

mutual
def decodeIncTree : ℕ → List (Bool × ℕ) → Option (IncTree × List (Bool × ℕ))
  | 0, _ => none
  | n+1, (b,k)::rest => (decodeIncForest n k rest).map fun x => (.node b x.1,x.2)
  | _+1, [] => none

def decodeIncForest : ℕ → ℕ → List (Bool × ℕ) → Option (IncForest × List (Bool × ℕ))
  | 0, _, _ => none
  | _+1, 0, rest => some (.nil,rest)
  | n+1, k+1, rest => do
      let (t,r) ← decodeIncTree n rest
      let (ch,r') ← decodeIncForest n k r
      return (.cons t ch,r')
end

mutual
/-- The degree word parser recovers precisely the original tree, leaving an
arbitrary suffix unchanged. This proves injectivity of the preorder shape. -/
theorem IncTree.decode_preorder : ∀ (t : IncTree) (fuel : ℕ) (rest : List (Bool × ℕ)),
    2*t.preorder.length+1 ≤ fuel →
      decodeIncTree fuel (t.preorder++rest) = some (t,rest)
  | .node b ch, fuel, rest, h => by
    cases fuel with
    | zero => simp [IncTree.preorder] at h
    | succ f =>
      have hf : 2*ch.preorder.length+2 ≤ f := by simp [IncTree.preorder] at h; omega
      simp [IncTree.preorder,decodeIncTree,IncForest.decode_preorder ch f rest hf]

theorem IncForest.decode_preorder : ∀ (ch : IncForest) (fuel : ℕ) (rest : List (Bool × ℕ)),
    2*ch.preorder.length+2 ≤ fuel →
      decodeIncForest fuel ch.childCount (ch.preorder++rest) = some (ch,rest)
  | .nil, fuel, rest, h => by
    cases fuel with
    | zero => simp [IncForest.preorder] at h
    | succ _ => rfl
  | .cons t ch, fuel, rest, h => by
    cases fuel with
    | zero => simp [IncForest.preorder] at h
    | succ f =>
      have ht : 2*t.preorder.length+1 ≤ f := by simp [IncForest.preorder] at h; omega
      have hc : 2*ch.preorder.length+2 ≤ f := by
        have hp := IncTree.preorder_length_pos t
        simp [IncForest.preorder] at h
        omega
      simp [IncForest.preorder,IncForest.childCount,decodeIncForest,List.append_assoc,
        IncTree.decode_preorder t f (ch.preorder++rest) ht,IncForest.decode_preorder ch f rest hc]
end

theorem IncTree.preorder_injective : Function.Injective IncTree.preorder := by
  intro t u h
  have h1 := IncTree.decode_preorder t (2*t.preorder.length+1) [] le_rfl
  have h2 := IncTree.decode_preorder u (2*t.preorder.length+1) [] (by rw [h])
  rw [h] at h1 h2
  exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1

/-- Rooted alternating incidence trees on s original labels and J block nodes,
with the root an original-label node. -/
def ExactIncTree (s J : ℕ) :=
  {t : IncTree // t.color=false ∧ t.alternating ∧ t.preorder.length=s+J ∧ wordBlocks t.preorder=J}

/-- Recover the original natural-degree list from finite word coordinates. -/
def incidenceWordList {N J : ℕ} (w : IncidenceWord N J) : List (Bool × ℕ) :=
  List.ofFn fun i => ((w.1 i).1,(w.1 i).2.val)

/-- Finite-coordinate form of the actual incidence preorder word. -/
def incidenceTreeWord {s J : ℕ} (t : ExactIncTree s J) : IncidenceWord (s+J) J := by
  let l := t.1.preorder
  let hlen : l.length=s+J := t.2.2.2.1
  let v (i : Fin (s+J)) := l.get (Fin.cast hlen.symm i)
  have hlen' : List.ofFn v = l := by
    apply List.ext_get
    · simp [hlen]
    · intro i hi hi'
      rw [List.get_ofFn]
      rfl
  let f (i : Fin (s+J)) : Bool × Fin (s+J+1) :=
    ((v i).1,⟨(v i).2,by
      have hh := IncTree.degree_le_length t.1 (v i) (List.get_mem _ _)
      change (v i).2 ≤ l.length at hh
      rw [hlen] at hh
      omega⟩)
  have hB : (univ.filter fun i => (f i).1=true).card = J := by
    have hh := t.2.2.2.2
    change wordBlocks l = J at hh
    rw [wordBlocks,← hlen',List.countP_ofFn] at hh
    exact hh
  have hR : (∑ i, if (f i).1=false then (f i).2.val else 0) = J := by
    have hh := IncTree.degree_balance t.1 t.2.2.1
    rw [t.2.1] at hh
    simp only [Bool.false_eq_true, ite_false, add_zero] at hh
    rw [t.2.2.2.2] at hh
    change wordOriginalDegree l = J at hh
    rw [wordOriginalDegree,← hlen',List.map_ofFn,List.sum_ofFn] at hh
    exact hh
  exact ⟨f,hB,hR⟩

theorem incidenceTreeWord_preorder {s J : ℕ} (t : ExactIncTree s J) :
    incidenceWordList (incidenceTreeWord t) = t.1.preorder := by
  unfold incidenceWordList incidenceTreeWord
  apply List.ext_get
  · simp [t.2.2.2.1]
  · intro i hi hi'
    rw [List.get_ofFn]
    rfl

theorem incidenceTreeWord_injective (s J : ℕ) :
    Function.Injective (incidenceTreeWord : ExactIncTree s J → IncidenceWord (s+J) J) := by
  intro t u h
  apply Subtype.ext
  apply IncTree.preorder_injective
  rw [← incidenceTreeWord_preorder t,← incidenceTreeWord_preorder u,h]

instance (s J : ℕ) : Finite (ExactIncTree s J) :=
  Finite.of_injective incidenceTreeWord (incidenceTreeWord_injective s J)

noncomputable instance (s J : ℕ) : Fintype (ExactIncTree s J) := Fintype.ofFinite _

/-- The actual rooted ordered bipartite tree shapes cost polynomially many
choices per block, even when the number s of original labels is much larger. -/
theorem exactIncTree_card_bound (s J : ℕ) (hs : 1 ≤ s) (hJ : J ≤ s) :
    Fintype.card (ExactIncTree s J) ≤ (48*s^3)^J :=
  (Fintype.card_le_of_injective incidenceTreeWord (incidenceTreeWord_injective s J)).trans
    (incidenceWord_card_bound_labels s J hs hJ)


/-! Positional and non-tree incidence records. -/

/-- A variable-length record list with at most H entries. -/
def BoundedRecord (α : Type*) (H : ℕ) := {l : List α // l.length ≤ H}

/-- Pad to H positions with absent entries. -/
def boundedRecordCode {α : Type*} {H : ℕ} (r : BoundedRecord α H) : Fin H → Option α :=
  fun i => r.1[i.val]?

theorem boundedRecordCode_injective (α : Type*) (H : ℕ) :
    Function.Injective (boundedRecordCode : BoundedRecord α H → Fin H → Option α) := by
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < H
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (by have := a.2; omega),
      List.getElem?_eq_none (by have := b.2; omega)]

instance (α : Type*) [Finite α] (H : ℕ) : Finite (BoundedRecord α H) :=
  Finite.of_injective boundedRecordCode (boundedRecordCode_injective α H)

noncomputable instance (α : Type*) [Fintype α] (H : ℕ) : Fintype (BoundedRecord α H) :=
  Fintype.ofFinite _

theorem boundedRecord_card_le (α : Type*) [Fintype α] (H : ℕ) :
    Fintype.card (BoundedRecord α H) ≤ (Fintype.card α+1)^H := by
  have h := Fintype.card_le_of_injective boundedRecordCode (boundedRecordCode_injective α H)
  simpa [Fintype.card_fun,Fintype.card_option] using h

/-- Endpoints and two local role slots of one excess non-tree incidence. -/
abbrev ExtraIncidence (s : ℕ) := Fin (2*s) × Fin (2*s) × Fin (3*s+1) × Fin (3*s+1)

/-- Per-block arity, excess, and parent-role slot. -/
abbrev BlockAux (s : ℕ) := Fin (2*s+1) × Fin (s^3+1) × Fin (2*s)

theorem extraIncidence_card_le (s : ℕ) (hs : 1 ≤ s) :
    Fintype.card (ExtraIncidence s) ≤ 64*s^4 := by
  simp only [ExtraIncidence,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ 2*s*(2*s*(4*s*(4*s))) := by gcongr <;> omega
    _ = _ := by ring

theorem blockAux_card_le (s : ℕ) (hs : 1 ≤ s) :
    Fintype.card (BlockAux s) ≤ 12*s^5 := by
  simp only [BlockAux,Fintype.card_prod,Fintype.card_fin]
  have h3 : 1 ≤ s^3 := by exact Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 3*s*(2*s^3*(2*s)) := by gcongr <;> omega
    _ = _ := by ring

/-- A topology-independent finite code for the incidence-tree shape, at most H
non-tree incidences and the local per-block auxiliary positions. The normalized
surface type at each block is encoded separately. -/
abbrev HierarchyAuxCode (s J H : ℕ) :=
  ExactIncTree s J × BoundedRecord (ExtraIncidence s) H × (Fin J → BlockAux s)

/-- Once J≤H, all structural incidence/position records cost at most
(40000 s^12)^H. This explicitly rules out any extraneous factor C^s. -/
theorem hierarchyAuxCode_card_le (s J H : ℕ) (hs : 1 ≤ s) (hJs : J ≤ s) (hJH : J ≤ H) :
    Fintype.card (HierarchyAuxCode s J H) ≤ (40000*s^12)^H := by
  have he := extraIncidence_card_le s hs
  have hs4 : 1 ≤ s^4 := by exact Nat.one_le_pow _ _ (by omega)
  have he' : Fintype.card (ExtraIncidence s)+1 ≤ 65*s^4 := by omega
  have htree := exactIncTree_card_bound s J hs hJs
  have hrec := (boundedRecord_card_le (ExtraIncidence s) H).trans (Nat.pow_le_pow_left he' H)
  have haux := Nat.pow_le_pow_left (blockAux_card_le s hs) J
  change Fintype.card (ExactIncTree s J × (BoundedRecord (ExtraIncidence s) H × (Fin J → BlockAux s))) ≤ _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ (48*s^3)^J*((65*s^4)^H*(12*s^5)^J) := Nat.mul_le_mul htree (Nat.mul_le_mul hrec haux)
    _ = ((48*s^3)*(12*s^5))^J*(65*s^4)^H := by rw [mul_pow (48*s^3) (12*s^5)]; ring
    _ ≤ ((48*s^3)*(12*s^5))^H*(65*s^4)^H := by
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by positivity) hJH
    _ = (37440*s^12)^H := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right (s^12) (by norm_num)) H

/-! Real entropy absorption: planarizing cuts O(sqrt(R(q+R))) and positional
marks never cost an uncontrolled exponential factor per original label. -/

/-- Quantitative Young absorption of the planarization overhead. -/
theorem sqrt_planarization_absorption {q R L ε : ℝ}
    (hq : 0 ≤ q) (hR : 0 ≤ R) (hL : 1 ≤ L) (hε : 0 < ε) :
    (R+Real.sqrt (R*(q+R)))*L ≤ ε*q+(2+1/(4*ε))*R*L^2 := by
  have hqS := Real.sq_sqrt hq
  have hRS := Real.sq_sqrt hR
  have hq0 := Real.sqrt_nonneg q
  have hR0 := Real.sqrt_nonneg R
  have hS : Real.sqrt (R*(q+R)) ≤ Real.sqrt R*Real.sqrt q+R := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg hR (mul_nonneg hR0 hq0)]
  have hY : Real.sqrt R*Real.sqrt q*L ≤ ε*q+R*L^2/(4*ε) := by
    have hh : 4*ε*(Real.sqrt R*Real.sqrt q*L) ≤
        4*ε*(ε*q)+R*L^2 := by
      have hs := sq_nonneg (2*ε*Real.sqrt q - Real.sqrt R*L)
      nlinarith [congrArg (fun x : ℝ => 4*ε^2*x) hqS,
        congrArg (fun x : ℝ => L^2*x) hRS]
    have he : 0 < 4*ε := by positivity
    have hmul := (le_div_iff₀ he).mpr (by linarith :
      (Real.sqrt R*Real.sqrt q*L - ε*q)*(4*ε) ≤ R*L^2)
    linarith
  have hRL : R*L ≤ R*L^2 := by
    have hL' : L ≤ L^2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hL' hR
  calc
    _ ≤ (R+(Real.sqrt R*Real.sqrt q+R))*L :=
      mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hS) (by linarith)
    _ = 2*(R*L)+Real.sqrt R*Real.sqrt q*L := by ring
    _ ≤ 2*(R*L^2)+(ε*q+R*L^2/(4*ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left hRL (by norm_num)) hY
    _ = _ := by ring


end RandomThresholds
