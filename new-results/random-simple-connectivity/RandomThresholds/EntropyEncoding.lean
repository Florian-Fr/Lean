import RandomThresholds.EntropyCompression
import Mathlib.Data.List.OfFn

/-! Separate the preorder token stream into node payloads and an ordinary
finite shape word. This makes the entropy enumeration of block and stem
choices independent of the combinatorial shape overhead. -/
namespace RandomThresholds.Pruning

universe u v
variable {B : Type u} {X : Type v}

abbrev NodeData (B : Type*) (X : Type*) := List (B × X) × B × Bool

abbrev ShapeData (X : Type*) := Option (Option X)

def SepToken.payload : SepToken B X → Option (NodeData B X)
  | .node s b m => some (s,b,m)
  | _ => none

def SepToken.shape : SepToken B X → ShapeData X
  | .node _ _ _ => none
  | .child x => some (some x)
  | .close => some none

def joinTokens : List (ShapeData X) → List (NodeData B X) → List (SepToken B X)
  | [], _ => []
  | none :: sh, (s,b,m)::p => .node s b m :: joinTokens sh p
  | none :: _, [] => []
  | some (some x)::sh, p => .child x :: joinTokens sh p
  | some none::sh, p => .close :: joinTokens sh p

/-- No information is lost by the split into shape and payload lists. -/
theorem join_split_tokens (l : List (SepToken B X)) :
    joinTokens (l.map SepToken.shape) (l.filterMap SepToken.payload) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [List.filterMap_cons,SepToken.shape,SepToken.payload,joinTokens,ih]

theorem splitTokens_injective :
    Function.Injective (fun l : List (SepToken B X) =>
      (l.map SepToken.shape,l.filterMap SepToken.payload)) := by
  intro l m h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change l.map SepToken.shape = m.map SepToken.shape at h₁
  change l.filterMap SepToken.payload = m.filterMap SepToken.payload at h₂
  rw [← join_split_tokens l, ← join_split_tokens m,h₁,h₂]

def CompressedTree.payloads (t : CompressedTree B X) : List (NodeData B X) :=
  t.encode.filterMap SepToken.payload

def CompressedForest.payloads (ch : CompressedForest B X) : List (NodeData B X) :=
  ch.encode.filterMap SepToken.payload

theorem CompressedTree.payloads_node (s : List (B × X)) (b : B) (m : Bool)
    (ch : CompressedForest B X) :
    (CompressedTree.node s b m ch).payloads = (s,b,m)::ch.payloads := rfl

theorem CompressedForest.payloads_cons (x : X) (t : CompressedTree B X)
    (ch : CompressedForest B X) :
    (CompressedForest.cons x t ch).payloads = t.payloads ++ ch.payloads := by
  simp [CompressedForest.payloads,CompressedTree.payloads,
    CompressedForest.encode,List.filterMap_cons,SepToken.payload]

mutual

theorem CompressedTree.payloads_length : ∀ t : CompressedTree B X,
    t.payloads.length = t.nodeCount
  | .node s b m ch => by
    rw [CompressedTree.payloads_node,List.length_cons,CompressedForest.payloads_length ch]
    simp [CompressedTree.nodeCount,Nat.add_comm]

theorem CompressedForest.payloads_length : ∀ ch : CompressedForest B X,
    ch.payloads.length = ch.nodeCount
  | .nil => rfl
  | .cons x t ch => by
    rw [CompressedForest.payloads_cons,List.length_append,CompressedTree.payloads_length t,
      CompressedForest.payloads_length ch]
    rfl

end

def payloadSize (size : B → ℕ) (p : NodeData B X) : ℕ :=
    stemSize size p.1 + size p.2.1

mutual

theorem CompressedTree.payload_size_sum (size : B → ℕ) : ∀ t : CompressedTree B X,
    (t.payloads.map (payloadSize size)).sum = t.totalSize size
  | .node s b m ch => by
    rw [CompressedTree.payloads_node,List.map_cons,List.sum_cons,CompressedForest.payload_size_sum size ch]
    rfl

theorem CompressedForest.payload_size_sum (size : B → ℕ) : ∀ ch : CompressedForest B X,
    (ch.payloads.map (payloadSize size)).sum = ch.totalSize size
  | .nil => rfl
  | .cons x t ch => by
    rw [CompressedForest.payloads_cons,List.map_append,List.sum_append,
      CompressedTree.payload_size_sum size t,CompressedForest.payload_size_sum size ch]
    rfl

end

theorem stem_length_le_size (size : B → ℕ) (hs : ∀ b, 1 ≤ size b)
    (stem : List (B × X)) : stem.length ≤ stemSize size stem := by
  induction stem with
  | nil => rfl
  | cons p stem ih =>
    have hp := hs p.1
    simp only [stemSize,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem payload_stem_length_le (size : B → ℕ) (hs : ∀ b, 1 ≤ size b)
    (t : CompressedTree B X) {p : NodeData B X} (hp : p ∈ t.payloads) :
    p.1.length ≤ t.totalSize size := by
  have hmem : payloadSize size p ∈ t.payloads.map (payloadSize size) :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  have hle := List.le_sum_of_mem hmem
  rw [CompressedTree.payload_size_sum] at hle
  have hstem := stem_length_le_size size hs p.1
  unfold payloadSize at hle
  omega

/-- A list of fixed length can be encoded as a finite function. -/
def listToFin {A : Type*} (l : List A) {n : ℕ} (h : l.length = n) : Fin n → A :=
  fun i => l.get (Fin.cast h.symm i)

theorem listToFin_ofFn {A : Type*} (l : List A) {n : ℕ} (h : l.length = n) :
    List.ofFn (listToFin l h) = l := by
  subst n
  exact List.ofFn_get l

/-- Convert an arbitrary bounded-length stem into a finite dependent
chain code and recover the original stem exactly. -/
def stemToCode (l : List (B × X)) {N : ℕ} (h : l.length ≤ N) : ChainCode (B × X) N :=
  ⟨⟨l.length,Nat.lt_succ_of_le h⟩,l.get⟩

theorem stemToCode_ofFn (l : List (B × X)) {N : ℕ} (h : l.length ≤ N) :
    List.ofFn (stemToCode l h).2 = l := List.ofFn_get l

theorem stemToCode_size (size : B → ℕ) (l : List (B × X)) {N : ℕ} (h : l.length ≤ N) :
    chainCodeSize (fun p : B × X => size p.1) (stemToCode l h) = stemSize size l := by
  unfold chainCodeSize stemToCode stemSize
  rw [← List.sum_ofFn]
  change (List.ofFn (fun i : Fin l.length => size (l[i]).1)).sum = _
  exact congrArg List.sum (List.ofFn_getElem_eq_map l (fun p : B × X => size p.1))

section ValidExits

variable (valid : B × X → Prop)

mutual

def SepTree.validExits : SepTree B X → Prop
  | .node b _ ch => ch.validExits b

def SepForest.validExits : B → SepForest B X → Prop
  | _, .nil => True
  | b, .cons x t ch => valid (b,x) ∧ t.validExits ∧ ch.validExits b

end

mutual

def CompressedTree.validExits : CompressedTree B X → Prop
  | .node s b _ ch => (∀ p ∈ s, valid p) ∧ ch.validExits b

def CompressedForest.validExits : B → CompressedForest B X → Prop
  | _, .nil => True
  | b, .cons x t ch => valid (b,x) ∧ t.validExits ∧ ch.validExits b

end

theorem CompressedTree.validExits_prepend (b : B) (x : X) (t : CompressedTree B X)
    (hv : valid (b,x)) (ht : t.validExits valid) :
    (t.prepend b x).validExits valid := by
  cases t
  simp [CompressedTree.validExits,CompressedTree.prepend] at ht ⊢
  exact ⟨⟨hv,ht.1⟩,ht.2⟩

mutual

theorem SepTree.compress_validExits : ∀ t : SepTree B X,
    t.validExits valid → t.compress.validExits valid
  | .node b false (.cons x t .nil), h => by
      simp only [SepTree.validExits,SepForest.validExits] at h
      simp only [SepTree.compress]
      exact CompressedTree.validExits_prepend valid b x t.compress h.1
        (SepTree.compress_validExits t h.2.1)
  | .node b false .nil, _ => by
      simp [SepTree.compress,CompressedTree.validExits,SepForest.compress,
        CompressedForest.validExits]
  | .node b false (.cons x t (.cons y u ch)), h => by
      simp only [SepTree.validExits] at h
      simp only [SepTree.compress,CompressedTree.validExits]
      exact ⟨by simp,SepForest.compress_validExits b (.cons x t (.cons y u ch)) h⟩
  | .node b true ch, h => by
      simp only [SepTree.validExits] at h
      simp only [SepTree.compress,CompressedTree.validExits]
      exact ⟨by simp,SepForest.compress_validExits b ch h⟩

theorem SepForest.compress_validExits : ∀ (b : B) (ch : SepForest B X),
    ch.validExits valid b → ch.compress.validExits valid b
  | _, .nil, _ => by simp [SepForest.compress,CompressedForest.validExits]
  | b, .cons x t ch, h => by
      simp only [SepForest.validExits] at h
      simp only [SepForest.compress,CompressedForest.validExits]
      exact ⟨h.1,SepTree.compress_validExits t h.2.1,SepForest.compress_validExits b ch h.2.2⟩

end

mutual

theorem CompressedTree.payload_validExits :
    ∀ (t : CompressedTree B X), t.validExits valid →
      ∀ p ∈ t.payloads, ∀ e ∈ p.1, valid e
  | .node s b m ch, h, p, hp, e, he => by
      simp only [CompressedTree.validExits] at h
      rw [CompressedTree.payloads_node,List.mem_cons] at hp
      rcases hp with rfl|hp
      · exact h.1 e he
      · exact CompressedForest.payload_validExits b ch h.2 p hp e he

theorem CompressedForest.payload_validExits :
    ∀ (b : B) (ch : CompressedForest B X), ch.validExits valid b →
      ∀ p ∈ ch.payloads, ∀ e ∈ p.1, valid e
  | _, .nil, _, p, hp, _e, _he => by simp [CompressedForest.payloads,CompressedForest.encode,
      List.filterMap_cons,SepToken.payload] at hp
  | b, .cons x t ch, h, p, hp, e, he => by
      simp only [CompressedForest.validExits] at h
      rw [CompressedForest.payloads_cons,List.mem_append] at hp
      rcases hp with hp|hp
      · exact CompressedTree.payload_validExits t h.2.1 p hp e he
      · exact CompressedForest.payload_validExits b ch h.2.2 p hp e he

end

/-- A bounded-length list of valid block/exit pairs gives a dependent
chain code over precisely the valid pairs, not all artificial choices. -/
def validStemCode (l : List (B × X)) {N : ℕ} (h : l.length ≤ N)
    (hv : ∀ p ∈ l, valid p) : ChainCode {p : B × X // valid p} N :=
  ⟨⟨l.length,Nat.lt_succ_of_le h⟩,fun i => ⟨l.get i,hv _ (List.get_mem l i)⟩⟩

def readValidStem {N : ℕ} (p : ChainCode {p : B × X // valid p} N) : List (B × X) :=
  List.ofFn fun i => (p.2 i).1

theorem readValidStem_code (l : List (B × X)) {N : ℕ} (h : l.length ≤ N)
    (hv : ∀ p ∈ l, valid p) : readValidStem valid (validStemCode valid l h hv) = l :=
  List.ofFn_get l

theorem validStemCode_size (size : B → ℕ) (l : List (B × X)) {N : ℕ} (h : l.length ≤ N)
    (hv : ∀ p ∈ l, valid p) :
    chainCodeSize (fun p : {p : B × X // valid p} => size p.1.1)
        (validStemCode valid l h hv) = stemSize size l := by
  unfold chainCodeSize stemSize
  rw [← List.sum_ofFn]
  change (List.ofFn (fun i : Fin l.length => size (l[i]).1)).sum = _
  exact congrArg List.sum (List.ofFn_getElem_eq_map l (fun p : B × X => size p.1))

end ValidExits

#print axioms join_split_tokens
#print axioms splitTokens_injective
#print axioms CompressedTree.payload_size_sum
#print axioms payload_stem_length_le
#print axioms stemToCode_size
#print axioms SepTree.compress_validExits
#print axioms CompressedTree.payload_validExits
#print axioms validStemCode_size

end RandomThresholds.Pruning
