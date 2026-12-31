import RandomThresholds.EntropySkeleton

/-! An explicit invertible compression of rooted ordered decomposition trees.
A node has a block label, a mark flag, and an ordered list of child slots.
An unmarked node with exactly one child is represented by its block and exit
slot in a chain rather than a skeleton node. This module proves reconstruction,
size and skeleton properties without assuming a compression function. -/
namespace RandomThresholds.Pruning
universe u v

mutual

inductive SepTree (B : Type u) (X : Type v)
  | node : B → Bool → SepForest B X → SepTree B X

inductive SepForest (B : Type u) (X : Type v)
  | nil : SepForest B X
  | cons : X → SepTree B X → SepForest B X → SepForest B X

end

mutual

inductive CompressedTree (B : Type u) (X : Type v)
  | node : List (B × X) → B → Bool → CompressedForest B X → CompressedTree B X

inductive CompressedForest (B : Type u) (X : Type v)
  | nil : CompressedForest B X
  | cons : X → CompressedTree B X → CompressedForest B X → CompressedForest B X

end

variable {B X : Type*}

def CompressedTree.prepend (b : B) (x : X) : CompressedTree B X → CompressedTree B X
  | .node s c m ch => .node ((b,x)::s) c m ch

mutual

/-- Compress maximal unmarked single-child chains. -/
def SepTree.compress : SepTree B X → CompressedTree B X
  | .node b false (.cons x t .nil) => (t.compress).prepend b x
  | .node b m ch => .node [] b m ch.compress

def SepForest.compress : SepForest B X → CompressedForest B X
  | .nil => .nil
  | .cons x t ch => .cons x t.compress ch.compress

end

def expandChain : List (B × X) → SepTree B X → SepTree B X
  | [], t => t
  | (b,x)::s, t => .node b false (.cons x (expandChain s t) .nil)

mutual

/-- Expand the chain stem above each skeleton node. -/
def CompressedTree.expand : CompressedTree B X → SepTree B X
  | .node s b m ch => expandChain s (.node b m ch.expand)

def CompressedForest.expand : CompressedForest B X → SepForest B X
  | .nil => .nil
  | .cons x t ch => .cons x t.expand ch.expand

end

theorem CompressedTree.expand_prepend (b : B) (x : X) (t : CompressedTree B X) :
    (t.prepend b x).expand = SepTree.node b false (SepForest.cons x t.expand SepForest.nil) := by
  cases t
  rfl

mutual

/-- Reconstruction is exact for every original ordered decomposition tree. -/
theorem SepTree.expand_compress : ∀ t : SepTree B X, t.compress.expand = t
  | .node b false (.cons x t .nil) => by
      simp [SepTree.compress, CompressedTree.expand_prepend, SepTree.expand_compress t]
  | .node b false .nil => by simp [SepTree.compress, CompressedTree.expand, expandChain,
      SepForest.compress,CompressedForest.expand]
  | .node b false (.cons x t (.cons y u ch)) => by
      simp [SepTree.compress, CompressedTree.expand, expandChain,
        SepForest.compress,CompressedForest.expand, SepTree.expand_compress t,
        SepTree.expand_compress u, SepForest.expand_compress ch]
  | .node b true ch => by
      simp [SepTree.compress, CompressedTree.expand, expandChain, SepForest.expand_compress ch]

theorem SepForest.expand_compress : ∀ ch : SepForest B X, ch.compress.expand = ch
  | .nil => rfl
  | .cons x t ch => by
    simp [SepForest.compress,CompressedForest.expand,
      SepTree.expand_compress t,SepForest.expand_compress ch]

end

theorem SepTree.compress_injective : Function.Injective (SepTree.compress :
    SepTree B X → CompressedTree B X) := by
  intro t u h
  rw [← SepTree.expand_compress t, ← SepTree.expand_compress u, h]

mutual

def SepTree.totalSize (size : B → ℕ) : SepTree B X → ℕ
  | .node b _ ch => size b + ch.totalSize size

def SepForest.totalSize (size : B → ℕ) : SepForest B X → ℕ
  | .nil => 0
  | .cons _ t ch => t.totalSize size + ch.totalSize size

end

def stemSize (size : B → ℕ) (s : List (B × X)) : ℕ := (s.map fun p => size p.1).sum

mutual

def CompressedTree.totalSize (size : B → ℕ) : CompressedTree B X → ℕ
  | .node s b _ ch => stemSize size s + size b + ch.totalSize size

def CompressedForest.totalSize (size : B → ℕ) : CompressedForest B X → ℕ
  | .nil => 0
  | .cons _ t ch => t.totalSize size + ch.totalSize size

end

theorem CompressedTree.totalSize_prepend (size : B → ℕ) (b : B) (x : X)
    (t : CompressedTree B X) :
    (t.prepend b x).totalSize size = size b + t.totalSize size := by
  cases t
  simp [CompressedTree.prepend,CompressedTree.totalSize,stemSize]
  omega

mutual

/-- Chain suppression preserves the sum of block sizes, with no cost per
suppressed node other than its recorded block. -/
theorem SepTree.totalSize_compress (size : B → ℕ) :
    ∀ t : SepTree B X, t.compress.totalSize size = t.totalSize size
  | .node b false (.cons x t .nil) => by
      simp [SepTree.compress, CompressedTree.totalSize_prepend, SepTree.totalSize,
        SepForest.totalSize, SepTree.totalSize_compress size t]
  | .node b false .nil => by simp [SepTree.compress, CompressedTree.totalSize,
      stemSize, SepForest.compress,CompressedForest.totalSize,SepTree.totalSize,
      SepForest.totalSize]
  | .node b false (.cons x t (.cons y u ch)) => by
      simp [SepTree.compress, CompressedTree.totalSize,stemSize, SepForest.compress,
        CompressedForest.totalSize, SepTree.totalSize,SepForest.totalSize,
        SepTree.totalSize_compress size t, SepTree.totalSize_compress size u,
        SepForest.totalSize_compress size ch]
  | .node b true ch => by
      simp [SepTree.compress, CompressedTree.totalSize,stemSize, SepTree.totalSize,
        SepForest.totalSize_compress size ch]

theorem SepForest.totalSize_compress (size : B → ℕ) :
    ∀ ch : SepForest B X, ch.compress.totalSize size = ch.totalSize size
  | .nil => rfl
  | .cons x t ch => by
    simp [SepForest.compress,CompressedForest.totalSize,SepForest.totalSize,
      SepTree.totalSize_compress size t,SepForest.totalSize_compress size ch]

end

/-! Skeleton size accounting directly on the recursive trees. -/

def SepForest.childCount : SepForest B X → ℕ
  | .nil => 0
  | .cons _ _ ch => ch.childCount + 1

mutual

def SepTree.markCount : SepTree B X → ℕ
  | .node _ m ch => (if m then 1 else 0) + ch.markCount

def SepForest.markCount : SepForest B X → ℕ
  | .nil => 0
  | .cons _ t ch => t.markCount + ch.markCount

end

mutual

def SepTree.leavesMarked : SepTree B X → Prop
  | .node _ m ch => (m = true ∨ 0 < ch.childCount) ∧ ch.leavesMarked

def SepForest.leavesMarked : SepForest B X → Prop
  | .nil => True
  | .cons _ t ch => t.leavesMarked ∧ ch.leavesMarked

end

mutual

def CompressedTree.nodeCount : CompressedTree B X → ℕ
  | .node _ _ _ ch => 1 + ch.nodeCount

def CompressedForest.nodeCount : CompressedForest B X → ℕ
  | .nil => 0
  | .cons _ t ch => t.nodeCount + ch.nodeCount

end

theorem CompressedTree.nodeCount_prepend (b : B) (x : X) (t : CompressedTree B X) :
    (t.prepend b x).nodeCount = t.nodeCount := by cases t; rfl

mutual

/-- In the explicit compressed tree, at most 2J−1 skeleton nodes remain
when every leaf carries a mark. -/
theorem SepTree.nodeCount_compress_le : ∀ t : SepTree B X,
    t.leavesMarked → t.compress.nodeCount+1 ≤ 2*t.markCount
  | .node b false (.cons x t .nil), h => by
      have ht := SepTree.nodeCount_compress_le t h.2.1
      simpa [SepTree.compress, CompressedTree.nodeCount_prepend, SepTree.markCount,
        SepForest.markCount] using ht
  | .node _ false .nil, h => by
      simp [SepTree.leavesMarked,SepForest.childCount] at h
  | .node b false (.cons x t (.cons y u ch)), h => by
      have hf := SepForest.nodeCount_compress_le (.cons x t (.cons y u ch)) h.2
      simp only [SepTree.compress, CompressedTree.nodeCount, SepTree.markCount,
        Bool.false_eq_true,ite_false,zero_add] 
      simp only [SepForest.childCount] at hf
      omega
  | .node b true ch, h => by
      have hf := SepForest.nodeCount_compress_le ch h.2
      simp only [SepTree.compress,CompressedTree.nodeCount, SepTree.markCount,
        ite_true]
      omega

theorem SepForest.nodeCount_compress_le : ∀ ch : SepForest B X,
    ch.leavesMarked → ch.compress.nodeCount + ch.childCount ≤ 2*ch.markCount
  | .nil, _ => by simp [SepForest.compress,CompressedForest.nodeCount,
        SepForest.childCount,SepForest.markCount]
  | .cons x t ch, h => by
      have ht := SepTree.nodeCount_compress_le t h.1
      have hf := SepForest.nodeCount_compress_le ch h.2
      simp only [SepForest.compress,CompressedForest.nodeCount,
        SepForest.childCount,SepForest.markCount]
      omega

end

/-- Preorder encoding of a compressed separator tree. Each node contributes
a node token carrying its stem, block and mark, one close token, and one
child-slot token per outgoing tree edge. -/
inductive SepToken (B : Type u) (X : Type v)
  | node : List (B × X) → B → Bool → SepToken B X
  | child : X → SepToken B X
  | close : SepToken B X

mutual

def CompressedTree.encode : CompressedTree B X → List (SepToken B X)
  | .node s b m ch => .node s b m :: ch.encode

def CompressedForest.encode : CompressedForest B X → List (SepToken B X)
  | .nil => [.close]
  | .cons x t ch => .child x :: (t.encode ++ ch.encode)

end

mutual

def decodeTree : ℕ → List (SepToken B X) →
    Option (CompressedTree B X × List (SepToken B X))
  | 0, _ => none
  | n+1, .node s b m :: rest =>
      (decodeForest n rest).map fun p => (.node s b m p.1,p.2)
  | _+1, _ => none

def decodeForest : ℕ → List (SepToken B X) →
    Option (CompressedForest B X × List (SepToken B X))
  | 0, _ => none
  | _+1, .close :: rest => some (.nil,rest)
  | n+1, .child x :: rest => do
      let (t,rest') ← decodeTree n rest
      let (ch,tail) ← decodeForest n rest'
      return (.cons x t ch,tail)
  | _+1, _ => none

end

mutual

theorem CompressedTree.encode_length :
    ∀ t : CompressedTree B X, t.encode.length+1 = 3*t.nodeCount
  | .node s b m ch => by
      have h := CompressedForest.encode_length ch
      simp only [CompressedTree.encode,List.length_cons,CompressedTree.nodeCount]
      omega

theorem CompressedForest.encode_length :
    ∀ ch : CompressedForest B X, ch.encode.length = 3*ch.nodeCount+1
  | .nil => rfl
  | .cons x t ch => by
      have ht := CompressedTree.encode_length t
      have hc := CompressedForest.encode_length ch
      simp only [CompressedForest.encode, List.length_cons,List.length_append,
        CompressedForest.nodeCount]
      omega

end

mutual

/-- The prefix decoder returns the original tree and leaves the suffix
unchanged, with enough fuel for the encoded prefix. -/
theorem CompressedTree.decode_encode :
    ∀ (t : CompressedTree B X) (n : ℕ) (rest : List (SepToken B X)),
    t.encode.length ≤ n → decodeTree n (t.encode ++ rest) = some (t,rest)
  | .node s b m ch, n, rest, h => by
      cases n with
      | zero => simp [CompressedTree.encode] at h
      | succ n =>
        have hn : ch.encode.length ≤ n := by
          simp only [CompressedTree.encode,List.length_cons] at h
          omega
        simp [CompressedTree.encode, decodeTree, CompressedForest.decode_encode ch n rest hn]

theorem CompressedForest.decode_encode :
    ∀ (ch : CompressedForest B X) (n : ℕ) (rest : List (SepToken B X)),
    ch.encode.length ≤ n → decodeForest n (ch.encode ++ rest) = some (ch,rest)
  | .nil, n, rest, h => by
      cases n with
      | zero => simp [CompressedForest.encode] at h
      | succ n => rfl
  | .cons x t ch, n, rest, h => by
      cases n with
      | zero => simp [CompressedForest.encode] at h
      | succ n =>
        have ht : t.encode.length ≤ n := by
          simp only [CompressedForest.encode,List.length_cons,List.length_append] at h
          omega
        have hc : ch.encode.length ≤ n := by
          simp only [CompressedForest.encode,List.length_cons,List.length_append] at h
          omega
        simp [CompressedForest.encode,decodeForest,List.append_assoc,
          CompressedTree.decode_encode t n (ch.encode ++ rest) ht,
          CompressedForest.decode_encode ch n rest hc]

end

theorem CompressedTree.encode_injective : Function.Injective (CompressedTree.encode :
    CompressedTree B X → List (SepToken B X)) := by
  intro t u h
  have ht := CompressedTree.decode_encode t t.encode.length [] le_rfl
  have hu := CompressedTree.decode_encode u t.encode.length [] (by rw [h])
  rw [h] at ht
  rw [h] at hu
  exact Prod.mk.inj (Option.some.inj (ht.symm.trans hu)) |>.1

/-- The actual original-tree encoding is injective and its token length
depends only on the number of marks, not on suppressed chain length. -/
theorem SepTree.compressed_encoding (t : SepTree B X) (ht : t.leavesMarked) :
    (t.compress.encode.length+1 ≤ 3*(2*t.markCount-1)) ∧
    ∀ u : SepTree B X, u.compress.encode = t.compress.encode → u = t := by
  refine ⟨?_, ?_⟩
  · have hh := SepTree.nodeCount_compress_le t ht
    rw [CompressedTree.encode_length]
    omega
  · intro u hu
    exact SepTree.compress_injective (CompressedTree.encode_injective hu)

#print axioms SepTree.expand_compress
#print axioms SepTree.compress_injective
#print axioms SepTree.totalSize_compress
#print axioms SepTree.nodeCount_compress_le
#print axioms CompressedTree.decode_encode
#print axioms SepTree.compressed_encoding

end RandomThresholds.Pruning
