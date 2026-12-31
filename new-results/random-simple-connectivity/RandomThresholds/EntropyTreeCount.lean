import RandomThresholds.EntropyEncoding
import Mathlib.Data.Fintype.Card

/-! Weighted enumeration of the actual recursively-defined compressed trees.
The only geometric input still absent is identification of planar irreducible
map blocks with the abstract block alphabet and enumeration of those blocks. -/
namespace RandomThresholds.Pruning

universe u v
variable {B : Type u} {X : Type v}

abbrev ExactCompressedTree (size : B → ℕ) (valid : B × X → Prop) (j N : ℕ) :=
  { t : CompressedTree B X //
    t.nodeCount = j ∧ t.totalSize size = N ∧ t.validExits valid }

abbrev FullTreeCode (valid : B × X → Prop) (j N : ℕ) :=
  SkeletonCode B {p : B × X // valid p} j j 0 N ×
    (Fin j → Bool) × (Fin (3*j-1) → ShapeData X)

variable (size : B → ℕ) (valid : B × X → Prop)

def payloadAt {j N : ℕ} (t : ExactCompressedTree size valid j N) (i : Fin j) :
    NodeData B X :=
  listToFin t.1.payloads ((CompressedTree.payloads_length _).trans t.2.1) i

theorem payloadAt_mem {j N : ℕ} (t : ExactCompressedTree size valid j N) (i : Fin j) :
    payloadAt size valid t i ∈ t.1.payloads := List.get_mem _ _

theorem payloadAt_length_le (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) (i : Fin j) :
    (payloadAt size valid t i).1.length ≤ N := by
  exact (payload_stem_length_le size hsize t.1 (payloadAt_mem size valid t i)).trans_eq t.2.2.1

theorem payloadAt_valid {j N : ℕ} (t : ExactCompressedTree size valid j N) (i : Fin j) :
    ∀ p ∈ (payloadAt size valid t i).1, valid p :=
  CompressedTree.payload_validExits valid t.1 t.2.2.2 _ (payloadAt_mem size valid t i)

/-- The payload part of the finite tree encoding. -/
def treeSkeletonCode (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) :
    SkeletonCode B {p : B × X // valid p} j j 0 N :=
  (fun i => (payloadAt size valid t i).2.1,
   fun i => validStemCode valid (payloadAt size valid t i).1
     (payloadAt_length_le size valid hsize t i) (payloadAt_valid size valid t i),
   fun i => Fin.elim0 i)

theorem shapeLength {j N : ℕ} (t : ExactCompressedTree size valid j N) :
    (t.1.encode.map SepToken.shape).length = 3*j-1 := by
  have h := CompressedTree.encode_length t.1
  rw [t.2.1] at h
  rw [List.length_map]
  omega

/-- The complete finite code of an actual compressed tree, including
its positional shape word and marks. -/
def encodeFullTree (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) : FullTreeCode valid j N :=
  (treeSkeletonCode size valid hsize t,
   fun i => (payloadAt size valid t i).2.2,
   listToFin (t.1.encode.map SepToken.shape) (shapeLength size valid t))

/-- Reconstruct the node payload list by unfolding the dependent stem codes. -/
def readPayloads {j N : ℕ} (p : FullTreeCode valid j N) : List (NodeData B X) :=
  List.ofFn fun i : Fin j =>
    (readValidStem valid (p.1.2.1 i), p.1.1 i,p.2.1 i)

/-- Reconstruct the preorder token list from finite code arrays. -/
def readFullTree {j N : ℕ} (p : FullTreeCode valid j N) : List (SepToken B X) :=
  joinTokens (List.ofFn p.2.2) (readPayloads valid p)

theorem readPayloads_encodeFullTree (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) :
    readPayloads valid (encodeFullTree size valid hsize t) = t.1.payloads := by
  unfold readPayloads encodeFullTree treeSkeletonCode
  have he : (fun i : Fin j =>
      (readValidStem valid (validStemCode valid (payloadAt size valid t i).1
        (payloadAt_length_le size valid hsize t i) (payloadAt_valid size valid t i)),
        (payloadAt size valid t i).2.1, (payloadAt size valid t i).2.2)) =
      payloadAt size valid t := by
    funext i
    rw [readValidStem_code]
  change List.ofFn _ = _
  rw [he]
  exact listToFin_ofFn _ ((CompressedTree.payloads_length t.1).trans t.2.1)

theorem readFullTree_encodeFullTree (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) :
    readFullTree valid (encodeFullTree size valid hsize t) = t.1.encode := by
  unfold readFullTree
  rw [readPayloads_encodeFullTree]
  have he : List.ofFn (encodeFullTree size valid hsize t).2.2 =
      t.1.encode.map SepToken.shape := listToFin_ofFn _ (shapeLength size valid t)
  rw [he]
  exact join_split_tokens _

theorem encodeFullTree_injective (hsize : ∀ b, 1 ≤ size b) (j N : ℕ) :
    Function.Injective (encodeFullTree size valid hsize :
      ExactCompressedTree size valid j N → FullTreeCode valid j N) := by
  intro t u h
  apply Subtype.ext
  apply CompressedTree.encode_injective
  rw [← readFullTree_encodeFullTree size valid hsize t,
    ← readFullTree_encodeFullTree size valid hsize u,h]

/-- The code's total size is exactly the original tree's total block size. -/
theorem treeSkeletonCode_size (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) :
    skeletonCodeSize size (fun p : {p : B × X // valid p} => size p.1.1)
      (treeSkeletonCode size valid hsize t) = N := by
  unfold skeletonCodeSize treeSkeletonCode
  change (∑ i : Fin j, size (payloadAt size valid t i).2.1) +
    (∑ i : Fin j, chainCodeSize (fun p : {p : B × X // valid p} => size p.1.1)
      (validStemCode valid (payloadAt size valid t i).1
        (payloadAt_length_le size valid hsize t i) (payloadAt_valid size valid t i))) = N
  simp_rw [validStemCode_size]
  rw [← Finset.sum_add_distrib]
  have he : (fun i : Fin j => size (payloadAt size valid t i).2.1 +
      stemSize size (payloadAt size valid t i).1) =
      (fun i : Fin j => payloadSize size (payloadAt size valid t i)) := by
    funext i
    exact Nat.add_comm _ _
  rw [he, ← List.sum_ofFn]
  have hmap : List.ofFn (fun i : Fin j => payloadSize size (payloadAt size valid t i)) =
      t.1.payloads.map (payloadSize size) := by
    change List.ofFn (payloadSize size ∘ payloadAt size valid t) = _
    rw [← List.map_ofFn]
    congr 1
    exact listToFin_ofFn _ ((CompressedTree.payloads_length t.1).trans t.2.1)
  rw [hmap,CompressedTree.payload_size_sum,t.2.2.1]

section FiniteCount

variable [Fintype B] [Fintype X] [DecidablePred valid]

/-- The actual finite code space at total size N. -/
abbrev ExactFullTreeCode (j N : ℕ) :=
  { p : SkeletonCode B {p : B × X // valid p} j j 0 N //
      p ∈ sizeSkeletonCodes size (fun p : {p : B × X // valid p} => size p.1.1) j j 0 N } ×
    (Fin j → Bool) × (Fin (3*j-1) → ShapeData X)

noncomputable def encodeExactFullTree (hsize : ∀ b, 1 ≤ size b)
    {j N : ℕ} (t : ExactCompressedTree size valid j N) : ExactFullTreeCode size valid j N :=
  (⟨(encodeFullTree size valid hsize t).1,by
    classical
    simp only [sizeSkeletonCodes,Finset.mem_filter,Finset.mem_univ,true_and]
    exact treeSkeletonCode_size size valid hsize t⟩,
   (encodeFullTree size valid hsize t).2)

theorem encodeExactFullTree_injective (hsize : ∀ b, 1 ≤ size b) (j N : ℕ) :
    Function.Injective (encodeExactFullTree size valid hsize :
      ExactCompressedTree size valid j N → ExactFullTreeCode size valid j N) := by
  intro t u h
  apply encodeFullTree_injective size valid hsize j N
  exact congrArg (fun p : ExactFullTreeCode size valid j N => (p.1.1,p.2)) h

/-- Actual recursively defined compressed trees of fixed total size N and
j skeleton nodes obey the weighted enumeration bound. -/
theorem compressedTree_card_le (hsize : ∀ b, 1 ≤ size b) (z : ℝ) (hz : 0 < z)
    (hmB : ∑ b, z^(size b) ≤ 1)
    (hmC : ∑ p : {p : B × X // valid p}, z^(size p.1.1) ≤ 37/64)
    (j N : ℕ) :
    (Nat.card (ExactCompressedTree size valid j N) : ℝ) ≤
      (64/27)^j / z^N * (2:ℝ)^j * ((Fintype.card X : ℝ) + 2)^(3*j-1) := by
  classical
  have hinj := encodeExactFullTree_injective size valid hsize j N
  have hfin : Finite (ExactCompressedTree size valid j N) := Finite.of_injective _ hinj
  let _ := Fintype.ofFinite (ExactCompressedTree size valid j N)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [← Nat.card_eq_fintype_card] at hcard
  have hcast : (Nat.card (ExactCompressedTree size valid j N):ℝ) ≤
      (Fintype.card (ExactFullTreeCode size valid j N):ℝ) := by exact_mod_cast hcard
  have hC := sizeSkeletonCodes_card_le size (fun p : {p : B × X // valid p} => size p.1.1)
    z hz hmB hmC j j 0 N
  simp only [pow_zero,one_mul] at hC
  have hval : Fintype.card (ExactFullTreeCode size valid j N) =
      (sizeSkeletonCodes size (fun p : {p : B × X // valid p} => size p.1.1) j j 0 N).card *
      (2^j * (Fintype.card X+2)^(3*j-1)) := by
    simp [ExactFullTreeCode, ShapeData, Nat.add_assoc]
  rw [hval,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at hcast
  calc
    _ ≤ _ := hcast
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- Original ordered trees with all leaves marked and at most J marked
vertices, total block size N, and valid exit choices. -/
abbrev MarkedSepTrees (J N : ℕ) :=
  {t : SepTree B X //
    t.totalSize size = N ∧ t.validExits valid ∧ t.leavesMarked ∧ t.markCount ≤ J}

/-- The possible skeleton dimensions are at most 2J. -/
def compressMarkedTree {J N : ℕ} (t : MarkedSepTrees size valid J N) :
    Σ j : Fin (2*J+1), ExactCompressedTree size valid j.val N := by
  have ht := SepTree.nodeCount_compress_le t.1 t.2.2.2.1
  have hmark := t.2.2.2.2
  exact ⟨⟨t.1.compress.nodeCount,by omega⟩,
    ⟨t.1.compress,rfl,(SepTree.totalSize_compress size t.1).trans t.2.1,
      SepTree.compress_validExits valid t.1 t.2.2.1⟩⟩

omit [Fintype B] [Fintype X] [DecidablePred valid] in
theorem compressMarkedTree_injective (J N : ℕ) :
    Function.Injective (compressMarkedTree size valid :
      MarkedSepTrees size valid J N →
      Σ j : Fin (2*J+1), ExactCompressedTree size valid j.val N) := by
  intro t u h
  apply Subtype.ext
  apply SepTree.compress_injective
  exact congrArg (fun p : Σ j : Fin (2*J+1), ExactCompressedTree size valid j.val N =>
    p.2.1) h

/-- All marked original separator trees satisfy a uniform weighted count,
with no factor depending on the number of suppressed unary nodes. -/
theorem markedSepTrees_card_le (hsize : ∀ b, 1 ≤ size b) (z : ℝ) (hz : 0 < z)
    (hmB : ∑ b, z^(size b) ≤ 1)
    (hmC : ∑ p : {p : B × X // valid p}, z^(size p.1.1) ≤ 37/64)
    (J N : ℕ) :
    (Nat.card (MarkedSepTrees size valid J N):ℝ) ≤
      ((2*J+1:ℕ):ℝ) * ((64/27)^ (2*J) / z^N * 2^(2*J) *
        ((Fintype.card X:ℝ)+2)^(6*J)) := by
  classical
  have h : ∀ j : Fin (2*J+1),
      Finite (ExactCompressedTree size valid j.val N) :=
    fun j => Finite.of_injective _ (encodeExactFullTree_injective size valid hsize j.val N)
  let _ (j : Fin (2*J+1)) : Fintype (ExactCompressedTree size valid j.val N) :=
    @Fintype.ofFinite _ (h j)
  have hf : Finite (MarkedSepTrees size valid J N) :=
    Finite.of_injective _ (compressMarkedTree_injective size valid J N)
  let _ := Fintype.ofFinite (MarkedSepTrees size valid J N)
  have hcard := Fintype.card_le_of_injective _ (compressMarkedTree_injective size valid J N)
  rw [Fintype.card_sigma] at hcard
  have hcast : (Nat.card (MarkedSepTrees size valid J N):ℝ) ≤
      ∑ j : Fin (2*J+1), (Nat.card (ExactCompressedTree size valid j.val N):ℝ) := by
    simp_rw [Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  calc
    _ ≤ _ := hcast
    _ ≤ ∑ j : Fin (2*J+1), ((64/27)^ (2*J) / z^N * 2^(2*J) *
        ((Fintype.card X:ℝ)+2)^(6*J)) := by
      apply Finset.sum_le_sum
      intro j _
      refine (compressedTree_card_le size valid hsize z hz hmB hmC j.val N).trans ?_
      have hj : j.val ≤ 2*J := by omega
      have hpow : (64/27:ℝ)^j.val ≤ (64/27:ℝ)^(2*J) :=
        pow_le_pow_right₀ (by norm_num) hj
      have hpow2 : (2:ℝ)^j.val ≤ (2:ℝ)^(2*J) :=
        pow_le_pow_right₀ (by norm_num) hj
      have hnX : 0 ≤ (Fintype.card X:ℝ) := Nat.cast_nonneg _
      have hpow3 : ((Fintype.card X:ℝ)+2)^(3*j.val-1) ≤
          ((Fintype.card X:ℝ)+2)^(6*J) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      apply mul_le_mul
      · exact mul_le_mul (div_le_div_of_nonneg_right hpow (pow_nonneg hz.le _))
          hpow2 (by positivity) (by positivity)
      · exact hpow3
      · positivity
      · positivity
    _ = _ := by simp [nsmul_eq_mul]

end FiniteCount

#print axioms readFullTree_encodeFullTree
#print axioms encodeFullTree_injective
#print axioms treeSkeletonCode_size
#print axioms encodeExactFullTree_injective
#print axioms compressedTree_card_le
#print axioms markedSepTrees_card_le

end RandomThresholds.Pruning
