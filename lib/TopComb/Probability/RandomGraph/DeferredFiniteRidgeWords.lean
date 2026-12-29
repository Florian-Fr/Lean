module

public import TopComb.Probability.RandomGraph.DeferredForestAddress
public import TopComb.Probability.RandomGraph.DeferredOnlineForest

/-! # Finite addresses for the online ridge words

A bounded seed number and a bounded list of offspring/position letters
give exactly one finite regular-tree address. The partial encoder checks
all three bounds, and its decoder commutes with extension by a subtree
prefix. -/

@[expose] public section
noncomputable section

open Function Finset
open scoped Classical

namespace TopComb.RandomGraph

/-- A seed number and a bounded regular-tree address. -/
abbrev FiniteRidgeAddress (S D d cap : ℕ) := Fin S × RegularPoissonAddress D d cap

/-- Forget the proof bounding an offspring slot. -/
def finiteRidgeLetter {D d : ℕ} (a : Fin D × Fin d) : ℕ × Fin d :=
  (a.1.val,a.2)

theorem finiteRidgeLetter_injective (D d : ℕ) :
    Function.Injective (finiteRidgeLetter (D := D) (d := d)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun p : ℕ × Fin d => p.2) h)

/-- Regard a list of bounded natural-number slots as a list of Fin slots. -/
def boundedRidgeLetters (D d : ℕ) (l : List (ℕ × Fin d))
    (h : ∀ b ∈ l, b.1 < D) : List (Fin D × Fin d) :=
  l.pmap (fun b hb => (⟨b.1,hb⟩,b.2)) h

theorem boundedRidgeLetters_length (D d : ℕ) (l : List (ℕ × Fin d))
    (h : ∀ b ∈ l, b.1 < D) :
    (boundedRidgeLetters D d l h).length = l.length :=
  List.length_pmap

theorem finiteRidgeLetter_map_bounded (D d : ℕ) (l : List (ℕ × Fin d))
    (h : ∀ b ∈ l, b.1 < D) :
    (boundedRidgeLetters D d l h).map finiteRidgeLetter = l := by
  unfold boundedRidgeLetters
  rw [List.map_pmap]
  change List.pmap (fun (b : ℕ × Fin d) (_ : b.1 < D) => b) l h = l
  rw [List.pmap_eq_map]
  simp

/-- Decode a finite address to the stable online word. -/
def finiteRidgeDecode (S D d cap : ℕ) (a : FiniteRidgeAddress S D d cap) : RidgeWord d :=
  (a.1.val,(regularAddressList D d cap a.2).map finiteRidgeLetter)

/-- The exact three bounds for a word to belong to the finite address array. -/
def FiniteRidgeWordBound (S D d cap : ℕ) (w : RidgeWord d) : Prop :=
  w.1 < S ∧ w.2.length < cap ∧ ∀ b ∈ w.2, b.1 < D

theorem finiteRidgeDecode_bound (S D d cap : ℕ) (a : FiniteRidgeAddress S D d cap) :
    FiniteRidgeWordBound S D d cap (finiteRidgeDecode S D d cap a) := by
  refine ⟨a.1.isLt,?_,?_⟩
  · simp only [finiteRidgeDecode,List.length_map]
    exact regularAddressList_length_lt D d cap a.2
  · intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.1 hb
    exact x.1.isLt

theorem finiteRidgeDecode_injective (S D d cap : ℕ) :
    Function.Injective (finiteRidgeDecode S D d cap) := by
  intro a b h
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst h)
  · apply regularAddressList_injective D d cap
    exact (List.map_injective_iff.2 (finiteRidgeLetter_injective D d)) (congrArg Prod.snd h)

/-- Encode a word once its seed, depth and offspring-slot bounds are known. -/
def finiteRidgeEncodeBounded (S D d cap : ℕ) (w : RidgeWord d)
    (h : FiniteRidgeWordBound S D d cap w) : FiniteRidgeAddress S D d cap :=
  (⟨w.1,h.1⟩,regularAddressOfList D d cap (boundedRidgeLetters D d w.2 h.2.2)
    (by rw [boundedRidgeLetters_length]; exact h.2.1))

theorem finiteRidgeDecode_encodeBounded (S D d cap : ℕ) (w : RidgeWord d)
    (h : FiniteRidgeWordBound S D d cap w) :
    finiteRidgeDecode S D d cap (finiteRidgeEncodeBounded S D d cap w h) = w := by
  apply Prod.ext
  · rfl
  · simp [finiteRidgeDecode,finiteRidgeEncodeBounded,regularAddressList_ofList,
      finiteRidgeLetter_map_bounded]

/-- A partial encoder for arbitrary online words. -/
def finiteRidgeEncode (S D d cap : ℕ) (w : RidgeWord d) :
    Option (FiniteRidgeAddress S D d cap) :=
  if h : FiniteRidgeWordBound S D d cap w then
    some (finiteRidgeEncodeBounded S D d cap w h) else none

theorem finiteRidgeEncode_eq_some_of_bound (S D d cap : ℕ) (w : RidgeWord d)
    (h : FiniteRidgeWordBound S D d cap w) :
    finiteRidgeEncode S D d cap w = some (finiteRidgeEncodeBounded S D d cap w h) := by
  rw [finiteRidgeEncode,dite_eq_left h]

theorem finiteRidgeEncode_eq_none_iff (S D d cap : ℕ) (w : RidgeWord d) :
    finiteRidgeEncode S D d cap w = none ↔ ¬ FiniteRidgeWordBound S D d cap w := by
  by_cases h : FiniteRidgeWordBound S D d cap w <;> simp [finiteRidgeEncode,h]

theorem finiteRidgeEncode_decode (S D d cap : ℕ) (a : FiniteRidgeAddress S D d cap) :
    finiteRidgeEncode S D d cap (finiteRidgeDecode S D d cap a) = some a := by
  have hb := finiteRidgeDecode_bound S D d cap a
  rw [finiteRidgeEncode_eq_some_of_bound S D d cap _ hb]
  apply congrArg some
  apply finiteRidgeDecode_injective S D d cap
  exact finiteRidgeDecode_encodeBounded S D d cap _ hb

theorem finiteRidgeEncode_eq_some_iff (S D d cap : ℕ) (w : RidgeWord d)
    (a : FiniteRidgeAddress S D d cap) :
    finiteRidgeEncode S D d cap w = some a ↔ finiteRidgeDecode S D d cap a = w := by
  constructor
  · intro h
    by_cases hb : FiniteRidgeWordBound S D d cap w
    · rw [finiteRidgeEncode_eq_some_of_bound S D d cap w hb] at h
      rw [← Option.some.inj h,finiteRidgeDecode_encodeBounded]
    · simp [finiteRidgeEncode,hb] at h
  · intro h
    rw [← h,finiteRidgeEncode_decode]

/-- The regular subtree at a finite decoded word embeds into a larger
finite capped tree, with its seed unchanged. -/
def finiteRidgePrefixEmbedding (S D d cap t cap' : ℕ)
    (a : FiniteRidgeAddress S D d cap)
    (hfit : (finiteRidgeDecode S D d cap a).2.length + t ≤ cap') :
    RegularPoissonAddress D d t ↪ FiniteRidgeAddress S D d cap' where
  toFun b := (a.1,regularPrefixEmbedding D d t cap' (regularAddressList D d cap a.2)
    (by simpa [finiteRidgeDecode] using hfit) b)
  inj' := fun _ _ h => (regularPrefixEmbedding D d t cap' (regularAddressList D d cap a.2)
    (by simpa [finiteRidgeDecode] using hfit)).injective (congrArg Prod.snd h)

theorem finiteRidgeDecode_prefixEmbedding (S D d cap t cap' : ℕ)
    (a : FiniteRidgeAddress S D d cap)
    (hfit : (finiteRidgeDecode S D d cap a).2.length + t ≤ cap')
    (b : RegularPoissonAddress D d t) :
    finiteRidgeDecode S D d cap' (finiteRidgePrefixEmbedding S D d cap t cap' a hfit b) =
      ((finiteRidgeDecode S D d cap a).1,
        (finiteRidgeDecode S D d cap a).2 ++
          (regularAddressList D d t b).map finiteRidgeLetter) := by
  simp [finiteRidgeDecode,finiteRidgePrefixEmbedding,regularPrefixEmbedding,
    regularAddressList_ofList,List.map_append]

/-- The same subtree embedding, with a primary (false) query tag. -/
def finiteRidgeTaggedPrefixEmbedding (S D d cap t cap' : ℕ)
    (a : FiniteRidgeAddress S D d cap)
    (hfit : (finiteRidgeDecode S D d cap a).2.length+t ≤ cap') :
    RegularPoissonAddress D d t ↪ FiniteRidgeAddress S D d cap' × Bool where
  toFun b := (finiteRidgePrefixEmbedding S D d cap t cap' a hfit b,false)
  inj' := fun _ _ h => (finiteRidgePrefixEmbedding S D d cap t cap' a hfit).injective
    (congrArg Prod.fst h)

theorem card_finiteRidgeAddress_le (S D d cap : ℕ) :
    Fintype.card (FiniteRidgeAddress S D d cap) ≤ S*(D*d+1)^cap := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_regularPoissonAddress_le D d cap)

end TopComb.RandomGraph
