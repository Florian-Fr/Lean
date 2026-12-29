module

public import TopComb.CubeRips.Earlier
public import TopComb.CubeRips.Matching

/-! # Initial segments of the Hamming cube

In binary order the link of the last vertex at scale two has
the intersecting-pair description of Lemma 7 of arXiv:2103.01040.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset TauCeti.SetLike PreAbstractSimplicialComplex HammingVR Nat

/-- The Rips complex on the words of value less than `m`. -/
def initial (n m r : ℕ) : PreAbstractSimplicialComplex (Word n) where
  faces := {σ | σ.Nonempty ∧ (∀ x ∈ σ, ofBits x < m) ∧
    ∀ x ∈ σ, ∀ y ∈ σ, hammingDist x y ≤ r}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1,fun _ hb hn =>
    ⟨hn,fun x hx => ha.2.1 x (hb hx),fun x hx y hy => ha.2.2 x (hb hx) y (hb hy)⟩⟩

variable {n m r : ℕ} {x : Word n} {σ : Finset (Word n)}

theorem mem_initial : σ ∈ initial n m r ↔ σ.Nonempty ∧ (∀ x ∈ σ, ofBits x < m) ∧
    ∀ x ∈ σ, ∀ y ∈ σ, hammingDist x y ≤ r := Iff.rfl

theorem initial_full (n r : ℕ) :
    initial n (2^n) r = (vr n r).toPreAbstractSimplicialComplex := by
  ext σ
  change σ ∈ initial n (2^n) r ↔ σ ∈ vr n r
  rw [mem_initial]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun _ _ => ofBits_lt_two_pow _,h.2⟩⟩

theorem delete_last (x : Word n) (r : ℕ) :
    deletion (initial n (ofBits x+1) r) {x} = initial n (ofBits x) r := by
  ext σ
  change σ ∈ deletion (initial n (ofBits x+1) r) {x} ↔ σ ∈ initial n (ofBits x) r
  rw [mem_deletion,singleton_subset_iff,mem_initial,mem_initial]
  constructor
  · rintro ⟨⟨hn,h,h'⟩,hx⟩
    refine ⟨hn,fun y hy => lt_of_le_of_ne (Nat.le_of_lt_succ (h y hy)) ?_,h'⟩
    exact fun he => hx (value_injective he ▸ hy)
  rintro ⟨hn,h,h'⟩
  exact ⟨⟨hn,fun y hy => Nat.lt_succ_of_lt (h y hy),h'⟩,fun hx => (h x hx).false⟩

theorem mem_link_last :
    σ ∈ link (initial n (ofBits x+1) r) {x} ↔ σ.Nonempty ∧
      (∀ y ∈ σ, ofBits y < ofBits x ∧ hammingDist x y ≤ r) ∧
      ∀ y ∈ σ, ∀ z ∈ σ, hammingDist y z ≤ r := by
  rw [mem_link_nonempty,Finset.disjoint_singleton_right,
    Finset.union_comm,← Finset.insert_eq,mem_initial]
  constructor
  · rintro ⟨hn,hx,_,hv,hd⟩
    have h (y : Word n) (hy : y ∈ σ) : ofBits y < ofBits x ∧ hammingDist x y ≤ r := by
      refine ⟨lt_of_le_of_ne (le_of_lt_succ (hv y (mem_insert_of_mem hy))) ?_,
        hd x (mem_insert_self _ _) y (mem_insert_of_mem hy)⟩
      exact fun he => hx (value_injective he ▸ hy)
    exact ⟨hn,h,fun y hy z hz => hd y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)⟩
  rintro ⟨hn,h,hd⟩
  refine ⟨hn,fun hx => (h x hx).1.false,insert_nonempty _ _,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact lt_succ_self _
    exact Nat.lt_succ_of_lt (h y hy).1
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|hy₁ <;> rcases mem_insert.mp hz with rfl|hz₁
  · simp
  · exact (h _ hz₁).2
  · rw [hammingDist_comm]
    exact (h _ hy₁).2
  exact hd _ hy₁ _ hz₁

/-- Link of the last vertex in binary order, at scale two. -/
def earlierLink (x : Word n) := link (initial n (ofBits x+1) 2) {x}

theorem mem_earlierLink : σ ∈ earlierLink x ↔ σ.Nonempty ∧ (∀ y ∈ σ, Earlier x y) ∧
    ∀ y ∈ σ, ∀ z ∈ σ, ∃ i ∈ label x y, i ∈ label x z := by
  rw [earlierLink,mem_link_last]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  exact forall_congr' fun y => forall_congr' fun hy => forall_congr' fun z =>
    forall_congr' fun hz => close_iff (Earlier.pos (h y hy)) (Earlier.pos (h z hz))
      (h y hy).2 (h z hz).2

/-- Pair labelling of the link, with the leading bit as distinguished coordinate. -/
def earlierLabels (hx : 0 < ofBits x) :
    Labels (earlierLink x) (ones x) ((ones x).max' (ones_nonempty hx)) where
  top := max'_mem _ _
  pos := (pos_le (max'_mem _ _)).1
  high := fun _ ha => le_max' _ _ ha
  active := Earlier x
  lab := label x
  edge := flip x
  sound := fun _ h => h.pair
  realize := fun _ ha _ hb => realize ha hb
  unique := fun _ _ _ _ h => label_inj x h
  face := fun _ => mem_earlierLink

end TopComb.CubeRips
