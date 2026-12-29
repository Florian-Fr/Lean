module

public import TopComb.TopologicalPach.SignedMultipartiteCore

@[expose] public section

/-!
# Ordered-color slices and support counts

Split a complete multipartite complex at its first color. The coboundary of a
cochain on a simplex containing a vertex of that color is its value on the
opposite face minus the coboundary of its slice.
-/

noncomputable section

open Finset TopComb.Expansion
open scoped Classical

namespace TopComb.TopologicalPach

variable {κ β K : Type*} [LinearOrder κ] [DecidableEq β] [Field K]
variable [LinearOrder (κ × β)]

/-- Slice of a cochain obtained by adjoining one vertex of a first color. -/
def signedSlice (i : κ) (a : β) (φ : Finset (κ × β) → K) : Finset (κ × β) → K :=
  fun s => φ (insert (i,a) s)

omit [LinearOrder κ] [DecidableEq β] [LinearOrder (κ × β)] in
/-- Signed coboundary identity for a vertex strictly before every vertex of a face. -/
theorem signedCobd_insert_first {V : Type*} [LinearOrder V] (φ : Finset V → K) (v : V)
    (s : Finset V) (hv : ∀ w ∈ s, v < w) :
    signedCobd K φ (insert v s) = φ s - signedCobd K (fun t => φ (insert v t)) s := by
  have hn : v ∉ s := fun h => lt_irrefl _ (hv _ h)
  have hs0 : SetChain.sgn K (insert v s) v = 1 := by
    have he : (insert v s).filter (· < v) = ∅ := by
      ext w
      simp only [mem_filter,mem_insert,notMem_empty,iff_false,not_and]
      rintro (rfl | h)
      · exact lt_irrefl _
      · exact not_lt_of_gt (hv _ h)
    simp [SetChain.sgn,SetChain.pos,he]
  have hs1 (w : V) (hw : w ∈ s) :
      SetChain.sgn K (insert v s) w = -SetChain.sgn K s w := by
    unfold SetChain.sgn SetChain.pos
    rw [filter_insert,ite_eq_left (hv _ hw),card_insert_of_notMem (fun h => hn (mem_filter.1 h).1),
      pow_succ]
    ring
  rw [signedCobd_apply,sum_insert hn,erase_insert hn,hs0,one_mul,signedCobd_apply,sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have hvw : v ≠ w := fun h => hn (by simpa [h] using hw)
  rw [hs1 w hw,erase_insert_of_ne hvw,neg_mul]

/-- Assemble a cochain from its values on the tail and its slices at the first color. -/
def assembleSigned (i : κ) (P : Finset (κ × β) → K)
    (Q : β → Finset (κ × β) → K) (s : Finset (κ × β)) : K :=
  if h : ∃ a, (i,a) ∈ s then Q (Classical.choose h) (s.erase (i, Classical.choose h)) else P s

omit [LinearOrder (κ × β)] [Field K] in
theorem assembleSigned_tail {i : κ} {l : List κ} (hi : i ∉ l)
    (P : Finset (κ × β) → K) (Q : β → Finset (κ × β) → K)
    {s : Finset (κ × β)} (hs : FaceOn l s) : assembleSigned i P Q s = P s := by
  unfold assembleSigned
  rw [dite_eq_right]
  exact fun ⟨a,ha⟩ => hs.notMem hi a ha

omit [LinearOrder (κ × β)] [Field K] in
theorem assembleSigned_insert {i : κ} {l : List κ} (hi : i ∉ l)
    (P : Finset (κ × β) → K) (Q : β → Finset (κ × β) → K)
    (a : β) {s : Finset (κ × β)} (hs : FaceOn l s) :
    assembleSigned i P Q (insert (i,a) s) = Q a s := by
  unfold assembleSigned
  have h : ∃ b, (i,b) ∈ insert (i,a) s := ⟨a,mem_insert_self _ _⟩
  rw [dite_eq_left h]
  have hh : Classical.choose h = a := by
    rcases mem_insert.1 (Classical.choose_spec h) with he | he
    · exact (Prod.mk.inj he).2
    · exact (hs.notMem hi _ he).elim
  rw [hh,erase_insert (hs.notMem hi a)]

omit [LinearOrder (κ × β)] [DecidableEq β] in
theorem faceOn_sorted_lt {i : κ} {l : List κ} (hl : (i::l).Pairwise (· < ·))
    {s : Finset (κ × β)} (hs : FaceOn l s) : ∀ w ∈ s, i < w.1 :=
  fun w hw => (List.pairwise_cons.1 hl).1 _ (hs.2 w hw)

variable (hord : ∀ x y : κ × β, x.1 < y.1 → x < y)

include hord in
/-- Slicing and the coboundary in the tail of a sorted color list. -/
theorem signedSlice_cobd {i : κ} {l : List κ} (hl : (i::l).Pairwise (· < ·))
    (a : β) (φ : Finset (κ × β) → K) {s : Finset (κ × β)} (hs : FaceOn l s) :
    signedSlice i a (signedCobd K φ) s = φ s - signedCobd K (signedSlice i a φ) s := by
  unfold signedSlice
  convert signedCobd_insert_first φ (i,a) s (fun w hw => hord _ _ (faceOn_sorted_lt hl hs w hw)) using 1 <;> congr!

/-- The coboundary on tail faces sees only the tail values of the assembled cochain. -/
theorem signedCobd_assemble_tail {i : κ} {l : List κ} (hi : i ∉ l)
    (P : Finset (κ × β) → K) (Q : β → Finset (κ × β) → K)
    {s : Finset (κ × β)} (hs : FaceOn l s) :
    signedCobd K (assembleSigned i P Q) s = signedCobd K P s := by
  simp only [signedCobd_apply]
  exact sum_congr rfl fun v _ => by
    congr 1
    apply assembleSigned_tail hi P Q
    exact hs.subset (by
      convert erase_subset v s using 1; congr!)

include hord in
/-- The coboundary on faces containing the first color. -/
theorem signedCobd_assemble_insert {i : κ} {l : List κ} (hl : (i::l).Pairwise (· < ·))
    (P : Finset (κ × β) → K) (Q : β → Finset (κ × β) → K)
    (a : β) {s : Finset (κ × β)} (hs : FaceOn l s) :
    signedCobd K (assembleSigned i P Q) (insert (i,a) s) = P s - signedCobd K (Q a) s := by
  have hi : i ∉ l := fun h => lt_irrefl _ ((List.pairwise_cons.1 hl).1 _ h)
  have he := signedSlice_cobd hord hl a (assembleSigned i P Q) hs
  unfold signedSlice at he
  rw [he,assembleSigned_tail hi P Q hs]
  congr 1
  simp only [signedCobd_apply]
  exact sum_congr rfl fun v _ => by
    congr 1
    apply assembleSigned_insert hi P Q a
    exact hs.subset (by
      convert erase_subset v s using 1; congr!)

section Count

variable [Fintype κ] [Fintype β]

/-- Unnormalized support cardinality on faces of a given color list. -/
def signedSupportOn (l : List κ) (k : ℕ) (φ : Finset (κ × β) → K) : ℕ :=
  ((facesOn β l k).filter fun s => φ s ≠ 0).card

omit [LinearOrder (κ × β)] [LinearOrder κ] [DecidableEq β] in
theorem signedSupportOn_congr {l : List κ} {k : ℕ} {φ ψ : Finset (κ × β) → K}
    (h : ∀ s, FaceOn l s → s.card = k → φ s = ψ s) :
    signedSupportOn l k φ = signedSupportOn l k ψ := by
  unfold signedSupportOn
  congr 1
  ext s
  simp only [mem_filter,mem_facesOn]
  exact and_congr_right fun hs => by rw [h _ hs.1 hs.2]

omit [LinearOrder (κ × β)] in
theorem signedSupportOn_sub_le (l : List κ) (k : ℕ) (φ ψ : Finset (κ × β) → K) :
    signedSupportOn l k (φ-ψ) ≤ signedSupportOn l k φ + signedSupportOn l k ψ := by
  unfold signedSupportOn
  refine (card_le_card (t := ((facesOn β l k).filter fun s => φ s ≠ 0) ∪
    ((facesOn β l k).filter fun s => ψ s ≠ 0)) ?_).trans (card_union_le _ _)
  intro s hs
  obtain ⟨hs,hne⟩ := mem_filter.1 hs
  rw [mem_union]
  by_cases h : φ s = 0
  · right
    exact mem_filter.2 ⟨hs,by simpa [h] using hne⟩
  · left
    exact mem_filter.2 ⟨hs,h⟩

omit [LinearOrder (κ × β)] in
theorem signedSupportOn_cons {i : κ} {l : List κ} (hi : i ∉ l)
    (k : ℕ) (φ : Finset (κ × β) → K) :
    signedSupportOn (i::l) (k+1) φ =
      signedSupportOn l (k+1) φ + ∑ a : β, signedSupportOn l k (signedSlice i a φ) := by
  unfold signedSupportOn
  simp_rw [card_filter,signedSlice]
  exact
    sum_facesOn_cons (β := β) hi k (fun s => if φ s ≠ 0 then 1 else 0)

omit [LinearOrder (κ × β)] in
theorem signedSupportOn_assemble {i : κ} {l : List κ} (hi : i ∉ l)
    (k : ℕ) (P : Finset (κ × β) → K) (Q : β → Finset (κ × β) → K) :
    signedSupportOn (i::l) (k+1) (assembleSigned i P Q) =
      signedSupportOn l (k+1) P + ∑ a : β, signedSupportOn l k (Q a) := by
  rw [signedSupportOn_cons hi]
  congr 1
  · exact signedSupportOn_congr fun s hs _ => assembleSigned_tail hi P Q hs
  · exact sum_congr rfl fun a _ => signedSupportOn_congr
      (fun s hs _ => assembleSigned_insert hi P Q a hs)

end Count
end TopComb.TopologicalPach
