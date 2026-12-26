module

public import TopComb.CohenMacaulay.Shellable
public import TopComb.Shelling.LexPoset
public import PaperLib.Order.Interval.ShellablePoset
public import TauCeti.Combinatorics.NoncrossingPartition.Mobius
import TopComb.Shelling.PosetLabeling

/-!
# The lattice of noncrossing partitions is shellable

Let `s` be a finite subset of a linear order and `NC(s)` the lattice of the noncrossing partitions
of `s`, `TauCeti.NoncrossingPartition s`. For `s = univ : Finset (Fin n)` this is `NC(n)`.

* `TopComb.NoncrossingPartition.covBy_iff`, `TopComb.NoncrossingPartition.gradeOrder`: **`NC(s)` is
  graded** by the number of elements minus the number of parts.
* `TopComb.NoncrossingPartition.isELLabeling_mergeLabel`: **`NC(s)` is EL-shellable.** If `P ⋖ Q`,
  then `Q` arises from `P` by merging two parts. The label of `P ⋖ Q` is the larger one of the two
  smallest elements of these parts. This is the restriction of the labeling of the partition lattice
  of A. Björner; that the restriction is an EL-labeling is due to A. Björner and P. Edelman.
* `TopComb.NoncrossingPartition.isShellable_orderComplex`,
  `TopComb.NoncrossingPartition.isHomotopyCohenMacaulay_orderComplex`: the order complex of the
  proper part of `NC(s)`, with `|s| = d + 3`, is shellable of dimension `d`, and homotopy
  Cohen–Macaulay.
* `TopComb.NoncrossingPartition.nonempty_homotopyEquiv_sphereWedge`: **the proper part of `NC(s)` is
  homotopy equivalent to a wedge of `C (n - 1)` spheres of dimension `n - 3`**, where `n = |s| ≥ 3`
  and `C k` is the Catalan number.

The labels of a maximal chain of an interval `[P, Q]` are the elements that are smallest in their
part of `P`, but not in their part of `Q`. Each of them occurs once.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Math. 1 (1972), 333–350.
* C. A. Athanasiadis, T. Brady, C. Watt, *Shellability of noncrossing partition lattices*,
  arXiv:math/0503007.
-/

@[expose] public section

open Finset TauCeti CategoryTheory TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.NoncrossingPartition

open AcyclicCat ArrowChain

/-! ### The smallest elements of the parts -/

section Finpartition

variable {α : Type u} [LinearOrder α] {s : Finset α} {P Q : Finpartition s} {i j x y : α}

/-- The elements that are the smallest ones in their part. -/
def partMinima (P : Finpartition s) : Finset α := s.filter fun i => ∀ j ∈ P.part i, i ≤ j

theorem mem_partMinima : i ∈ partMinima P ↔ i ∈ s ∧ ∀ j ∈ P.part i, i ≤ j := mem_filter

theorem exists_mem_partMinima (P : Finpartition s) (hx : x ∈ s) :
    ∃ m ∈ partMinima P, m ∈ P.part x ∧ P.part m = P.part x ∧ ∀ y ∈ P.part x, m ≤ y := by
  obtain ⟨m, hm, h⟩ := (P.part x).exists_min_image id ⟨x, P.mem_part_self.2 hx⟩
  have hms := P.part_subset x hm
  have e := (P.mem_part_iff_part_eq_part hms hx).1 hm
  exact ⟨m, mem_partMinima.2 ⟨hms, fun j hj => h j (e ▸ hj)⟩, hm, e, h⟩

theorem eq_of_mem_partMinima (hi : i ∈ partMinima P) (hj : j ∈ partMinima P)
    (h : j ∈ P.part i) : i = j := by
  obtain ⟨hi, hi'⟩ := mem_partMinima.1 hi
  obtain ⟨hj, hj'⟩ := mem_partMinima.1 hj
  refine le_antisymm (hi' j h) (hj' i ?_)
  rw [(P.mem_part_iff_part_eq_part hj hi).1 h]
  exact P.mem_part_self.2 hi

theorem card_partMinima (P : Finpartition s) : (partMinima P).card = P.parts.card := by
  refine card_bij (fun i _ => P.part i) (fun i hi => P.part_mem.2 (mem_partMinima.1 hi).1)
    (fun i hi j hj h => eq_of_mem_partMinima hi hj ?_) fun B hB => ?_
  · rw [h]
    exact P.mem_part_self.2 (mem_partMinima.1 hj).1
  · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨m, hm, -, h, -⟩ := exists_mem_partMinima P (P.subset hB hx)
    exact ⟨m, hm, h.trans (P.part_eq_of_mem hB hx)⟩

theorem partMinima_anti (h : P ≤ Q) : partMinima Q ⊆ partMinima P := fun i hi => by
  obtain ⟨hi, hi'⟩ := mem_partMinima.1 hi
  exact mem_partMinima.2 ⟨hi, fun j hj => hi' j (Finpartition.part_mono h i hj)⟩

theorem eq_of_partMinima_subset (h : P ≤ Q) (h' : partMinima P ⊆ partMinima Q) : P = Q := by
  refine le_antisymm h (Finpartition.le_iff_forall_part_subset.2 fun x y hy => ?_)
  have hys := Q.part_subset x hy
  have hx : x ∈ s := Q.part_nonempty.1 ⟨y, hy⟩
  obtain ⟨m, hm, hmx, hm', -⟩ := exists_mem_partMinima P hx
  obtain ⟨l, hl, hly, hl', -⟩ := exists_mem_partMinima P hys
  have h₁ : Q.part m = Q.part x :=
    (Q.mem_part_iff_part_eq_part (P.part_subset x hmx) hx).1 (Finpartition.part_mono h x hmx)
  have h₂ : Q.part l = Q.part y :=
    (Q.mem_part_iff_part_eq_part (P.part_subset y hly) hys).1 (Finpartition.part_mono h y hly)
  have h₃ : Q.part y = Q.part x := (Q.mem_part_iff_part_eq_part hys hx).1 hy
  have e : m = l := eq_of_mem_partMinima (h' hm) (h' hl) (by
    rw [h₁, ← h₃, ← h₂]
    exact Q.mem_part_self.2 (P.part_subset y hly))
  rw [← hm', e, hl']
  exact P.mem_part_self.2 hys

/-- The partition that arises from `P` by merging the parts of `a` and of `b`. -/
noncomputable def mergeParts (P : Finpartition s) (a b : α) : Finpartition s :=
  open Classical in Finpartition.ofSetSetoid
    { r := fun x y => P.part x = P.part y ∨ x ∈ P.part a ∪ P.part b ∧ y ∈ P.part a ∪ P.part b
      iseqv := by
        have key : ∀ {x y}, P.part x = P.part y → y ∈ P.part a ∪ P.part b →
            x ∈ P.part a ∪ P.part b := by
          intro x y h hy
          have hys : y ∈ s := (mem_union.1 hy).elim (P.part_subset a ·) (P.part_subset b ·)
          have hx := Finpartition.mem_part_of_part_eq_part hys h.symm
          rcases mem_union.1 hy with hy | hy
          · rw [(P.mem_part_iff_part_eq_part hys (P.part_nonempty.1 ⟨y, hy⟩)).1 hy] at hx
            exact mem_union_left _ hx
          · rw [(P.mem_part_iff_part_eq_part hys (P.part_nonempty.1 ⟨y, hy⟩)).1 hy] at hx
            exact mem_union_right _ hx
        refine ⟨fun x => Or.inl rfl, fun h => h.imp Eq.symm And.symm, ?_⟩
        rintro x y z (h | h) (h' | h')
        · exact Or.inl (h.trans h')
        · exact Or.inr ⟨key h h'.1, h'.2⟩
        · exact Or.inr ⟨h.1, key h'.symm h.2⟩
        · exact Or.inr ⟨h.1, h'.2⟩ } s

theorem mem_part_mergeParts {a b : α} : y ∈ (mergeParts P a b).part x ↔ x ∈ s ∧ y ∈ s ∧
    (P.part x = P.part y ∨ x ∈ P.part a ∪ P.part b ∧ y ∈ P.part a ∪ P.part b) := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel s

end Finpartition

/-! ### The first step in an interval -/

variable {α : Type u} [LinearOrder α] {s : Finset α} {P Q : TauCeti.NoncrossingPartition s}

/-- **The first step in an interval of the lattice of noncrossing partitions.** Let `P < Q` and let
`m` be the least element that is smallest in its part of `P`, but not in its part of `Q`. Then there
is a noncrossing partition `A ≤ Q` that arises from `P` by merging the part of `m` with another part
that has a smaller element, and `A` is below all `B` in `[P, Q]` in which `m` is not the smallest
element of its part. -/
theorem exists_first_step (h : P < Q) : ∃ (A : TauCeti.NoncrossingPartition s) (m : α), P ≤ A ∧
    A ≤ Q ∧ m ∈ partMinima P.1 ∧ m ∉ partMinima Q.1 ∧ partMinima A.1 = (partMinima P.1).erase m ∧
      (∀ i ∈ partMinima P.1, i ∉ partMinima Q.1 → m ≤ i) ∧
        ∀ B : TauCeti.NoncrossingPartition s, P ≤ B → B ≤ Q → m ∉ partMinima B.1 → A ≤ B := by
  have hle : P.1 ≤ Q.1 := h.le
  have hne : (partMinima P.1 \ partMinima Q.1).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h' => h.ne (Subtype.ext (eq_of_partMinima_subset hle h'))
  obtain ⟨m, hm, hmin⟩ := exists_min_image _ id hne
  obtain ⟨hmP, hmQ⟩ := mem_sdiff.1 hm
  have hmin' : ∀ i ∈ partMinima P.1, i ∉ partMinima Q.1 → m ≤ i := fun i hi hi' =>
    hmin i (mem_sdiff.2 ⟨hi, hi'⟩)
  have hms := (mem_partMinima.1 hmP).1
  obtain ⟨c, hcQ, hcm, hc, hc'⟩ := exists_mem_partMinima Q.1 hms
  have hcs := (mem_partMinima.1 hcQ).1
  have hcP := partMinima_anti hle hcQ
  have hcltm : c < m := lt_of_le_of_ne (hc' m (Q.1.mem_part_self.2 hms)) fun e => hmQ (e ▸ hcQ)
  set U := P.1.part c ∪ P.1.part m with hU
  have hUs : ∀ {x}, x ∈ U → x ∈ s := fun hx =>
    (mem_union.1 hx).elim (P.1.part_subset c ·) (P.1.part_subset m ·)
  have hUQ : ∀ {x}, x ∈ U → x ∈ Q.1.part m := fun hx => by
    rcases mem_union.1 hx with hx | hx
    · rw [← hc]
      exact Finpartition.part_mono hle c hx
    · exact Finpartition.part_mono hle m hx
  -- elements of the part of `m` in `Q` that are not in `U` are larger than `m`
  have hlt : ∀ {x}, x ∈ Q.1.part m → x ∉ U → c < x ∧ m < x := by
    intro x hx hxU
    have hxs := Q.1.part_subset m hx
    obtain ⟨l, hl, hlx, hl', hl''⟩ := exists_mem_partMinima P.1 hxs
    have hls := (mem_partMinima.1 hl).1
    have hlU : l ∉ U := fun h => hxU (by
      rcases mem_union.1 h with h | h
      · exact mem_union_left _ (by
          rw [← (P.1.mem_part_iff_part_eq_part hls hcs).1 h, hl']; exact P.1.mem_part_self.2 hxs)
      · exact mem_union_right _ (by
          rw [← (P.1.mem_part_iff_part_eq_part hls hms).1 h, hl']; exact P.1.mem_part_self.2 hxs))
    have hlQ : l ∈ Q.1.part m := by
      rw [← (Q.1.mem_part_iff_part_eq_part hxs hms).1 hx]
      exact Finpartition.part_mono hle x hlx
    have hlQ' : l ∉ partMinima Q.1 := fun h => hlU (by
      rw [← eq_of_mem_partMinima hcQ h (hc ▸ hlQ)]
      exact mem_union_left _ (P.1.mem_part_self.2 hcs))
    have h₁ : m < l := lt_of_le_of_ne (hmin' l hl hlQ') fun e => hlU (by
      rw [← e]
      exact mem_union_right _ (P.1.mem_part_self.2 hms))
    have h₂ := hl'' x (P.1.mem_part_self.2 hxs)
    exact ⟨hcltm.trans (h₁.trans_le h₂), h₁.trans_le h₂⟩
  -- a part of `P` in the part of `m` in `Q` does not surround elements of `U`
  have hcross : ∀ {x f y}, x ∈ Q.1.part m → x ∉ U → f ∈ U → P.1.part x = P.1.part y → y ∈ s →
      x < f → f < y → False := by
    intro x f y hx hxU hf hxy hys hxf hfy
    have hxs := Q.1.part_subset m hx
    obtain ⟨h₁, h₂⟩ := hlt hx hxU
    rcases mem_union.1 hf with hf | hf
    · have e := (P.1.mem_part_iff_part_eq_part (P.1.part_subset c hf) hcs).1 hf
      have := P.2.part_eq_part hcs hxs e.symm hxy h₁ hxf hfy
      exact hxU (mem_union_left _ (this ▸ P.1.mem_part_self.2 hxs))
    · have e := (P.1.mem_part_iff_part_eq_part (P.1.part_subset m hf) hms).1 hf
      have := P.2.part_eq_part hms hxs e.symm hxy h₂ hxf hfy
      exact hxU (mem_union_right _ (this ▸ P.1.mem_part_self.2 hxs))
  have hPA : P.1 ≤ mergeParts P.1 c m := Finpartition.le_iff_forall_part_subset.2 fun x y hy =>
    have hx := P.1.part_nonempty.1 ⟨y, hy⟩
    have hy' := P.1.part_subset x hy
    mem_part_mergeParts.2 ⟨hx, hy', Or.inl ((P.1.mem_part_iff_part_eq_part hy' hx).1 hy).symm⟩
  have hAQ : ∀ B : TauCeti.NoncrossingPartition s, P ≤ B → c ∈ B.1.part m →
      mergeParts P.1 c m ≤ B.1 := by
    intro B hB hcB
    have hBU : ∀ {x}, x ∈ U → B.1.part x = B.1.part m := fun hx => by
      rcases mem_union.1 hx with hx | hx
      · rw [← (B.1.mem_part_iff_part_eq_part hcs hms).1 hcB]
        exact (B.1.mem_part_iff_part_eq_part (P.1.part_subset c hx) hcs).1
          (Finpartition.part_mono (show P.1 ≤ B.1 from hB) c hx)
      · exact (B.1.mem_part_iff_part_eq_part (P.1.part_subset m hx) hms).1
          (Finpartition.part_mono (show P.1 ≤ B.1 from hB) m hx)
    refine Finpartition.le_iff_forall_part_subset.2 fun x y hy => ?_
    obtain ⟨hx, hy, h | ⟨h, h'⟩⟩ := mem_part_mergeParts.1 hy
    · refine Finpartition.part_mono (show P.1 ≤ B.1 from hB) x ?_
      exact Finpartition.mem_part_of_part_eq_part hx h
    · exact Finpartition.mem_part_of_part_eq_part hx ((hBU h).trans (hBU h').symm)
  have hA : (mergeParts P.1 c m).IsNoncrossing := by
    refine Finpartition.isNoncrossing_iff_part.2 fun a ha b hb e he d hd hab hbe hed => ?_
    suffices h : b ∈ (mergeParts P.1 c m).part a from
      (((mergeParts P.1 c m).mem_part_iff_part_eq_part hb ha).1 h).symm
    have hQ : Q.1.part a = Q.1.part b := by
      have h₁ := Finpartition.part_mono (hAQ Q h.le hcm)
      exact Finpartition.isNoncrossing_iff_part.1 Q.2 a ha b hb e (h₁ a he) d (h₁ b hd) hab hbe hed
    have haQ : a ∈ Q.1.part b := hQ ▸ Q.1.mem_part_self.2 ha
    have hbQ : b ∈ Q.1.part a := hQ ▸ Q.1.mem_part_self.2 hb
    obtain ⟨-, hes, he⟩ := mem_part_mergeParts.1 he
    obtain ⟨-, hds, hd⟩ := mem_part_mergeParts.1 hd
    refine mem_part_mergeParts.2 ⟨ha, hb, ?_⟩
    rcases he with he | ⟨haU, heU⟩
    · rcases hd with hd | ⟨hbU, -⟩
      · exact Or.inl (P.2.part_eq_part ha hb he hd hab hbe hed)
      · by_cases haU : a ∈ U
        · exact Or.inr ⟨haU, hbU⟩
        · have : a ∈ Q.1.part m := by
            rw [← (Q.1.mem_part_iff_part_eq_part hb hms).1 (hUQ hbU)]
            exact haQ
          exact (hcross this haU hbU he hes hab hbe).elim
    · by_cases hbU : b ∈ U
      · exact Or.inr ⟨haU, hbU⟩
      · rcases hd with hd | ⟨hbU', -⟩
        · have : b ∈ Q.1.part m := by
            rw [← (Q.1.mem_part_iff_part_eq_part ha hms).1 (hUQ haU)]
            exact hbQ
          exact (hcross this hbU heU hd hds hbe hed).elim
        · exact (hbU hbU').elim
  refine ⟨⟨_, hA⟩, m, hPA, hAQ Q h.le hcm, hmP, hmQ, ?_, hmin', fun B hPB hBQ hmB => ?_⟩
  · have hcU : c ∈ U := mem_union_left _ (P.1.mem_part_self.2 hcs)
    have hmU : m ∈ U := mem_union_right _ (P.1.mem_part_self.2 hms)
    ext i
    rw [mem_erase]
    constructor
    · intro hi
      refine ⟨?_, partMinima_anti hPA hi⟩
      rintro rfl
      exact hcltm.not_ge ((mem_partMinima.1 hi).2 c (mem_part_mergeParts.2 ⟨hms, hcs, Or.inr
        ⟨hmU, hcU⟩⟩))
    · rintro ⟨him, hi⟩
      have hi' := mem_partMinima.1 hi
      refine mem_partMinima.2 ⟨hi'.1, fun j hj => ?_⟩
      obtain ⟨-, hjs, hj | ⟨hiU, hjU⟩⟩ := mem_part_mergeParts.1 hj
      · exact hi'.2 j (Finpartition.mem_part_of_part_eq_part hi'.1 hj)
      · rcases mem_union.1 hiU with hiU | hiU
        · rw [← eq_of_mem_partMinima hcP hi hiU]
          exact hc' j (hUQ hjU)
        · exact absurd (eq_of_mem_partMinima hmP hi hiU).symm him
  · obtain ⟨l, hl, hlm, -, hl'⟩ := exists_mem_partMinima B.1 hms
    have hlt' : l < m := lt_of_le_of_ne (hl' m (B.1.mem_part_self.2 hms)) fun e => hmB (e ▸ hl)
    have hlQ : l ∈ partMinima Q.1 := by
      by_contra h'
      exact (hmin' l (partMinima_anti hPB hl) h').not_gt hlt'
    have : c = l := eq_of_mem_partMinima hcQ hlQ
      (hc ▸ Finpartition.part_mono (show B.1 ≤ Q.1 from hBQ) m hlm)
    exact hAQ B hPB (this ▸ hlm)

/-! ### The rank -/

theorem card_parts_lt (h : P < Q) : Q.1.parts.card < P.1.parts.card := by
  rw [← card_partMinima, ← card_partMinima]
  refine card_lt_card ((partMinima_anti (show P.1 ≤ Q.1 from h.le)).ssubset_of_ne fun e => ?_)
  exact h.ne (Subtype.ext (eq_of_partMinima_subset (show P.1 ≤ Q.1 from h.le) e.ge))

/-- **The covering relations of the lattice of noncrossing partitions**: `Q` covers `P` if and only
if `P ≤ Q` and `Q` has one part less. -/
theorem covBy_iff : P ⋖ Q ↔ P ≤ Q ∧ Q.1.parts.card + 1 = P.1.parts.card := by
  constructor
  · intro h
    obtain ⟨A, m, h₁, h₂, h₃, h₄, h₅, -⟩ := exists_first_step h.lt
    have h₆ : A = Q := by
      refine (h.eq_or_eq h₁ h₂).resolve_left ?_
      rintro rfl
      exact notMem_erase m (partMinima A.1) (h₅ ▸ h₃)
    refine ⟨h.le, ?_⟩
    rw [← card_partMinima, ← card_partMinima, ← h₆, h₅, card_erase_add_one h₃]
  · rintro ⟨h₁, h₂⟩
    refine ⟨lt_of_le_of_ne h₁ (by rintro rfl; omega), fun R h₃ h₄ => ?_⟩
    have h₅ := card_parts_lt h₃
    have h₆ := card_parts_lt h₄
    omega

variable (s) in
/-- **The lattice of noncrossing partitions is graded** by the number of elements minus the number
of parts (G. Kreweras). -/
@[instance_reducible]
def gradeOrder : GradeOrder ℕ (TauCeti.NoncrossingPartition s) where
  grade P := s.card - P.1.parts.card
  grade_strictMono P Q h := by
    have h₁ := card_parts_lt h
    have h₂ := P.1.card_parts_le_card
    change s.card - _ < s.card - _
    omega
  covBy_grade P Q h := by
    have h₁ := (covBy_iff.1 h).2
    have h₂ := P.1.card_parts_le_card
    exact Order.covBy_iff_add_one_eq.2 (by omega)

/-! ### The labeling -/

/-- The label of the pair `P`, `Q`: the least element that is smallest in its part of `P`, but not
in its part of `Q`. If `Q` arises by merging two parts of `P`, it is the larger one of the two
smallest elements of these parts. -/
def mergeLabel (P Q : TauCeti.NoncrossingPartition s) : WithTop α :=
  (partMinima P.1 \ partMinima Q.1).min

theorem mergeLabel_le {i : α} (h : i ∈ partMinima P.1) (h' : i ∉ partMinima Q.1) :
    mergeLabel P Q ≤ i := min_le (mem_sdiff.2 ⟨h, h'⟩)

/-- The label of a covering relation. -/
theorem exists_mergeLabel_eq (h : P ⋖ Q) : ∃ m ∈ partMinima P.1, m ∉ partMinima Q.1 ∧
    mergeLabel P Q = m ∧ ∀ i ∈ partMinima P.1, i ∉ partMinima Q.1 → i = m := by
  have h₁ := partMinima_anti (show P.1 ≤ Q.1 from h.le)
  have h₂ := (covBy_iff.1 h).2
  rw [← card_partMinima, ← card_partMinima, ← card_sdiff_add_card_eq_card h₁] at h₂
  obtain ⟨m, hm⟩ := card_eq_one.1 (show (partMinima P.1 \ partMinima Q.1).card = 1 by omega)
  have h₃ : m ∈ partMinima P.1 \ partMinima Q.1 := hm ▸ mem_singleton_self m
  refine ⟨m, (mem_sdiff.1 h₃).1, (mem_sdiff.1 h₃).2, by rw [mergeLabel, hm, min_singleton],
    fun i hi hi' => ?_⟩
  exact mem_singleton.1 (hm ▸ mem_sdiff.2 ⟨hi, hi'⟩)

/-- In a chain from `P` to `Q` every element that is smallest in its part of `P`, but not in its
part of `Q`, bounds some label. -/
theorem exists_label_le {i : α} (h : i ∈ partMinima P.1) (h' : i ∉ partMinima Q.1)
    (c : ArrowChain P Q) : ∃ l ∈ c.labels (edgeLabeling mergeLabel), l ≤ i := by
  induction c with
  | nil => exact (h' h).elim
  | @cons P R Q f hf c ih =>
    rw [labels_cons]
    by_cases hR : i ∈ partMinima R.1
    · obtain ⟨l, hl, hl'⟩ := ih hR h'
      exact ⟨l, List.mem_cons_of_mem _ hl, hl'⟩
    · exact ⟨_, List.mem_cons_self, mergeLabel_le h hR⟩

/-- **The lattice of noncrossing partitions is EL-shellable** (A. Björner, *Shellable and
Cohen–Macaulay partially ordered sets*, 1980, with P. Edelman): the labeling of the covering
relation that merges two parts by the larger one of their smallest elements is an EL-labeling. -/
theorem isELLabeling_mergeLabel :
    IsELLabeling (edgeLabeling (mergeLabel (s := s))) := by
  refine isELLabeling_of_first_step fun P Q h => ?_
  obtain ⟨A, m, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_first_step h
  have hmA : m ∉ partMinima A.1 := h₅ ▸ notMem_erase m _
  have hPA : P ⋖ A := covBy_iff.2
    ⟨h₁, by rw [← card_partMinima, ← card_partMinima, h₅, card_erase_add_one h₃]⟩
  have hl : mergeLabel P A = m := by
    obtain ⟨m', -, -, h, h'⟩ := exists_mergeLabel_eq hPA
    rw [h, h' m h₃ hmA]
  refine ⟨A, hPA, h₂, fun B hAB hBQ => ?_, fun B hPB hBQ hne => ?_⟩
  · obtain ⟨m', h, h', e, -⟩ := exists_mergeLabel_eq hAB
    rw [h₅, mem_erase] at h
    rw [hl, e, WithTop.coe_lt_coe]
    exact lt_of_le_of_ne (h₆ m' h.2 fun h'' => h' (partMinima_anti (show B.1 ≤ Q.1 from hBQ) h''))
      h.1.symm
  · obtain ⟨m', h, h', e, hu⟩ := exists_mergeLabel_eq hPB
    have hm : m ∈ partMinima B.1 := by
      by_contra hm
      refine hne ((hPB.eq_or_eq h₁ (h₇ B hPB.le hBQ hm)).resolve_left ?_).symm
      rintro rfl
      exact hmA h₃
    have hlt : m < m' := lt_of_le_of_ne
      (h₆ m' h fun h'' => h' (partMinima_anti (show B.1 ≤ Q.1 from hBQ) h'')) (by
        rintro rfl
        exact h' hm)
    refine ⟨by rw [hl, e, WithTop.coe_lt_coe]; exact hlt, fun d _ => ?_⟩
    obtain ⟨l, hl, hl'⟩ := exists_label_le hm h₄ d
    exact ⟨l, hl, (hl'.trans (by rw [e, WithTop.coe_le_coe]; exact hlt.le)).not_gt⟩

/-! ### The order complex of the proper part -/

/-- The number of steps of a saturated chain. -/
theorem length_add_card_parts {c : ArrowChain P Q} (hc : c.IsSaturated) :
    c.length + Q.1.parts.card = P.1.parts.card := by
  induction c with
  | nil => exact Nat.zero_add _
  | cons f hf c ih =>
    have h₁ := ih hc.2
    have h₂ := (covBy_iff.1 ((indecomposable_iff_covBy f).1 hc.1)).2
    rw [length_cons]
    omega

theorem card_parts_bot : (⊥ : TauCeti.NoncrossingPartition s).1.parts.card = s.card :=
  Finpartition.card_bot s

theorem card_parts_top (hs : s.Nonempty) :
    (⊤ : TauCeti.NoncrossingPartition s).1.parts.card = 1 := by
  have h₁ := card_le_card (Finpartition.parts_top_subset s)
  have h₂ := card_pos.2 ((⊤ : Finpartition s).parts_nonempty (Finset.nonempty_iff_ne_empty.1 hs))
  rw [card_singleton] at h₁
  exact le_antisymm h₁ h₂

theorem nonempty_properPart (hs : 3 ≤ s.card) :
    Nonempty {P : TauCeti.NoncrossingPartition s // P ≠ ⊥ ∧ P ≠ ⊤} := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  by_contra hE
  have hcov : (⊥ : TauCeti.NoncrossingPartition s) ⋖ ⊤ :=
    ⟨bot_lt_iff_ne_bot.2 fun e => by
        have h := card_parts_bot (s := s)
        rw [← e, card_parts_top hne] at h
        omega,
      fun R h₁ h₂ => hE ⟨⟨R, h₁.ne', h₂.ne⟩⟩⟩
  have := (covBy_iff.1 hcov).2
  rw [card_parts_bot, card_parts_top hne] at this
  omega

variable (s) in
/-- **The proper part of the lattice of noncrossing partitions of `d + 3` elements is shellable** of
dimension `d`. -/
theorem isShellable_orderComplex {d : ℕ} (hs : s.card = d + 3) :
    (orderComplex {P : TauCeti.NoncrossingPartition s //
      P ≠ ⊥ ∧ P ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d := by
  have := nonempty_properPart (s := s) (by omega)
  have hne : s.Nonempty := card_pos.1 (by omega)
  refine isShellable_iff_isNonpureShellable.2 ⟨isNonpureShellable_orderComplex_of_hasImprovements
    exists_eq_subtype_iff isELLabeling_mergeLabel.hasImprovements, ?_⟩
  let _ := gradeOrder s
  have h := Order.isPure_orderComplex_Ioo (⊥ : TauCeti.NoncrossingPartition s) ⊤
  have h₁ : grade ℕ (⊥ : TauCeti.NoncrossingPartition s) = 0 := by
    change s.card - _ = 0
    rw [card_parts_bot, Nat.sub_self]
  have h₂ : grade ℕ (⊤ : TauCeti.NoncrossingPartition s) = d + 2 := by
    change s.card - _ = _
    rw [card_parts_top hne, hs]
    rfl
  have h₃ : Set.Ioo (⊥ : TauCeti.NoncrossingPartition s) ⊤ = {P | P ≠ ⊥ ∧ P ≠ ⊤} := by
    ext P
    exact and_congr bot_lt_iff_ne_bot lt_top_iff_ne_top
  rw [h₁, h₂, h₃] at h
  exact h

variable (s) in
/-- The proper part of the lattice of noncrossing partitions is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex (hs : 3 ≤ s.card) :
    IsHomotopyCohenMacaulay (orderComplex {P : TauCeti.NoncrossingPartition s //
      P ≠ ⊥ ∧ P ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_of_isShellable
    (isShellable_orderComplex s (Nat.sub_add_cancel hs).symm)

/-- **The homotopy type of the lattice of noncrossing partitions.** Let `s` have `n ≥ 3` elements.
The order complex of the proper part of the lattice of noncrossing partitions of `s` is homotopy
equivalent to a wedge of `C (n - 1)` spheres of dimension `n - 3`, where `C k` is the `k`-th Catalan
number. This follows from the EL-labeling and from the value of the Möbius function that G. Kreweras
determined in *Sur les partitions non croisées d'un cycle* (1972). -/
theorem nonempty_homotopyEquiv_sphereWedge (hs : 3 ≤ s.card) :
    Nonempty (Nerve.Poly (orderComplex {P : TauCeti.NoncrossingPartition s //
      P ≠ ⊥ ∧ P ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{u} fun _ : ULift.{u} (Fin (catalan (s.card - 1))) => s.card - 3) := by
  classical
  have hne := nonempty_properPart hs
  have h := (isELLabeling_mergeLabel (s := s)).hasImprovements
  have hlen (c : SaturatedChain (⊥ : TauCeti.NoncrossingPartition s) ⊤) :
      c.1.length = s.card - 1 := by
    have := length_add_card_parts c.2
    rw [card_parts_bot, card_parts_top (card_pos.1 (by omega))] at this
    omega
  have hf : Finite (SaturatedChain (⊥ : TauCeti.NoncrossingPartition s) ⊤) := by
    obtain ⟨m, e, -⟩ := exists_equiv_fin_lexPrec
      fun c : SaturatedChain (⊥ : TauCeti.NoncrossingPartition s) ⊤ =>
        c.1.labels (edgeLabeling mergeLabel)
    exact .of_equiv _ e
  let I := {c : SaturatedChain (⊥ : TauCeti.NoncrossingPartition s) ⊤ //
    IsMediocre (edgeLabeling mergeLabel) c.1}
  have : Fintype I := Fintype.ofFinite I
  have hmu : (IncidenceAlgebra.mu ℤ (⊥ : TauCeti.NoncrossingPartition s) ⊤) =
      ∑ᶠ c : I, (-1 : ℤ) ^ c.1.1.length :=
    mu_bot_top_eq_finsum_mediocre (let ⟨x⟩ := hne; ⟨x.1, x.2⟩) h
  rw [TauCeti.NoncrossingPartition.mu_bot_top] at hmu
  simp only [hlen, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul] at hmu
  have hcard : catalan (s.card - 1) = Fintype.card I := by
    have := congrArg Int.natAbs hmu
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
      mul_one, one_mul, Finset.card_univ] at this
    exact_mod_cast this
  obtain ⟨φ⟩ : Nonempty (Nerve.Poly (orderComplex {P : TauCeti.NoncrossingPartition s //
      P ≠ ⊥ ∧ P ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{u} fun c : I => c.1.1.length - 2) :=
    nonempty_homotopyEquiv_sphereWedge_orderComplex exists_eq_subtype_iff h
  have hd : (fun c : I => c.1.1.length - 2) = fun _ => s.card - 3 := funext fun c => by
    rw [hlen]
    omega
  rw [hd] at φ
  rw [hcard]
  let E := (Equiv.ulift.{u} (α := Fin (Fintype.card I))).trans (Fintype.equivFin I).symm
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph E fun _ => s.card - 3
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

end TopComb.NoncrossingPartition
