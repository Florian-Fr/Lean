module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.Tactic.Abel

/-!
# Kneser's addition theorem

Let `A` and `B` be finite nonempty subsets of an abelian group `G`, and let `K` be the stabilizer of
the sumset `A + B`, that is the subgroup of all `g` with `g + A + B = A + B`. By a theorem of
M. Kneser, `|A + B| ≥ |A + K| + |B + K| - |K|`.

* `TopComb.ncard_add_stabilizer_add_ncard_add_stabilizer_le`: **Kneser's addition theorem**, for
  sets, with `AddAction.stabilizer` and the sizes of the sets `A + K` and `B + K`;
* `TopComb.kneser_addition_theorem`: the same as a lower bound for `|A + B|` in the integers;
* `TopComb.ncard_add_ncard_le_ncard_add_add_card_stabilizer`: `|A| + |B| ≤ |A + B| + |K|`.

## Implementation notes

The proof is the one of M. DeVos. Instead of passing to the quotient `G / K`, the sets `A` and `B`
are replaced by `A + K` and `B + K`, and all subgroups that occur contain `K`. A *convergent* is a
pair of a subset `C` of `A + B` and a finite subgroup `H` with `C + H = C` and
`|C| + |H| ≥ |A ∩ B| + |(A ∪ B) + H|`; a convergent with the smallest subgroup is considered. The
finite subgroups are represented by finite sets.

## References

* M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, arXiv:1303.3539.
* M. Kneser, *Abschätzungen der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953),
  459–484.
-/

@[expose] public section

open Finset Pointwise

namespace TopComb

namespace KneserAddition

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B C H K : Finset G}

/-! ### Finite subgroups and stabilizers as finite sets -/

/-- A finite set that is a subgroup. -/
private def IsSub (H : Finset G) : Prop := 0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H

omit [DecidableEq G] in
private theorem IsSub.neg_mem (hH : IsSub H) {x : G} (hx : x ∈ H) : -x ∈ H := by
  simpa using hH.2 0 hH.1 x hx

omit [DecidableEq G] in
private theorem IsSub.add_mem (hH : IsSub H) {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H := by
  simpa using hH.2 x hx (-y) (hH.neg_mem hy)

private theorem mem_coset {a x : G} : x ∈ a +ᵥ H ↔ x - a ∈ H := by
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨x - a, h, by simp⟩

private theorem subset_add_self (hH : 0 ∈ H) (A : Finset G) : A ⊆ A + H :=
  fun a ha => mem_add.2 ⟨a, ha, 0, hH, add_zero a⟩

/-- A set is periodic if it contains all translates of its elements. -/
private theorem add_eq_self (hH : 0 ∈ H) (h : ∀ a ∈ A, ∀ x ∈ H, a + x ∈ A) : A + H = A :=
  Subset.antisymm (fun _ hy => by
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_add.1 hy
    exact h a ha x hx) (subset_add_self hH A)

private theorem add_mem_of_periodic (h : A + H = A) {a x : G} (ha : a ∈ A) (hx : x ∈ H) :
    a + x ∈ A := h ▸ add_mem_add ha hx

private theorem IsSub.add_self (hH : IsSub H) : H + H = H :=
  add_eq_self hH.1 fun _ ha _ hx => hH.add_mem ha hx

/-- The stabilizer of a nonempty finite set, as a finite set. -/
private def stab (C : Finset G) : Finset G := (C - C).filter fun g => ∀ c ∈ C, g + c ∈ C

private theorem mem_stab (hC : C.Nonempty) {g : G} : g ∈ stab C ↔ ∀ c ∈ C, g + c ∈ C := by
  rw [stab, mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨c, hc⟩ := hC
  exact mem_sub.2 ⟨g + c, h c hc, c, hc, by simp⟩

private theorem isSub_stab (hC : C.Nonempty) : IsSub (stab C) := by
  refine ⟨(mem_stab hC).2 (by simp), fun x hx y hy => (mem_stab hC).2 fun c hc => ?_⟩
  rw [mem_stab hC] at hx hy
  have hbij : C.image (y + ·) = C := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 hy) ?_
    rw [card_image_of_injective _ (add_right_injective y)]
  obtain ⟨c', hc', h⟩ := mem_image.1 (hbij.symm ▸ hc)
  have : x - y + c = x + c' := by rw [← h]; abel
  rw [this]
  exact hx c' hc'

private theorem add_stab (C : Finset G) : C + stab C = C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · exact add_eq_self (isSub_stab hC).1 fun c hc g hg => add_comm g c ▸ (mem_stab hC).1 hg c hc

private theorem subset_stab (hC : C.Nonempty) (h : C + H = C) : H ⊆ stab C := fun g hg =>
  (mem_stab hC).2 fun c hc => add_comm c g ▸ add_mem_of_periodic h hc hg

/-- The size of a periodic set is a multiple of the size of the subgroup. -/
private theorem card_dvd_card (hH : IsSub H) (A : Finset G) (hA : A + H = A) : #H ∣ #A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    have hsub : a +ᵥ H ⊆ A := fun x hx => by
      have := add_mem_of_periodic hA ha (mem_coset.1 hx)
      rwa [add_sub_cancel] at this
    have h1 := ih (A \ (a +ᵥ H)) (sdiff_ssubset hsub ⟨a, mem_coset.2 (by simpa using hH.1)⟩)
      (add_eq_self hH.1 fun c hc x hx => by
        obtain ⟨hc, hc'⟩ := mem_sdiff.1 hc
        refine mem_sdiff.2 ⟨add_mem_of_periodic hA hc hx, fun h => hc' (mem_coset.2 ?_)⟩
        have := hH.2 _ (mem_coset.1 h) _ hx
        rwa [show c + x - a - x = c - a by abel] at this)
    have h2 := card_sdiff_add_card_eq_card hsub
    rw [card_vadd_finset] at h2
    rw [← h2]
    exact (Nat.dvd_add_right h1).2 dvd_rfl

/-! ### The main argument -/

/-- The inequality of Kneser's theorem. -/
private def Holds (A B : Finset G) : Prop :=
  #(A + stab (A + B)) + #(B + stab (A + B)) ≤ #(A + B) + #(stab (A + B))

/-- A convergent `(C, H)`, for sets `A` and `B` and a subgroup `K` that stabilizes both. -/
private structure IsConvergent (A B K C H : Finset G) : Prop where
  subset : C ⊆ A + B
  isSub : IsSub H
  le : K ⊆ H
  periodic : C + H = C
  card_le : #(A ∩ B) + #((A ∪ B) + H) ≤ #C + #H

/-- The part of a union in a coset of a subgroup. -/
private theorem card_coset_le (hH : IsSub H) {H' : Finset G} (hH' : H' ⊆ H) {x : G}
    (hx : x ∈ (A ∪ B) + H) :
    #H + #((A ∪ B) + H') ≤
      #((A ∪ B) + H) + (#((A ∩ (x +ᵥ H)) + H') + #((B ∩ (x +ᵥ H)) + H')) := by
  have h1 : (x +ᵥ H) ∪ ((A ∪ B) + H') ⊆ (A ∪ B) + H := by
    refine union_subset (fun y hy => ?_) (add_subset_add_left hH')
    obtain ⟨c, hc, h, hh, rfl⟩ := mem_add.1 hx
    exact mem_add.2 ⟨c, hc, h + (y - (c + h)), hH.add_mem hh (mem_coset.1 hy), by abel⟩
  have h2 : (x +ᵥ H) ∩ ((A ∪ B) + H') ⊆
      ((A ∩ (x +ᵥ H)) + H') ∪ ((B ∩ (x +ᵥ H)) + H') := by
    intro y hy
    obtain ⟨hy, hy'⟩ := mem_inter.1 hy
    obtain ⟨c, hc, h, hh, rfl⟩ := mem_add.1 hy'
    have hcx : c ∈ x +ᵥ H := by
      refine mem_coset.2 ?_
      have := hH.2 _ (mem_coset.1 hy) _ (hH' hh)
      rwa [show c + h - x - h = c - x by abel] at this
    rcases mem_union.1 hc with hc | hc
    · exact mem_union_left _ (add_mem_add (mem_inter.2 ⟨hc, hcx⟩) hh)
    · exact mem_union_right _ (add_mem_add (mem_inter.2 ⟨hc, hcx⟩) hh)
  have h3 := card_union_add_card_inter (x +ᵥ H) ((A ∪ B) + H')
  rw [card_vadd_finset] at h3
  have h4 := card_le_card h1
  have h5 := (card_le_card h2).trans (card_union_le _ _)
  omega

/-- The step from a convergent `(C, H)` with smallest `H` to the sums of parts of `A` and `B` in
cosets of `H`. -/
private theorem step
    (ih : ∀ A' B' : Finset G, A'.Nonempty → B'.Nonempty → #(A' + B') < #(A + B) → Holds A' B')
    (hC : IsConvergent A B K C H) (hCne : C.Nonempty)
    (hmin : ∀ C' H', IsConvergent A B K C' H' → #H ≤ #H') {x : G}
    (hx : ¬ x +ᵥ H ⊆ A + B) {A' B' : Finset G} (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hAK' : A' + K = A') (hsum : A' + B' ⊆ x +ᵥ H) :
    ∃ H', H' ⊆ H ∧
      #((A ∪ B) + H) + (#(A' + H') + #(B' + H')) < #H + #((A ∪ B) + H') ∧
      #A' + #B' + #H' ≤ #H ∧ #A' + #B' ≤ #(A' + B') + #H' ∧
      #((A ∪ B) + H) + #(A ∩ B) + #(A' + B') ≤ #H + #(A + B) := by
  have hD : (A' + B').Nonempty := hA'.add hB'
  have hDAB : A' + B' ⊆ A + B := add_subset_add hA hB
  have hdisj : Disjoint C (A' + B') := by
    rw [disjoint_left]
    intro y hy hy'
    refine hx fun z hz => hC.subset ?_
    have := add_mem_of_periodic hC.periodic hy
      (hC.isSub.2 _ (mem_coset.1 hz) _ (mem_coset.1 (hsum hy')))
    rwa [show y + (z - x - (y - x)) = z by abel] at this
  have hCD : C ∪ (A' + B') ⊆ A + B := union_subset hC.subset hDAB
  have hcard := card_le_card hCD
  rw [card_union_of_disjoint hdisj] at hcard
  have hCpos := card_pos.2 hCne
  set H' := stab (A' + B') with hH'
  have hsub : IsSub H' := isSub_stab hD
  have hle : H' ⊆ H := by
    intro g hg
    obtain ⟨y, hy⟩ := hD
    have := hC.isSub.2 _ (mem_coset.1 (hsum ((mem_stab ⟨y, hy⟩).1 hg y hy))) _
      (mem_coset.1 (hsum hy))
    rwa [show g + y - x - (y - x) = g by abel] at this
  have hKH' : K ⊆ H' := subset_stab hD (by rw [add_right_comm, hAK'])
  have hlt : #H' < #H := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hle, fun h => hx fun z hz => hDAB ?_⟩)
    obtain ⟨y, hy⟩ := hD
    have := add_mem_of_periodic (add_stab (A' + B')) hy (x := z - y) (by
      rw [← hH', h, show z - y = z - x - (y - x) by abel]
      exact hC.isSub.2 _ (mem_coset.1 hz) _ (mem_coset.1 (hsum hy)))
    rwa [add_sub_cancel] at this
  have hnot : #(C ∪ (A' + B')) + #H' < #(A ∩ B) + #((A ∪ B) + H') := by
    by_contra! h
    refine absurd (hmin (C ∪ (A' + B')) H' ⟨hCD, hsub, hKH', ?_, h⟩) (not_le.2 hlt)
    rw [union_add, add_stab]
    congr 1
    exact add_eq_self hsub.1 fun c hc g hg => add_mem_of_periodic hC.periodic hc (hle hg)
  rw [card_union_of_disjoint hdisj] at hnot
  have h1 : #(A' + H') + #(B' + H') ≤ #(A' + B') + #H' := ih A' B' hA' hB' (by omega)
  have h2 := hC.card_le
  have h3 : #((A ∪ B) + H') ≤ #((A ∪ B) + H) := card_le_card (add_subset_add_left hle)
  have h4 : #A' ≤ #(A' + H') := card_le_card (subset_add_self hsub.1 _)
  have h5 : #B' ≤ #(B' + H') := card_le_card (subset_add_self hsub.1 _)
  refine ⟨H', hle, by omega, ?_, by omega, by omega⟩
  obtain ⟨p, hp⟩ := card_dvd_card hsub (A' + H') (by rw [add_assoc, hsub.add_self])
  obtain ⟨q, hq⟩ := card_dvd_card hsub (B' + H') (by rw [add_assoc, hsub.add_self])
  obtain ⟨r, hr⟩ := card_dvd_card hsub H
    (add_eq_self hsub.1 fun c hc g hg => hC.isSub.add_mem hc (hle hg))
  have h6 : #H' * (p + q) < #H' * r := by rw [mul_add]; omega
  have h7 : #H' * (p + q + 1) ≤ #H' * r :=
    Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left h6)
  rw [mul_add, mul_add] at h7
  omega

/-- Kneser's theorem for periodic sets with a common element. -/
private theorem holds_of_mem (hA : A + stab (A + B) = A) (hB : B + stab (A + B) = B)
    (h0 : (A ∩ B).Nonempty)
    (ih : ∀ A' B' : Finset G, A'.Nonempty → B'.Nonempty → #(A' + B') < #(A + B) → Holds A' B')
    (ih' : Holds (A ∩ B) (A ∪ B)) : #A + #B ≤ #(A + B) + #(stab (A + B)) := by
  by_contra! hlt
  have hAne : A.Nonempty := h0.mono inter_subset_left
  have hBne : B.Nonempty := h0.mono inter_subset_right
  have hABne := hAne.add hBne
  set K := stab (A + B) with hKdef
  have hK : IsSub K := isSub_stab hABne
  have hUK : (A ∪ B) + K = A ∪ B := by rw [union_add, hA, hB]
  have hunion := card_union_add_card_inter A B
  classical
  -- a convergent
  have hex : ∃ n, ∃ C H, IsConvergent A B K C H ∧ #H = n := by
    refine ⟨_, (A ∩ B) + (A ∪ B), stab ((A ∩ B) + (A ∪ B)), ⟨?_, ?_, ?_, add_stab _, ?_⟩, rfl⟩
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      obtain ⟨hy, hy'⟩ := mem_inter.1 hy
      rcases mem_union.1 hz with hz | hz
      · rw [add_comm A B]
        exact add_mem_add hy' hz
      · exact add_mem_add hy hz
    · exact isSub_stab (h0.add (hAne.mono subset_union_left))
    · exact subset_stab (h0.add (hAne.mono subset_union_left)) (by rw [add_assoc, hUK])
    · refine le_trans (Nat.add_le_add_right (card_le_card (subset_add_self ?_ _)) _) ih'
      exact (isSub_stab (h0.add (hAne.mono subset_union_left))).1
  obtain ⟨C, H, hC, hH⟩ := Nat.find_spec hex
  have hmin : ∀ C' H', IsConvergent A B K C' H' → #H ≤ #H' := fun C' H' h => by
    rw [hH]
    exact Nat.find_min' hex ⟨C', H', h, rfl⟩
  have hc := hC.card_le
  have hC1 := card_le_card hC.subset
  have hUH : ∀ x ∈ A ∪ B, x ∈ (A ∪ B) + H := fun x hx => subset_add_self hC.isSub.1 _ hx
  have hCne : C.Nonempty := by
    have h1 := card_pos.2 h0
    obtain ⟨y, hy⟩ := h0
    have h2 : #H ≤ #((A ∪ B) + H) := by
      rw [← card_vadd_finset y H]
      exact card_le_card fun z hz => mem_add.2
        ⟨y, mem_union_left _ (mem_inter.1 hy).1, z - y, mem_coset.1 hz, by abel⟩
    rw [← card_pos]
    omega
  -- a coset that is not contained in the sum
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ A, ∃ b ∈ B, ¬ (a + b) +ᵥ H ⊆ A + B := by
    by_contra! h
    have hHK : H ⊆ K := subset_stab hABne (add_eq_self hC.isSub.1 fun c hc x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hc
      exact h a ha b hb (mem_coset.2 (by simpa using hx)))
    obtain rfl := Subset.antisymm hHK hC.le
    rw [hUK] at hc
    omega
  have hper : ∀ {E : Finset G} (x : G), E + K = E → (E ∩ (x +ᵥ H)) + K = E ∩ (x +ᵥ H) := by
    intro E x hE
    refine add_eq_self hK.1 fun c hc g hg => ?_
    obtain ⟨h1, h2⟩ := mem_inter.1 hc
    refine mem_inter.2 ⟨add_mem_of_periodic hE h1 hg, mem_coset.2 ?_⟩
    rw [add_sub_right_comm]
    exact hC.isSub.add_mem (mem_coset.1 h2) (hC.le hg)
  have hsum : ∀ (E F : Finset G) (x y : G), (E ∩ (x +ᵥ H)) + (F ∩ (y +ᵥ H)) ⊆ (x + y) +ᵥ H := by
    intro E F x y z hz
    obtain ⟨c, hc, c', hc', rfl⟩ := mem_add.1 hz
    refine mem_coset.2 ?_
    rw [add_sub_add_comm]
    exact hC.isSub.add_mem (mem_coset.1 (mem_inter.1 hc).2) (mem_coset.1 (mem_inter.1 hc').2)
  have hself : ∀ x : G, x ∈ x +ᵥ H := fun x => mem_coset.2 (by simpa using hC.isSub.1)
  obtain ⟨H₁, h1H, h11, h12, h13, h14⟩ := step ih hC hCne hmin hab
    ⟨a, mem_inter.2 ⟨ha, hself a⟩⟩ ⟨b, mem_inter.2 ⟨hb, hself b⟩⟩ inter_subset_left
    inter_subset_left (hper a hA) (hsum A B a b)
  have h15 := card_coset_le hC.isSub h1H (hUH a (mem_union_left _ ha))
  have h16 := card_coset_le hC.isSub h1H (hUH b (mem_union_right _ hb))
  have hlt1 : #((B ∩ (b +ᵥ H)) + H₁) < #((B ∩ (a +ᵥ H)) + H₁) := by omega
  have hlt2 : #((A ∩ (a +ᵥ H)) + H₁) < #((A ∩ (b +ᵥ H)) + H₁) := by omega
  have hne1 : (B ∩ (a +ᵥ H)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, empty_add, card_empty] at hlt1
    omega
  have hne2 : (A ∩ (b +ᵥ H)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, empty_add, card_empty] at hlt2
    omega
  have hdisj : Disjoint (a +ᵥ H) (b +ᵥ H) := by
    rw [disjoint_left]
    intro x hx hx'
    have : a +ᵥ H = b +ᵥ H := by
      have h1 := hC.isSub.2 _ (mem_coset.1 hx') _ (mem_coset.1 hx)
      rw [show x - b - (x - a) = a - b by abel] at h1
      ext y
      rw [mem_coset, mem_coset]
      constructor
      · intro hy
        have := hC.isSub.add_mem hy h1
        rwa [sub_add_sub_cancel] at this
      · intro hy
        have := hC.isSub.2 _ hy _ h1
        rwa [sub_sub_sub_cancel_right] at this
    rw [this] at hlt1
    omega
  obtain ⟨H₂, h2H, h21, h22, h23, h24⟩ := step ih hC hCne hmin
    (x := b + a) (by rwa [add_comm]) hne2 hne1 inter_subset_left inter_subset_left (hper b hA)
    (hsum A B b a)
  -- the final count
  have hfin : #(A ∪ B) + 2 * #H ≤ #((A ∪ B) + H) + (#(A ∩ (a +ᵥ H)) + #(B ∩ (a +ᵥ H))) +
      (#(A ∩ (b +ᵥ H)) + #(B ∩ (b +ᵥ H))) := by
    have h1 : (A ∪ B) ∪ ((a +ᵥ H) ∪ (b +ᵥ H)) ⊆ (A ∪ B) + H := by
      refine union_subset hUH (union_subset (fun y hy => ?_) fun y hy => ?_)
      · exact mem_add.2 ⟨a, mem_union_left _ ha, y - a, mem_coset.1 hy, by abel⟩
      · exact mem_add.2 ⟨b, mem_union_right _ hb, y - b, mem_coset.1 hy, by abel⟩
    have h2 := card_le_card h1
    have h3 := card_union_add_card_inter (A ∪ B) ((a +ᵥ H) ∪ (b +ᵥ H))
    rw [card_union_of_disjoint hdisj, card_vadd_finset, card_vadd_finset, inter_union_distrib_left,
      union_inter_distrib_right, union_inter_distrib_right] at h3
    have h4 := card_union_le (A ∩ (a +ᵥ H) ∪ B ∩ (a +ᵥ H)) (A ∩ (b +ᵥ H) ∪ B ∩ (b +ᵥ H))
    have h5 := card_union_le (A ∩ (a +ᵥ H)) (B ∩ (a +ᵥ H))
    have h6 := card_union_le (A ∩ (b +ᵥ H)) (B ∩ (b +ᵥ H))
    omega
  omega

private theorem stab_vadd (x : G) (C : Finset G) : stab (x +ᵥ C) = stab C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  ext g
  rw [mem_stab hC.vadd_finset, mem_stab hC]
  constructor
  · intro h c hc
    have := mem_coset.1 (h (x + c) (mem_coset.2 (by simpa using hc)))
    rwa [show g + (x + c) - x = g + c by abel] at this
  · intro h c hc
    refine mem_coset.2 ?_
    have := h _ (mem_coset.1 hc)
    rwa [← add_sub_assoc] at this

/-- Kneser's theorem, with the stabilizer as a finite set. The induction is on the size of `A + B`,
then on `2 |A + B| - |A| - |B|`, then on `|A|`. -/
private theorem holds (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) : Holds A B := by
  have hAle : #A ≤ #(A + B) := card_le_card_add_right hB
  have hBle : #B ≤ #(A + B) := card_le_card_add_left hA
  have hK : IsSub (stab (A + B)) := isSub_stab (hA.add hB)
  by_cases hper : A + stab (A + B) = A ∧ B + stab (A + B) = B
  · obtain ⟨hAK, hBK⟩ := hper
    rw [Holds, hAK, hBK]
    by_cases h : ∃ a ∈ A, ∃ a' ∈ A, a' - a ∉ stab (A + B)
    · obtain ⟨a, ha, a', ha', haa⟩ := h
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ B, b + (a' - a) ∉ B := by
        by_contra! h
        refine haa ((mem_stab (hA.add hB)).2 fun c hc => ?_)
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hc
        rw [add_left_comm, add_comm (a' - a)]
        exact add_mem_add hx (h y hy)
      set B' := (a - b) +ᵥ B with hB'
      have hsum : A + B' = (a - b) +ᵥ (A + B) := add_vadd_comm _ _ _
      have hcB : #B' = #B := card_vadd_finset _ _
      have hcs : #(A + B') = #(A + B) := by rw [hsum, card_vadd_finset]
      have hst : stab (A + B') = stab (A + B) := by rw [hsum, stab_vadd]
      have haB : a ∈ B' := mem_coset.2 (by rwa [sub_sub_cancel])
      have haB' : a' ∉ B' := fun h => hb' (by
        have := mem_coset.1 h
        rwa [show a' - (a - b) = b + (a' - a) by abel] at this)
      have hBn' : B'.Nonempty := ⟨a, haB⟩
      have h0 : (A ∩ B').Nonempty := ⟨a, mem_inter.2 ⟨ha, haB⟩⟩
      have h1 : #(A ∩ B') < #A := card_lt_card
        (ssubset_iff_of_subset inter_subset_left |>.2 ⟨a', ha', fun h => haB' (mem_inter.1 h).2⟩)
      have h2 := card_union_add_card_inter A B'
      have h3 : #((A ∩ B') + (A ∪ B')) ≤ #(A + B') := by
        refine card_le_card fun x hx => ?_
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
        obtain ⟨hy, hy'⟩ := mem_inter.1 hy
        rcases mem_union.1 hz with hz | hz
        · rw [add_comm A B']
          exact add_mem_add hy' hz
        · exact add_mem_add hy hz
      have key := holds_of_mem (A := A) (B := B') (by rw [hst, hAK]) (by
          rw [hst, hB', vadd_add_assoc, hBK]) h0
        (fun A₁ B₁ hA₁ hB₁ hlt => holds A₁ B₁ hA₁ hB₁)
        (holds (A ∩ B') (A ∪ B') h0 (hA.mono subset_union_left))
      rwa [hcB, hcs, hst] at key
    · push Not at h
      obtain ⟨a, ha⟩ := hA
      have h1 : A ⊆ a +ᵥ stab (A + B) := fun a' ha' => mem_coset.2 (h a ha a' ha')
      have h2 := card_le_card h1
      rw [card_vadd_finset] at h2
      omega
  · have hsum : (A + stab (A + B)) + (B + stab (A + B)) = A + B := by
      rw [add_add_add_comm, hK.add_self, add_stab]
    have hA' : A ⊆ A + stab (A + B) := subset_add_self hK.1 A
    have hB' : B ⊆ B + stab (A + B) := subset_add_self hK.1 B
    have h1 : #A + #B < #(A + stab (A + B)) + #(B + stab (A + B)) := by
      by_contra! h
      have h2 := card_le_card hA'
      have h3 := card_le_card hB'
      exact hper ⟨(eq_of_subset_of_card_le hA' (by omega)).symm,
        (eq_of_subset_of_card_le hB' (by omega)).symm⟩
    have h2 : #(A + stab (A + B)) ≤ #((A + stab (A + B)) + (B + stab (A + B))) :=
      card_le_card_add_right (hB.mono hB')
    have h3 : #(B + stab (A + B)) ≤ #((A + stab (A + B)) + (B + stab (A + B))) :=
      card_le_card_add_left (hA.mono hA')
    have key := holds (A + stab (A + B)) (B + stab (A + B)) (hA.mono hA') (hB.mono hB')
    rwa [Holds, hsum, add_assoc, hK.add_self, add_assoc, hK.add_self] at key
termination_by (#(A + B), 2 * #(A + B) - #A - #B, #A)
decreasing_by
  all_goals simp only [Prod.lex_def]
  · omega
  · rw [← hB']
    omega
  · rw [hsum] at h2 h3 ⊢
    omega

end KneserAddition

open KneserAddition

variable {G : Type*} [AddCommGroup G] {A B : Set G}

/-- **Kneser's addition theorem** (M. DeVos, *A short proof of Kneser's addition theorem for abelian
groups*, arXiv:1303.3539, Theorem 1). Let `A` and `B` be finite nonempty subsets of an abelian group
`G`, and let `K` be the stabilizer of `A + B`. Then `|A + K| + |B + K| ≤ |A + B| + |K|`. -/
theorem ncard_add_stabilizer_add_ncard_add_stabilizer_le (hA : A.Finite) (hB : B.Finite)
    (hA' : A.Nonempty) (hB' : B.Nonempty) {K : AddSubgroup G}
    (hK : K = AddAction.stabilizer G (A + B)) :
    (A + (K : Set G)).ncard + (B + (K : Set G)).ncard ≤ (A + B).ncard + Nat.card K := by
  classical
  lift A to Finset G using hA
  lift B to Finset G using hB
  have hA' : A.Nonempty := by simpa using hA'
  have hB' : B.Nonempty := by simpa using hB'
  have hKs : (K : Set G) = (stab (A + B) : Finset G) := by
    ext g
    rw [hK, SetLike.mem_coe, AddAction.mem_stabilizer_iff, mem_coe, mem_stab (hA'.add hB'),
      ← coe_add, ← coe_vadd_finset, coe_inj]
    constructor
    · intro h c hc
      rw [← h]
      exact vadd_mem_vadd_finset hc
    · intro h
      refine eq_of_subset_of_card_le (fun x hx => ?_) (card_vadd_finset _ _).ge
      obtain ⟨c, hc, rfl⟩ := mem_vadd_finset.1 hx
      exact h c hc
  have h := holds A B hA' hB'
  have hKc : Nat.card K = #(stab (A + B)) := by
    rw [← Set.ncard_coe_finset, ← hKs]
    exact Nat.card_coe_set_eq _
  rw [hKc, hKs, ← coe_add, ← coe_add, ← coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Set.ncard_coe_finset]
  exact h

/-- **Kneser's addition theorem** in the form of the paper (M. DeVos, *A short proof of Kneser's
addition theorem for abelian groups*, arXiv:1303.3539, Theorem 1): for finite nonempty subsets `A`
and `B` of an abelian group with `K = {g | g + A + B = A + B}`,
`|A + B| ≥ |A + K| + |B + K| - |K|`. -/
theorem kneser_addition_theorem (hA : A.Finite) (hB : B.Finite) (hA' : A.Nonempty)
    (hB' : B.Nonempty) {K : Set G} (hK : K = {g | {g} + A + B = A + B}) :
    ((A + K).ncard + (B + K).ncard - K.ncard : ℤ) ≤ (A + B).ncard := by
  have hKs : K = (AddAction.stabilizer G (A + B) : Set G) := by
    ext g
    rw [hK, SetLike.mem_coe, AddAction.mem_stabilizer_iff, Set.mem_ofPred_eq, add_assoc,
      Set.singleton_add, ← Set.image_vadd]
    rfl
  have h := ncard_add_stabilizer_add_ncard_add_stabilizer_le hA hB hA' hB' rfl
  have hc : Nat.card (AddAction.stabilizer G (A + B)) = K.ncard := by
    rw [hKs]
    exact Nat.card_coe_set_eq _
  rw [hc, ← hKs] at h
  omega

/-- The stabilizer of the sum of two finite nonempty sets is finite. -/
theorem finite_stabilizer_add (hA : A.Finite) (hB : B.Finite) (hA' : A.Nonempty)
    (hB' : B.Nonempty) : (AddAction.stabilizer G (A + B) : Set G).Finite := by
  obtain ⟨c, hc⟩ := hA'.add hB'
  refine ((hA.add hB).image (· - c)).subset fun g hg => ⟨g + c, ?_, add_sub_cancel_right g c⟩
  have := Set.vadd_mem_vadd_set (a := g) hc
  rwa [show g +ᵥ (A + B) = A + B from hg] at this

/-- A consequence of Kneser's addition theorem: `|A| + |B| ≤ |A + B| + |K|`, where `K` is the
stabilizer of `A + B`. In particular `|A + B| ≥ |A| + |B| - 1` if the stabilizer is trivial. -/
theorem ncard_add_ncard_le_ncard_add_add_card_stabilizer (hA : A.Finite) (hB : B.Finite)
    (hA' : A.Nonempty) (hB' : B.Nonempty) :
    A.ncard + B.ncard ≤ (A + B).ncard + Nat.card (AddAction.stabilizer G (A + B)) := by
  have hK := finite_stabilizer_add hA hB hA' hB'
  have h0 : (0 : G) ∈ (AddAction.stabilizer G (A + B) : Set G) := zero_mem _
  refine le_trans (Nat.add_le_add ?_ ?_)
    (ncard_add_stabilizer_add_ncard_add_stabilizer_le hA hB hA' hB' rfl)
  · exact Set.ncard_le_ncard (Set.subset_add_left _ h0) (hA.add hK)
  · exact Set.ncard_le_ncard (Set.subset_add_left _ h0) (hB.add hK)

end TopComb
