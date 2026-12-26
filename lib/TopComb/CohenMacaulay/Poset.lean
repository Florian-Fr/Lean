module

public import TopComb.CohenMacaulay.Join
public import TopComb.CohenMacaulay.RankSelection
public import TopComb.CohenMacaulay.Shellable
public import TopComb.Nerve.MappingCylinder
public import TopComb.Shelling.RankSelection

/-!
# Cohen–Macaulay posets

A poset `P` is Cohen–Macaulay over `R`, or homotopy Cohen–Macaulay, if its order complex is. This
file describes the property by the open intervals of the poset.

* `TopComb.isCohenMacaulay_orderComplex_of_intervals`,
  `TopComb.isHomotopyCohenMacaulay_orderComplex_of_intervals`: `P` is Cohen–Macaulay if for `P`, for
  all posets `P_{<x}`, `P_{>x}` and for all open intervals `(x, y)` the homology of the order
  complex vanishes below its dimension.
* `TopComb.isCohenMacaulay_orderComplex_iff`, `TopComb.isHomotopyCohenMacaulay_orderComplex_iff`:
  **if the lengths of the chains are bounded, this is an equivalence.** So the property can be
  verified on the open intervals of the poset with a bottom and a top element added.
* `TopComb.isCohenMacaulay_orderComplex_Iio`, `TopComb.isCohenMacaulay_orderComplex_Ioi`,
  `TopComb.isCohenMacaulay_orderComplex_Ioo`: intervals of Cohen–Macaulay posets are
  Cohen–Macaulay.
* `TopComb.isCohenMacaulay_orderComplex_rankSelection`,
  `TopComb.isHomotopyCohenMacaulay_orderComplex_rankSelection`: **rank-selected subposets of
  Cohen–Macaulay posets are Cohen–Macaulay**, and the same for finite homotopy Cohen–Macaulay
  posets.
* `TopComb.isCohenMacaulay_orderComplex_sumLex`: ordinal sums; in particular a bottom or a top
  element may be added (`TopComb.isCohenMacaulay_orderComplex_withBot`,
  `TopComb.isCohenMacaulay_orderComplex_withTop`).

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TauCeti.AbstractSimplicialComplex

namespace TopComb

open Nerve

variable {R : Type*} [CommRing R]

/-! ### Joins of full subcomplexes -/

section FullSub

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {A B : Set ι}

omit [DecidableEq ι] in
theorem sumElim_val_injective (hAB : Disjoint A B) :
    Function.Injective (Sum.elim Subtype.val Subtype.val : A ⊕ B → ι) :=
  Subtype.val_injective.sumElim Subtype.val_injective fun a b h =>
    Set.disjoint_left.1 hAB a.2 (h ▸ b.2)

/-- A full subcomplex on `A ∪ B` is a copy of the join of the restrictions to `A` and `B`, if the
union of a face in `A` and a face in `B` is a face. -/
theorem map_join_restrict
    (h : ∀ s ∈ K, ∀ t ∈ K, (s : Set ι) ⊆ A → (t : Set ι) ⊆ B → s ∪ t ∈ K) :
    ((K.restrict A).join (K.restrict B)).map (Sum.elim Subtype.val Subtype.val) =
      fullSub K (A ∪ B) := by
  classical
  have himage : ∀ (s : Finset A) (t : Finset B),
      (s.disjSum t).image (Sum.elim Subtype.val Subtype.val) =
        s.image Subtype.val ∪ t.image Subtype.val := fun s t => by
    ext x
    simp
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_fullSub]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    rw [← toLeft_disjSum_toRight (u := ρ)] at hρ ⊢
    obtain ⟨hne, h₁, h₂⟩ := disjSum_mem_join_iff.1 hρ
    rw [himage]
    rw [mem_restrict_iff] at h₁ h₂
    have hA : ((ρ.toLeft.image Subtype.val : Finset ι) : Set ι) ⊆ A := by
      rw [coe_image]
      exact Subtype.coe_image_subset A _
    have hB : ((ρ.toRight.image Subtype.val : Finset ι) : Set ι) ⊆ B := by
      rw [coe_image]
      exact Subtype.coe_image_subset B _
    refine ⟨?_, by rw [coe_union]; exact Set.union_subset_union hA hB⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · rw [h₁, h₂] at hne
      simp at hne
    · rwa [h₁, image_empty, empty_union]
    · rwa [h₂, image_empty, union_empty]
    · exact h _ h₁ _ h₂ hA hB
  · rintro ⟨hτ, hsub⟩
    have hs : ((τ.subtype (· ∈ A)).disjSum (τ.subtype (· ∈ B))).image
        (Sum.elim Subtype.val Subtype.val) = τ := by
      rw [himage]
      ext x
      simp only [mem_union, mem_image, mem_subtype, Subtype.exists, exists_and_left, exists_prop,
        exists_eq_right_right]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (hsub hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    have hface : ∀ (C : Set ι) [DecidablePred (· ∈ C)], τ.subtype (· ∈ C) = ∅ ∨
        τ.subtype (· ∈ C) ∈ K.restrict C := fun C _ => by
      rcases (τ.subtype (· ∈ C)).eq_empty_or_nonempty with h | h
      · exact .inl h
      · refine .inr ((mem_restrict_iff_map _ _ _).2 ?_)
        refine (K.isRelLowerSet_faces hτ).2 ?_ (h.map)
        rw [subtype_map]
        exact filter_subset _ _
    refine ⟨_, disjSum_mem_join_iff.2 ⟨?_, hface A, hface B⟩, hs⟩
    by_contra! hne
    rw [hne.1, hne.2] at hs
    simp only [disjSum_empty, map_empty, image_empty] at hs
    exact (K.isRelLowerSet_faces hτ).1.ne_empty hs.symm

omit [DecidableEq ι] in
theorem isAcyclicBelowDim_restrict_iff [DecidableEq ι] :
    IsAcyclicBelowDim R (K.restrict A) ↔ IsAcyclicBelowDim R (fullSub K A) := by
  rw [← isAcyclicBelowDim_map_iff Subtype.val_injective]
  rw [show (K.restrict A).map Subtype.val = fullSub K A from
    SetLike.ext fun τ => mem_map_restrict_iff K A τ]

theorem isConnBelowDim_restrict_iff :
    IsConnBelowDim (K.restrict A) ↔ IsConnBelowDim (fullSub K A) := by
  rw [← isConnBelowDim_map_iff Subtype.val_injective]
  rw [show (K.restrict A).map Subtype.val = fullSub K A from
    SetLike.ext fun τ => mem_map_restrict_iff K A τ]

end FullSub

/-! ### Links in order complexes -/

section Links

variable {P : Type*} [PartialOrder P] [DecidableEq P] {S A B T I : Set P} {σ τ : Finset P}

/-- The elements of `S` that are smaller or larger than each element of `σ`. -/
def strictlyComparable (S : Set P) (σ : Finset P) : Set P := {y | y ∈ S ∧ ∀ x ∈ σ, y < x ∨ x < y}

/-- The link of a chain `σ` of `S` in the order complex of `S` is the order complex of the poset of
the elements that are smaller or larger than each element of `σ`. -/
theorem link_fullSub_orderComplex_eq
    (hσ : σ ∈ augFaces (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)) :
    link (fullSub (orderComplex P).toPreAbstractSimplicialComplex S) σ =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex (strictlyComparable S σ) := by
  have hσ' : (∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p) ∧ ∀ p ∈ σ, p ∈ S := by
    rcases hσ with rfl | hσ
    · simp
    · exact (mem_fullSub_orderComplex.1 hσ).2
  refine SetLike.ext fun ρ => ?_
  rw [mem_link_nonempty, mem_fullSub_orderComplex, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨hne, hdis, -, hch, hS⟩
    refine ⟨hne, fun p hp q hq => hch p (mem_union_left _ hp) q (mem_union_left _ hq), fun p hp =>
      ⟨hS p (mem_union_left _ hp), fun x hx => ?_⟩⟩
    have hpx : p ≠ x := fun h => disjoint_left.1 hdis hp (h ▸ hx)
    exact (hch p (mem_union_left _ hp) x (mem_union_right _ hx)).imp (lt_of_le_of_ne · hpx)
      (lt_of_le_of_ne · hpx.symm)
  · rintro ⟨hne, hch, hS⟩
    refine ⟨hne, disjoint_left.2 fun x hx hxσ => ?_, hne.mono subset_union_left, ?_, ?_⟩
    · exact ((hS x hx).2 x hxσ).elim (lt_irrefl x) (lt_irrefl x)
    · intro p hp q hq
      rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
      · exact hch p hp q hq
      · exact ((hS p hp).2 q hq).imp le_of_lt le_of_lt
      · exact ((hS q hq).2 p hp).symm.imp le_of_lt le_of_lt
      · exact hσ'.1 p hp q hq
    · intro p hp
      exact (mem_union.1 hp).elim (fun hp => (hS p hp).1) (hσ'.2 p)

/-- A property of complexes that holds for the order complexes of `S` and of all its intervals, and
that is closed under ordinal sums, holds for all links of chains of `S`. -/
theorem forall_strictlyComparable_of_intervals {p : Set P → Prop}
    (hp : ∀ A B : Set P, (∀ a ∈ A, ∀ b ∈ B, a < b) → p A → p B → p (A ∪ B)) (h₀ : p S)
    (h₁ : ∀ x ∈ S, p (S ∩ Set.Iio x)) (h₂ : ∀ x ∈ S, p (S ∩ Set.Ioi x))
    (h₃ : ∀ x ∈ S, ∀ y ∈ S, x < y → p (S ∩ Set.Ioo x y))
    (hσ : σ ∈ augFaces (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)) :
    p (strictlyComparable S σ) := by
  induction hn : σ.card using Nat.strong_induction_on generalizing S σ with
  | _ n ih =>
    subst hn
    rcases hσ with rfl | hσ
    · simpa [strictlyComparable] using h₀
    obtain ⟨hne, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
    obtain ⟨x, hx, hmax⟩ := σ.exists_maximal hne
    have hle : ∀ y ∈ σ, y ≤ x := fun y hy => (hch y hy x hx).elim id fun h => hmax hy h
    have hxS := hS x hx
    have he : strictlyComparable S σ =
        strictlyComparable (S ∩ Set.Iio x) (σ.erase x) ∪ (S ∩ Set.Ioi x) := by
      ext y
      constructor
      · rintro ⟨hy, h⟩
        exact (h x hx).imp (fun h' => ⟨⟨hy, h'⟩, fun z hz => h z (mem_of_mem_erase hz)⟩)
          fun h' => ⟨hy, h'⟩
      · rintro (⟨⟨hy, hyx⟩, h⟩ | ⟨hy, hyx⟩)
        · refine ⟨hy, fun z hz => ?_⟩
          by_cases hzx : z = x
          · exact .inl (hzx ▸ hyx)
          · exact h z (mem_erase.2 ⟨hzx, hz⟩)
        · exact ⟨hy, fun z hz => .inr ((hle z hz).trans_lt hyx)⟩
    rw [he]
    refine hp _ _ (fun a ha b hb => lt_trans ha.1.2 hb.2) ?_ (h₂ x hxS)
    refine ih _ (card_erase_lt_of_mem hx) (h₁ x hxS) (fun y hy => ?_) (fun y hy => ?_)
      (fun y hy z hz hyz => ?_) ?_ rfl
    · rw [Set.inter_assoc, Set.inter_eq_right.2 (Set.Iio_subset_Iio (le_of_lt hy.2))]
      exact h₁ y hy.1
    · rw [Set.inter_assoc, Set.inter_comm (Set.Iio x), Set.Ioi_inter_Iio]
      exact h₃ y hy.1 x hxS hy.2
    · have hsub : Set.Ioo y z ⊆ Set.Iio x := fun w hw => lt_trans hw.2 hz.2
      rw [Set.inter_assoc, Set.inter_eq_right.2 hsub]
      exact h₃ y hy.1 z hz.1 hyz
    · rcases (σ.erase x).eq_empty_or_nonempty with h | h
      · exact .inl h
      · refine .inr (mem_fullSub_orderComplex.2 ⟨h, fun p hp q hq => hch p (mem_of_mem_erase hp) q
          (mem_of_mem_erase hq), fun p hp => ⟨hS p (mem_of_mem_erase hp), ?_⟩⟩)
        exact lt_of_le_of_ne (hle p (mem_of_mem_erase hp)) (ne_of_mem_erase hp)

/-- Let `σ` be a maximal chain of `T`. Suppose that `I ⊆ S` consists of elements that
are smaller or larger than each element of `T`, and that all other elements of `S` with this
property for the elements of `σ` are in `T`. Then `I` is the set of the elements of `S` that are
smaller or larger than each element of `σ`. -/
theorem strictlyComparable_eq_of_maximal (hIS : I ⊆ S)
    (hI : ∀ z ∈ I, ∀ t ∈ T, z < t ∨ t < z)
    (hσ : Maximal (· ∈ fullSub (orderComplex P).toPreAbstractSimplicialComplex T) σ)
    (h : ∀ z ∈ S, (∀ t ∈ σ, z < t ∨ t < z) → z ∈ I ∨ z ∈ T) : strictlyComparable S σ = I := by
  obtain ⟨-, hch, hT⟩ := mem_fullSub_orderComplex.1 hσ.1
  ext z
  refine ⟨fun ⟨hz, hzσ⟩ => (h z hz hzσ).resolve_right fun hzT => ?_,
    fun hz => ⟨hIS hz, fun t ht => hI z hz t (hT t ht)⟩⟩
  have hmem : insert z σ ∈ fullSub (orderComplex P).toPreAbstractSimplicialComplex T := by
    refine mem_fullSub_orderComplex.2 ⟨insert_nonempty z σ, fun p hp q hq => ?_, fun p hp => ?_⟩
    · rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
      · exact .inl le_rfl
      · exact (hzσ q hq').imp le_of_lt le_of_lt
      · exact (hzσ p hp').symm.imp le_of_lt le_of_lt
      · exact hch p hp' q hq'
    · rcases mem_insert.1 hp with rfl | hp
      · exact hzT
      · exact hT p hp
  have hzz := hσ.2 hmem (subset_insert z σ) (mem_insert_self z σ)
  exact (hzσ z hzz).elim (lt_irrefl z) (lt_irrefl z)

/-- If the lengths of the chains are bounded, the intervals of `S` are the sets of the elements that
are smaller or larger than each element of a suitable chain. -/
theorem exists_strictlyComparable_eq {n : ℕ} (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (hTS : T ⊆ S) (hIS : I ⊆ S) (hI : ∀ z ∈ I, ∀ t ∈ T, z < t ∨ t < z) (hτ : τ.Nonempty)
    (hτch : ∀ p ∈ τ, ∀ q ∈ τ, p ≤ q ∨ q ≤ p) (hτT : ∀ p ∈ τ, p ∈ T)
    (h : ∀ z ∈ S, (∀ t ∈ τ, z < t ∨ t < z) → z ∈ I ∨ z ∈ T) :
    ∃ σ ∈ augFaces (fullSub (orderComplex P).toPreAbstractSimplicialComplex S),
      strictlyComparable S σ = I := by
  obtain ⟨σ, hτσ, hσ⟩ := exists_maximal_of_card_le (n := n)
    (K := fullSub (orderComplex P).toPreAbstractSimplicialComplex T) (fun τ hτ => hn τ hτ.1)
    (mem_fullSub_orderComplex.2 ⟨hτ, hτch, hτT⟩)
  exact ⟨σ, .inr (fullSub_mono _ hTS hσ.1), strictlyComparable_eq_of_maximal hIS hI hσ
    fun z hz hzσ => h z hz fun t ht => hzσ t (hτσ ht)⟩

end Links

/-! ### The interval criterion -/

section Intervals

variable {P : Type*} [PartialOrder P] [DecidableEq P]

theorem isAcyclicBelowDim_orderComplex_coe_iff {A : Set P} :
    IsAcyclicBelowDim R (orderComplex A).toPreAbstractSimplicialComplex ↔
      IsAcyclicBelowDim R (fullSub (orderComplex P).toPreAbstractSimplicialComplex A) := by
  rw [← restrict_orderComplex, isAcyclicBelowDim_restrict_iff]

theorem isConnBelowDim_orderComplex_coe_iff {A : Set P} :
    IsConnBelowDim (orderComplex A).toPreAbstractSimplicialComplex ↔
      IsConnBelowDim (fullSub (orderComplex P).toPreAbstractSimplicialComplex A) := by
  rw [← restrict_orderComplex, isConnBelowDim_restrict_iff]

theorem isCohenMacaulay_orderComplex_coe_iff {A : Set P} :
    IsCohenMacaulay R (orderComplex A).toPreAbstractSimplicialComplex ↔
      IsCohenMacaulay R (fullSub (orderComplex P).toPreAbstractSimplicialComplex A) := by
  rw [← restrict_orderComplex, ← isCohenMacaulay_map_iff Subtype.val_injective]
  rw [show ((orderComplex P).toPreAbstractSimplicialComplex.restrict A).map Subtype.val =
    fullSub _ A from SetLike.ext fun τ => mem_map_restrict_iff _ A τ]

theorem isHomotopyCohenMacaulay_orderComplex_coe_iff {A : Set P} :
    IsHomotopyCohenMacaulay (orderComplex A).toPreAbstractSimplicialComplex ↔
      IsHomotopyCohenMacaulay (fullSub (orderComplex P).toPreAbstractSimplicialComplex A) := by
  rw [← restrict_orderComplex, ← isHomotopyCohenMacaulay_map_iff Subtype.val_injective]
  rw [show ((orderComplex P).toPreAbstractSimplicialComplex.restrict A).map Subtype.val =
    fullSub _ A from SetLike.ext fun τ => mem_map_restrict_iff _ A τ]

/-- If every element of `A` is smaller than every element of `B`, the order complex of `A ∪ B` is a
copy of the join of the order complexes. -/
theorem map_join_orderComplex_coe {A B : Set P} (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ((orderComplex A).toPreAbstractSimplicialComplex.join
      (orderComplex B).toPreAbstractSimplicialComplex).map (Sum.elim Subtype.val Subtype.val) =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex (A ∪ B) := by
  rw [← restrict_orderComplex, ← restrict_orderComplex, map_join_restrict]
  intro s hs t ht hsA htB
  have hs' := (mem_orderComplex_iff'.1 hs).2
  have ht' := (mem_orderComplex_iff'.1 ht).2
  refine mem_orderComplex_iff'.2 ⟨(mem_orderComplex_iff.1 hs).1.mono subset_union_left, ?_⟩
  intro p hp q hq
  rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
  · exact hs' p hp q hq
  · exact .inl (h p (hsA hp) q (htB hq)).le
  · exact .inr (h q (hsA hq) p (htB hp)).le
  · exact ht' p hp q hq

omit [DecidableEq P] in
theorem disjoint_of_forall_lt {A B : Set P} (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : Disjoint A B :=
  Set.disjoint_left.2 fun a ha hb => lt_irrefl a (h a ha a hb)

/-- **Interval criterion.** If the homology of the order complexes of `P`, of the posets `P_{<x}`
and `P_{>x}` and of the open intervals of `P` vanishes below the dimension, then `P` is
Cohen–Macaulay. -/
theorem isCohenMacaulay_orderComplex_of_intervals
    (h₀ : IsAcyclicBelowDim R (orderComplex P).toPreAbstractSimplicialComplex)
    (h₁ : ∀ x : P, IsAcyclicBelowDim R (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex)
    (h₂ : ∀ x : P, IsAcyclicBelowDim R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex)
    (h₃ : ∀ x y : P, x < y →
      IsAcyclicBelowDim R (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex) :
    IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex := by
  rw [← fullSub_univ (orderComplex P).toPreAbstractSimplicialComplex]
  intro σ hσ
  rw [link_fullSub_orderComplex_eq hσ]
  refine forall_strictlyComparable_of_intervals (p := fun A => IsAcyclicBelowDim R
    (fullSub (orderComplex P).toPreAbstractSimplicialComplex A)) (fun A B hAB hA hB => ?_)
    (by rwa [fullSub_univ]) (fun x _ => ?_) (fun x _ => ?_) (fun x _ y _ hxy => ?_) hσ
  · rw [← map_join_orderComplex_coe hAB,
      isAcyclicBelowDim_map_iff (sumElim_val_injective (disjoint_of_forall_lt hAB))]
    exact (isAcyclicBelowDim_orderComplex_coe_iff.2 hA).join
      (isAcyclicBelowDim_orderComplex_coe_iff.2 hB)
  · rw [Set.univ_inter, ← isAcyclicBelowDim_orderComplex_coe_iff]
    exact h₁ x
  · rw [Set.univ_inter, ← isAcyclicBelowDim_orderComplex_coe_iff]
    exact h₂ x
  · rw [Set.univ_inter, ← isAcyclicBelowDim_orderComplex_coe_iff]
    exact h₃ x y hxy

/-- **Interval criterion, homotopy version**, for finite posets. -/
theorem isHomotopyCohenMacaulay_orderComplex_of_intervals [Finite P]
    (h₀ : IsConnBelowDim (orderComplex P).toPreAbstractSimplicialComplex)
    (h₁ : ∀ x : P, IsConnBelowDim (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex)
    (h₂ : ∀ x : P, IsConnBelowDim (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex)
    (h₃ : ∀ x y : P, x < y →
      IsConnBelowDim (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex) :
    IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex := by
  rw [← fullSub_univ (orderComplex P).toPreAbstractSimplicialComplex]
  intro σ hσ
  rw [link_fullSub_orderComplex_eq hσ]
  refine forall_strictlyComparable_of_intervals (p := fun A => IsConnBelowDim
    (fullSub (orderComplex P).toPreAbstractSimplicialComplex A)) (fun A B hAB hA hB => ?_)
    (by rwa [fullSub_univ]) (fun x _ => ?_) (fun x _ => ?_) (fun x _ y _ hxy => ?_) hσ
  · rw [← map_join_orderComplex_coe hAB,
      isConnBelowDim_map_iff (sumElim_val_injective (disjoint_of_forall_lt hAB))]
    exact (isConnBelowDim_orderComplex_coe_iff.2 hA).join
      (isConnBelowDim_orderComplex_coe_iff.2 hB)
  · rw [Set.univ_inter, ← isConnBelowDim_orderComplex_coe_iff]
    exact h₁ x
  · rw [Set.univ_inter, ← isConnBelowDim_orderComplex_coe_iff]
    exact h₂ x
  · rw [Set.univ_inter, ← isConnBelowDim_orderComplex_coe_iff]
    exact h₃ x y hxy

/-! ### Intervals of Cohen–Macaulay posets -/

section Bounded

variable {n : ℕ}

theorem exists_link_eq_Iio (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n) (x : P) :
    ∃ σ, link (orderComplex P).toPreAbstractSimplicialComplex σ =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.Iio x) := by
  obtain ⟨σ, hσ, h⟩ := exists_strictlyComparable_eq (S := Set.univ) (T := Set.Ici x)
    (I := Set.Iio x) (τ := {x}) hn (Set.subset_univ _) (Set.subset_univ _)
    (fun z hz t ht => .inl (lt_of_lt_of_le hz ht)) (singleton_nonempty x) (by simp) (by simp)
    fun z _ hz => (hz x (mem_singleton_self x)).imp id le_of_lt
  exact ⟨σ, by simpa only [fullSub_univ, h] using link_fullSub_orderComplex_eq hσ⟩

theorem exists_link_eq_Ioi (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n) (x : P) :
    ∃ σ, link (orderComplex P).toPreAbstractSimplicialComplex σ =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.Ioi x) := by
  obtain ⟨σ, hσ, h⟩ := exists_strictlyComparable_eq (S := Set.univ) (T := Set.Iic x)
    (I := Set.Ioi x) (τ := {x}) hn (Set.subset_univ _) (Set.subset_univ _)
    (fun z hz t ht => .inr (lt_of_le_of_lt ht hz)) (singleton_nonempty x) (by simp) (by simp)
    fun z _ hz => (hz x (mem_singleton_self x)).symm.imp id le_of_lt
  exact ⟨σ, by simpa only [fullSub_univ, h] using link_fullSub_orderComplex_eq hσ⟩

theorem exists_link_eq_Ioo (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n) {x y : P} (hxy : x < y) :
    ∃ σ, link (orderComplex P).toPreAbstractSimplicialComplex σ =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.Ioo x y) := by
  obtain ⟨σ, hσ, h⟩ := exists_strictlyComparable_eq (S := Set.univ) (T := {z | z ≤ x ∨ y ≤ z})
    (I := Set.Ioo x y) (τ := {x, y}) hn (Set.subset_univ _) (Set.subset_univ _)
    (fun z hz t ht => ht.symm.imp (lt_of_lt_of_le hz.2) (lt_of_le_of_lt · hz.1))
    (insert_nonempty _ _) (by simp [hxy.le]) (by simp) fun z _ hz => by
      rcases hz x (by simp) with h₁ | h₁
      · exact .inr (.inl h₁.le)
      · rcases hz y (by simp) with h₂ | h₂
        · exact .inl ⟨h₁, h₂⟩
        · exact .inr (.inr h₂.le)
  exact ⟨σ, by simpa only [fullSub_univ, h] using link_fullSub_orderComplex_eq hσ⟩

/-- The elements below an element of a Cohen–Macaulay poset form a Cohen–Macaulay poset. -/
theorem isCohenMacaulay_orderComplex_Iio (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) (x : P) :
    IsCohenMacaulay R (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex := by
  obtain ⟨σ, hσ⟩ := exists_link_eq_Iio hn x
  exact isCohenMacaulay_orderComplex_coe_iff.2 (hσ ▸ h.link σ)

/-- The elements above an element of a Cohen–Macaulay poset form a Cohen–Macaulay poset. -/
theorem isCohenMacaulay_orderComplex_Ioi (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) (x : P) :
    IsCohenMacaulay R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex := by
  obtain ⟨σ, hσ⟩ := exists_link_eq_Ioi hn x
  exact isCohenMacaulay_orderComplex_coe_iff.2 (hσ ▸ h.link σ)

/-- Open intervals of Cohen–Macaulay posets are Cohen–Macaulay. -/
theorem isCohenMacaulay_orderComplex_Ioo (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) {x y : P}
    (hxy : x < y) : IsCohenMacaulay R (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex :=
  have ⟨σ, hσ⟩ := exists_link_eq_Ioo hn hxy
  isCohenMacaulay_orderComplex_coe_iff.2 (hσ ▸ h.link σ)

theorem isHomotopyCohenMacaulay_orderComplex_Iio (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex) (x : P) :
    IsHomotopyCohenMacaulay (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex := by
  obtain ⟨σ, hσ⟩ := exists_link_eq_Iio hn x
  exact isHomotopyCohenMacaulay_orderComplex_coe_iff.2 (hσ ▸ h.link σ)

theorem isHomotopyCohenMacaulay_orderComplex_Ioi (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex) (x : P) :
    IsHomotopyCohenMacaulay (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex := by
  obtain ⟨σ, hσ⟩ := exists_link_eq_Ioi hn x
  exact isHomotopyCohenMacaulay_orderComplex_coe_iff.2 (hσ ▸ h.link σ)

theorem isHomotopyCohenMacaulay_orderComplex_Ioo (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex) {x y : P}
    (hxy : x < y) :
    IsHomotopyCohenMacaulay (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex :=
  have ⟨σ, hσ⟩ := exists_link_eq_Ioo hn hxy
  isHomotopyCohenMacaulay_orderComplex_coe_iff.2 (hσ ▸ h.link σ)

/-- **Cohen–Macaulay posets and intervals.** A poset `P` in which the lengths of the chains are
bounded is Cohen–Macaulay if and only if the homology of the order complexes of `P`, of the posets
`P_{<x}` and `P_{>x}` and of the open intervals of `P` vanishes below the dimension. -/
theorem isCohenMacaulay_orderComplex_iff (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n) :
    IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsAcyclicBelowDim R (orderComplex P).toPreAbstractSimplicialComplex ∧
      (∀ x : P, IsAcyclicBelowDim R (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex) ∧
      (∀ x : P, IsAcyclicBelowDim R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex) ∧
      ∀ x y : P, x < y →
        IsAcyclicBelowDim R (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex :=
  ⟨fun h => ⟨h.isAcyclicBelowDim,
    fun x => (isCohenMacaulay_orderComplex_Iio hn h x).isAcyclicBelowDim,
    fun x => (isCohenMacaulay_orderComplex_Ioi hn h x).isAcyclicBelowDim,
    fun _ _ hxy => (isCohenMacaulay_orderComplex_Ioo hn h hxy).isAcyclicBelowDim⟩,
    fun h => isCohenMacaulay_orderComplex_of_intervals h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- **Homotopy Cohen–Macaulay posets and intervals**, for finite posets. -/
theorem isHomotopyCohenMacaulay_orderComplex_iff [Finite P] :
    IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsConnBelowDim (orderComplex P).toPreAbstractSimplicialComplex ∧
      (∀ x : P, IsConnBelowDim (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex) ∧
      (∀ x : P, IsConnBelowDim (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex) ∧
      ∀ x y : P, x < y →
        IsConnBelowDim (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite P
  have hn : ∀ τ ∈ orderComplex P, τ.card ≤ Fintype.card P := fun τ _ => τ.card_le_univ
  exact ⟨fun h => ⟨h.isConnBelowDim,
    fun x => (isHomotopyCohenMacaulay_orderComplex_Iio hn h x).isConnBelowDim,
    fun x => (isHomotopyCohenMacaulay_orderComplex_Ioi hn h x).isConnBelowDim,
    fun _ _ hxy => (isHomotopyCohenMacaulay_orderComplex_Ioo hn h hxy).isConnBelowDim⟩,
    fun h => isHomotopyCohenMacaulay_orderComplex_of_intervals h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-! ### Rank selection -/

/-- Let `r` be a strictly monotone function with values in `{0, …, d}` on a poset whose maximal
chains have `d + 1` elements. Then `r` is injective on the chains, and every chain lies in a chain
with an element of each rank. -/
theorem injOn_and_exists_image_eq_range {d : ℕ}
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {r : P → ℕ} (hr : StrictMono r)
    (hrd : ∀ x, r x ≤ d) :
    (∀ τ ∈ (orderComplex P).toPreAbstractSimplicialComplex, Set.InjOn r (τ : Set P)) ∧
      ∀ τ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
        ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, τ ⊆ ρ ∧
          ρ.image r = range (d + 1) := by
  have hinj : ∀ τ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      Set.InjOn r (τ : Set P) := by
    intro τ hτ x hx y hy hxy
    by_contra hne
    rcases (mem_orderComplex_iff'.1 hτ).2 x hx y hy with h' | h'
    · exact (hr (lt_of_le_of_ne h' hne)).ne hxy
    · exact (hr (lt_of_le_of_ne h' (Ne.symm hne))).ne' hxy
  refine ⟨hinj, fun τ hτ => ?_⟩
  obtain ⟨ρ, hρ, hτρ, hc⟩ := hP.exists_coface hτ
  refine ⟨ρ, hρ, hτρ, eq_of_subset_of_card_le
    (image_subset_iff.2 fun x _ => mem_range_succ_iff.2 (hrd x)) ?_⟩
  rw [card_image_of_injOn (hinj ρ hρ), card_range, hc]

/-- **Rank selection** for a strictly monotone function `r` with values in `{0, …, d}` on a
Cohen–Macaulay poset whose maximal chains have `d + 1` elements. -/
theorem isCohenMacaulay_orderComplex_of_strictMono {d : ℕ}
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {r : P → ℕ} (hr : StrictMono r)
    (hrd : ∀ x, r x ≤ d) (S : Set ℕ) :
    IsCohenMacaulay R (orderComplex (r ⁻¹' S)).toPreAbstractSimplicialComplex := by
  obtain ⟨h₁, h₂⟩ := injOn_and_exists_image_eq_range hP hr hrd
  rw [← restrict_orderComplex]
  exact h.colorSelection h₁ h₂ S

/-- **Rank selection, homotopy version**, for a strictly monotone function `r` with values in
`{0, …, d}` on a finite homotopy Cohen–Macaulay poset whose maximal chains have `d + 1` elements. -/
theorem isHomotopyCohenMacaulay_orderComplex_of_strictMono {P : Type} [PartialOrder P]
    [DecidableEq P] [Finite P] {d : ℕ}
    (h : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {r : P → ℕ} (hr : StrictMono r)
    (hrd : ∀ x, r x ≤ d) (S : Set ℕ) :
    IsHomotopyCohenMacaulay (orderComplex (r ⁻¹' S)).toPreAbstractSimplicialComplex := by
  obtain ⟨h₁, h₂⟩ := injOn_and_exists_image_eq_range hP hr hrd
  rw [← restrict_orderComplex]
  exact h.colorSelection h₁ h₂ S

omit [DecidableEq P] in
/-- If the maximal chains of `P` have `d + 1` elements, the height is a strictly monotone function
with values in `{0, …, d}`. -/
theorem toNat_height_of_isPure {d : ℕ}
    (hd : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) :
    (∀ x : P, ((Order.height x).toNat : ℕ∞) = Order.height x) ∧
      (StrictMono fun x : P => (Order.height x).toNat) ∧ ∀ x : P, (Order.height x).toNat ≤ d := by
  classical
  have hht : ∀ x : P, Order.height x ≤ d := by
    intro x
    refine Order.height_le fun p _ => ?_
    have hp : univ.image p ∈ (orderComplex P).toPreAbstractSimplicialComplex := by
      refine mem_orderComplex_iff'.2 ⟨univ_nonempty.image _, fun a ha b hb => ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      exact (le_total i j).imp (fun h => p.strictMono.monotone h) fun h => p.strictMono.monotone h
    obtain ⟨ρ, -, hpρ, hc⟩ := hd.exists_coface hp
    have := card_le_card hpρ
    rw [card_image_of_injective _ p.strictMono.injective, card_univ, Fintype.card_fin, hc] at this
    exact_mod_cast Nat.le_of_succ_le_succ this
  have hcoe : ∀ x : P, ((Order.height x).toNat : ℕ∞) = Order.height x := fun x =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (hht x))
  refine ⟨hcoe, fun x y hxy => ?_, fun x => ?_⟩
  · have := Order.height_strictMono hxy ((hht x).trans_lt (ENat.natCast_lt_top d))
    rw [← hcoe x, ← hcoe y] at this
    exact_mod_cast this
  · have := hht x
    rw [← hcoe x] at this
    exact_mod_cast this

/-- **Rank-selected subposets of Cohen–Macaulay posets are Cohen–Macaulay.** Let `P` be a
Cohen–Macaulay poset in which the lengths of the chains are bounded. For every set `S` of ranks, the
poset of the elements whose height is in `S` is Cohen–Macaulay. -/
theorem isCohenMacaulay_orderComplex_rankSelection (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n)
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) (S : Set ℕ∞) :
    IsCohenMacaulay R
      (orderComplex {x : P | Order.height x ∈ S}).toPreAbstractSimplicialComplex := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isCohenMacaulay_of_subsingleton
  obtain ⟨d, hd⟩ := h.exists_isPure hn
  obtain ⟨hcoe, hr, hrd⟩ := toNat_height_of_isPure hd
  have key := isCohenMacaulay_orderComplex_of_strictMono h hd hr hrd {k : ℕ | (k : ℕ∞) ∈ S}
  rw [isCohenMacaulay_orderComplex_coe_iff] at key ⊢
  convert key using 2
  ext x
  exact iff_of_eq (congrArg (· ∈ S) (hcoe x).symm)

/-- **Rank-selected subposets of finite homotopy Cohen–Macaulay posets are homotopy
Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_orderComplex_rankSelection {P : Type} [PartialOrder P]
    [DecidableEq P] [Finite P]
    (h : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex) (S : Set ℕ∞) :
    IsHomotopyCohenMacaulay
      (orderComplex {x : P | Order.height x ∈ S}).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite P
  obtain ⟨d, hd⟩ := (h.isCohenMacaulay (R := ℤ)).exists_isPure
    (n := Fintype.card P) fun τ _ => τ.card_le_univ
  obtain ⟨hcoe, hr, hrd⟩ := toNat_height_of_isPure hd
  have key := isHomotopyCohenMacaulay_orderComplex_of_strictMono h hd hr hrd
    {k : ℕ | (k : ℕ∞) ∈ S}
  rw [isHomotopyCohenMacaulay_orderComplex_coe_iff] at key ⊢
  convert key using 2
  ext x
  exact iff_of_eq (congrArg (· ∈ S) (hcoe x).symm)

end Bounded

end Intervals

/-! ### Isomorphisms and ordinal sums -/

section Sums

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq P] [DecidableEq Q]

omit [DecidableEq P] in
theorem map_orderComplex_orderIso (e : P ≃o Q) :
    (orderComplex P).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  have h := map_orderComplex_eq_fullSub e.toOrderEmbedding
  rwa [show Set.range e.toOrderEmbedding = Set.univ from e.surjective.range_eq, fullSub_univ] at h

/-- The Cohen–Macaulay property is preserved by isomorphisms of posets. -/
theorem isCohenMacaulay_orderComplex_congr (e : P ≃o Q) :
    IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex := by
  rw [← map_orderComplex_orderIso e, isCohenMacaulay_map_iff e.injective]

/-- The homotopy Cohen–Macaulay property is preserved by isomorphisms of posets. -/
theorem isHomotopyCohenMacaulay_orderComplex_congr (e : P ≃o Q) :
    IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex := by
  rw [← map_orderComplex_orderIso e, isHomotopyCohenMacaulay_map_iff e.injective]

omit [DecidableEq P] [DecidableEq Q] in
/-- The connectivity below the dimension is preserved by isomorphisms of posets. -/
theorem isConnBelowDim_orderComplex_congr (e : P ≃o Q) :
    IsConnBelowDim (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsConnBelowDim (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_orderComplex_orderIso e, isConnBelowDim_map_iff e.injective]

/-- The order complex of an ordinal sum is a copy of the join of the order complexes. -/
theorem map_join_orderComplex_sumLex :
    ((orderComplex P).toPreAbstractSimplicialComplex.join
      (orderComplex Q).toPreAbstractSimplicialComplex).map toLex =
      (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff]
  have key : ∀ (s : Finset P) (t : Finset Q), (s.disjSum t).image toLex ∈ orderComplex (P ⊕ₗ Q) ↔
      s.disjSum t ∈ (orderComplex P).toPreAbstractSimplicialComplex.join
        (orderComplex Q).toPreAbstractSimplicialComplex := by
    intro s t
    rw [disjSum_mem_join_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff',
      mem_orderComplex_iff', mem_orderComplex_iff', image_nonempty]
    have hor : (s.disjSum t).Nonempty ↔ s.Nonempty ∨ t.Nonempty := by
      simp only [nonempty_iff_ne_empty, ne_eq, disjSum_eq_empty, not_and_or]
    rw [hor]
    have hs := s.eq_empty_or_nonempty
    have ht := t.eq_empty_or_nonempty
    constructor
    · rintro ⟨hne, hch⟩
      refine ⟨hne, hs.imp id fun hs => ⟨hs, fun p hp q hq => ?_⟩,
        ht.imp id fun ht => ⟨ht, fun p hp q hq => ?_⟩⟩
      · simpa using hch (toLex (.inl p)) (mem_image_of_mem _ (inl_mem_disjSum.2 hp))
          (toLex (.inl q)) (mem_image_of_mem _ (inl_mem_disjSum.2 hq))
      · simpa using hch (toLex (.inr p)) (mem_image_of_mem _ (inr_mem_disjSum.2 hp))
          (toLex (.inr q)) (mem_image_of_mem _ (inr_mem_disjSum.2 hq))
    · rintro ⟨hne, h₁, h₂⟩
      have h₁' : ∀ p ∈ s, ∀ q ∈ s, p ≤ q ∨ q ≤ p := by
        rcases h₁ with rfl | h₁
        · simp
        · exact h₁.2
      have h₂' : ∀ p ∈ t, ∀ q ∈ t, p ≤ q ∨ q ≤ p := by
        rcases h₂ with rfl | h₂
        · simp
        · exact h₂.2
      refine ⟨hne, fun a ha b hb => ?_⟩
      obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
      rcases a with a | a <;> rcases b with b | b
      · simpa using h₁' a (inl_mem_disjSum.1 ha') b (inl_mem_disjSum.1 hb')
      · exact .inl (Sum.Lex.inl_lt_inr a b).le
      · exact .inr (Sum.Lex.inl_lt_inr b a).le
      · simpa using h₂' a (inr_mem_disjSum.1 ha') b (inr_mem_disjSum.1 hb')
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    rw [← toLeft_disjSum_toRight (u := ρ)] at hρ ⊢
    exact (key _ _).2 hρ
  · intro hτ
    have he : (τ.image ofLex).image toLex = τ := by
      rw [image_image]
      exact image_id
    refine ⟨τ.image ofLex, ?_, he⟩
    rw [← he, ← toLeft_disjSum_toRight (u := τ.image ofLex)] at hτ
    rw [← toLeft_disjSum_toRight (u := τ.image ofLex)]
    exact (key _ _).1 hτ

/-- **Ordinal sums** of Cohen–Macaulay posets are Cohen–Macaulay. -/
theorem isCohenMacaulay_orderComplex_sumLex
    (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex) :
    IsCohenMacaulay R (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex := by
  rw [← map_join_orderComplex_sumLex, isCohenMacaulay_map_iff toLex.injective]
  exact hP.join hQ

/-- **Ordinal sums** of finite homotopy Cohen–Macaulay posets are homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_sumLex [Finite P] [Finite Q]
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex) :
    IsHomotopyCohenMacaulay (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex := by
  rw [← map_join_orderComplex_sumLex, isHomotopyCohenMacaulay_map_iff toLex.injective]
  exact hP.join hQ

/-- Finite chains are homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_of_total {C : Type*} [PartialOrder C]
    [DecidableEq C] [Finite C] (hC : ∀ a b : C, a ≤ b ∨ b ≤ a) :
    IsHomotopyCohenMacaulay (orderComplex C).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite C
  convert isHomotopyCohenMacaulay_simplex (univ : Finset C) using 1
  refine SetLike.ext fun τ => ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff',
    mem_simplex]
  exact ⟨fun h => ⟨h.1, subset_univ τ⟩, fun h => ⟨h.1, fun a _ b _ => hC a b⟩⟩

/-- A bottom element may be added to a Cohen–Macaulay poset. -/
theorem isCohenMacaulay_orderComplex_withBot
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) :
    IsCohenMacaulay R (orderComplex (WithBot P)).toPreAbstractSimplicialComplex := by
  classical
  rw [isCohenMacaulay_orderComplex_congr WithBot.orderIsoPUnitSumLex]
  exact isCohenMacaulay_orderComplex_sumLex
    (isHomotopyCohenMacaulay_orderComplex_of_total le_total).isCohenMacaulay h

/-- A top element may be added to a Cohen–Macaulay poset. -/
theorem isCohenMacaulay_orderComplex_withTop
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) :
    IsCohenMacaulay R (orderComplex (WithTop P)).toPreAbstractSimplicialComplex := by
  classical
  rw [isCohenMacaulay_orderComplex_congr WithTop.orderIsoSumLexPUnit]
  exact isCohenMacaulay_orderComplex_sumLex h
    (isHomotopyCohenMacaulay_orderComplex_of_total le_total).isCohenMacaulay

end Sums

end TopComb
