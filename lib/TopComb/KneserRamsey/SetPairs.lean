module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The permutation argument for Bollobás set pairs

For a collection of pairs `(A i, B i)` with the cross-intersection property, at most
one pair can occur in order in a permutation. The number of permutations witnessing
a particular pair depends only on its two cardinalities. Comparing with all splittings
of a fixed set proves the bound and shows that equality forces every order to witness
some pair. This is the counting part of Theorem 18 of arXiv:2510.25734.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.KneserRamsey

variable {α β ι : Type} {a b : ℕ}

/-- The hypotheses on a uniform system of cross-intersecting set pairs. -/
structure SetPairs (A B : ι → Finset α) (a b : ℕ) : Prop where
  left : ∀ i, (A i).card = a
  right : ∀ i, (B i).card = b
  disjoint : ∀ i, Disjoint (A i) (B i)
  cross : ∀ i j, i ≠ j → ¬ Disjoint (A i) (B j)

namespace SetPairs

variable {A B : ι → Finset α}

theorem flip (h : SetPairs A B a b) : SetPairs B A b a :=
  ⟨h.right, h.left, fun i => (h.disjoint i).symm,
    fun i j hij hd => h.cross j i hij.symm hd.symm⟩

section Orders

variable [LinearOrder β]

/-- All points of the first set precede all points of the second in the order given by `w`. -/
def InOrder (w : α → β) (X Y : Finset α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, w x < w y

/-- The initial segment of a finite set in the order given by an injection. -/
theorem exists_initial [DecidableEq α] (w : α → β) (hw : Function.Injective w)
    (S : Finset α) (ha : a ≤ S.card) :
    ∃ X ⊆ S, X.card = a ∧ InOrder w X (S \ X) := by
  induction a generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun _ h => (notMem_empty _ h).elim⟩
  | succ a ih =>
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image w (card_pos.mp (by omega))
    obtain ⟨X, hX, hcard, hlt⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hx' : x ∉ X := fun h => (mem_erase.mp (hX h)).1 rfl
    refine ⟨insert x X, insert_subset hx (hX.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hx', hcard], ?_⟩
    intro u hu v hv
    obtain ⟨hvS, hv⟩ := mem_sdiff.mp hv
    have hvx : v ≠ x := by rintro rfl; exact hv (mem_insert_self _ _)
    rcases mem_insert.mp hu with rfl | hu
    · exact (hmin v hvS).lt_of_ne (hw.ne hvx.symm)
    · exact hlt u hu v (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨hvx, hvS⟩, fun hh => hv (mem_insert_of_mem hh)⟩)

variable [Fintype α]

/-- Permutations witnessing one set pair. -/
def witnesses (w : α → β) (X Y : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun p => InOrder (w ∘ p) X Y

theorem mem_witnesses {w : α → β} {p : Equiv.Perm α} {X Y : Finset α} :
    p ∈ witnesses w X Y ↔ InOrder (w ∘ p) X Y := by simp [witnesses]

/-- Two disjoint pairs with the same respective sizes have equally many witnesses. -/
theorem card_witnesses_eq (w : α → β) {X Y U V : Finset α}
    (hX : X.card = U.card) (hY : Y.card = V.card)
    (hXY : Disjoint X Y) (hUV : Disjoint U V) :
    (witnesses w X Y).card = (witnesses w U V).card := by
  let f := equivOfCardEq hX
  let g := equivOfCardEq hY
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair
    (Sum.elim (fun x : X => x.val) (fun y : Y => y.val))
    (Sum.elim (fun x : X => (f x).val) (fun y : Y => (g y).val))
    (Subtype.val_injective.sumElim Subtype.val_injective
      (fun x y => disjoint_iff_ne.mp hXY _ x.property _ y.property))
    ((Subtype.val_injective.comp f.injective).sumElim
      (Subtype.val_injective.comp g.injective)
      (fun x y => disjoint_iff_ne.mp hUV _ (f x).property _ (g y).property))
  have heX (x : X) : e x.val = (f x).val := he (.inl x)
  have heY (y : Y) : e y.val = (g y).val := he (.inr y)
  refine card_bij' (fun p _ => e.symm.trans p) (fun p _ => e.trans p) ?_ ?_ ?_ ?_
  · intro p hp
    refine mem_witnesses.mpr fun u hu v hv => ?_
    obtain ⟨x, hx⟩ := f.surjective ⟨u, hu⟩
    obtain ⟨y, hy⟩ := g.surjective ⟨v, hv⟩
    have hu' : e x.val = u := (heX x).trans (congrArg Subtype.val hx)
    have hv' : e y.val = v := (heY y).trans (congrArg Subtype.val hy)
    rw [← hu', ← hv']
    simpa using mem_witnesses.mp hp _ x.property _ y.property
  · intro p hp
    refine mem_witnesses.mpr fun x hx y hy => ?_
    change w (p (e x)) < w (p (e y))
    rw [show e x = (f ⟨x, hx⟩).val from heX ⟨x, hx⟩,
      show e y = (g ⟨y, hy⟩).val from heY ⟨y, hy⟩]
    exact mem_witnesses.mp hp _ (f ⟨x, hx⟩).property _ (g ⟨y, hy⟩).property
  · intro p _
    ext
    simp
  · intro p _
    ext
    simp

/-- Count witnesses for a finite family of cross-intersecting pairs by summing the
disjoint contributions of its members. -/
theorem card_union_witnesses (w : α → β) (I : Finset ι) (A B : ι → Finset α)
    {X Y : Finset α} (hXY : Disjoint X Y)
    (hA : ∀ i ∈ I, (A i).card = X.card) (hB : ∀ i ∈ I, (B i).card = Y.card)
    (hd : ∀ i ∈ I, Disjoint (A i) (B i))
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    (I.biUnion (fun i => witnesses w (A i) (B i))).card =
      I.card * (witnesses w X Y).card := by
  have hdisj : (I : Set ι).PairwiseDisjoint fun i => witnesses w (A i) (B i) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (hc i hi j hj hij)
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp (hc j hj i hi hij.symm)
    exact (mem_witnesses.mp hp x hx y hy').asymm (mem_witnesses.mp hq y hy x hx')
  rw [card_biUnion hdisj, sum_congr rfl (fun i hi =>
    card_witnesses_eq w (hA i hi) (hB i hi) (hd i hi) hXY), sum_const, smul_eq_mul]

/-- The splittings of a fixed set account for all permutations. -/
theorem card_all_witnesses (w : α → β) (hw : Function.Injective w)
    {X Y : Finset α} (hXY : Disjoint X Y) :
    Fintype.card (Equiv.Perm α) =
      (X.card + Y.card).choose X.card * (witnesses w X Y).card := by
  let S := X ∪ Y
  have hS : S.card = X.card + Y.card := card_union_of_disjoint hXY
  let F := S.powersetCard X.card
  have hall : F.biUnion (fun U => witnesses w U (S \ U)) = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨U, hu, hc, h⟩ :=
      exists_initial (a := X.card) (w ∘ p) (hw.comp p.injective) S (by omega)
    exact mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨hu, hc⟩, mem_witnesses.mpr h⟩
  have he := card_union_witnesses w F id (fun U => S \ U) hXY
    (fun _ h => (mem_powersetCard.mp h).2) (by
      intro U hU
      obtain ⟨hu, hc⟩ := mem_powersetCard.mp hU
      rw [card_sdiff_of_subset hu, hS, hc]
      omega)
    (fun _ _ => disjoint_sdiff) (by
      intro U hU V hV hne hd
      obtain ⟨hu, hc⟩ := mem_powersetCard.mp hU
      obtain ⟨-, hc'⟩ := mem_powersetCard.mp hV
      apply hne
      apply eq_of_subset_of_card_le _ (hc'.trans hc.symm).le
      intro x hx
      exact by_contra fun hh => disjoint_left.mp hd hx (mem_sdiff.mpr ⟨hu hx, hh⟩))
  simp only [id_eq, hall, card_univ, show F.card = (X.card + Y.card).choose X.card by
    unfold F; rw [card_powersetCard, hS]] at he
  exact he

variable [Fintype ι]

/-- Every permutation witnesses a pair when the number of pairs reaches the bound. -/
theorem counting (h : SetPairs A B a b) (i₀ : ι) (w : α → β) (hw : Function.Injective w) :
    Fintype.card ι ≤ (a + b).choose a ∧
    (Fintype.card ι = (a + b).choose a → ∃ i, InOrder w (A i) (B i)) := by
  have hcard := card_union_witnesses w univ A B (h.disjoint i₀)
    (fun i _ => (h.left i).trans (h.left i₀).symm)
    (fun i _ => (h.right i).trans (h.right i₀).symm)
    (fun i _ => h.disjoint i) (fun i _ j _ => h.cross i j)
  rw [card_univ] at hcard
  have htot := card_all_witnesses w hw (h.disjoint i₀)
  rw [h.left, h.right] at htot
  constructor
  · have hle := card_le_univ (univ.biUnion fun i => witnesses w (A i) (B i))
    rw [hcard, htot] at hle
    have hpos := Fintype.card_pos (α := Equiv.Perm α)
    rw [htot] at hpos
    exact Nat.le_of_mul_le_mul_right hle (Nat.pos_of_mul_pos_left hpos)
  · intro he
    rw [he, ← htot] at hcard
    have hmem : Equiv.refl α ∈ univ.biUnion (fun i => witnesses w (A i) (B i)) := by
      rw [eq_univ_of_card _ hcard]
      exact mem_univ _
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hmem
    exact ⟨i, mem_witnesses.mp hi⟩

end Orders

variable [Fintype α] [LinearOrder α] [Fintype ι]

/-- Theorem 18 of arXiv:2510.25734, Bollobás's inequality for uniform set pairs. -/
theorem card_le_choose (h : SetPairs A B a b) :
    Fintype.card ι ≤ (a + b).choose a := by
  cases isEmpty_or_nonempty ι with
  | inl hι => simp
  | inr hι => exact (h.counting hι.some id Function.injective_id).1

/-- In the equality case every exchange in a left set gives another left set.
Order `A i` without `x` first, followed by `y`, then `x`, then the remaining points.
The right set of the witnessing pair meets `A i`, so the entire left set must precede
`x` in this order. -/
theorem exchange_left (h : SetPairs A B a b) (he : Fintype.card ι = (a + b).choose a)
    {i : ι} {x y : α} (hx : x ∈ A i) (hy : y ∈ B i) :
    ∃ j, A j = insert y ((A i).erase x) := by
  let rank (z : α) : ℕ :=
    if z ∈ (A i).erase x then 0 else if z = y then 1 else if z = x then 2 else 3
  let w (z : α) := toLex (rank z, z)
  have hw : Function.Injective w := fun _ _ e => (Prod.mk.inj (toLex.injective e)).2
  obtain ⟨j, hj⟩ := (h.counting i w hw).2 he
  have hxy : x ≠ y := disjoint_iff_ne.mp (h.disjoint i) _ hx _ hy
  have hy' : y ∉ A i := fun hyA => disjoint_left.mp (h.disjoint i) hyA hy
  have h₁ : rank x = 2 := by simp [rank, hxy]
  have h₂ : rank y = 1 := by simp [rank, hy']
  have hle {u v : α} (hlt : w u < w v) : rank u ≤ rank v := by
    rcases Prod.Lex.lt_iff.mp hlt with hh | ⟨hh, -⟩
    · exact le_of_lt hh
    · exact le_of_eq hh
  have hij : i ≠ j := by
    rintro rfl
    have := hle (hj _ hx _ hy)
    omega
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp (h.cross i j hij)
  refine ⟨j, eq_of_subset_of_card_le ?_ ?_⟩
  · intro u hu
    by_contra hno
    have huv := hle (hj _ hu _ hz')
    have hux : u ≠ x := by
      rintro rfl
      have hzx : z ≠ u := (disjoint_iff_ne.mp (h.disjoint j) _ hu _ hz').symm
      have : rank z = 0 := ite_eq_left (mem_erase.mpr ⟨hzx, hz⟩)
      omega
    have h₃ : rank u = 3 := by
      simp only [mem_insert, not_or] at hno
      simp only [rank, ite_eq_right hno.2, ite_eq_right hno.1, ite_eq_right hux]
    by_cases hzx : z = x
    · subst z
      omega
    · have : rank z = 0 := ite_eq_left (mem_erase.mpr ⟨hzx, hz⟩)
      omega
  · rw [card_insert_of_notMem (fun hh => hy' (mem_of_mem_erase hh)), card_erase_of_mem hx,
      h.left, h.left]
    have := card_pos.mpr (show (A i).Nonempty from ⟨x, hx⟩)
    rw [h.left] at this
    omega

/-- Exchanging the two points on both sides preserves the pair system. -/
theorem exchange (h : SetPairs A B a b) (he : Fintype.card ι = (a + b).choose a)
    {i : ι} {x y : α} (hx : x ∈ A i) (hy : y ∈ B i) :
    ∃ j, A j = insert y ((A i).erase x) ∧ B j = insert x ((B i).erase y) := by
  have he' : Fintype.card ι = (b + a).choose b := by
    rw [he, Nat.add_comm b a, Nat.choose_symm_add]
  obtain ⟨j, hj⟩ := h.exchange_left he hx hy
  obtain ⟨k, hk⟩ := h.flip.exchange_left he' hy hx
  have hjk : j = k := by
    by_contra hne
    have hxy : x ≠ y := disjoint_iff_ne.mp (h.disjoint i) _ hx _ hy
    apply h.cross j k hne
    rw [hj, hk]
    refine disjoint_left.mpr fun z hz hz' => ?_
    simp only [mem_insert, mem_erase] at hz hz'
    have hdisj : z ∈ A i → z ∈ B i → False := fun h₁ h₂ => disjoint_left.mp (h.disjoint i) h₁ h₂
    grind
  exact ⟨j, hj, hjk.symm ▸ hk⟩

/-- Repeated exchanges realize every splitting of a fixed pair's union. -/
theorem realizes (h : SetPairs A B a b) (he : Fintype.card ι = (a + b).choose a)
    (i₀ : ι) {X : Finset α} (hsub : X ⊆ A i₀ ∪ B i₀) (hc : X.card = a) :
    ∃ i, A i = X ∧ A i ∪ B i = A i₀ ∪ B i₀ := by
  let J := univ.filter fun j => A j ∪ B j = A i₀ ∪ B i₀
  obtain ⟨i, hi, hmin⟩ := J.exists_min_image (fun i => #(A i \ X))
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hU := (mem_filter.mp hi).2
  refine ⟨i, ?_, hU⟩
  by_contra hne
  obtain ⟨x, hx, hx'⟩ := not_subset.mp
    (show ¬ A i ⊆ X from fun hh => hne (eq_of_subset_of_card_le hh
      (by rw [h.left, hc])))
  obtain ⟨y, hy, hy'⟩ := not_subset.mp
    (show ¬ X ⊆ A i from fun hh => hne (eq_of_subset_of_card_le hh
      (by rw [h.left, hc])).symm)
  have hyB : y ∈ B i :=
    (mem_union.mp (show y ∈ A i ∪ B i from hU.symm ▸ hsub hy)).resolve_left hy'
  obtain ⟨j, hj, hj'⟩ := h.exchange he hx hyB
  have hjJ : j ∈ J := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hj, hj', ← hU]
    ext z
    simp only [mem_insert, mem_erase, mem_union]
    grind
  have hh := hmin j hjJ
  have heq : A j \ X = (A i \ X).erase x := by
    rw [hj]
    ext z
    simp only [mem_insert, mem_erase, mem_sdiff]
    grind
  have hmem : x ∈ A i \ X := mem_sdiff.mpr ⟨hx, hx'⟩
  rw [heq, card_erase_of_mem hmem] at hh
  have := card_pos.mpr (show (A i \ X).Nonempty from ⟨x, hmem⟩)
  omega

/-- Theorem 18 of arXiv:2510.25734, equality in Bollobás's inequality. All left
sets are the `a`-subsets of one `(a + b)`-set, and the right sets are their complements
in that set. -/
theorem equality (h : SetPairs A B a b) (he : Fintype.card ι = (a + b).choose a) :
    ∃ S : Finset α, S.card = a + b ∧ univ.image A = S.powersetCard a ∧
      ∀ i, B i = S \ A i := by
  have hpos : 0 < Fintype.card ι := he.symm ▸ Nat.choose_pos (Nat.le_add_right a b)
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
  let S := A i₀ ∪ B i₀
  have hS : S.card = a + b := by
    unfold S
    rw [card_union_of_disjoint (h.disjoint i₀), h.left, h.right]
  have hfull : S.powersetCard a ⊆ univ.image A := by
    intro X hX
    obtain ⟨hx, hc⟩ := mem_powersetCard.mp hX
    obtain ⟨i, hi, -⟩ := h.realizes he i₀ hx hc
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  have him : univ.image A = S.powersetCard a := by
    apply Eq.symm
    apply eq_of_subset_of_card_le hfull
    rw [card_powersetCard, hS, ← he, ← card_univ]
    exact card_image_le
  refine ⟨S, hS, him, fun i => ?_⟩
  have hi : A i ∈ S.powersetCard a := him ▸ mem_image_of_mem A (mem_univ i)
  obtain ⟨j, hj, hj'⟩ := h.realizes he i₀ (mem_powersetCard.mp hi).1 (h.left i)
  have hji : j = i := by
    by_contra hne
    exact h.cross j i hne (by rw [hj]; exact h.disjoint i)
  subst j
  unfold S
  rw [← hj']
  ext x
  simp only [mem_sdiff, mem_union]
  have hdisj : x ∈ A i → x ∈ B i → False := fun h₁ h₂ => disjoint_left.mp (h.disjoint i) h₁ h₂
  tauto

end SetPairs
end TopComb.KneserRamsey
