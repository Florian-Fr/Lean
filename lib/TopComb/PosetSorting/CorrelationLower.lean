module

public import TopComb.PosetSorting.CorrelationLowerBasic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive correlation for deletions in a poset

The lower bound in Chan and Pak, *Correlation inequalities for linear extensions*,
Theorem 1.1, follows from a form of Fishburn's inequality for two lower ideals.

* `orderCount_fkg` compares the numbers of order-preserving maps to a finite chain.
  Extend maps by zero on the deleted ideal and use the four functions theorem.
* `tendsto_orderCount` computes the leading term of the order polynomial. Injective
  maps are classified by a linear extension and their image. Ties have negligible
  density as the size of the chain tends to infinity.
* `fishburn` passes to the limit. Deleting two distinct minimal points then gives
  `correlation_lower` in natural numbers and `correlation_lower_ratio` over the reals.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical FinsetFamily Nat Topology

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The order-preserving maps from `r` to a chain of size `m`. -/
def orderMaps (r : X → X → Prop) (m : ℕ) : Finset (X → Fin m) :=
  {f | ∀ a b, r a b → f a ≤ f b}

/-- The order polynomial evaluated at `m`. -/
def orderCount (r : X → X → Prop) (m : ℕ) : ℕ := #(orderMaps r m)

/-- A lower ideal for a relation on `X`. -/
def IsLowerIdeal (r : X → X → Prop) (A : Finset X) : Prop :=
  ∀ ⦃a b⦄, r a b → b ∈ A → a ∈ A

section Finite

variable {r : X → X → Prop} {A B : Finset X} {m : ℕ}

@[simp] theorem mem_orderMaps {f : X → Fin m} :
    f ∈ orderMaps r m ↔ ∀ a b, r a b → f a ≤ f b :=
  mem_filter_univ _

private def pinned (r : X → X → Prop) (A : Finset X) (m : ℕ) [NeZero m] :
    Finset (X → Fin m) :=
  {f ∈ orderMaps r m | ∀ a ∈ A, f a = 0}

private theorem card_pinned [NeZero m] (ha : IsLowerIdeal r A) :
    #(pinned r A m) = orderCount (deleteSet r A) m := by
  let extend (f : {z // z ∉ A} → Fin m) (a : X) :=
    if h : a ∈ A then 0 else f ⟨a, h⟩
  refine card_nbij' (fun f a => f a.val) extend ?_ ?_ ?_ ?_
  · intro f hf
    exact mem_orderMaps.2 (fun a b h => mem_orderMaps.1 (mem_filter.1 hf).1 _ _ h)
  · intro f hf
    refine mem_filter.2 ⟨mem_orderMaps.2 ?_, fun a h => by simp [extend, h]⟩
    intro a b h
    by_cases h₁ : a ∈ A
    · simp [extend, h₁]
    have h₂ : b ∉ A := fun hb => h₁ (ha h hb)
    simpa only [extend, dite_eq_right h₁, dite_eq_right h₂] using
      mem_orderMaps.1 hf ⟨a, h₁⟩ ⟨b, h₂⟩ h
  · intro f hf
    funext a
    by_cases h : a ∈ A
    · simp [extend, h, (mem_filter.1 hf).2 a h]
    · simp [extend, h]
  · intro f _
    funext a
    simp [extend, a.property]

/-- The FKG inequality for order-preserving maps, with two lower ideals deleted. -/
theorem orderCount_fkg (ha : IsLowerIdeal r A) (hb : IsLowerIdeal r B) (hm : 0 < m) :
    orderCount (deleteSet r A) m * orderCount (deleteSet r B) m ≤
      orderCount (deleteSet r (A ∪ B)) m * orderCount (deleteSet r (A ∩ B)) m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu : IsLowerIdeal r (A ∪ B) := fun _ _ h h' =>
    mem_union.2 ((mem_union.1 h').imp (ha h) (hb h))
  have hi : IsLowerIdeal r (A ∩ B) := fun _ _ h h' =>
    mem_inter.2 ((mem_inter.1 h').imp (ha h) (hb h))
  rw [← card_pinned ha, ← card_pinned hb, ← card_pinned hu, ← card_pinned hi]
  refine (le_card_infs_mul_card_sups _ _).trans
    (Nat.mul_le_mul (card_le_card ?_) (card_le_card ?_))
  · intro f hf
    obtain ⟨g, hg, k, hk, rfl⟩ := mem_infs.1 hf
    obtain ⟨hg, hg₀⟩ := mem_filter.1 hg
    obtain ⟨hk, hk₀⟩ := mem_filter.1 hk
    refine mem_filter.2 ⟨mem_orderMaps.2 (fun a b h =>
      inf_le_inf (mem_orderMaps.1 hg a b h) (mem_orderMaps.1 hk a b h)), ?_⟩
    intro a ha'
    rcases mem_union.1 ha' with h | h
    · exact le_antisymm (inf_le_left.trans_eq (hg₀ a h)) (Fin.zero_le _)
    · exact le_antisymm (inf_le_right.trans_eq (hk₀ a h)) (Fin.zero_le _)
  · intro f hf
    obtain ⟨g, hg, k, hk, rfl⟩ := mem_sups.1 hf
    obtain ⟨hg, hg₀⟩ := mem_filter.1 hg
    obtain ⟨hk, hk₀⟩ := mem_filter.1 hk
    refine mem_filter.2 ⟨mem_orderMaps.2 (fun a b h =>
      sup_le_sup (mem_orderMaps.1 hg a b h) (mem_orderMaps.1 hk a b h)), ?_⟩
    intro a ha'
    obtain ⟨h₁, h₂⟩ := mem_inter.1 ha'
    change g a ⊔ k a = 0
    rw [hg₀ a h₁, hk₀ a h₂, sup_idem]

end Finite

section Counting

omit [DecidableEq X] in
private theorem sorted_image {m : ℕ} {f : X → Fin m} (e : X ≃ Fin (Fintype.card X))
    (he : (fun a b => f a ≤ f b) = ofEquiv e) {s : Finset (Fin m)}
    (hs : #s = Fintype.card X) (hi : univ.image f = s) :
    f = (s.orderEmbOfFin hs) ∘ e := by
  have hsort : StrictMono (f ∘ e.symm) := by
    intro a b h
    apply lt_of_not_ge
    intro h'
    have h'' : (fun x y => f x ≤ f y) (e.symm b) (e.symm a) := h'
    rw [he, ofEquiv_apply, e.apply_symm_apply, e.apply_symm_apply] at h''
    exact h.not_ge h''
  have h := orderEmbOfFin_unique hs
    (fun _ => hi ▸ mem_image_of_mem _ (mem_univ _)) hsort
  funext x
  simpa using congrFun h (e x)

/-- A tie-free order-preserving map is a linear extension with a choice of values. -/
theorem card_injective_orderMaps (r : X → X → Prop) (m : ℕ) :
    #{f ∈ orderMaps r m | Function.Injective f} =
      #(linearExtensions r) * m.choose (Fintype.card X) := by
  trans #((linearExtensions r) ×ˢ (univ : Finset (Fin m)).powersetCard (Fintype.card X))
  · refine card_bij (fun f _ => ((fun a b => f a ≤ f b), univ.image f)) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hf, hinj⟩ := mem_filter.1 hf
      refine mem_product.2 ⟨mem_linearExtensions.2 ⟨hinj.isLinearOrder_onFun (· ≤ ·),
        mem_orderMaps.1 hf⟩, mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩
      exact (card_image_of_injective _ hinj).trans card_univ
    · intro f hf g _ h
      obtain ⟨hord, him⟩ := Prod.mk.inj h
      have hf' := (mem_filter.1 hf).2
      have : IsLinearOrder X (fun a b => f a ≤ f b) := hf'.isLinearOrder_onFun (· ≤ ·)
      obtain ⟨e, he⟩ := exists_eq_ofEquiv rfl (fun a b => f a ≤ f b)
      have hn : #(univ.image f) = Fintype.card X :=
        (card_image_of_injective _ hf').trans card_univ
      exact (sorted_image e he hn rfl).trans (sorted_image e (hord.symm.trans he) hn him.symm).symm
    · rintro ⟨s, t⟩ h
      obtain ⟨hs, ht⟩ := mem_product.1 h
      obtain ⟨hs, hr⟩ := mem_linearExtensions.1 hs
      obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl s
      have ht' : #t = Fintype.card X := (mem_powersetCard.1 ht).2
      let f := t.orderEmbOfFin ht'
      refine ⟨f ∘ e, mem_filter.2 ⟨mem_orderMaps.2 (fun a b h =>
        f.monotone (hr a b h)), f.injective.comp e.injective⟩, Prod.ext ?_ ?_⟩
      · funext a b
        exact propext f.le_iff_le
      · change univ.image (f ∘ e) = t
        rw [← image_image, image_univ_of_surjective e.surjective]
        exact image_orderEmbOfFin_univ _ _
  · rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]

/-- Ties contribute at most the number of non-injective maps with no order constraint. -/
theorem orderCount_bounds (r : X → X → Prop) (m : ℕ) :
    #(linearExtensions r) * m.choose (Fintype.card X) ≤ orderCount r m ∧
    orderCount r m + m.descFactorial (Fintype.card X) ≤
      #(linearExtensions r) * m.choose (Fintype.card X) + m ^ Fintype.card X := by
  have hall : orderMaps (Eq : X → X → Prop) m = univ := by
    ext f
    exact iff_of_true (mem_orderMaps.2 (fun _ _ h => h ▸ le_rfl)) (mem_univ _)
  rw [← card_injective_orderMaps]
  refine ⟨card_le_card (filter_subset _ _), ?_⟩
  have h₁ := card_filter_add_card_filter_not (s := orderMaps r m) Function.Injective
  have h₂ := card_filter_add_card_filter_not (s := orderMaps (Eq : X → X → Prop) m)
    Function.Injective
  rw [card_injective_orderMaps, card_linearExtensions_eq, ← Nat.descFactorial_eq_factorial_mul_choose,
    hall, card_univ, Fintype.card_fun, Fintype.card_fin] at h₂
  have h₃ := card_le_card (filter_subset_filter (fun f : X → Fin m => ¬ Function.Injective f)
    (subset_univ (orderMaps r m)))
  unfold orderCount
  rw [← h₁, ← h₂, add_assoc, add_comm _ (m.descFactorial _)]
  exact Nat.add_le_add_left (Nat.add_le_add_left h₃ _) _

end Counting

section Limits

private theorem tendsto_descFactorial_ratio (n : ℕ) :
    Tendsto (fun m : ℕ => (m.descFactorial n : ℝ) / (m : ℝ) ^ n) atTop (𝓝 1) := by
  have h : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one h).mp (isEquivalent_descFactorial n)

/-- The order polynomial of an `n`-point poset has leading coefficient `e(P) / n!`. -/
theorem tendsto_orderCount (r : X → X → Prop) :
    Tendsto (fun m : ℕ => (orderCount r m : ℝ) / (m : ℝ) ^ Fintype.card X)
      atTop (𝓝 ((#(linearExtensions r) : ℝ) / (Fintype.card X)!)) := by
  let n := Fintype.card X
  let e := #(linearExtensions r)
  have hd := tendsto_descFactorial_ratio n
  have h₁ : Tendsto (fun m : ℕ => (e : ℝ) * m.choose n / (m : ℝ) ^ n)
      atTop (𝓝 ((e : ℝ) / n !)) := by
    have h := hd.const_mul ((e : ℝ) / n !)
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun m => ?_)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hn]
  have h₂ := (h₁.add (tendsto_const_nhds (x := (1 : ℝ)))).sub hd
  rw [add_sub_cancel_right] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · refine Eventually.of_forall fun m => div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (orderCount_bounds r m).1
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have h : (orderCount r m : ℝ) + m.descFactorial n ≤ (e : ℝ) * m.choose n + (m : ℝ) ^ n := by
      exact_mod_cast (orderCount_bounds r m).2
    have h' := div_le_div_of_nonneg_right h (show 0 ≤ (m : ℝ) ^ n by positivity)
    rw [add_div, add_div, div_self (show (m : ℝ) ^ n ≠ 0 by positivity)] at h'
    exact le_sub_iff_add_le.mpr h'

end Limits

section Correlation

/-- Fishburn's inequality for the normalized extension counts after deleting two lower ideals. -/
theorem fishburn {r : X → X → Prop} {A B : Finset X}
    (ha : IsLowerIdeal r A) (hb : IsLowerIdeal r B) :
    (deletedCount r A : ℝ) / (Fintype.card X - #A)! *
      ((deletedCount r B : ℝ) / (Fintype.card X - #B)!) ≤
    (deletedCount r (A ∪ B) : ℝ) / (Fintype.card X - #(A ∪ B))! *
      ((deletedCount r (A ∩ B) : ℝ) / (Fintype.card X - #(A ∩ B))!) := by
  have h (S : Finset X) :
      Tendsto (fun m : ℕ => (orderCount (deleteSet r S) m : ℝ) / (m : ℝ) ^ (Fintype.card X - #S))
        atTop (𝓝 ((deletedCount r S : ℝ) / (Fintype.card X - #S)!)) := by
    have hc : Fintype.card {z // z ∉ S} = Fintype.card X - #S :=
      (Fintype.card_subtype_compl (· ∈ S)).trans (by rw [Fintype.card_coe])
    simpa only [hc, deletedCount] using tendsto_orderCount (deleteSet r S)
  have hcard : Fintype.card X - #A + (Fintype.card X - #B) =
      Fintype.card X - #(A ∪ B) + (Fintype.card X - #(A ∩ B)) := by
    have := card_union_add_card_inter A B
    have := card_le_univ A
    have := card_le_univ B
    have := card_le_univ (A ∪ B)
    have := card_le_univ (A ∩ B)
    omega
  apply le_of_tendsto_of_tendsto ((h A).mul (h B)) ((h (A ∪ B)).mul (h (A ∩ B)))
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast orderCount_fkg ha hb hm) (by positivity)

omit [Fintype X] [DecidableEq X] in
private theorem singleton_ideal {r : X → X → Prop} {x : X} (hx : ∀ z, r z x → z = x) :
    IsLowerIdeal r {x} := by
  intro a b h hb
  rw [mem_singleton] at hb ⊢
  exact hx _ (hb ▸ h)

private theorem card_ge_two {x y : X} (hxy : x ≠ y) : 2 ≤ Fintype.card X :=
  (card_pair hxy).symm.le.trans (card_le_univ _)

/-- The lower bound of Chan and Pak, Theorem 1.1, with denominators cleared.
The count inequality holds even for a relation that is not a partial order. -/
theorem correlation_lower (r : X → X → Prop) {x y : X}
    (hx : ∀ z, r z x → z = x) (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    Fintype.card X * deletedCount r {x} * deletedCount r {y} ≤
      (Fintype.card X - 1) * #(linearExtensions r) * deletedCount r {x, y} := by
  let n := Fintype.card X
  have hn : 2 ≤ n := card_ge_two hxy
  have h := fishburn (singleton_ideal hx) (singleton_ideal hy)
  rw [singleton_union, singleton_inter_of_notMem (notMem_singleton.mpr hxy),
    deletedCount_empty, card_empty, Nat.sub_zero, card_pair hxy, card_singleton, card_singleton,
    div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h' : deletedCount r {x} * deletedCount r {y} * ((n - 2)! * n !) ≤
      deletedCount r {x, y} * #(linearExtensions r) * ((n - 1)! * (n - 1)!) := by
    exact_mod_cast h
  have h₁ : n * (n - 1)! = n ! := Nat.mul_factorial_pred (by omega)
  have h₂ : (n - 1) * (n - 2)! = (n - 1)! := Nat.mul_factorial_pred (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos (n - 1))
    (Nat.factorial_pos (n - 2)))
  calc
    _ = deletedCount r {x} * deletedCount r {y} * ((n - 2)! * n !) := by
      rw [← h₁]
      unfold n
      ring
    _ ≤ _ := h'
    _ = _ := by
      rw [← h₂]
      unfold n
      ring

/-- Chan and Pak, Theorem 1.1, lower bound. Distinct minimal elements already force
`n ≥ 2`, and the same proof covers the two-element case. -/
theorem correlation_lower_ratio (r : X → X → Prop) [IsPartialOrder X r] {x y : X}
    (hx : ∀ z, r z x → z = x) (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    (Fintype.card X : ℝ) / (Fintype.card X - 1 : ℝ) ≤
      (#(linearExtensions r) : ℝ) * deletedCount r {x, y} /
        ((deletedCount r {x} : ℝ) * deletedCount r {y}) := by
  have hn : 1 < Fintype.card X := card_ge_two hxy
  have hx' : (0 : ℝ) < deletedCount r {x} := Nat.cast_pos.mpr (deletedCount_pos r _)
  have hy' : (0 : ℝ) < deletedCount r {y} := Nat.cast_pos.mpr (deletedCount_pos r _)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn.le,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) (mul_pos hx' hy'),
    ← mul_assoc, mul_comm _ (↑(Fintype.card X - 1) : ℝ), ← mul_assoc]
  exact_mod_cast correlation_lower r hx hy hxy

end Correlation

end TopComb.PosetSorting
