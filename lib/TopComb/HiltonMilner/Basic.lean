module

public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Deletion and link for the shifting argument of arXiv:2411.02513 -/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

/-- A finite set system. -/
abbrev Family := Finset (Finset ℕ)

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- A family of `k`-subsets of `V`. -/
def Uniform (V : Finset ℕ) (k : ℕ) (F : Family) := ∀ s ∈ F, s ⊆ V ∧ s.card = k

/-- Every member of each family meets every member of the other. -/
def Cross (A B : Family) := ∀ s ∈ A, ∀ t ∈ B, ¬Disjoint s t

theorem Cross.symm (h : Cross A B) : Cross B A :=
  fun _ hu _ hv hd => h _ hv _ hu hd.symm

theorem Uniform.sub (h : Uniform V k F) (hs : s ∈ F) : s ⊆ V := (h s hs).1
theorem Uniform.size (h : Uniform V k F) (hs : s ∈ F) : s.card = k := (h s hs).2

/-- Sets avoiding `i`. -/
def del (i : ℕ) (F : Family) := F.filter fun s => i ∉ s

/-- Remove `i` from each set containing it. -/
def link (i : ℕ) (F : Family) :=
  (F.filter fun s => i ∈ s).image fun s => s.erase i

@[simp] theorem mem_del : s ∈ del i F ↔ s ∈ F ∧ i ∉ s := mem_filter

@[simp] theorem mem_link : s ∈ link i F ↔ i ∉ s ∧ insert i s ∈ F := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    exact ⟨notMem_erase _ _, by rwa [insert_erase hi]⟩
  · rintro ⟨hi,ht⟩
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨ht, mem_insert_self ..⟩, erase_insert hi⟩

theorem card_link_add_del (i : ℕ) (F : Family) :
    (link i F).card + (del i F).card = F.card := by
  unfold link del
  rw [card_image_of_injOn, card_filter_add_card_filter_not]
  intro a ha b hb he
  exact (insert_erase (mem_filter.mp ha).2).symm.trans
    ((congrArg (insert i) he).trans (insert_erase (mem_filter.mp hb).2))

theorem Uniform.del (hf : Uniform V k F) (i : ℕ) : Uniform (V.erase i) k (del i F) := by
  intro s hs
  obtain ⟨hs, hi⟩ := mem_del.mp hs
  exact ⟨fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hi, hf.sub hs hj⟩, hf.size hs⟩

theorem Uniform.link (hf : Uniform V (k+1) F) (i : ℕ) :
    Uniform (V.erase i) k (link i F) := by
  intro s hs
  obtain ⟨hi, hs⟩ := mem_link.mp hs
  refine ⟨fun j hj => mem_erase.mpr
    ⟨ne_of_mem_of_not_mem hj hi, hf.sub hs (mem_insert_of_mem hj)⟩, ?_⟩
  exact Nat.succ.inj ((card_insert_of_notMem hi).symm.trans (hf.size hs))

theorem Cross.deletion (h : Cross A B) (i : ℕ) : Cross (del i A) (del i B) :=
  fun _ hu _ hv => h _ (mem_del.mp hu).1 _ (mem_del.mp hv).1

theorem Cross.link_del (h : Cross A B) (i : ℕ) : Cross (link i A) (del i B) := by
  intro s hs t ht hd
  exact h _ (mem_link.mp hs).2 _ (mem_del.mp ht).1
    (disjoint_insert_left.mpr ⟨(mem_del.mp ht).2, hd⟩)

theorem shadow_del (h : B.shadow ⊆ A) (i : ℕ) : (del i B).shadow ⊆ del i A := by
  intro s hs
  obtain ⟨t, ht, j, hj, rfl⟩ := mem_shadow_iff.mp hs
  exact mem_del.mpr ⟨h (mem_shadow_iff.mpr ⟨t,(mem_del.mp ht).1,j,hj,rfl⟩),
    fun hi => (mem_del.mp ht).2 (mem_erase.mp hi).2⟩

theorem shadow_link (h : B.shadow ⊆ A) (i : ℕ) : (link i B).shadow ⊆ link i A := by
  intro s hs
  obtain ⟨t, ht, j, hj, rfl⟩ := mem_shadow_iff.mp hs
  obtain ⟨hi,ht⟩ := mem_link.mp ht
  refine mem_link.mpr ⟨fun he => hi (mem_erase.mp he).2, h (mem_shadow_iff.mpr
    ⟨_, ht, j, mem_insert_of_mem hj, ?_⟩)⟩
  exact erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm

/-- Minimise an integer statistic on any nonempty collection of objects. -/
theorem minimise {α : Type} (p : α → Prop) (f : α → ℕ) {x : α} (hx : p x) :
    ∃ y, p y ∧ ∀ z, p z → f y ≤ f z := by
  classical
  have he : ∃ k, ∃ a, p a ∧ f a = k := ⟨_,x,hx,rfl⟩
  obtain ⟨y, hy, ey⟩ := Nat.find_spec he
  exact ⟨y, hy, fun z hz => ey.trans_le (Nat.find_min' he ⟨z,hz,rfl⟩)⟩

end TopComb.HiltonMilner
