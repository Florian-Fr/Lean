module

public import TopComb.HiltonMilner.Statistics

/-!
# The first two sets in a shifted family

After shifting outside a distinguished pair, both sides contain a common
initial set and, if they have size at least two, a common second set.
They are identified as minimizers of the sum of their labels
(arXiv:2411.02513, proofs of Lemmas 3 and 6).
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- A family closed under shifts of the labels in `V` to smaller labels. -/
def Shifted (V : Finset ℕ) (A : Family) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, i < j → Stable i j A

/-- A set admitting at most one predecessor via an elementary shift. -/
def Initial (V : Finset ℕ) (P : Family) (s : Finset ℕ) : Prop :=
  s ∉ P ∧ ∀ i ∈ V, ∀ j ∈ s, i ∉ s → i < j → swap i j s ∈ P

variable {P : Family}

theorem first_outside (h : Uniform V m A) (hs : Shifted V A) (hl : P.card < A.card) :
    ∃ s ∈ A, Initial V P s := by
  obtain ⟨x,hx,hp⟩ := not_subset.mp (fun e => hl.not_ge (card_le_card (show A ⊆ P from e)))
  obtain ⟨s,hy,hmin⟩ := exists_min_image (A \ P) wt ⟨x,mem_sdiff.mpr ⟨hx,hp⟩⟩
  obtain ⟨ha,hp⟩ := mem_sdiff.mp hy
  refine ⟨s,ha,hp,fun i hi j hj he hlt => ?_⟩
  by_contra hn
  exact (wt_swap he hj hlt).not_ge (hmin _ (mem_sdiff.mpr
    ⟨hs i hi j (h.sub ha hj) hlt _ ha he hj,hn⟩))

private theorem initial_lt (hp : P.card ≤ 1) (hs : s ⊆ V) (ht : t ⊆ V)
    (he : s.card = t.card) (hu : Initial V P s) (hv : Initial V P t)
    (hi : i ∈ s) (hi' : i ∉ t) (hj : j ∈ t) (hj' : j ∉ s) (hlt : i < j) : False := by
  have hw := hv.2 i (hs hi) j hj hi' hlt
  suffices s ⊆ swap i j t by
    apply hu.1
    have hh : (swap i j t).card ≤ s.card := by
      rw [swap, card_insert_of_notMem (by simp [hi']), card_erase_add_one hj, he]
    exact (eq_of_subset_of_card_le this hh).symm ▸ hw
  intro a ha
  by_cases hae : a = i
  · exact mem_insert.mpr (.inl hae)
  by_cases hat : a ∈ t
  · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hj',hat⟩))
  exfalso
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem ha hj') with hlt' | hgt
  · have eq := card_le_one.mp hp _ (hv.2 a (hs ha) j hj hat hlt') _ hw
    have hm : a ∈ swap i j t := eq ▸ mem_insert_self a (t.erase j)
    simp [swap, hae, hat] at hm
  have eq := card_le_one.mp hp _ (hu.2 j (ht hj) a ha hj' hgt) _ hw
  have hm : j ∈ swap i j t := eq ▸ mem_insert_self j (s.erase a)
  simp [swap, hlt.ne'] at hm

theorem initial_unique (hp : P.card ≤ 1) (hs : s ⊆ V) (ht : t ⊆ V)
    (he : s.card = t.card) (hu : Initial V P s) (hv : Initial V P t) : s = t := by
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (fun h => hn (eq_of_subset_of_card_le h he.ge))
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (fun h => hn (eq_of_subset_of_card_le h he.le).symm)
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hi hj') with hlt|hgt
  · exact initial_lt hp hs ht he hu hv hi hi' hj hj' hlt
  exact initial_lt hp ht hs he.symm hv hu hj hj' hi hi' hgt

theorem initial_subset (hp : P.card ≤ 1) (hs : s ⊆ V) (hsub : t ⊆ V)
    (he : s.card < t.card) (hu : Initial V P s) (ht : Initial V ∅ t) : s ⊆ t := by
  intro i hi
  by_contra hi'
  have hh : 2 ≤ (t \ s).card := by
    have h1 : t ⊆ (t \ s) ∪ s.erase i := by
      intro a ha
      by_cases h : a ∈ s
      · exact mem_union.mpr (.inr (mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hi',h⟩))
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha,h⟩))
    have := (card_le_card h1).trans (card_union_le ..)
    have := card_erase_add_one hi
    omega
  have hw (j) (hj : j ∈ t \ s) : swap j i s ∈ P := by
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have lt : j < i := lt_of_not_ge fun h =>
      notMem_empty _ (ht.2 i (hs hi) j hj hi' (lt_of_le_of_ne h (ne_of_mem_of_not_mem hi hj')))
    have hv : j ∈ V := hsub hj
    exact hu.2 j hv i hi hj' lt
  obtain ⟨j,hj,k,hk,hne⟩ := one_lt_card.mp hh
  have eq := card_le_one.mp hp _ (hw j hj) _ (hw k hk)
  have hm : j ∈ swap k i s := eq ▸ mem_insert_self j (s.erase i)
  simp [swap, hne, (mem_sdiff.mp hj).2] at hm

end TopComb.HiltonMilner
