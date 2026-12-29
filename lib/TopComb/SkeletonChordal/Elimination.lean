module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.UpperLower.Basic

/-!
# Five elimination characterizations of skeleton chordality

Definitions 4 and 44 and Theorem 50 of B. Benedetti and M. Pavelka,
*Skeleton Chordalities*, arXiv:2607.21166. A complex is represented by its
hereditary family of faces, with the empty face included. Restriction to a
finite vertex set is implemented by bounding the faces under consideration.
The elimination argument also works for families without downward closure.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

/-- The five skeleton properties in Proposition 47 of arXiv:2607.21166. -/
inductive Kind
  | emtander
  | mid
  | weak
  | veryWeak
  | clique

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {S T F G : Finset V}
  {v : V} {p : Kind} {l : V → ℕ}

/-- The required conclusion for two distinct faces of the same size through `v`.
In the very weak case adjacency means that the union has one extra vertex. -/
def Response (p : Kind) (K : Set (Finset V)) (F G : Finset V) (v : V) : Prop :=
  match p with
  | .emtander => ∀ H ⊆ F ∪ G, #H = #F → H ∈ K
  | .mid => ∀ e ⊆ (F ∪ G).erase v, #e = 2 →
      e ∈ K ∧ ∃ H ⊆ (F ∪ G).erase v, #H = #F ∧ e ⊆ H ∧ H ∈ K
  | .weak => ∃ H ⊆ (F ∪ G).erase v, #H = #F ∧ H ∈ K
  | .veryWeak => #(F ∪ G) = #F + 1 → (F ∪ G).erase v ∈ K
  | .clique => ∀ e ⊆ F ∪ G, #e = 2 → e ∈ K

/-- A skeleton-simplicial vertex in the complex induced on `S`, Definition 44
of arXiv:2607.21166. Membership of `v` in `S` is specified separately. -/
def Simplicial (p : Kind) (K : Set (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∀ F ⊆ S, F ∈ K → v ∈ F → ∀ G ⊆ S, G ∈ K → v ∈ G →
    F ≠ G → #F = #G → Response p K F G v

/-- A labeling satisfies the specified condition whenever `v` is the common
maximum of the two faces, Definition 4 of arXiv:2607.21166. -/
def Ordered (p : Kind) (K : Set (Finset V)) (S : Finset V) (l : V → ℕ) : Prop :=
  ∀ v ∈ S, Simplicial p K (S.filter (fun x => l x ≤ l v)) v

/-- Labels are distinct natural numbers on the given vertex set. Only the
relative order matters. -/
def Chordal (p : Kind) (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∃ l : V → ℕ, Set.InjOn l S ∧ Ordered p K S l

theorem Simplicial.restrict (h : Simplicial p K S v) (ht : T ⊆ S) :
    Simplicial p K T v :=
  fun F hf hF hv G hg => h F (hf.trans ht) hF hv G (hg.trans ht)

theorem Ordered.restrict (h : Ordered p K S l) (ht : T ⊆ S) : Ordered p K T l :=
  fun v hv => (h v (ht hv)).restrict (filter_subset_filter _ ht)

/-- Heredity under vertex deletions, Propositions 26, 28, 30 and 32 of
arXiv:2607.21166. -/
theorem Chordal.restrict (h : Chordal p K S) (ht : T ⊆ S) : Chordal p K T := by
  obtain ⟨l, hi, hl⟩ := h
  exact ⟨l, hi.mono (coe_subset.mpr ht), hl.restrict ht⟩

/-- Proposition 47 of arXiv:2607.21166 for the five skeleton properties. -/
theorem Chordal.exists_simplicial (h : Chordal p K S) (hs : S.Nonempty) :
    ∃ v ∈ S, Simplicial p K S v := by
  obtain ⟨l, _, hl⟩ := h
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image l hs
  exact ⟨v, hv, (hl v hv).restrict fun _ hx => mem_filter.mpr ⟨hx, hmax _ hx⟩⟩

/-- Appending a simplicial vertex as the vertex with largest label. -/
theorem Ordered.append (h : Ordered p K (S.erase v) l) (hi : Set.InjOn l ↑(S.erase v))
    (hv : Simplicial p K S v) (m : ℕ) (hm : ∀ x ∈ S.erase v, l x < m) :
    Set.InjOn (fun x => if x = v then m else l x) S ∧
      Ordered p K S (fun x => if x = v then m else l x) := by
  constructor
  · intro x hx y hy he
    change (if x = v then m else l x) = (if y = v then m else l y) at he
    split_ifs at he with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · exact ((hm y (mem_erase.mpr ⟨h₂, hy⟩)).ne he.symm).elim
    · exact ((hm x (mem_erase.mpr ⟨h₁, hx⟩)).ne he).elim
    · exact hi (mem_erase.mpr ⟨h₁, hx⟩) (mem_erase.mpr ⟨h₂, hy⟩) he
  · intro x hx
    by_cases he : x = v
    · subst x
      exact hv.restrict (filter_subset _ _)
    have hxe := mem_erase.mpr ⟨he, hx⟩
    refine (h x hxe).restrict ?_
    intro y hy
    obtain ⟨hy, hle⟩ := mem_filter.mp hy
    simp only [ite_eq_right he] at hle
    by_cases hy' : y = v
    · rw [ite_eq_left hy'] at hle
      exact ((hm _ hxe).not_ge hle).elim
    rw [ite_eq_right hy'] at hle
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hy', hy⟩, hle⟩

/-- Lemma 49 of arXiv:2607.21166 for the skeleton properties, with labels
`0, …, #S - 1`. -/
theorem exists_labeling (h : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, Simplicial p K T v) :
    ∃ l : V → ℕ, Set.InjOn l S ∧ Ordered p K S l ∧ ∀ x ∈ S, l x < #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨v, hv, hp⟩ := h S (Subset.refl _) hs
      obtain ⟨l, hi, hl, hb⟩ := ih (S.erase v) (erase_ssubset hv)
        fun _ ht => h _ (ht.trans (erase_subset _ _))
      obtain ⟨hi', hl'⟩ := hl.append hi hp _ hb
      refine ⟨_, hi', hl', ?_⟩
      intro x hx
      have he := card_lt_card (erase_ssubset hv)
      split
      · exact he
      · exact (hb _ (mem_erase.mpr ⟨by assumption, hx⟩)).trans he
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0, by simp, fun _ hx => (notMem_empty _ hx).elim, by simp⟩

/-- **Theorem 50 of arXiv:2607.21166.** For each of the five skeleton
chordalities, a single ordering for all face sizes exists exactly when every
nonempty induced subcomplex has the corresponding simplicial vertex. -/
theorem chordal_iff (p : Kind) (K : Set (Finset V)) (S : Finset V) :
    Chordal p K S ↔ ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, Simplicial p K T v := by
  refine ⟨fun h _ ht => (h.restrict ht).exists_simplicial, fun h => ?_⟩
  obtain ⟨l, hi, hl, -⟩ := exists_labeling h
  exact ⟨l, hi, hl⟩

/-- Main Theorem III of arXiv:2607.21166. -/
theorem emtander_iff (K : Set (Finset V)) (S : Finset V) :
    Chordal .emtander K S ↔
      ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, Simplicial .emtander K T v :=
  chordal_iff _ _ _

end TopComb.SkeletonChordal
