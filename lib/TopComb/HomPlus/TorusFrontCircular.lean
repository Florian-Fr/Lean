module

public import TopComb.HomPlus.TorusFrontComplex
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Selections of points on a circle and torus fronts

Let `m`, `N` and `g` be natural numbers. The points of the circular `N`-set `ZMod N` are arranged on
a circle of length `N`, and `circDist` is the distance of two points on this circle.

* `CircularCell m N g`: the cells of the cubical complex `Φ_{m,N,g}` whose vertices are the
  selections of `m` points of the circular `N`-set such that any two of the points have distance at
  least `g`. A cell is a collection of `m` sets, each of which consists of one point or of two
  points at distance `1`; any two of the sets have distance at least `g`. The order is the inclusion
  of cells.
* `CircularCell.dim`: the dimension, the number of the sets with two elements.
* `circularIso`: **`Φ_{m,m+n,g}` is isomorphic to the complex of torus fronts** with `m` northbound
  and `n` eastbound edges whose horizontal legs have length at least `g`. Here `g ≥ 1`,
  `m + n ≥ 3`, and `m ≥ 2` or `g ≤ m + n`. The isomorphism preserves the dimension
  (`dim_circularIso`).
* `isEmpty_frontComplex_one`: for `m = 1` and `g > n + 1` the complex of torus fronts is empty,
  whereas each single point is a vertex of `Φ_{1,n+1,g}`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 20.13, p. 358, and
  Proposition 20.17, p. 361.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

/-! ### The distance on the circle -/

section Dist

variable {N g : ℕ} {S : Finset (ZMod N)}

/-- The distance of two points of the circular `N`-set on the circle of length `N`. -/
def circDist (x y : ZMod N) : ℕ := min (x - y).val (y - x).val

theorem circDist_comm (x y : ZMod N) : circDist x y = circDist y x := min_comm _ _

@[simp] theorem circDist_self (x : ZMod N) : circDist x x = 0 := by simp [circDist]

theorem circDist_add_le (x : ZMod N) (j : ℕ) : circDist x (x + j) ≤ j := by
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left, ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem circDist_lt [NeZero N] (x y : ZMod N) : circDist x y < N :=
  (min_le_left _ _).trans_lt (ZMod.val_lt _)

theorem circDist_eq_one_iff (hN : 2 ≤ N) {x y : ZMod N} :
    circDist x y = 1 ↔ y = x + 1 ∨ x = y + 1 := by
  have : NeZero N := ⟨by omega⟩
  have h₁ : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  have h : ∀ z : ZMod N, z.val = 1 ↔ z = 1 := fun z =>
    ⟨fun hz => ZMod.val_injective N (hz.trans h₁.symm), fun hz => hz ▸ h₁⟩
  constructor
  · intro hd
    rcases min_choice (x - y).val (y - x).val with h' | h' <;> rw [circDist, h', h] at hd
    · exact Or.inr (by rw [← hd]; ring)
    · exact Or.inl (by rw [← hd]; ring)
  · intro hd
    have key : ∀ z : ZMod N, circDist z (z + 1) = 1 := fun z => by
      refine le_antisymm (by simpa using circDist_add_le z 1) (le_min ?_ ?_) <;>
      · rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
        intro h0
        have : (1 : ZMod N) = 0 := by
          first | linear_combination h0 | linear_combination -h0
        rw [this, ZMod.val_zero] at h₁
        exact zero_ne_one h₁
    rcases hd with rfl | rfl
    · exact key x
    · rw [circDist_comm]
      exact key y

/-- The condition on the legs in terms of distances. -/
theorem hasLegs_iff_circDist [NeZero N] (h : 2 ≤ #S ∨ g ≤ N) :
    HasLegs g S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g ≤ circDist x y := by
  rw [hasLegs_iff]
  constructor
  · intro hS
    have key : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g ≤ (y - x).val := fun x hx y hy hxy => by
      by_contra hlt
      refine hS x hx _ (Nat.pos_of_ne_zero fun h0 => hxy ?_) (not_le.1 hlt) (by simpa using hy)
      rw [ZMod.val_eq_zero, sub_eq_zero] at h0
      exact h0.symm
    exact fun x hx y hy hxy => le_min (key y hy x hx hxy.symm) (key x hx y hy hxy)
  · intro hS x hx j hj hjg hxj
    by_cases h₁ : x + j = x
    · have h₂ : N ≤ j := Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using h₁))
      obtain ⟨y, hy, hxy⟩ := exists_mem_ne (one_lt_two.trans_le (h.resolve_right (by omega))) x
      exact absurd (hS y hy x hx hxy) (by have := circDist_lt y x; omega)
    · exact absurd (hS x hx _ hxj (Ne.symm h₁)) (by have := circDist_add_le x j; omega)

end Dist

/-! ### The complex of selections -/

/-- **The cells of the cubical complex `Φ_{m,N,g}`**: collections of `m` subsets of the circular
`N`-set. Each set consists of one element or of two elements at distance `1`, and elements of
different sets have distance at least `g`. -/
@[ext]
structure CircularCell (m N g : ℕ) where
  /-- The collection of sets. -/
  sets : Finset (Finset (ZMod N))
  /-- There are `m` sets. -/
  card_sets : #sets = m
  /-- Each set consists of one element or of two elements at distance `1`. -/
  shape : ∀ s ∈ sets, (∃ x, s = {x}) ∨ ∃ x y, circDist x y = 1 ∧ s = {x, y}
  /-- Different sets have distance at least `g`. -/
  dist : ∀ s ∈ sets, ∀ t ∈ sets, s ≠ t → ∀ x ∈ s, ∀ y ∈ t, g ≤ circDist x y

namespace CircularCell

variable {m N g : ℕ} {c d : CircularCell m N g}

/-- One cell is contained in another one if the sets of the first cell are contained in the
corresponding sets of the second cell. -/
instance : LE (CircularCell m N g) where
  le c d := ∃ e : {s // s ∈ c.sets} ≃ {t // t ∈ d.sets}, ∀ s, s.1 ⊆ (e s).1

theorem le_def : c ≤ d ↔ ∃ e : {s // s ∈ c.sets} ≃ {t // t ∈ d.sets}, ∀ s, s.1 ⊆ (e s).1 := Iff.rfl

instance : PartialOrder (CircularCell m N g) where
  le_refl _ := ⟨Equiv.refl _, fun _ => Subset.rfl⟩
  le_trans _ _ _ := fun ⟨e, he⟩ ⟨e', he'⟩ => ⟨e.trans e', fun s => (he s).trans (he' _)⟩
  le_antisymm c d := fun ⟨e, he⟩ ⟨e', he'⟩ => by
    have h₁ : ∑ s, #(e s).1 = ∑ t : {t // t ∈ d.sets}, #t.1 :=
      Equiv.sum_comp e fun t => #t.1
    have h₂ : ∑ t, #(e' t).1 = ∑ s : {s // s ∈ c.sets}, #s.1 :=
      Equiv.sum_comp e' fun s => #s.1
    have h₃ : ∑ t : {t // t ∈ d.sets}, #t.1 ≤ ∑ t, #(e' t).1 :=
      sum_le_sum fun t _ => card_le_card (he' t)
    have h₄ : ∀ s, s.1 = (e s).1 := fun s => eq_of_subset_of_card_le (he s)
      ((sum_eq_sum_iff_of_le fun s _ => card_le_card (he s)).1
        (le_antisymm (sum_le_sum fun s _ => card_le_card (he s)) (by omega)) s (mem_univ _)).ge
    ext s
    exact ⟨fun hs => (h₄ ⟨s, hs⟩).symm.subst (motive := (· ∈ d.sets)) (e _).2, fun hs => by
      have := h₄ (e.symm ⟨s, hs⟩)
      rw [Equiv.apply_symm_apply] at this
      exact this.subst (motive := (· ∈ c.sets)) (e.symm _).2⟩

/-- **The dimension of a cell** is the number of its sets with two elements. -/
def dim (c : CircularCell m N g) : ℕ := #(c.sets.filter fun s => #s = 2)

theorem nonempty_of_mem {s : Finset (ZMod N)} (hs : s ∈ c.sets) : s.Nonempty := by
  rcases c.shape s hs with ⟨x, rfl⟩ | ⟨x, y, -, rfl⟩
  exacts [singleton_nonempty _, insert_nonempty _ _]

/-- Different sets of a cell are disjoint for `g ≥ 1`. -/
theorem eq_of_mem (hg : 1 ≤ g) {s t : Finset (ZMod N)} (hs : s ∈ c.sets) (ht : t ∈ c.sets)
    {x : ZMod N} (hxs : x ∈ s) (hxt : x ∈ t) : s = t := by
  by_contra hne
  have := c.dist s hs t ht hne x hxs x hxt
  rw [circDist_self] at this
  omega

/-- For `g ≥ 1` a cell `c` is contained in `d` if and only if each set of `d` contains a set
of `c`. -/
theorem le_iff (hg : 1 ≤ g) : c ≤ d ↔ ∀ t ∈ d.sets, ∃ s ∈ c.sets, s ⊆ t := by
  constructor
  · rintro ⟨e, he⟩ t ht
    refine ⟨_, (e.symm ⟨t, ht⟩).2, ?_⟩
    simpa using he (e.symm ⟨t, ht⟩)
  · intro h
    choose f hf hsub using h
    let φ : {t // t ∈ d.sets} → {s // s ∈ c.sets} := fun t => ⟨f t.1 t.2, hf _ _⟩
    have hφ : Function.Injective φ := by
      rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      have h₁ : f t ht = f t' ht' := congrArg Subtype.val h
      obtain ⟨x, hx⟩ := nonempty_of_mem (hf t ht)
      exact Subtype.ext (eq_of_mem hg ht ht' (hsub _ _ hx) (hsub _ _ (h₁ ▸ hx)))
    have hφ' : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2
      ⟨hφ, by rw [Fintype.card_coe, Fintype.card_coe, d.card_sets, c.card_sets]⟩
    refine ⟨(Equiv.ofBijective φ hφ').symm, fun s => ?_⟩
    obtain ⟨t, rfl⟩ := hφ'.2 s
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hsub _ _

end CircularCell

/-! ### The sets of a flip -/

namespace Flip

variable {m n g : ℕ} {F G : Flip m n} {i j x : ZMod (m + n)}

/-- The set of the positions of the northbound edge `i` of the flip `F`: this is `{i, i + 1}` if the
vertex `i + 1` is a corner of the flip, and `{i}` otherwise. -/
def place (F : Flip m n) (i : ZMod (m + n)) : Finset (ZMod (m + n)) :=
  if i + 1 ∈ F.corners then {i, i + 1} else {i}

theorem mem_place : x ∈ F.place i ↔ x = i ∨ i + 1 ∈ F.corners ∧ x = i + 1 := by
  rw [place]
  split_ifs with h <;> simp [h]

theorem self_mem_place : i ∈ F.place i := mem_place.2 (Or.inl rfl)

theorem notMem_north (h : i ∈ F.corners) : i ∉ F.north := (F.isNW i h).2

theorem sub_one_mem_north (h : i ∈ F.corners) : i - 1 ∈ F.north := (F.isNW i h).1

theorem place_injOn : Set.InjOn F.place F.north := by
  intro i hi j hj h
  have h₁ := mem_place.1 (h ▸ self_mem_place (F := F) (i := i))
  rcases h₁ with h₁ | ⟨h₁, rfl⟩
  · exact h₁
  · exact (notMem_north h₁ hi).elim

variable (hN : 3 ≤ m + n)
include hN

theorem one_ne_zero' : (1 : ZMod (m + n)) ≠ 0 := by
  have : Fact (1 < m + n) := ⟨by omega⟩
  exact one_ne_zero

theorem two_ne_zero' : (2 : ZMod (m + n)) ≠ 0 := by
  have h : ((2 : ℕ) : ZMod (m + n)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd two_pos h) (by omega)
  exact_mod_cast h

theorem add_one_ne (i : ZMod (m + n)) : i + 1 ≠ i := fun h => one_ne_zero' hN (by simpa using h)

theorem mem_corners_of_mem_place (h : i + 1 ∈ F.place i) : i + 1 ∈ F.corners :=
  (mem_place.1 h).elim (fun h => (add_one_ne hN i h).elim) And.left

theorem card_place : #(F.place i) = if i + 1 ∈ F.corners then 2 else 1 := by
  rw [place]
  split_ifs
  · exact card_pair (add_one_ne hN i).symm
  · exact card_singleton _

/-- The condition on the legs for all members of a flip in terms of distances. -/
theorem mem_frontComplex_iff_circDist (h : 2 ≤ m ∨ g ≤ m + n) :
    F ∈ frontComplex m n g ↔ ∀ i ∈ F.north, ∀ j ∈ F.north, i ≠ j →
      ∀ x ∈ F.place i, ∀ y ∈ F.place j, g ≤ circDist x y := by
  have : NeZero (m + n) := ⟨by omega⟩
  have hS : ∀ S ∈ F.members, HasLegs g S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g ≤ circDist x y :=
    fun S hS => hasLegs_iff_circDist (by rwa [card_of_mem_members hS])
  constructor
  · intro hF i hi j hj hij x hx y hy
    have key : ∀ i ∈ F.north, ∀ x ∈ F.place i, ∀ j ∈ F.north, i ≠ j → ∀ y ∈ F.place j,
        x ≠ y ∧ x ∈ flipAt F.north (F.corners.filter fun k => k = x ∨ k = y) := by
      intro i hi x hx j hj hij y hy
      rcases mem_place.1 hx with rfl | ⟨hx', rfl⟩ <;>
        rcases mem_place.1 hy with rfl | ⟨hy', rfl⟩
      · refine ⟨hij, mem_flipAt.2 (Or.inl ⟨hi, fun h => ?_⟩)⟩
        obtain ⟨h, h' | h'⟩ := mem_filter.1 h
        exacts [add_one_ne hN _ h', notMem_north h (h' ▸ hj)]
      · refine ⟨fun h => notMem_north hy' (h ▸ hi), mem_flipAt.2 (Or.inl ⟨hi, fun h => ?_⟩)⟩
        obtain ⟨h, h' | h'⟩ := mem_filter.1 h
        exacts [add_one_ne hN _ h', hij (add_right_cancel h')]
      · exact ⟨fun h => notMem_north hx' (h ▸ hj),
          mem_flipAt.2 (Or.inr (mem_filter.2 ⟨hx', Or.inl rfl⟩))⟩
      · exact ⟨fun h => hij (add_right_cancel h),
          mem_flipAt.2 (Or.inr (mem_filter.2 ⟨hx', Or.inl rfl⟩))⟩
    obtain ⟨h₁, h₂⟩ := key i hi x hx j hj hij y hy
    obtain ⟨-, h₃⟩ := key j hj y hy i hi hij.symm x hx
    simp only [or_comm (b := _ = x)] at h₃
    have hK : flipAt F.north (F.corners.filter fun k => k = x ∨ k = y) ∈ F.members :=
      mem_members.2 ⟨_, filter_subset _ _, rfl⟩
    exact (hS _ hK).1 (hF _ hK) x h₂ y h₃ h₁
  · intro hd S hSF
    refine (hS S hSF).2 fun x hx y hy hxy => ?_
    obtain ⟨K, hK, rfl⟩ := mem_members.1 hSF
    have key : ∀ x ∈ flipAt F.north K, ∃ i ∈ F.north, x ∈ F.place i ∧
        x = if i + 1 ∈ K then i + 1 else i := fun x hx => by
      rcases mem_flipAt.1 hx with ⟨h₁, h₂⟩ | h₁
      · exact ⟨x, h₁, self_mem_place, (ite_eq_right h₂).symm⟩
      · refine ⟨x - 1, sub_one_mem_north (hK h₁), mem_place.2 (Or.inr ?_), ?_⟩
        · exact ⟨by simpa using hK h₁, by simp⟩
        · simp [h₁]
    obtain ⟨i, hi, hxi, hx'⟩ := key x hx
    obtain ⟨j, hj, hyj, hy'⟩ := key y hy
    exact hd i hi j hj (fun h => hxy (by rw [hx', hy', h])) x hxi y hyj

/-- The order of flips in terms of the positions of the northbound edges. -/
theorem le_iff_place : F ≤ G ↔ ∀ j ∈ G.north, ∃ i ∈ F.north, F.place i ⊆ G.place j := by
  have : NeZero (m + n) := ⟨by omega⟩
  constructor
  · rintro h j hj
    obtain ⟨hc, K, hK, -, hF⟩ := le_def.1 h
    by_cases hjK : j + 1 ∈ K
    · have hjG := hK hjK
      refine ⟨j + 1, hF ▸ mem_flipAt.2 (Or.inr hjK), fun x hx => ?_⟩
      rcases mem_place.1 hx with rfl | ⟨h', -⟩
      · exact mem_place.2 (Or.inr ⟨hjG, rfl⟩)
      · exact (add_one_notMem_corners hjG (hc h')).elim
    · refine ⟨j, hF ▸ mem_flipAt.2 (Or.inl ⟨hj, hjK⟩), fun x hx => ?_⟩
      exact mem_place.2 ((mem_place.1 hx).imp_right fun h' => ⟨hc h'.1, h'.2⟩)
  · intro h
    have key : ∀ j ∈ G.north, j ∈ F.north ∨ j + 1 ∈ F.north ∧ j + 1 ∈ G.corners := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := h j hj
      rcases mem_place.1 (hij self_mem_place) with rfl | ⟨h', rfl⟩
      exacts [Or.inl hi, Or.inr ⟨hi, h'⟩]
    have hsub : flipAt G.north (G.corners.filter (· ∈ F.north)) ⊆ F.north := by
      intro e he
      rcases mem_flipAt.1 he with ⟨h₁, h₂⟩ | h₁
      · exact (key e h₁).resolve_right fun h' => h₂ (mem_filter.2 h'.symm)
      · exact (mem_filter.1 h₁).2
    have heq := eq_of_subset_of_card_le hsub (by
      rw [F.card_north, card_of_mem_members (mem_members.2 ⟨_, filter_subset _ _, rfl⟩)])
    refine le_def.2 ⟨fun k hk => ?_, _, filter_subset _ _,
      disjoint_left.2 fun k hk h' => notMem_north h' (mem_filter.1 hk).2, heq.symm⟩
    · have hk₁ := sub_one_mem_north hk
      have hk₂ : k - 1 + 1 = k := by ring
      rw [← heq] at hk₁
      rcases mem_flipAt.1 hk₁ with ⟨h₁, h₂⟩ | h₁
      · obtain ⟨i, hi, hij⟩ := h _ h₁
        rcases mem_place.1 (hij self_mem_place) with rfl | ⟨h', -⟩
        · have := mem_corners_of_mem_place hN
            (hij (mem_place.2 (Or.inr ⟨by rwa [hk₂], rfl⟩)))
          rwa [hk₂] at this
        · rwa [hk₂] at h'
      · obtain ⟨h₁, h₃⟩ := mem_filter.1 h₁
        obtain ⟨i, hi, hij⟩ := h _ (sub_one_mem_north h₁)
        rcases mem_place.1 (hij self_mem_place) with rfl | ⟨h', rfl⟩
        · rw [← heq] at hi
          rcases mem_flipAt.1 hi with ⟨-, h'⟩ | h'
          · exact (h' (mem_filter.2 ⟨by simpa using h₁, by simpa using h₃⟩)).elim
          · exact (notMem_north (mem_filter.1 h').1 (sub_one_mem_north h₁)).elim
        · have h₄ : k ∈ F.place (k - 1 - 1 + 1) :=
            mem_place.2 (Or.inr ⟨by simpa using hk, by ring⟩)
          rcases mem_place.1 (hij h₄) with h₅ | ⟨-, h₅⟩
          · exact (two_ne_zero' hN (by linear_combination h₅)).elim
          · exact (one_ne_zero' hN (by linear_combination h₅)).elim

end Flip

/-! ### The isomorphism -/

variable {m n g : ℕ}

/-- The cell of `Φ_{m,m+n,g}` that belongs to a flip: the collection of the sets of positions of the
northbound edges. -/
def toCircularCell (hN : 3 ≤ m + n) (h : 2 ≤ m ∨ g ≤ m + n) (F : frontComplex m n g) :
    CircularCell m (m + n) g where
  sets := F.1.north.image F.1.place
  card_sets := by rw [card_image_of_injOn Flip.place_injOn, F.1.card_north]
  shape := by
    simp only [forall_mem_image]
    intro i _
    rw [Flip.place]
    split_ifs
    · exact Or.inr ⟨i, i + 1, (circDist_eq_one_iff (by omega)).2 (Or.inl rfl), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
  dist := by
    simp only [forall_mem_image]
    exact fun i hi j hj hij => (Flip.mem_frontComplex_iff_circDist hN h).1 F.2 i hi j hj
      fun h' => hij (h' ▸ rfl)

theorem toCircularCell_le_iff (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n)
    {F G : frontComplex m n g} :
    toCircularCell hN h F ≤ toCircularCell hN h G ↔ F ≤ G := by
  rw [CircularCell.le_iff hg, ← Subtype.coe_le_coe, Flip.le_iff_place hN]
  simp only [toCircularCell, forall_mem_image, exists_mem_image]

theorem toCircularCell_injective (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n) :
    Function.Injective (toCircularCell (n := n) hN h) := by
  have : NeZero (m + n) := ⟨by omega⟩
  intro F G h'
  exact le_antisymm ((toCircularCell_le_iff hN hg h).1 h'.le)
    ((toCircularCell_le_iff hN hg h).1 h'.ge)

theorem toCircularCell_surjective (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n) :
    Function.Surjective (toCircularCell (n := n) hN h) := by
  intro c
  have : NeZero (m + n) := ⟨by omega⟩
  let S : Finset (ZMod (m + n)) := univ.filter fun i => {i} ∈ c.sets ∨ {i, i + 1} ∈ c.sets
  let K : Finset (ZMod (m + n)) := univ.filter fun k => {k - 1, k} ∈ c.sets
  have hS : ∀ {i}, i ∈ S ↔ {i} ∈ c.sets ∨ {i, i + 1} ∈ c.sets := by simp [S]
  have hK : ∀ {k}, k ∈ K ↔ {k - 1, k} ∈ c.sets := by simp [K]
  have hK' : ∀ {i}, i + 1 ∈ K ↔ {i, i + 1} ∈ c.sets := by simp [K]
  have hNW : ∀ k ∈ K, IsNW S k := fun k hk => by
    have hk := hK.1 hk
    refine ⟨hS.2 (Or.inr (by simpa using hk)), fun h' => ?_⟩
    rcases hS.1 h' with h' | h'
    · have := CircularCell.eq_of_mem hg hk h' (x := k) (by simp) (by simp)
      have h₁ : k - 1 ∈ ({k} : Finset (ZMod (m + n))) := this ▸ mem_insert_self _ _
      exact Flip.one_ne_zero' hN (by linear_combination -mem_singleton.1 h₁)
    · have := CircularCell.eq_of_mem hg hk h' (x := k) (by simp) (by simp)
      have h₁ : k - 1 ∈ ({k, k + 1} : Finset (ZMod (m + n))) := this ▸ mem_insert_self _ _
      rcases mem_insert.1 h₁ with h₁ | h₁
      · exact Flip.one_ne_zero' hN (by linear_combination -h₁)
      · exact Flip.two_ne_zero' hN (by linear_combination -mem_singleton.1 h₁)
  let q : ZMod (m + n) → Finset (ZMod (m + n)) := fun i => if i + 1 ∈ K then {i, i + 1} else {i}
  have himage : S.image q = c.sets := by
    ext s
    constructor
    · intro hs
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
      dsimp only [q]
      split_ifs with h'
      · exact hK'.1 h'
      · exact (hS.1 hi).resolve_right (hK'.not.1 h')
    · intro hs
      have key : ∀ i, {i, i + 1} ∈ c.sets → {i, i + 1} ∈ S.image q := fun i hi =>
        mem_image.2 ⟨i, hS.2 (Or.inr hi), ite_eq_left (hK'.2 hi)⟩
      rcases c.shape s hs with ⟨i, rfl⟩ | ⟨x, y, hxy, rfl⟩
      · refine mem_image.2 ⟨i, hS.2 (Or.inl hs), ite_eq_right fun h' => ?_⟩
        have := CircularCell.eq_of_mem hg hs (hK'.1 h') (x := i) (by simp) (by simp)
        have h₁ : i + 1 ∈ ({i} : Finset (ZMod (m + n))) := by rw [this]; simp
        exact Flip.add_one_ne hN i (mem_singleton.1 h₁)
      · rcases (circDist_eq_one_iff (by omega)).1 hxy with rfl | rfl
        · exact key x hs
        · rw [pair_comm] at hs ⊢
          exact key y hs
  have hinj : Set.InjOn q S := by
    intro i hi j hj h'
    have h₁ : i ∈ q j := by
      rw [← show q i = q j from h']
      dsimp only [q]
      split_ifs <;> simp
    dsimp only [q] at h₁
    split_ifs at h₁ with h₂
    · rcases mem_insert.1 h₁ with h₁ | h₁
      · exact h₁
      · rw [← mem_singleton.1 h₁] at h₂
        exact ((hNW i h₂).2 hi).elim
    · exact mem_singleton.1 h₁
  let F : Flip m n := ⟨S, by rw [← card_image_of_injOn hinj, himage, c.card_sets], K, hNW⟩
  have hF : F ∈ frontComplex m n g := by
    refine (Flip.mem_frontComplex_iff_circDist hN h).2 fun i hi j hj hij => ?_
    have key : ∀ i ∈ S, F.place i ∈ c.sets := fun i hi => himage ▸ mem_image_of_mem q hi
    exact c.dist _ (key i hi) _ (key j hj) (Flip.place_injOn.ne hi hj hij)
  exact ⟨⟨F, hF⟩, CircularCell.ext himage⟩

/-- **The complexes `Φ_{m,m+n,g}` and `TF_{m,n,g}` are isomorphic.** Here `m` is the number of
northbound edges and `n` is the number of eastbound edges. -/
noncomputable def circularIso (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n) :
    frontComplex m n g ≃o CircularCell m (m + n) g where
  toEquiv := Equiv.ofBijective (toCircularCell hN h)
    ⟨toCircularCell_injective hN hg h, toCircularCell_surjective hN hg h⟩
  map_rel_iff' := toCircularCell_le_iff hN hg h

/-- The isomorphism assigns to a flip the collection of the sets of positions of its northbound
edges. -/
theorem circularIso_sets (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n)
    (F : frontComplex m n g) : (circularIso hN hg h F).sets = F.1.north.image F.1.place := rfl

/-- The isomorphism preserves the dimension. -/
theorem dim_circularIso (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n)
    (F : frontComplex m n g) : (circularIso hN hg h F).dim = F.1.dim := by
  rw [CircularCell.dim, circularIso_sets, filter_image, card_image_of_injOn
    (Flip.place_injOn.mono (coe_subset.2 (filter_subset _ _))), Flip.dim]
  refine card_bij (fun i _ => i + 1) (fun i hi => ?_) (fun _ _ _ _ => add_right_cancel)
    fun k hk => ⟨k - 1, mem_filter.2 ⟨Flip.sub_one_mem_north hk, ?_⟩, by ring⟩
  · have := (mem_filter.1 hi).2
    rw [Flip.card_place hN] at this
    by_contra h'
    rw [ite_eq_right h'] at this
    omega
  · rw [Flip.card_place hN, ite_eq_left (by simpa using hk)]

/-- For `m = 1` the horizontal leg of a front has length `n + 1`, and so there is no front whose
horizontal legs have length at least `g > n + 1`. -/
theorem isEmpty_frontComplex_one (hg : 1 + n < g) : IsEmpty (frontComplex 1 n g) := by
  refine ⟨fun F => ?_⟩
  have h := F.2 F.1.north (Flip.mem_members.2 ⟨∅, empty_subset _, flipAt_empty _⟩)
  obtain ⟨e, he⟩ := card_pos.1 (F.1.card_north.symm ▸ one_pos)
  exact hasLegs_iff.1 h e he (1 + n) (by omega) hg (by rwa [ZMod.natCast_self, add_zero])

/-- Each point of the circular `N`-set is a vertex of `Φ_{1,N,g}`, for every `g`. -/
theorem nonempty_circularCell_one (N g : ℕ) : Nonempty (CircularCell 1 N g) :=
  ⟨⟨{{0}}, rfl, fun _ hs => Or.inl ⟨0, mem_singleton.1 hs⟩, fun _ hs _ ht hst =>
    (hst ((mem_singleton.1 hs).trans (mem_singleton.1 ht).symm)).elim⟩⟩

end TopComb.TorusFront
