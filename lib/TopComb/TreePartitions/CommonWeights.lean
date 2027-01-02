module

public import TopComb.TreePartitions.RootedOrder
public import TopComb.FairDivision.KKM
public import Mathlib.Order.Extension.Linear
public import Mathlib.Topology.Order.LocalExtr

/-!
# Common weights for orientations of a tree

Let `V` be a rooted tree with the root `r`, as an order (`IsTreeOrder`); the edges are the elements
other than `r`. An orientation of the edges is given by the set `up` of the edges that are directed
towards the root. For nonnegative weights `w` on the edges, `awayCost w up y` is the total weight of
the edges that point away from `y`.

* `IsTreeOrder.exists_common_weights`: for `L` orientations of a tree with `L + 1` vertices there
  are weights `w` with sum `1` and different vertices `β 1, …, β L` such that `β c` minimizes the
  cost for the orientation `c`.
* `IsTreeOrder.awayCost_congr`, `IsTreeOrder.not_up_top`, `IsTreeOrder.up_branch`: if `F` is the set
  of edges of positive weight, then the cost is constant on the parts given by `F`, and all edges of
  `F` at a part of minimizers are directed towards this part.

The proof applies the colorful KKM theorem of Gale to the simplex of weights. A vertex `y` and a
set `J` of edges have a label in `J`: the first edge of `J` on the way from `y` to the root, or
the largest element of `J` in a linear extension of the order if there is no such edge. If the
weights converge and the support shrinks from `J` to `F`, then the labels of the vertices of a
part `Z` given by `F` are edges inside `Z` or one edge at `Z` that depends only on `Z`
(`IsTreeOrder.label_compatible`). So at most `|Z|` labels belong to `Z`.

## References

* M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
  theorem for trees and connected maximin share allocations of chores*, arXiv:2609.38628,
  Section 4.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} [PartialOrder V] {F J : Finset V} {r x x' y z f : V}

/-! ### Labels -/

/-- The edge `x` is the **label** of the vertex `y` for the set `J` of edges: it is the least
element of `J` above `y`, or the largest element of `J` in a linear extension of the order if no
element of `J` lies above `y`. -/
def IsLabel (J : Finset V) (y x : V) : Prop :=
  x ∈ J ∧ ((y ≤ x ∧ ∀ f ∈ J, y ≤ f → x ≤ f) ∨
    ((∀ f ∈ J, ¬ y ≤ f) ∧ ∀ f ∈ J, toLinearExtension f ≤ toLinearExtension x))

theorem IsTreeOrder.exists_isLabel (hV : IsTreeOrder V) (hJ : J.Nonempty) (y : V) :
    ∃ x, IsLabel J y x := by
  by_cases h : ∃ f ∈ J, y ≤ f
  · obtain ⟨f, hf, hyf, hmin⟩ := hV.exists_least h
    exact ⟨f, hf, .inl ⟨hyf, hmin⟩⟩
  · push Not at h
    obtain ⟨f, hf, hmax⟩ := J.exists_max_image (fun f => toLinearExtension f) hJ
    exact ⟨f, hf, .inr ⟨h, hmax⟩⟩

theorem toLinearExtension_injective : Function.Injective (toLinearExtension : V → _) :=
  fun _ _ h => h

/-- **Labels are compatible with coarsening.** Let `F ⊆ J` and let `x` be the label of `y` for
`J`. Then `x` is an edge inside the part of `y` given by `F`, or the top of this part, or the part
contains the root and `x` is the largest element of `F`. -/
theorem IsTreeOrder.label_compatible (hV : IsTreeOrder V) (hFJ : F ⊆ J) (h : IsLabel J y x) :
    (x ∉ F ∧ partTop F r x = partTop F r y) ∨ (x ∈ F ∧ x = partTop F r y) ∨
      (partTop F r y = r ∧ x ∈ F ∧ ∀ f ∈ F, toLinearExtension f ≤ toLinearExtension x) := by
  obtain ⟨hxJ, h | h⟩ := h
  · rcases hV.partTop_cases F r y with h' | h'
    · by_cases hxF : x ∈ F
      · exact .inr (.inl ⟨hxF, (h.2 _ (hFJ h'.1) h'.2.1).antisymm (h'.2.2 x hxF h.1)⟩)
      · exact .inl ⟨hxF, partTop_eq_of_least h'.1 (h.2 _ (hFJ h'.1) h'.2.1) fun g hg hxg =>
          h'.2.2 g hg (h.1.trans hxg)⟩
    · refine .inl ⟨fun hxF => h'.1 x hxF h.1, ?_⟩
      rw [h'.2]
      exact partTop_eq_root fun f hf hxf => h'.1 f hf (h.1.trans hxf)
  · have hy : partTop F r y = r := partTop_eq_root fun f hf => h.1 f (hFJ hf)
    by_cases hxF : x ∈ F
    · exact .inr (.inr ⟨hy, hxF, fun f hf => h.2 f (hFJ hf)⟩)
    · refine .inl ⟨hxF, ?_⟩
      rw [hy]
      refine partTop_eq_root fun f hf hxf => hxF ?_
      have := (toLinearExtension.monotone hxf).antisymm (h.2 f (hFJ hf))
      rwa [toLinearExtension_injective this]

/-- The vertex of the part of `y` given by `F` that is assigned to the label `x` of `y`. -/
def slot (F : Finset V) (r y x : V) : V :=
  if x ∈ F then partTop F r y else x

theorem IsTreeOrder.partTop_slot (hV : IsTreeOrder V) (hFJ : F ⊆ J) (hF : ∀ f ∈ F, f ≤ r)
    (h : IsLabel J y x) : partTop F r (slot F r y x) = partTop F r y := by
  rw [slot]
  split_ifs with hx
  · exact hV.partTop_self hF hV.partTop_mem_insert
  · rcases hV.label_compatible hFJ h with h | h | h
    exacts [h.2, absurd h.1 hx, absurd h.2.1 hx]

/-- Different labels are assigned to different vertices. -/
theorem IsTreeOrder.slot_injective (hV : IsTreeOrder V) {J' : Finset V} {y' : V} (hr : r ∉ J)
    (hr' : r ∉ J') (hFJ : F ⊆ J) (hFJ' : F ⊆ J') (h : IsLabel J y x) (h' : IsLabel J' y' x')
    (hs : slot F r y x = slot F r y' x') : x = x' := by
  have hmem : ∀ {y : V}, partTop F r y ∈ insert r F := hV.partTop_mem_insert
  rw [slot, slot] at hs
  split_ifs at hs with h1 h2 h2
  · rcases hV.label_compatible hFJ h with h3 | h3 | h3
    · exact absurd h1 h3.1
    · rcases hV.label_compatible hFJ' h' with h4 | h4 | h4
      · exact absurd h2 h4.1
      · rw [h3.2, hs, ← h4.2]
      · exact absurd (hFJ (h3.2.trans (hs.trans h4.1) ▸ h3.1)) hr
    · rcases hV.label_compatible hFJ' h' with h4 | h4 | h4
      · exact absurd h2 h4.1
      · exact absurd (hFJ' (h4.2.trans (hs.symm.trans h3.1) ▸ h4.1)) hr'
      · exact toLinearExtension_injective ((h4.2.2 x h1).antisymm (h3.2.2 x' h2))
  · have h3 : x' ∈ insert r F := hs ▸ hmem
    rcases mem_insert.1 h3 with h3 | h3
    exacts [absurd (h3 ▸ h'.1) hr', absurd h3 h2]
  · have h3 : x ∈ insert r F := hs ▸ hmem
    rcases mem_insert.1 h3 with h3 | h3
    exacts [absurd (h3 ▸ h.1) hr, absurd h3 h1]
  · exact hs

/-! ### The cost of a vertex -/

variable [Fintype V] {w : V → ℝ} {up : V → Prop}

/-- **The weight of the edges that point away from `y`.** The edge `f` is directed towards the
root if `up f`; it points away from `y` if its tail is on the side of `y`. -/
def awayCost (w : V → ℝ) (up : V → Prop) (y : V) : ℝ :=
  ∑ f, if up f ↔ y ≤ f then w f else 0

/-- The cost depends only on the sides of the edges of positive weight. -/
theorem IsTreeOrder.awayCost_congr (hV : IsTreeOrder V) (hr : ∀ x, x ≤ r)
    (h : partTop (univ.filter fun f => w f ≠ 0) r y = partTop (univ.filter fun f => w f ≠ 0) r z) :
    awayCost w up y = awayCost w up z := by
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : w f = 0
  · simp [hf]
  · have hf' : f ∈ univ.filter fun f => w f ≠ 0 := mem_filter.2 ⟨mem_univ f, hf⟩
    rw [← hV.partTop_le_iff (hr y) hf', h, hV.partTop_le_iff (hr z) hf']

/-- Two vertices that are separated by the edge `f` only. -/
theorem awayCost_eq_add (h : ∀ g, w g ≠ 0 → g ≠ f → (y ≤ g ↔ z ≤ g)) (hy : up f ↔ y ≤ f)
    (hz : ¬ (up f ↔ z ≤ f)) : awayCost w up y = awayCost w up z + w f := by
  rw [awayCost, awayCost, ← add_sum_erase _ _ (mem_univ f), ← add_sum_erase univ _ (mem_univ f),
    ite_eq_left hy, ite_eq_right hz, zero_add, add_comm]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  by_cases hg0 : w g = 0
  · simp [hg0]
  · rw [h g hg0 (ne_of_mem_erase hg)]

/-- If the vertices of a part given by the edges of positive weight minimize the cost, then the edge
above this part is directed towards the part. -/
theorem IsTreeOrder.not_up_top (hV : IsTreeOrder V) (hr : ∀ x, x ≤ r) (hw : ∀ f, 0 ≤ w f)
    (hwr : w r = 0) (hy : ∀ z, awayCost w up y ≤ awayCost w up z)
    (ht : w (partTop (univ.filter fun f => w f ≠ 0) r y) ≠ 0) :
    ¬ up (partTop (univ.filter fun f => w f ≠ 0) r y) := by
  set F := univ.filter fun f => w f ≠ 0
  have hF : ∀ {f}, f ∈ F ↔ w f ≠ 0 := by simp [F]
  intro hup
  set t := partTop F r y with htdef
  have htF : t ∈ F := hF.2 ht
  have hyt : y ≤ t := hV.le_partTop (hr y)
  have htr : t < r := lt_of_le_of_ne (hr t) fun h => ht (h ▸ hwr)
  -- the parent of `t`
  obtain ⟨p, hp, hmin⟩ := (univ.filter fun p => t < p).exists_minimal
    ⟨r, mem_filter.2 ⟨mem_univ r, htr⟩⟩
  have hp : t < p := (mem_filter.1 hp).2
  have hle : ∀ g, t < g → p ≤ g := fun g hg => by
    rcases hV hp.le hg.le with h | h
    exacts [h, hmin (mem_filter.2 ⟨mem_univ g, hg⟩) h]
  have h := awayCost_eq_add (w := w) (up := up) (y := y) (z := p) (f := t) (fun g hg hgt =>
    ⟨fun h => hle g (lt_of_le_of_ne ((hV.partTop_le_iff (hr y) (hF.2 hg)).2 h) hgt.symm),
      fun h => hyt.trans (hp.le.trans h)⟩) (by simp [hup, hyt]) (by simp [hup, hp.not_ge])
  have := hy p
  have := lt_of_le_of_ne (hw t) ht.symm
  linarith

/-- If the vertices of a part given by the edges of positive weight minimize the cost, then the
edges below this part are directed towards the part. -/
theorem IsTreeOrder.up_branch (hV : IsTreeOrder V) (hr : ∀ x, x ≤ r) (hw : ∀ f, 0 ≤ w f)
    (hy : ∀ z, awayCost w up y ≤ awayCost w up z)
    (hf : f ∈ branches (univ.filter fun f => w f ≠ 0)
      (partTop (univ.filter fun f => w f ≠ 0) r y)) :
    up f := by
  set F := univ.filter fun f => w f ≠ 0
  have hF : ∀ {f}, f ∈ F ↔ w f ≠ 0 := by simp [F]
  obtain ⟨hfF, hft, hmin⟩ := mem_branches.1 hf
  by_contra hup
  have hyf : ¬ y ≤ f := fun h => hft.not_ge ((hV.partTop_le_iff (hr y) hfF).2 h)
  have h := awayCost_eq_add (w := w) (up := up) (y := y) (z := f) (f := f) (fun g hg hgf => by
    rw [← hV.partTop_le_iff (hr y) (hF.2 hg)]
    exact ⟨hft.le.trans, fun h => hmin g (hF.2 hg) (lt_of_le_of_ne h hgf.symm)⟩)
    (by simp [hup, hyf]) (by simp [hup])
  have := hy f
  have := lt_of_le_of_ne (hw f) (hF.1 hfF).symm
  linarith

/-! ### The theorem -/

/-- **Common weights.** For `L ≥ 1` orientations of a tree with `L + 1` vertices there are weights
with sum `1` on the edges and different vertices `β c` such that `β c` has the least cost for the
orientation `c`. -/
theorem IsTreeOrder.exists_common_weights (hV : IsTreeOrder V) (hr : ∀ x, x ≤ r) {L : ℕ}
    (hL : 1 ≤ L) (hcard : Fintype.card V = L + 1) (up : Fin L → V → Prop) :
    ∃ w : V → ℝ, (∀ f, 0 ≤ w f) ∧ w r = 0 ∧ ∑ f, w f = 1 ∧
      ∃ β : Fin L → V, Function.Injective β ∧
        ∀ c z, awayCost w (up c) (β c) ≤ awayCost w (up c) z := by
  obtain ⟨d, rfl⟩ : ∃ d, L = d + 1 := ⟨L - 1, by omega⟩
  have e : {f : V // f ≠ r} ≃ Fin (d + 1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, hcard, Fintype.card_subtype_eq]; rfl)
  -- a point of the simplex gives weights on the edges
  let W : (Fin (d + 1) → ℝ) → V → ℝ := fun x f => if h : f = r then 0 else x (e ⟨f, h⟩)
  have hWr : ∀ x, W x r = 0 := fun x => by simp [W]
  have hWe : ∀ x j, W x (e.symm j) = x j := fun x j => by
    simp only [W, (e.symm j).2, dite_false]
    exact congrArg x (e.apply_symm_apply j)
  have hWcont : ∀ f, Continuous fun x => W x f := fun f => by
    by_cases h : f = r
    · simp only [W, h, dite_true]; exact continuous_const
    · simp only [W, h, dite_false]; exact continuous_apply _
  have hW0 : ∀ x ∈ simplex (Fin (d + 1)), ∀ f, 0 ≤ W x f := fun x hx f => by
    by_cases h : f = r
    · rw [h, hWr]
    · simp only [W, h, dite_false]; exact hx.1 _
  have hWsum : ∀ x ∈ simplex (Fin (d + 1)), ∑ f, W x f = 1 := fun x hx => by
    rw [← hx.2, ← Fintype.sum_subtype_add_sum_subtype (fun f => f ≠ r), ← e.symm.sum_comp]
    rw [Fintype.sum_eq_zero (fun i : {f : V // ¬ f ≠ r} => W x i) fun i => by
      rw [not_not.1 i.2, hWr], add_zero]
    exact sum_congr rfl fun j _ => hWe x j
  have hcost : ∀ c y, Continuous fun x => awayCost (W x) (up c) y := fun c y => by
    refine continuous_finsetSum _ fun f _ => ?_
    split_ifs
    exacts [hWcont f, continuous_const]
  -- the closed covers
  let C : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ) := fun c j =>
    ⋃ (J : Finset V) (y : V) (_ : r ∉ J ∧ IsLabel J y (e.symm j)),
      {x | (∀ f ∉ J, W x f = 0) ∧ ∀ z, awayCost (W x) (up c) y ≤ awayCost (W x) (up c) z}
  have hC : ∀ c, IsKKMCover (C c) := fun c => by
    refine (isKKMCover_iff _).2 ⟨fun j => ?_, fun x hx => ?_⟩
    · refine isClosed_iUnion_of_finite fun J => isClosed_iUnion_of_finite fun y =>
        isClosed_iUnion_of_finite fun _ => ?_
      rw [Set.ofPred_and]
      refine IsClosed.inter ?_ ?_
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun f => isClosed_iInter fun _ =>
          isClosed_eq (hWcont f) continuous_const
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun z => isClosed_le (hcost c y) (hcost c z)
    · obtain ⟨y, -, hy⟩ :=
        (univ : Finset V).exists_min_image (awayCost (W x) (up c)) ⟨r, mem_univ r⟩
      have hJ : (univ.filter fun f => W x f ≠ 0).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
        have := hWsum x hx
        rw [sum_eq_zero fun f hf => not_not.1 (h hf)] at this
        exact zero_ne_one this
      obtain ⟨f, hf⟩ := hV.exists_isLabel hJ y
      have hf0 : W x f ≠ 0 := (mem_filter.1 hf.1).2
      have hfr : f ≠ r := fun h => hf0 (h ▸ hWr x)
      refine ⟨e ⟨f, hfr⟩, ?_, ?_⟩
      · simp only [C, Set.mem_iUnion]
        refine ⟨univ.filter fun f => W x f ≠ 0, y, ⟨by simp [hWr], ?_⟩, ?_,
          fun z => hy z (mem_univ z)⟩
        · rwa [e.symm_apply_apply]
        · intro f hf
          simpa using hf
      · refine lt_of_le_of_ne (hx.1 _) fun h => hf0 ?_
        simp only [W, hfr, dite_false]
        exact h.symm
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm C hC
  have hτ' : ∀ c, ∃ (J : Finset V) (y : V), (r ∉ J ∧ IsLabel J y (e.symm (τ c))) ∧
      (∀ f ∉ J, W x f = 0) ∧ ∀ z, awayCost (W x) (up c) y ≤ awayCost (W x) (up c) z := fun c => by
    have := hτ c
    simp only [C, Set.mem_iUnion] at this
    obtain ⟨J, y, h, h'⟩ := this
    exact ⟨J, y, h, h'⟩
  choose J y hJ hsupp hmin using hτ'
  let F := univ.filter fun f => W x f ≠ 0
  have hFJ : ∀ c, F ⊆ J c := fun c f hf => by
    by_contra h
    exact (mem_filter.1 hf).2 (hsupp c f h)
  refine ⟨W x, hW0 x hx, hWr x, hWsum x hx, fun c => slot F r (y c) (e.symm (τ c)),
    fun c c' h => ?_,
    fun c z => ?_⟩
  · have := hV.slot_injective (hJ c).1 (hJ c').1 (hFJ c) (hFJ c') (hJ c).2 (hJ c').2 h
    exact τ.injective (e.symm.injective (Subtype.ext this))
  · rw [hV.awayCost_congr hr (hV.partTop_slot (hFJ c) (fun f _ => hr f) (hJ c).2)]
    exact hmin c z

end TopComb.TreePartitions
