module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation

/-!
# Roots of induced subgraphs and the deletion of a vertex

Let `F` be a graph on `Y` and let `s` be a finite set of vertices. A root set of the induced
subgraph `F[s]` contains exactly one vertex of every connected component. When a vertex `x` is
deleted, the roots different from `x` and one neighbor of `x` in every component without a root form
a root set of `F[s - x]` (Section 3 of arXiv:2611.41670).

* `TopComb.TverbergGraphs.Linked`: two vertices are joined by a path in `F[s]`;
* `TopComb.TverbergGraphs.IsRootSet`: root sets;
* `TopComb.TverbergGraphs.IsRootSet.exists_erase`: root sets after the deletion of a vertex;
* `TopComb.TverbergGraphs.IsRootSet.erase_of_linked`: if the neighbors of `x` remain connected, no
  additional root is needed;
* `TopComb.TverbergGraphs.colorBound` and `TopComb.TverbergGraphs.colorBound_erase_le`: the numbers
  `2 deg(w) + χ(w)` and statement (O) in the proof of Theorem 3.3.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergGraphs

variable {Y : Type*} {F : SimpleGraph Y} {s : Finset Y}

/-! ### Paths in induced subgraphs -/

/-- The vertices `x` and `y` are equal or joined by a path in the subgraph of `F` induced on `s`. -/
def Linked (F : SimpleGraph Y) (s : Finset Y) : Y → Y → Prop :=
  Relation.ReflTransGen fun x y => x ∈ s ∧ y ∈ s ∧ F.Adj x y

theorem Linked.refl (x : Y) : Linked F s x x := Relation.ReflTransGen.refl

theorem Linked.trans {x y z : Y} (h : Linked F s x y) (h' : Linked F s y z) : Linked F s x z :=
  Relation.ReflTransGen.trans h h'

theorem Linked.symm {x y : Y} (h : Linked F s x y) : Linked F s y x := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .trans (.single ⟨h.2.1, h.1, h.2.2.symm⟩) ih

theorem Linked.of_adj {x y : Y} (hx : x ∈ s) (hy : y ∈ s) (h : F.Adj x y) : Linked F s x y :=
  Relation.ReflTransGen.single ⟨hx, hy, h⟩

theorem Linked.mono {t : Finset Y} (hst : s ⊆ t) {x y : Y} (h : Linked F s x y) : Linked F t x y :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hst h.1, hst h.2.1, h.2.2⟩) _ _ h

variable [DecidableEq Y]

/-- After the deletion of `x` a vertex `a` is linked to every vertex of its component or to a
neighbor of `x`. -/
theorem Linked.erase_or {x a b : Y} (h : Linked F s a b) (ha : a ≠ x) :
    (b ≠ x ∧ Linked F (s.erase x) a b) ∨
      ∃ c ∈ s.erase x, F.Adj x c ∧ Linked F (s.erase x) a c := by
  induction h with
  | refl => exact .inl ⟨ha, .refl _⟩
  | @tail b c _ h ih =>
    rcases ih with ⟨hb, ih⟩ | ih
    · have hb' := mem_erase.2 ⟨hb, h.1⟩
      by_cases hc : c = x
      · exact .inr ⟨b, hb', hc ▸ h.2.2.symm, ih⟩
      · exact .inl ⟨hc, ih.trans (.of_adj hb' (mem_erase.2 ⟨hc, h.2.1⟩) h.2.2)⟩
    · exact .inr ih

/-- If the neighbors of `x` are linked to each other after the deletion of `x`, the other vertices
of the component of `x` remain linked. -/
theorem Linked.erase_of_linked {x a b : Y} (h : Linked F s a b) (ha : a ≠ x) (hb : b ≠ x)
    (hx : ∀ y ∈ s.erase x, ∀ z ∈ s.erase x, F.Adj x y → F.Adj x z → Linked F (s.erase x) y z) :
    Linked F (s.erase x) a b := by
  rcases h.erase_or ha with ⟨-, h1⟩ | ⟨c, hc, hxc, h1⟩
  · exact h1
  · rcases h.symm.erase_or hb with ⟨-, h2⟩ | ⟨c', hc', hxc', h2⟩
    · exact h2.symm
    · exact h1.trans ((hx c hc c' hc' hxc hxc').trans h2.symm)

/-! ### Root sets -/

/-- A **root set** of the subgraph of `F` induced on `s`: a subset of `s` that contains exactly one
vertex of every connected component. -/
structure IsRootSet (F : SimpleGraph Y) (s ρ : Finset Y) : Prop where
  subset : ρ ⊆ s
  exists_linked : ∀ v ∈ s, ∃ x ∈ ρ, Linked F s x v
  eq_of_linked : ∀ x ∈ ρ, ∀ y ∈ ρ, Linked F s x y → x = y

variable {ρ : Finset Y}

/-- **Additional roots.** After the deletion of `x` there is a root set that consists of roots and
of neighbors of `x`. -/
theorem IsRootSet.exists_erase (h : IsRootSet F s ρ) (x : Y) :
    ∃ ρ', IsRootSet F (s.erase x) ρ' ∧ ∀ y ∈ ρ', y ∈ ρ ∨ F.Adj x y := by
  classical
  let A : Finset Y := {a ∈ s.erase x | a ∈ ρ ∨ F.Adj x a}
  let P : Finset (Finset Y) :=
    {B ∈ A.powerset | ∀ a ∈ B, ∀ b ∈ B, Linked F (s.erase x) a b → a = b}
  obtain ⟨B, hB, hmax⟩ := P.exists_max_image card ⟨∅, by simp [P]⟩
  obtain ⟨hBA, hBu⟩ := mem_filter.1 hB
  rw [mem_powerset] at hBA
  have hA (a) (ha : a ∈ A) : ∃ b ∈ B, Linked F (s.erase x) b a := by
    by_contra! hno
    have haB : a ∉ B := fun h => hno a h (.refl a)
    have h1 := hmax (insert a B) (mem_filter.2
      ⟨mem_powerset.2 (insert_subset ha hBA), fun b hb c hc hbc => by
        rcases mem_insert.1 hb with rfl | hb <;> rcases mem_insert.1 hc with rfl | hc
        · rfl
        · exact absurd hbc.symm (hno c ‹_›)
        · exact absurd hbc (hno b ‹_›)
        · exact hBu b hb c hc hbc⟩)
    rw [card_insert_of_notMem haB] at h1
    omega
  refine ⟨B, ⟨hBA.trans (filter_subset _ _), fun v hv => ?_, hBu⟩,
    fun y hy => (mem_filter.1 (hBA hy)).2⟩
  obtain ⟨hvx, hvs⟩ := mem_erase.1 hv
  obtain ⟨r, hr, hrv⟩ := h.exists_linked v hvs
  obtain ⟨a, ha, hav⟩ : ∃ a ∈ A, Linked F (s.erase x) v a := by
    rcases hrv.symm.erase_or hvx with ⟨hrx, h1⟩ | ⟨c, hc, hxc, h1⟩
    · exact ⟨r, mem_filter.2 ⟨mem_erase.2 ⟨hrx, h.subset hr⟩, .inl hr⟩, h1⟩
    · exact ⟨c, mem_filter.2 ⟨hc, .inr hxc⟩, h1⟩
  obtain ⟨b, hb, hba⟩ := hA a ha
  exact ⟨b, hb, hba.trans hav.symm⟩

/-- If `x` is not a root and its neighbors remain linked after the deletion of `x`, the root set
does not change. -/
theorem IsRootSet.erase_of_linked (h : IsRootSet F s ρ) {x : Y} (hxρ : x ∉ ρ)
    (hx : ∀ y ∈ s.erase x, ∀ z ∈ s.erase x, F.Adj x y → F.Adj x z → Linked F (s.erase x) y z) :
    IsRootSet F (s.erase x) ρ := by
  refine ⟨fun y hy => mem_erase.2 ⟨fun h => hxρ (h ▸ hy), h.subset hy⟩, fun v hv => ?_,
    fun y hy z hz hyz => h.eq_of_linked y hy z hz (hyz.mono (erase_subset _ _))⟩
  obtain ⟨hvx, hvs⟩ := mem_erase.1 hv
  obtain ⟨r, hr, hrv⟩ := h.exists_linked v hvs
  exact ⟨r, hr, hrv.erase_of_linked (fun h => hxρ (h ▸ hr)) hvx hx⟩

/-- If `x` has no neighbors in `s`, it is removed from the root set. -/
theorem IsRootSet.erase_of_forall_not_adj (h : IsRootSet F s ρ) {x : Y}
    (hx : ∀ y ∈ s, ¬F.Adj x y) : IsRootSet F (s.erase x) (ρ.erase x) := by
  refine ⟨erase_subset_erase x h.subset, fun v hv => ?_, fun y hy z hz hyz =>
    h.eq_of_linked y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) (hyz.mono (erase_subset _ _))⟩
  obtain ⟨hvx, hvs⟩ := mem_erase.1 hv
  obtain ⟨r, hr, hrv⟩ := h.exists_linked v hvs
  rcases hrv.symm.erase_or hvx with ⟨hrx, h1⟩ | ⟨c, hc, hxc, -⟩
  · exact ⟨r, mem_erase.2 ⟨hrx, hr⟩, h1.symm⟩
  · exact absurd hxc (hx c (mem_of_mem_erase hc))

omit [DecidableEq Y] in
/-- An isolated vertex is a root. -/
theorem IsRootSet.mem_of_forall_not_adj (h : IsRootSet F s ρ) {x : Y} (hxs : x ∈ s)
    (hx : ∀ y ∈ s, ¬F.Adj x y) : x ∈ ρ := by
  obtain ⟨r, hr, hrx⟩ := h.exists_linked x hxs
  rcases Relation.ReflTransGen.cases_tail hrx with h | ⟨c, -, hc⟩
  · exact h ▸ hr
  · exact absurd hc.2.2.symm (hx c hc.1)

/-! ### The numbers of colors -/

/-- The degree of `w` in the subgraph of `F` induced on `s`. -/
def degreeIn (F : SimpleGraph Y) (s : Finset Y) (w : Y) : ℕ :=
  open scoped Classical in #{y ∈ s | F.Adj w y}

/-- The number `φ(w) = 2 deg(w) + χ(w)` for the subgraph of `F` induced on `s`, where `χ(w) = 1` if
`w` is a root or satisfies the condition `T s w`, and `χ(w) = 0` otherwise. In Theorem 3.3 of
arXiv:2611.41670 the condition is that `w` lies on an induced cycle of length at least four. -/
def colorBound (F : SimpleGraph Y) (T : Finset Y → Y → Prop) (s ρ : Finset Y) (w : Y) : ℕ :=
  open scoped Classical in 2 * degreeIn F s w + if w ∈ ρ ∨ T s w then 1 else 0

theorem degreeIn_erase_of_adj {x y : Y} (hx : x ∈ s) (h : F.Adj x y) :
    degreeIn F (s.erase x) y + 1 = degreeIn F s y := by
  classical
  have hmem : x ∈ ({z ∈ s | F.Adj y z} : Finset Y) := mem_filter.2 ⟨hx, h.symm⟩
  rw [degreeIn, degreeIn, filter_erase]
  exact card_erase_add_one hmem

theorem degreeIn_erase_of_not_adj {x y : Y} (h : ¬F.Adj x y) :
    degreeIn F (s.erase x) y = degreeIn F s y := by
  classical
  rw [degreeIn, degreeIn, filter_erase, erase_eq_of_notMem]
  exact fun h' => h (mem_filter.1 h').2.symm

variable {T : Finset Y → Y → Prop} {ρ' : Finset Y} {x y : Y}

/-- **Statement (O)** in the proof of Theorem 3.3 of arXiv:2611.41670: after the deletion of `x` the
number `φ` drops by at least one at the neighbors of `x`, and by at least two at those that do not
become roots. At the other vertices it does not increase. -/
theorem colorBound_erase_le (hT : ∀ s t w, s ⊆ t → T s w → T t w) (hx : x ∈ s)
    (hρ' : ∀ y ∈ ρ', y ∈ ρ ∨ F.Adj x y) :
    (¬F.Adj x y → colorBound F T (s.erase x) ρ' y ≤ colorBound F T s ρ y) ∧
    (F.Adj x y → colorBound F T (s.erase x) ρ' y + 1 ≤ colorBound F T s ρ y) ∧
    (F.Adj x y → (y ∈ ρ' → y ∈ ρ) →
      colorBound F T (s.erase x) ρ' y + 2 ≤ colorBound F T s ρ y) := by
  classical
  have hle (h : y ∈ ρ' → y ∈ ρ) :
      (if y ∈ ρ' ∨ T (s.erase x) y then 1 else 0) ≤ if y ∈ ρ ∨ T s y then 1 else 0 := by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.imp h (hT _ _ _ (erase_subset _ _))) h2
    · exact Nat.zero_le _
    · exact le_rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [colorBound, colorBound, degreeIn_erase_of_not_adj h]
    have := hle fun h1 => (hρ' y h1).resolve_right h
    omega
  · rw [colorBound, colorBound, ← degreeIn_erase_of_adj hx h]
    split_ifs <;> omega
  · rw [colorBound, colorBound, ← degreeIn_erase_of_adj hx h]
    have := hle h'
    omega

end TopComb.TverbergGraphs
