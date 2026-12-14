module

public import TopComb.Nerve.Circular.Clique
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective

import Mathlib.Data.Finset.Sort

/-!
# Finite circular arcs and their nerves

The nerve of a family of discrete circular intervals has an intersection witness at the opening
endpoint of one of its arcs. Restriction to the opening endpoints consequently preserves the
nerve. Increasing maps of finite cycles preserve the order of points measured from any base point.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast

namespace NerveArcs

variable {ι : Type*} {m n : ℕ}

/-- Vertex `i` is dominated by the distinct vertex `j` when adjoining `j` preserves every face
containing `i`. -/
def Dominated (K : AbstractSimplicialComplex ι) (i j : ι) : Prop := by
  classical
  exact i ≠ j ∧ ∀ s ∈ K, i ∈ s → insert j s ∈ K

/-- A complex is minimal when none of its vertices is dominated, as in Section 2 of
arXiv:1410.4336. -/
def IsMinimal (K : AbstractSimplicialComplex ι) : Prop := ∀ i j, ¬Dominated K i j

/-- The nerve of a finite family of intervals in a finite cycle. -/
def discreteNerve [NeZero m] (a : ι → Fin m) (k : ι → ℕ) :
    AbstractSimplicialComplex ι :=
  nerve (fun i => (cyclicInterval m (a i) (k i) : Set (Fin m)))
    (fun i => ⟨a i, mem_cyclicInterval_self _ _⟩)

theorem mem_discreteNerve [NeZero m] {a : ι → Fin m} {k : ι → ℕ} {s : Finset ι} :
    s ∈ discreteNerve a k ↔
      s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ cyclicInterval m (a i) (k i) := by
  change (s.Nonempty ∧ (⋂ i ∈ s, (cyclicInterval m (a i) (k i) : Set (Fin m))).Nonempty) ↔ _
  simp only [Set.Nonempty, Set.mem_iInter₂, Finset.mem_coe]

theorem cyclicInterval_mono [NeZero m] (a : Fin m) {k l : ℕ} (h : k ≤ l) :
    cyclicInterval m a k ⊆ cyclicInterval m a l := by
  intro x hx
  rw [mem_cyclicInterval_iff_val_sub] at hx ⊢
  exact hx.trans h

/-- Containment of arcs implies domination of the corresponding vertices. -/
theorem dominated_discreteNerve_of_subset [NeZero m] {a : ι → Fin m} {k : ι → ℕ}
    {i j : ι} (hij : i ≠ j)
    (h : cyclicInterval m (a i) (k i) ⊆ cyclicInterval m (a j) (k j)) :
    Dominated (discreteNerve a k) i j := by
  classical
  refine ⟨hij, fun s hs hi => ?_⟩
  obtain ⟨-, x, hx⟩ := mem_discreteNerve.mp hs
  refine mem_discreteNerve.mpr ⟨Finset.insert_nonempty _ _, x, ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact h (hx i hi)
  · exact hx v hv

/-- A minimal arc nerve has distinct opening endpoints. -/
theorem injective_start_of_minimal [NeZero m] {a : ι → Fin m} {k : ι → ℕ}
    (hmin : IsMinimal (discreteNerve a k)) : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases le_total (k i) (k j) with h | h
  · exact hmin i j (dominated_discreteNerve_of_subset hne
      (hij ▸ cyclicInterval_mono (a i) h))
  · exact hmin j i (dominated_discreteNerve_of_subset (Ne.symm hne)
      (hij ▸ cyclicInterval_mono (a i) h))

/-- A nonempty intersection of discrete arcs contains an opening endpoint of one of its arcs. -/
theorem exists_start_mem_intersection [NeZero m] {a : ι → Fin m} {k : ι → ℕ}
    {s : Finset ι} (hs : s.Nonempty) {x : Fin m}
    (hx : ∀ i ∈ s, x ∈ cyclicInterval m (a i) (k i)) :
    ∃ j ∈ s, ∀ i ∈ s, a j ∈ cyclicInterval m (a i) (k i) := by
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun i => (x - a i).val) hs
  refine ⟨j, hj, fun i hi => ?_⟩
  have hxi := hx i hi
  rw [mem_cyclicInterval_iff_val_sub] at hxi ⊢
  have hle : x - a j ≤ x - a i := Fin.le_def.mpr (hmin i hi)
  have heq : a j - a i = (x - a i) - (x - a j) := by abel
  rw [heq, Fin.sub_val_of_le hle]
  exact (Nat.sub_le _ _).trans hxi

theorem mem_discreteNerve_iff_start [NeZero m] {a : ι → Fin m} {k : ι → ℕ}
    {s : Finset ι} :
    s ∈ discreteNerve a k ↔
      s.Nonempty ∧ ∃ j, ∀ i ∈ s, a j ∈ cyclicInterval m (a i) (k i) := by
  constructor
  · intro h
    obtain ⟨hne, x, hx⟩ := mem_discreteNerve.mp h
    obtain ⟨j, -, hj⟩ := exists_start_mem_intersection hne hx
    exact ⟨hne, j, hj⟩
  · rintro ⟨hne, j, hj⟩
    exact mem_discreteNerve.mpr ⟨hne, a j, hj⟩

/-- An increasing embedding of finite cycles preserves their order measured from a base point. -/
theorem sub_val_le_sub_val_iff_of_strictMono {f : Fin n → Fin m} (hf : StrictMono f)
    (i x y : Fin n) :
    (f x - f i).val ≤ (f y - f i).val ↔ (x - i).val ≤ (y - i).val := by
  have hxi := hf.le_iff_le (a := i) (b := x)
  have hyi := hf.le_iff_le (a := i) (b := y)
  have hxy := hf.le_iff_le (a := x) (b := y)
  simp only [Fin.le_def] at hxi hyi hxy
  rw [val_sub_eq, val_sub_eq, val_sub_eq, val_sub_eq]
  split_ifs <;> omega

/-- Restricting an arc to an increasing sequence that contains its opening endpoint gives an arc
in the smaller cycle with the same opening endpoint. -/
theorem exists_restricted_length [NeZero m] [NeZero n] {f : Fin n → Fin m}
    (hf : StrictMono f) (i : Fin n) (k : ℕ) :
    ∃ l < n, ∀ j, f j ∈ cyclicInterval m (f i) k ↔
      j ∈ cyclicInterval n i l := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => f j ∈ cyclicInterval m (f i) k)
  have hi : i ∈ S := by simp [S, mem_cyclicInterval_self]
  obtain ⟨r, hr, hmax⟩ := S.exists_max_image (fun j => (j - i).val) ⟨i, hi⟩
  refine ⟨(r - i).val, (r - i).isLt, fun j => ?_⟩
  rw [mem_cyclicInterval_iff_val_sub, mem_cyclicInterval_iff_val_sub]
  constructor
  · intro hj
    exact hmax j (by simpa [S, mem_cyclicInterval_iff_val_sub] using hj)
  · intro hj
    have hle := (sub_val_le_sub_val_iff_of_strictMono hf i j r).mpr hj
    have hrk : (f r - f i).val ≤ k := by
      simpa [S, mem_cyclicInterval_iff_val_sub] using hr
    exact hle.trans hrk

/-- Moving the opening endpoint forward by one preserves containment when the length decreases
by at least one. -/
theorem cyclicInterval_succ_subset [NeZero n] (i : Fin n) {k l : ℕ} (h : l + 1 ≤ k) :
    cyclicInterval n (i + 1) l ⊆ cyclicInterval n i k := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨t + 1, ?_, ?_⟩
  · simp only [Finset.mem_range] at ht ⊢
    omega
  · simp only [Nat.cast_add, Nat.cast_one]
    abel

/-- Reversing the incidence relation for intervals of a fixed length gives another interval of
that length. -/
theorem mem_cyclicInterval_dual [NeZero n] {k : ℕ} (hk : k < n) (i x : Fin n) :
    x ∈ cyclicInterval n i k ↔ i ∈ cyclicInterval n (x - (k : Fin n)) k := by
  rw [mem_cyclicInterval_iff_val_sub, mem_cyclicInterval_iff_val_sub]
  have heq : i - (x - (k : Fin n)) = (k : Fin n) - (x - i) := by abel
  rw [heq, val_sub_eq (k : Fin n) (x - i), Fin.val_natCast, Nat.mod_eq_of_lt hk]
  split_ifs <;> omega

/-- The nerve of all equal-length intervals of a finite cycle is `N(n,k)`. -/
theorem discreteNerve_id_eq [NeZero n] {k : ℕ} (hk : k < n) :
    discreteNerve (id : Fin n → Fin n) (fun _ => k) = nerveComplex n k := by
  classical
  apply SetLike.ext
  intro s
  change s ∈ discreteNerve (id : Fin n → Fin n) (fun _ => k) ↔ s ∈ nervePre n k
  rw [mem_discreteNerve, nervePre_eq, mem_generated]
  constructor
  · rintro ⟨hne, x, hx⟩
    exact ⟨hne, _, ⟨x - (k : Fin n), rfl⟩,
      fun i hi => (mem_cyclicInterval_dual hk i x).mp (hx i hi)⟩
  · rintro ⟨hne, _, ⟨v, rfl⟩, hv⟩
    refine ⟨hne, v + (k : Fin n), fun i hi => ?_⟩
    apply (mem_cyclicInterval_dual hk i (v + (k : Fin n))).mpr
    simpa using hv hi

/-- If arcs are indexed by their opening endpoints and their nerve is minimal, all their lengths
are equal. -/
theorem length_eq_of_minimal [NeZero n] {k : Fin n → ℕ}
    (hmin : IsMinimal (discreteNerve (id : Fin n → Fin n) k)) (i j : Fin n) : k i = k j := by
  have hstep : ∀ v : Fin n, k v ≤ k (v + 1) := by
    intro v
    by_contra h
    have hlt : k (v + 1) + 1 ≤ k v := by omega
    have hne : v + 1 ≠ v := by intro heq; rw [heq] at hlt; omega
    exact hmin (v + 1) v
      (dominated_discreteNerve_of_subset hne (cyclicInterval_succ_subset v hlt))
  have hiter (v : Fin n) (t : ℕ) : k v ≤ k (v + (t : Fin n)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        ih.trans (hstep (v + (t : Fin n)))
  have hle (v w : Fin n) : k v ≤ k w := by
    have heq : v + ((w - v).val : Fin n) = w := by rw [Fin.cast_val_eq_self]; abel
    simpa only [heq] using hiter v (w - v).val
  exact (hle i j).antisymm (hle j i)

end NerveArcs
