module

public import Mathlib.Data.Fin.Tuple.Basic
public import TopComb.SqueezedComplexes.InitialSets

/-!
# Slices of initial sets

Let `D` be an initial set of tuples. The constructions of this file are used in recursions on the
length of the tuples.

* `TopComb.Squeezed.lowered D`: the tuples `a ∈ D` such that `D` contains `a` with all entries
  raised by one.
* `TopComb.Squeezed.consShift`, `TopComb.Squeezed.shiftTail`: a pair `{k, k + 1}` is put in front
  of a union of pairs that is translated by `k + 1`, and the inverse operation.
* `TopComb.Squeezed.slice D k`: the tuples `c` with `consShift k c ∈ D`. **The slices of initial
  sets are initial sets** (`TopComb.Squeezed.IsInitialSet.slice`).
* `TopComb.Squeezed.raiseFrom i a`: the entries of `a` from the index `i` on are raised by one.

## References

* I. Novik and H. Zheng, *Many neighborly spheres*, Math. Ann. 388 (2024), 969–984.
-/

@[expose] public section

open Finset

namespace TopComb.Squeezed

variable {t : ℕ}

/-- The members `a` of `D` such that `a` with all entries raised by one is a member, too. -/
def lowered (D : Finset (Fin t → ℕ)) : Finset (Fin t → ℕ) :=
  D.filter fun a => (fun q => a q + 1) ∈ D

/-- The tuple of the pair `{k, k + 1}` and the pairs of `c`, which are translated by `k + 1`. -/
def consShift (k : ℕ) (c : Fin t → ℕ) : Fin (t + 1) → ℕ := Fin.cons k fun q => c q + (k + 1)

/-- The pairs of `a` except the first one, translated in such a way that the first pair of `a`
becomes `{-1, 0}`. -/
def shiftTail (a : Fin (t + 1) → ℕ) : Fin t → ℕ := fun q => a q.succ - (a 0 + 1)

/-- The **slice** of `D` at `k`: the tuples that arise from the members `a` of `D` with `a 0 = k`
when the first pair is removed and the other pairs are translated by `-(k + 1)`. -/
def slice (D : Finset (Fin (t + 1) → ℕ)) (k : ℕ) : Finset (Fin t → ℕ) :=
  (D.filter fun a => a 0 = k).image shiftTail

/-- The entries of `a` from the index `i` on are raised by one. -/
def raiseFrom (i : ℕ) (a : Fin t → ℕ) : Fin t → ℕ := fun q => if (q : ℕ) < i then a q else a q + 1

variable {k : ℕ} {c c' : Fin t → ℕ} {a : Fin (t + 1) → ℕ} {D : Finset (Fin (t + 1) → ℕ)}

@[simp] theorem consShift_zero (k : ℕ) (c : Fin t → ℕ) : consShift k c 0 = k := rfl

@[simp] theorem consShift_succ (k : ℕ) (c : Fin t → ℕ) (q : Fin t) :
    consShift k c q.succ = c q + (k + 1) := rfl

@[simp] theorem shiftTail_consShift (k : ℕ) (c : Fin t → ℕ) : shiftTail (consShift k c) = c := by
  funext q
  simp [shiftTail]

theorem consShift_shiftTail (ha : IsSpaced a) : consShift (a 0) (shiftTail a) = a := by
  funext q
  cases q using Fin.cases with
  | zero => rfl
  | succ q =>
    have := ha 0 q.succ q.succ_pos
    rw [consShift_succ, shiftTail]
    omega

theorem shiftTail_apply (ha : IsSpaced a) (q : Fin t) : shiftTail a q + (a 0 + 1) = a q.succ := by
  have := congrFun (consShift_shiftTail ha) q.succ
  rwa [consShift_succ] at this

theorem isAdmissible_consShift_iff : IsAdmissible (consShift k c) ↔ 1 ≤ k ∧ IsAdmissible c := by
  constructor
  · refine fun h => ⟨h.one_le 0, fun p q hpq => ?_, fun q => ?_⟩
    · have := h.isSpaced p.succ q.succ (Fin.succ_lt_succ_iff.2 hpq)
      rw [consShift_succ, consShift_succ] at this
      omega
    · have := h.isSpaced 0 q.succ q.succ_pos
      rw [consShift_succ, consShift_zero] at this
      omega
  · refine fun ⟨hk, h⟩ => ⟨fun p q hpq => ?_, fun q => ?_⟩
    · cases q using Fin.cases with
      | zero => exact absurd hpq p.not_lt_zero
      | succ q =>
        cases p using Fin.cases with
        | zero =>
          have := h.one_le q
          rw [consShift_succ, consShift_zero]
          omega
        | succ p =>
          have := h.isSpaced p q (Fin.succ_lt_succ_iff.1 hpq)
          rw [consShift_succ, consShift_succ]
          omega
    · cases q using Fin.cases with
      | zero => exact hk
      | succ q =>
        rw [consShift_succ]
        omega

theorem consShift_le_iff : consShift k c ≤ consShift k c' ↔ c ≤ c' := by
  refine ⟨fun h q => ?_, fun h q => ?_⟩
  · have h1 : c q + (k + 1) ≤ c' q + (k + 1) := h q.succ
    exact Nat.le_of_add_le_add_right h1
  · cases q using Fin.cases with
    | zero => exact le_rfl
    | succ q => exact Nat.add_le_add_right (h q) _

theorem mem_slice_iff (hD : ∀ a ∈ D, IsSpaced a) : c ∈ slice D k ↔ consShift k c ∈ D := by
  rw [slice, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, rfl⟩ := mem_filter.1 ha
    rwa [consShift_shiftTail (hD a h1)]
  · exact fun h => ⟨_, mem_filter.2 ⟨h, rfl⟩, shiftTail_consShift k c⟩

theorem shiftTail_mem_slice (ha : a ∈ D) : shiftTail a ∈ slice D (a 0) :=
  mem_image_of_mem _ (mem_filter.2 ⟨ha, rfl⟩)

/-- **The slices of initial sets are initial sets.** -/
theorem IsInitialSet.slice (hD : IsInitialSet D) (k : ℕ) : IsInitialSet (slice D k) := by
  have hs := fun a ha => (hD.isAdmissible a ha).isSpaced
  refine ⟨fun c hc => ?_, fun c hc c' hc' hle => ?_⟩
  · exact (isAdmissible_consShift_iff.1 (hD.isAdmissible _ ((mem_slice_iff hs).1 hc))).2
  · have h1 := (mem_slice_iff hs).1 hc
    have h2 := (isAdmissible_consShift_iff.1 (hD.isAdmissible _ h1)).1
    exact (mem_slice_iff hs).2 (hD.mem_of_le _ h1 _ (isAdmissible_consShift_iff.2 ⟨h2, hc'⟩)
      (consShift_le_iff.2 hle))

/-- The first pair and the translated other pairs. -/
theorem facet_consShift (k : ℕ) (c : Fin t → ℕ) :
    facet (consShift k c) = {k, k + 1} ∪ (facet c).image (· + (k + 1)) := by
  ext v
  simp only [mem_facet, mem_union, mem_insert, mem_singleton, mem_image, Fin.exists_fin_succ,
    consShift_zero, consShift_succ]
  refine or_congr Iff.rfl ⟨fun ⟨q, hq⟩ => ?_, ?_⟩
  · exact ⟨v - (k + 1), ⟨q, by omega⟩, by omega⟩
  · rintro ⟨w, ⟨q, hq⟩, rfl⟩
    exact ⟨q, by omega⟩

theorem add_mem_facet_consShift {v : ℕ} (hv : 1 ≤ v) :
    v + (k + 1) ∈ facet (consShift k c) ↔ v ∈ facet c := by
  rw [facet_consShift]
  simp only [mem_union, mem_insert, mem_singleton, mem_image, Nat.add_right_cancel_iff,
    exists_eq_right, or_iff_right_iff_imp]
  omega

/-! ### Raised entries -/

variable {i j : ℕ} {b d : Fin t → ℕ}

theorem raiseFrom_zero (b : Fin t → ℕ) : raiseFrom 0 b = fun q => b q + 1 := by
  funext q
  simp [raiseFrom]

theorem raiseFrom_of_le (h : t ≤ i) (b : Fin t → ℕ) : raiseFrom i b = b := by
  funext q
  exact ite_eq_left (q.2.trans_le h)

theorem le_raiseFrom (i : ℕ) (b : Fin t → ℕ) (q : Fin t) : b q ≤ raiseFrom i b q := by
  rw [raiseFrom]
  split_ifs <;> omega

theorem raiseFrom_le_add_one (i : ℕ) (b : Fin t → ℕ) (q : Fin t) : raiseFrom i b q ≤ b q + 1 := by
  rw [raiseFrom]
  split_ifs <;> omega

theorem raiseFrom_anti (h : i ≤ j) (b : Fin t → ℕ) : raiseFrom j b ≤ raiseFrom i b := fun q => by
  simp only [raiseFrom]
  split_ifs <;> omega

theorem IsAdmissible.raiseFrom (hb : IsAdmissible b) (i : ℕ) : IsAdmissible (raiseFrom i b) := by
  refine ⟨fun p q hpq => ?_, fun q => (hb.one_le q).trans (le_raiseFrom i b q)⟩
  have h1 := hb.isSpaced p q hpq
  have h2 := Fin.lt_def.1 hpq
  simp only [Squeezed.raiseFrom]
  split_ifs <;> omega

theorem raiseFrom_consShift (i k : ℕ) (c : Fin t → ℕ) :
    raiseFrom (i + 1) (consShift k c) = consShift k (raiseFrom i c) := by
  funext q
  cases q using Fin.cases with
  | zero => simp [raiseFrom]
  | succ q =>
    rw [consShift_succ, raiseFrom, raiseFrom, consShift_succ, Fin.val_succ]
    simp only [Nat.add_lt_add_iff_right]
    split_ifs <;> omega

variable {D' : Finset (Fin t → ℕ)}

theorem lowered_subset (D' : Finset (Fin t → ℕ)) : lowered D' ⊆ D' := filter_subset _ _

theorem IsInitialSet.mem_raiseFrom_mono (hD : IsInitialSet D') (hb : IsAdmissible b) (h : i ≤ j)
    (hi : raiseFrom i b ∈ D') : raiseFrom j b ∈ D' :=
  hD.mem_of_le _ hi _ (hb.raiseFrom j) (raiseFrom_anti h b)

theorem IsInitialSet.mem_lowered_iff (hD : IsInitialSet D') (hb : IsAdmissible b) :
    b ∈ lowered D' ↔ raiseFrom 0 b ∈ D' := by
  rw [lowered, mem_filter, raiseFrom_zero]
  exact and_iff_right_of_imp fun h => hD.mem_of_le _ h _ hb fun q => Nat.le_succ _

/-- The members `a` of an initial set `D` whose raised tuple belongs to `D` form an initial set. -/
theorem IsInitialSet.lowered (hD : IsInitialSet D') : IsInitialSet (lowered D') := by
  refine ⟨fun b hb => hD.isAdmissible b (lowered_subset D' hb), fun b hb d hd hle => ?_⟩
  have hb' := hD.isAdmissible b (lowered_subset D' hb)
  rw [hD.mem_lowered_iff hb', raiseFrom_zero] at hb
  rw [hD.mem_lowered_iff hd]
  exact hD.mem_of_le _ hb _ (hd.raiseFrom 0) (by
    rw [raiseFrom_zero]
    exact fun q => Nat.succ_le_succ (hle q))

/-- The slice of the lowered set is contained in the lowered slice. -/
theorem IsInitialSet.slice_lowered_subset (hD : IsInitialSet D) (k : ℕ) :
    Squeezed.slice (Squeezed.lowered D) k ⊆ Squeezed.lowered (Squeezed.slice D k) := by
  intro c hc
  have hs := fun a ha => (hD.isAdmissible a ha).isSpaced
  have hs' := fun a ha => hs a (lowered_subset D ha)
  have h1 := (mem_slice_iff hs').1 hc
  have h2 := hD.isAdmissible _ (lowered_subset D h1)
  have h3 := (isAdmissible_consShift_iff.1 h2).2
  rw [hD.mem_lowered_iff h2] at h1
  rw [(hD.slice k).mem_lowered_iff h3, mem_slice_iff hs, ← raiseFrom_consShift]
  exact hD.mem_raiseFrom_mono h2 (Nat.zero_le _) h1

end TopComb.Squeezed
