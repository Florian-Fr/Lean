module

public import TopComb.PosetSorting.GapInequalities
public import TopComb.PosetSorting.CorrelationInsertion
public import TopComb.PosetSorting.CorrelationAvoidance

/-!
# The Kahn–Saks and Stanley inequalities

Insert a new isolated point immediately before the first mark. Its rank
difference from that mark is one and the difference of the old ranks
does not change. One of the log-concavity inequalities of the six counts
therefore gives the Kahn–Saks inequality for two marks. Adjoining a least
element then gives Stanley's log-concavity theorem for a single rank.

## References

* J. Kahn and M. Saks, *Balancing poset extensions*.
* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*,
  Theorem 1.3.
-/

@[expose] public section
noncomputable section

open Finset

namespace TopComb.PosetSorting

variable {X : Type*}

/-- The number of linear extensions in which the position of `y` exceeds
the position of `x` by `k`. -/
def gapCount [Fintype X] (r : X → X → Prop) (x y : X) (k : ℕ) : ℕ :=
  #{s ∈ linearExtensions r | (position s y : ℤ) - position s x = (k : ℤ)}

namespace RankGap

open Insertion

/-- The new point is isolated for `b = False` and least for `b = True`. -/
private def adjoin (r : X → X → Prop) (b : Prop) : Option X → Option X → Prop
  | none, none => True
  | none, some _ => b
  | some _, none => False
  | some x, some y => r x y

private instance (r : X → X → Prop) [IsPartialOrder X r] (b : Prop) :
    IsPartialOrder (Option X) (adjoin r b) where
  refl x := by cases x <;> simp [adjoin, refl_of r]
  trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [adjoin]
    · exact fun h _ => h
    · exact trans_of r
  antisymm x y := by
    cases x <;> cases y <;> simp [adjoin]
    exact antisymm_of r

/-- Delete the point adjoined as the extra element of the option type. -/
def omitNew : Deletion X (Option X) where
  x := none
  keep := some
  inj := fun _ _ h => Option.some.inj h
  ne := fun _ => Option.some_ne_none _
  hits := by rintro (_|a) h; exact (h rfl).elim; exact ⟨a,rfl⟩

private theorem isMin (r : X → X → Prop) (b : Prop) :
    ∀ z, adjoin r b z omitNew.x → z = omitNew.x := by
  rintro (_|a) h
  · rfl
  · exact False.elim h

variable [Fintype X]

private theorem position_some (t : Option X → Option X → Prop)
    [IsLinearOrder (Option X) t] (x : X) :
    position t (some x) = shift (slot omitNew t) (position (pull omitNew t) x) :=
  position_shift omitNew t x

/-- The position of the extra point is its slot index plus one. -/
theorem position_none (t : Option X → Option X → Prop)
    [IsLinearOrder (Option X) t] : position t none = slot omitNew t + 1 := by
  exact (Nat.sub_add_cancel (mem_Icc.mp (position_mem_Icc (s := t) none)).1).symm

private theorem adjacent (t : Option X → Option X → Prop)
    [IsLinearOrder (Option X) t] (x : X) :
    (position t (some x) : ℤ) - position t none = 1 ↔
      position (pull omitNew t) x = slot omitNew t + 1 := by
  rw [position_none,position_some,shift]
  split <;> omega

private theorem preserve_gap (t : Option X → Option X → Prop)
    [IsLinearOrder (Option X) t] (x y : X) (k : ℕ)
    (hx : position (pull omitNew t) x = slot omitNew t + 1) :
    (position t (some y) : ℤ) - position t (some x) = (k : ℤ) ↔
      (position (pull omitNew t) y : ℤ) - position (pull omitNew t) x = (k : ℤ) := by
  rw [position_some, position_some, shift, shift]
  split_ifs <;> omega


/-- Inserting the isolated point immediately before `x` is a bijection. -/
private theorem insert_before (r : X → X → Prop) (x y : X) (k : ℕ) :
    signedGapCount (adjoin r False) none (some x) (some y) 1 k = gapCount r x y k := by
  classical
  unfold signedGapCount gapCount
  refine card_bij (fun t _ => pull omitNew t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hx, hxy⟩ := mem_filter.mp ht
    have := (mem_linearExtensions.mp ht).1
    exact mem_filter.mpr ⟨(restrict_mem omitNew ht).1,
      (preserve_gap t x y k ((adjacent t x).mp hx)).mp hxy⟩
  · intro t ht u hu he
    obtain ⟨ht, hx, _⟩ := mem_filter.mp ht
    obtain ⟨hu, hx', _⟩ := mem_filter.mp hu
    have := (mem_linearExtensions.mp ht).1
    have := (mem_linearExtensions.mp hu).1
    replace hx := (adjacent t x).mp hx
    replace hx' := (adjacent u x).mp hx'
    rw [he,hx'] at hx
    exact restrict_inj omitNew t u he (Nat.succ.inj hx.symm)
  · intro s hs
    obtain ⟨hs,hxy⟩ := mem_filter.mp hs
    have := (mem_linearExtensions.mp hs).1
    obtain ⟨hx,hx'⟩ := mem_Icc.mp (position_mem_Icc (s := s) x)
    have hd : position s x - 1 < first s (fun a =>
        adjoin r False omitNew.x (omitNew.keep a)) :=
      lt_first.mpr ⟨by omega, fun _ h => False.elim h⟩
    obtain ⟨t,ht,hp,hd⟩ := restrict_surj omitNew (adjoin r False) (isMin r False) hs hd
    have := (mem_linearExtensions.mp ht).1
    have hpos : position (pull omitNew t) x = slot omitNew t + 1 := by
      rw [hp,hd,Nat.sub_add_cancel hx]
    refine ⟨t,mem_filter.mpr ⟨ht,(adjacent t x).mpr hpos,
      (preserve_gap t x y k hpos).mpr ?_⟩,hp⟩
    rwa [hp]

private theorem slot_least {r : X → X → Prop} {t : Option X → Option X → Prop}
    (ht : t ∈ linearExtensions (adjoin r True)) : slot omitNew t = 0 := by
  classical
  obtain ⟨htlin,he⟩ := mem_linearExtensions.mp ht
  have h : position t none = 1 := by
    unfold position
    refine card_eq_one.mpr ⟨none, ?_⟩
    ext a
    rw [mem_filter_univ, mem_singleton]
    have hleast : t none a := he _ _ (by cases a <;> trivial)
    exact ⟨fun ha => antisymm_of t ha hleast, by rintro rfl; exact refl_of t _⟩
  exact congrArg (· - 1) h

private theorem gap_least {r : X → X → Prop} {t : Option X → Option X → Prop}
    (ht : t ∈ linearExtensions (adjoin r True)) (x : X) (k : ℕ) :
    (position t (some x) : ℤ) - position t none = (k : ℤ) ↔
      position (pull omitNew t) x = k := by
  have := (mem_linearExtensions.mp ht).1
  have := (mem_linearExtensions.mp (restrict_mem omitNew ht).1).1
  have hx := (mem_Icc.mp (position_mem_Icc (s := pull omitNew t) x)).1
  rw [position_none,position_some,slot_least ht,shift]
  split <;> omega

/-- The difference from a new least element recovers the old position. -/
private theorem insert_least (r : X → X → Prop) (x : X) (k : ℕ) :
    gapCount (adjoin r True) none (some x) k = positionCount r x k := by
  classical
  unfold gapCount positionCount
  refine card_bij (fun t _ => pull omitNew t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hgap⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(restrict_mem omitNew ht).1,(gap_least ht x k).mp hgap⟩
  · intro t ht u hu he
    replace ht := (mem_filter.mp ht).1
    replace hu := (mem_filter.mp hu).1
    have := (mem_linearExtensions.mp ht).1
    have := (mem_linearExtensions.mp hu).1
    exact restrict_inj omitNew t u he ((slot_least ht).trans (slot_least hu).symm)
  · intro s hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    have := (mem_linearExtensions.mp hs).1
    have hd : 0 < first s (fun a => adjoin r True omitNew.x (omitNew.keep a)) :=
      lt_first.mpr ⟨Nat.zero_le _, fun a _ =>
        (mem_Icc.mp (position_mem_Icc (s := s) a)).1⟩
    obtain ⟨t,ht,hp,_⟩ := restrict_surj omitNew (adjoin r True) (isMin r True) hs hd
    exact ⟨t,mem_filter.mpr ⟨ht,(gap_least ht x k).mpr (by rwa [hp])⟩,hp⟩

end RankGap

open RankGap

variable [Fintype X]

/-- Kahn–Saks log-concavity for a prescribed positive rank difference. -/
theorem kahnSaks (r : X → X → Prop) [IsPartialOrder X r] (x y : X)
    {k : ℕ} (hk : 2 ≤ k) :
    gapCount r x y (k-1) * gapCount r x y (k+1) ≤ gapCount r x y k ^ 2 := by
  have hform := hasGapForm (adjoin r False) none (some x) (some y)
    (show 0 < 1 by decide) (show 0 < k-1 by omega)
  unfold HasGapForm at hform
  have h := hform.bc
  rw [Nat.cast_one, show ((k-1 : ℕ) : ℤ)+2 = ((k+1 : ℕ) : ℤ) by omega,
    show ((k-1 : ℕ) : ℤ)+1 = (k : ℤ) by omega,
    insert_before, insert_before, insert_before] at h
  rw [mul_comm]
  exact_mod_cast h

/-- Stanley's rank log-concavity theorem for linear extensions. -/
theorem stanley (r : X → X → Prop) [IsPartialOrder X r] (x : X)
    {k : ℕ} (hk : 2 ≤ k) :
    positionCount r x (k-1) * positionCount r x (k+1) ≤ positionCount r x k ^ 2 := by
  simpa only [insert_least] using kahnSaks (adjoin r True) none (some x) hk

/-- Stanley's inequality in probability form, for a uniform linear extension. -/
theorem stanley_prob (r : X → X → Prop) [IsPartialOrder X r] (x : X)
    {k : ℕ} (hk : 2 ≤ k) :
    extensionProb r (fun s => position s x = k-1) *
      extensionProb r (fun s => position s x = k+1) ≤
        extensionProb r (fun s => position s x = k) ^ 2 := by
  have eq (i : ℕ) : extensionProb r (fun s => position s x = i) =
      (positionCount r x i : ℝ) / #(linearExtensions r) := by
    unfold positionCount extensionProb
    congr 3
    ext s
    simp
  rw [eq,eq,eq,div_mul_div_comm,div_pow, sq (#(linearExtensions r) : ℝ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast stanley r x hk)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end TopComb.PosetSorting
