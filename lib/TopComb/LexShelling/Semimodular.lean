module

public import TopComb.LexShelling.RecursiveAtomOrder
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Grade

/-!
# Totally semimodular posets

A poset is *totally semimodular* if in every interval two different elements that cover the same
element are covered by a common element. In a finite totally semimodular poset every list of the
elements that cover an element `x` is a recursive atom ordering above `x`, and for graded posets
this property characterizes total semimodularity (Björner and Wachs).

## Main results

* `IsTotallySemimodular.isRecursiveAtomOrder`: every order of the atoms is recursive.
* `isTotallySemimodular_iff`: the characterization for finite graded posets.
* `isTotallySemimodular_of_isUpperModularLattice`: semimodular lattices, for instance geometric
  lattices, are totally semimodular; so are finite distributive lattices and their duals.
* `isRecursiveAtomOrder_of_forall_step`: a construction of recursive atom orderings that is used if
  the intervals above the elements covering `x` are known to have this property.

## References

* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
-/

@[expose] public section

universe u

namespace TopComb.LexShelling

variable {Q : Type u} [PartialOrder Q]

/-- A list of the elements that cover `x`, each of them once. -/
def IsAtomList (x : Q) (l : List Q) : Prop := l.Nodup ∧ ∀ a, a ∈ l ↔ x ⋖ a

/-- There is a list of the elements that cover `x` in which those with a given property come first.
-/
theorem exists_isAtomList [Finite Q] (x : Q) (p : Q → Prop) : ∃ m₁ m₂ : List Q,
    IsAtomList x (m₁ ++ m₂) ∧ (∀ z ∈ m₁, p z) ∧ ∀ z ∈ m₂, ¬ p z := by
  classical
  have := Fintype.ofFinite Q
  let l := (Finset.univ.filter fun a : Q => x ⋖ a).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ a, a ∈ l ↔ x ⋖ a := fun a => by simp [l]
  refine ⟨l.filter p, l.filter (¬ p ·), ⟨List.nodup_append.mpr ⟨hl.filter _, hl.filter _, ?_⟩, ?_⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · rintro a ha b hb rfl
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hb.2 ha.2
  · intro a
    rw [List.mem_append, List.mem_filter, List.mem_filter, hmem]
    by_cases h : p a <;> simp [h]
  · simpa using (List.mem_filter.mp hz).2
  · simpa using (List.mem_filter.mp hz).2

theorem IsRecursiveAtomOrder.isAtomList {x : Q} {l : List Q} (h : IsRecursiveAtomOrder x l) :
    IsAtomList x l := by
  cases h with
  | intro _ h₁ h₂ => exact ⟨h₁, h₂⟩

/-- **A construction of recursive atom orderings.** Let `l` be a list of the elements that cover
`x`. If for each such element `a` every list of the elements covering `a` is a recursive atom
ordering, then only the condition on pairs of elements of `l` has to be verified. -/
theorem isRecursiveAtomOrder_of_forall_step [Finite Q] {x : Q} {l : List Q} (hl : IsAtomList x l)
    (step : ∀ a, x ⋖ a → ∀ m, IsAtomList a m → IsRecursiveAtomOrder a m)
    (link : ∀ u a v, l = u ++ a :: v → ∀ b ∈ u, ∀ y, a < y → b < y →
      ∃ z, a ⋖ z ∧ z ≤ y ∧ ∃ c ∈ u, c < z) : IsRecursiveAtomOrder x l := by
  classical
  choose m₁ m₂ h₁ h₂ h₃ using fun a : Q => exists_isAtomList a fun z =>
    ∃ b ∈ l.takeWhile (· ≠ a), b < z
  refine .intro (fun a => m₁ a ++ m₂ a) hl.1 hl.2 (fun a ha => step a ha _ (h₁ a))
    (fun u a v e => ⟨m₁ a, m₂ a, rfl, ?_⟩) link
  have hu : l.takeWhile (· ≠ a) = u := by
    have hnd := hl.1
    rw [e] at hnd ⊢
    have hau : ∀ b ∈ u, b ≠ a := fun b hb =>
      (List.nodup_append.mp hnd).2.2 b hb a List.mem_cons_self
    rw [List.takeWhile_append_of_pos (by simpa using hau)]
    simp
  refine ⟨fun z hz => ?_, fun z hz b hb hbz => ?_⟩
  · simpa only [hu] using h₂ a z hz
  · exact h₃ a z hz ⟨b, by rwa [hu], hbz⟩

/-- **Totally semimodular posets** (Björner and Wachs): if `u ≠ v` cover `x` and lie below `y`, then
there is an element `z ≤ y` that covers `u` and `v`. -/
def IsTotallySemimodular (Q : Type u) [PartialOrder Q] : Prop :=
  ∀ ⦃x u v y : Q⦄, x ⋖ u → x ⋖ v → u ≠ v → u ≤ y → v ≤ y → ∃ z, u ⋖ z ∧ v ⋖ z ∧ z ≤ y

/-- If the poset of the elements `≥ x₀` is totally semimodular, every list of the elements that
cover `x₀` is a recursive atom ordering. -/
theorem isRecursiveAtomOrder_of_semimodular_above [Finite Q] {x₀ : Q}
    (h : ∀ ⦃x u v y : Q⦄, x₀ ≤ x → x ⋖ u → x ⋖ v → u ≠ v → u ≤ y → v ≤ y →
      ∃ z, u ⋖ z ∧ v ⋖ z ∧ z ≤ y) {l : List Q} (hl : IsAtomList x₀ l) :
    IsRecursiveAtomOrder x₀ l := by
  induction x₀ using WellFoundedGT.induction generalizing l with
  | ind x₀ ih =>
    refine isRecursiveAtomOrder_of_forall_step hl (fun a ha m hm => ih a ha.lt
      (fun x u v y hx => h (ha.le.trans hx)) hm) fun u a v e b hb y hay hby => ?_
    have hb' : x₀ ⋖ b := (hl.2 b).mp (e ▸ List.mem_append_left _ hb)
    have ha' : x₀ ⋖ a := (hl.2 a).mp (e ▸ by simp)
    have hne : a ≠ b := by
      have hnd := hl.1
      rw [e] at hnd
      exact fun h' => (List.nodup_append.mp hnd).2.2 b hb a List.mem_cons_self h'.symm
    obtain ⟨z, hz, hz', hzy⟩ := h le_rfl ha' hb' hne hay.le hby.le
    exact ⟨z, hz, hzy, b, hb, hz'.lt⟩

/-- **Every order of the atoms of a finite totally semimodular poset is recursive** (Björner and
Wachs), also for the elements that cover any element `x`. -/
theorem IsTotallySemimodular.isRecursiveAtomOrder [Finite Q] (h : IsTotallySemimodular Q) {x : Q}
    {l : List Q} (hl : IsAtomList x l) : IsRecursiveAtomOrder x l :=
  isRecursiveAtomOrder_of_semimodular_above (fun _ _ _ _ _ => @h _ _ _ _) hl

/-- **Characterization of totally semimodular posets** (Björner and Wachs). A finite graded poset is
totally semimodular if and only if every order of the elements that cover any element `x` is a
recursive atom ordering. -/
theorem isTotallySemimodular_iff [Finite Q] [GradeOrder ℕ Q] :
    IsTotallySemimodular Q ↔ ∀ (x : Q) (l : List Q), IsAtomList x l → IsRecursiveAtomOrder x l := by
  classical
  refine ⟨fun h x l => h.isRecursiveAtomOrder, fun h x u v y hu hv hne huy hvy => ?_⟩
  -- a list that begins with `u, v`
  obtain ⟨m₁, m₂, hm, h₁, h₂⟩ := exists_isAtomList x (· = u)
  have hl : IsAtomList x (u :: v :: ((m₁ ++ m₂).erase u).erase v) := by
    refine ⟨?_, fun a => ?_⟩
    · have hnd := (hm.1.erase u)
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hne, fun h' => (hm.1.mem_erase_iff.mp (List.mem_of_mem_erase h')).1 rfl⟩,
        hnd.not_mem_erase, hnd.erase v⟩
    · rw [List.mem_cons, List.mem_cons, (hm.1.erase u).mem_erase_iff, hm.1.mem_erase_iff, hm.2]
      constructor
      · rintro (rfl | rfl | h')
        exacts [hu, hv, h'.2.2]
      · intro ha
        by_cases hau : a = u
        · exact Or.inl hau
        · by_cases hav : a = v
          · exact Or.inr (Or.inl hav)
          · exact Or.inr (Or.inr ⟨hav, hau, ha⟩)
  have huy' : u < y := lt_of_le_of_ne huy (by
    rintro rfl
    exact hu.2 hv.lt (lt_of_le_of_ne hvy hne.symm))
  have hvy' : v < y := lt_of_le_of_ne hvy (by
    rintro rfl
    exact hv.2 hu.lt huy')
  cases h x _ hl with
  | intro next _ _ _ _ link =>
    obtain ⟨z, hz, hzy, c, hc, hcz⟩ := link [u] v _ rfl u (List.mem_singleton_self u) y hvy' huy'
    obtain rfl := List.mem_singleton.mp hc
    refine ⟨z, ?_, hz, hzy⟩
    have g₁ := Order.covBy_iff_add_one_eq.mp (hu.grade ℕ)
    have g₂ := Order.covBy_iff_add_one_eq.mp (hv.grade ℕ)
    have g₃ := Order.covBy_iff_add_one_eq.mp (hz.grade ℕ)
    refine ⟨hcz, fun w hw₁ hw₂ => ?_⟩
    have g₄ := grade_strictMono (𝕆 := ℕ) hw₁
    have g₅ := grade_strictMono (𝕆 := ℕ) hw₂
    omega

/-- **Semimodular lattices are totally semimodular.** -/
theorem isTotallySemimodular_of_isUpperModularLattice (L : Type u) [Lattice L]
    [IsUpperModularLattice L] : IsTotallySemimodular L := by
  intro x u v y hu hv hne huy hvy
  have hinf : u ⊓ v = x := by
    refine (hu.eq_or_eq (le_inf hu.le hv.le) inf_le_left).resolve_right fun h => ?_
    have hle : u ≤ v := inf_eq_left.mp h
    exact hne ((hv.eq_or_eq hu.le hle).resolve_left hu.ne')
  exact ⟨u ⊔ v, covBy_sup_of_inf_covBy_right (hinf ▸ hv), covBy_sup_of_inf_covBy_left (hinf ▸ hu),
    sup_le huy hvy⟩

end TopComb.LexShelling
