module

public import TopComb.ComplexClasses.SemimodularLattices
public import TopComb.LexShelling.Semimodular
public import TopComb.ShellableLattices.GradedPosets

/-!
# Geometric lattices without a principal filter

Let `L` be a finite geometric lattice, that is, a finite atomistic semimodular lattice, and let
`x ≠ ⊥` be an element of `L`. M. L. Wachs and J. W. Walker proved that the poset `L ∖ [x, ⊤]` of the
elements that are not above `x` is shellable. If `x` is an atom, these posets are the *geometric
semilattices*, for instance the posets of the nonempty intersections of affine hyperplanes. For
`x = ⊤` one obtains `L ∖ {⊤}`.

## Main results

* `TopComb.ShellableLattices.isRecursiveAtomOrder_filterComplement`: let `Q` be `L ∖ [x, ⊤]` with a
  greatest element added. A list of the elements that cover `y` in `Q` is a recursive atom ordering
  if an initial segment of it, together with `y`, has as supremum a coatom of `L` that is not above
  `x`.
* `TopComb.ShellableLattices.isPure_filterComplement`,
  `TopComb.ShellableLattices.isShellable_filterComplement`: **if `L` has rank `d + 1`, the order
  complex of `L ∖ [x, ⊤]` is shellable of dimension `d`.**
* `TopComb.ShellableLattices.isShellable_filterComplement_bot`: the same without the element `⊥`,
  with dimension `d - 1`.

## References

* M. L. Wachs, J. W. Walker, *On geometric semilattices*, Order 2 (1986), 367–385.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.LexShelling

universe u

namespace TopComb.ShellableLattices

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-! ### Coatoms that are not above `x` -/

section Coatoms

variable [Finite L] [IsUpperModularLattice L] {x : L}

/-- If `a` and `c` are different elements that cover `y`, then `a ⊔ c` covers `a`. -/
theorem covBy_sup_of_covBy {L : Type*} [Lattice L] [IsUpperModularLattice L] {y k c : L}
    (hc : y ⋖ c) (hk : y ≤ k) (hck : ¬ c ≤ k) : k ⋖ k ⊔ c := by
  refine covBy_sup_of_inf_covBy_right ?_
  rwa [(hc.eq_or_eq (le_inf hk hc.le) inf_le_right).resolve_right fun e =>
    hck (inf_eq_right.1 e)]

/-- In a finite atomistic semimodular lattice, every element that is not above `x` lies below a
coatom that is not above `x`. -/
theorem exists_coatom_not_ge [IsAtomistic L] {y : L} (hy : ¬ x ≤ y) :
    ∃ H, y ≤ H ∧ ¬ x ≤ H ∧ H ⋖ ⊤ := by
  obtain ⟨H, hyH, hH⟩ := Finite.exists_le_maximal (p := fun z : L => ¬ x ≤ z) hy
  have hne : H ≠ ⊤ := fun e => hH.1 (e ▸ le_top)
  have key : ∀ c, IsAtom c → ¬ c ≤ H → H ⊔ c = H ⊔ x := fun c hc hcH => by
    have hcov := covBy_sup_of_covBy (bot_covBy_iff.2 hc) bot_le hcH
    have hx : x ≤ H ⊔ c := by
      by_contra hx
      exact hcov.lt.not_ge (hH.2 hx le_sup_left)
    exact ((hcov.eq_or_eq le_sup_left (sup_le le_sup_left hx)).resolve_left fun e =>
      hH.1 (sup_eq_left.1 e)).symm
  have htop : H ⊔ x = ⊤ := top_le_iff.1 (le_iff_atom_le_imp.2 fun c hc _ => by
    by_cases hcH : c ≤ H
    · exact hcH.trans le_sup_left
    · exact key c hc hcH ▸ le_sup_right)
  obtain ⟨c, hc, hcH⟩ : ∃ c, IsAtom c ∧ ¬ c ≤ H := by
    by_contra! h
    exact hne (top_le_iff.1 (le_iff_atom_le_imp.2 fun c hc _ => h c hc))
  refine ⟨H, hyH, hH.1, ?_⟩
  rw [← htop, ← key c hc hcH]
  exact covBy_sup_of_covBy (bot_covBy_iff.2 hc) bot_le hcH

/-- Let `T` be a set of elements that cover `y` such that the supremum of `y` and `T` is a coatom
`H` not above `x`. Let `a` cover `y`, not above `x`. Then there is a coatom `K ≥ a` not above `x`
that is the supremum of `a` and elements of `T`. -/
theorem exists_coatom_above {y a H : L} {T : Set L} (hT : ∀ c ∈ T, y ⋖ c)
    (hH : H ⋖ ⊤) (hxH : ¬ x ≤ H) (hspan : ∀ w, y ≤ w → (∀ c ∈ T, c ≤ w) → H ≤ w)
    (hya : y ≤ a) (hxa : ¬ x ≤ a) : ∃ K, a ≤ K ∧ ¬ x ≤ K ∧ K ⋖ ⊤ ∧
      ∀ w, a ≤ w → (∀ c ∈ T, c ≤ K → c ≤ w) → K ≤ w := by
  obtain ⟨K, -, hK⟩ := Finite.exists_le_maximal (p := fun K : L => a ≤ K ∧ ¬ x ≤ K ∧
    ∀ w, a ≤ w → (∀ c ∈ T, c ≤ K → c ≤ w) → K ≤ w) (a := a) ⟨le_rfl, hxa, fun _ h _ => h⟩
  obtain ⟨haK, hxK, hKs⟩ := hK.1
  refine ⟨K, haK, hxK, ?_, hKs⟩
  have key : ∀ c ∈ T, ¬ c ≤ K → K ⋖ K ⊔ c ∧ K ⊔ c = K ⊔ x := fun c hc hcK => by
    have hcov := covBy_sup_of_covBy (hT c hc) (hya.trans haK) hcK
    have hx : x ≤ K ⊔ c := by
      by_contra hx
      refine hcov.lt.not_ge (hK.2 ⟨haK.trans le_sup_left, hx, fun w hw h => sup_le ?_ ?_⟩
        le_sup_left)
      · exact hKs w hw fun c' hc' hle => h c' hc' (hle.trans le_sup_left)
      · exact h c hc le_sup_right
    exact ⟨hcov, ((hcov.eq_or_eq le_sup_left (sup_le le_sup_left hx)).resolve_left fun e =>
      hxK (sup_eq_left.1 e)).symm⟩
  by_cases hall : ∀ c ∈ T, c ≤ K
  · have hle : H ≤ K := hspan K (hya.trans haK) hall
    rcases hH.eq_or_eq hle le_top with e | e
    · exact e ▸ hH
    · exact absurd (e ▸ le_top) hxK
  · push Not at hall
    obtain ⟨c, hc, hcK⟩ := hall
    have hle : H ≤ K ⊔ x := hspan _ ((hya.trans haK).trans le_sup_left) fun c' hc' => by
      by_cases h : c' ≤ K
      · exact h.trans le_sup_left
      · exact (key c' hc' h).2 ▸ le_sup_right
    have htop : K ⊔ x = ⊤ := (hH.eq_or_eq hle le_top).resolve_left fun e =>
      hxH (e ▸ le_sup_right)
    have := (key c hc hcK).1
    rwa [(key c hc hcK).2, htop] at this

end Coatoms

/-! ### The recursive atom orderings -/

/-- The poset `L ∖ [x, ⊤]` with a greatest element added, as a subset of `L`: the elements that are
not above `x`, and `⊤`. -/
abbrev FilterComplementTop (x : L) : Type u := {y : L // x ≤ y → y = ⊤}

section Order

variable [Finite L] [IsUpperModularLattice L] [IsAtomistic L] {x : L}

/-- The covering relations of `L ∖ [x, ⊤]`, with a greatest element added, are those of `L`. -/
theorem covBy_filterComplementTop_iff {y z : FilterComplementTop x} : y ⋖ z ↔ y.1 ⋖ z.1 := by
  refine ⟨fun h => ⟨h.lt, fun w h₁ h₂ => ?_⟩, fun h => ⟨h.lt, fun w h₁ h₂ => h.2 h₁ h₂⟩⟩
  by_cases hw : x ≤ w
  · have hz : z.1 = ⊤ := z.2 (hw.trans h₂.le)
    have hy : ¬ x ≤ y.1 := fun hy => (h.lt.trans_le (by rw [← Subtype.coe_le_coe, hz])
      : y < z).ne (Subtype.ext ((y.2 hy).trans hz.symm))
    obtain ⟨H, hyH, hxH, hH⟩ := exists_coatom_not_ge hy
    have hlt : (⟨H, fun h => absurd h hxH⟩ : FilterComplementTop x) < z := by
      rw [← Subtype.coe_lt_coe, hz]
      exact hH.lt
    rcases hyH.eq_or_lt with e | hlt'
    · rw [e] at h₁
      rw [hz] at h₂
      exact hH.2 h₁ h₂
    · exact h.2 (show y < ⟨H, fun h => absurd h hxH⟩ from hlt') hlt
  · exact h.2 (show y < ⟨w, fun h => absurd h hw⟩ from h₁) h₂

/-- A list of the elements that cover `a`, in the order: those with the property `p`, then those
with the property `q`, then the others. -/
theorem exists_isAtomList_three {Q : Type u} [PartialOrder Q] [Finite Q] (a : Q) (p q : Q → Prop) :
    ∃ l₁ l₂ l₃ : List Q, IsAtomList a (l₁ ++ (l₂ ++ l₃)) ∧ (∀ z, z ∈ l₁ ↔ a ⋖ z ∧ p z) ∧
      (∀ z, z ∈ l₂ ↔ a ⋖ z ∧ ¬ p z ∧ q z) ∧ ∀ z, z ∈ l₃ ↔ a ⋖ z ∧ ¬ p z ∧ ¬ q z := by
  classical
  have := Fintype.ofFinite Q
  let l (r : Q → Prop) : List Q := (Finset.univ.filter fun z : Q => a ⋖ z ∧ r z).toList
  have hl : ∀ r z, z ∈ l r ↔ a ⋖ z ∧ r z := fun r z => by simp [l]
  have hn : ∀ r, (l r).Nodup := fun r => Finset.nodup_toList _
  refine ⟨l p, l fun z => ¬ p z ∧ q z, l fun z => ¬ p z ∧ ¬ q z, ⟨?_, fun z => ?_⟩,
    hl _, hl _, hl _⟩
  · refine List.nodup_append.2 ⟨hn _, List.nodup_append.2 ⟨hn _, hn _, ?_⟩, ?_⟩
    · rintro z hz w hw rfl
      exact ((hl _ _).1 hw).2.2 ((hl _ _).1 hz).2.2
    · rintro z hz w hw rfl
      rcases List.mem_append.1 hw with hw | hw
      · exact ((hl _ _).1 hw).2.1 ((hl _ _).1 hz).2
      · exact ((hl _ _).1 hw).2.1 ((hl _ _).1 hz).2
  · rw [List.mem_append, List.mem_append, hl, hl, hl]
    tauto

/-- An initial segment `T` of a list without repetitions, and an element `a`. If `a` belongs to `T`,
the elements before `a` belong to `T`; otherwise all elements of `T` are before `a`. -/
theorem initial_segment {α : Type*} {T R u v : List α} {a : α} (hn : (T ++ R).Nodup)
    (h : T ++ R = u ++ a :: v) : (a ∈ T ∧ ∀ b ∈ u, b ∈ T) ∨ (a ∉ T ∧ ∀ c ∈ T, c ∈ u) := by
  have hau : a ∉ u := fun ha => by
    rw [h] at hn
    exact (List.nodup_append.1 hn).2.2 a ha a List.mem_cons_self rfl
  rcases List.append_eq_append_iff.1 h with ⟨w, rfl, -⟩ | ⟨w, rfl, hw⟩
  · exact .inr ⟨fun ha => hau (List.mem_append_left _ ha), fun c hc => List.mem_append_left _ hc⟩
  · cases w with
    | nil => exact .inr ⟨fun ha => hau (by simpa using ha), fun c hc => by simpa using hc⟩
    | cons b w =>
      obtain ⟨rfl, -⟩ := List.cons.inj hw
      exact .inl ⟨by simp, fun b hb => List.mem_append_left _ hb⟩

/-- **Recursive atom orderings of `L ∖ [x, ⊤]`** (Wachs and Walker), with a greatest element added.
Let `T ++ R` be a list of the elements that cover `y`. If `y ≠ ⊤`, let the supremum of `y` and `T`
be a coatom `H` of `L` that is not above `x`. Then the list is a recursive atom ordering. -/
theorem isRecursiveAtomOrder_filterComplement (y : FilterComplementTop x)
    (T R : List (FilterComplementTop x)) (hl : IsAtomList y (T ++ R))
    (hspan : y.1 = ⊤ ∨ ∃ H : L, H ⋖ ⊤ ∧ ¬ x ≤ H ∧ y.1 ≤ H ∧ (∀ z ∈ T, z.1 ≤ H) ∧
      ∀ w : L, y.1 ≤ w → (∀ z ∈ T, z.1 ≤ w) → H ≤ w) : IsRecursiveAtomOrder y (T ++ R) := by
  classical
  induction y using WellFoundedGT.induction generalizing T R with
  | ind y ih =>
    rcases hspan with htop | ⟨H, hH, hxH, hyH, hTH, hs⟩
    · -- no element covers `⊤`
      have hno : ∀ a, ¬ y ⋖ a := fun a ha => (show y.1 < a.1 from ha.lt).ne_top htop
      exact .intro (fun _ => []) hl.1 hl.2 (fun a ha => (hno a ha).elim)
        (fun u a v e => (hno a ((hl.2 a).1 (e ▸ by simp))).elim)
        fun u a v e => (hno a ((hl.2 a).1 (e ▸ by simp))).elim
    have hTy : ∀ c ∈ T, y.1 ⋖ c.1 := fun c hc =>
      covBy_filterComplementTop_iff.1 ((hl.2 c).1 (List.mem_append_left _ hc))
    -- the join of two elements that cover `y`
    have join : ∀ a c : FilterComplementTop x, y ⋖ a → y ⋖ c → c ≠ a → ¬ x ≤ a.1 ⊔ c.1 →
        ∃ z : FilterComplementTop x, z.1 = a.1 ⊔ c.1 ∧ a ⋖ z ∧ c < z := by
      intro a c ha hc hne hx
      have ha' := covBy_filterComplementTop_iff.1 ha
      have hc' := covBy_filterComplementTop_iff.1 hc
      have hca : ¬ c.1 ≤ a.1 := fun hle => hne (Subtype.ext
        ((ha'.eq_or_eq hc'.le hle).resolve_left hc'.ne'))
      have hac : ¬ a.1 ≤ c.1 := fun hle => hne (Subtype.ext
        ((hc'.eq_or_eq ha'.le hle).resolve_left ha'.ne')).symm
      refine ⟨⟨a.1 ⊔ c.1, fun h => absurd h hx⟩, rfl, covBy_filterComplementTop_iff.2
        (covBy_sup_of_covBy hc' ha'.le hca), ?_⟩
      exact show c.1 < a.1 ⊔ c.1 from right_lt_sup.2 hac
    -- an element that covers `a` and is larger than `c` is the join of `a` and `c`
    have eq_join : ∀ a c z : FilterComplementTop x, y ⋖ a → y ⋖ c → c ≠ a → a ⋖ z → c < z →
        a.1 ⊔ c.1 = z.1 := by
      intro a c z ha hc hne haz hcz
      have ha' := covBy_filterComplementTop_iff.1 ha
      have hc' := covBy_filterComplementTop_iff.1 hc
      have haz' := covBy_filterComplementTop_iff.1 haz
      refine (haz'.eq_or_eq le_sup_left (sup_le haz'.le hcz.le)).resolve_left fun e => hne ?_
      exact Subtype.ext ((ha'.eq_or_eq hc'.le (sup_eq_left.1 e)).resolve_left hc'.ne')
    -- the lists above the elements that cover `y`
    have next : ∀ a, y ⋖ a → ∃ n, IsRecursiveAtomOrder a n ∧ ∃ m₁ m₂, n = m₁ ++ m₂ ∧
        (∀ z ∈ m₁, ∃ b ∈ (T ++ R).takeWhile (· ≠ a), b < z) ∧
        ∀ z ∈ m₂, ∀ b ∈ (T ++ R).takeWhile (· ≠ a), ¬ b < z := by
      intro a ha
      set U := (T ++ R).takeWhile (· ≠ a) with hU
      have hal : a ∈ T ++ R := (hl.2 a).2 ha
      obtain ⟨v, huv⟩ : ∃ v, T ++ R = U ++ a :: v := by
        obtain ⟨s, t, hst⟩ := List.append_of_mem hal
        have hnd := hl.1
        rw [hst] at hnd
        have has : ∀ b ∈ s, b ≠ a := fun b hb =>
          (List.nodup_append.1 hnd).2.2 b hb a List.mem_cons_self
        refine ⟨t, ?_⟩
        rw [hU, hst, List.takeWhile_append_of_pos (by simpa using has)]
        simp
      have hUy : ∀ b ∈ U, y ⋖ b := fun b hb =>
        (hl.2 b).1 (huv ▸ List.mem_append_left _ hb)
      have hUa : ∀ b ∈ U, b ≠ a := fun b hb => by
        have hnd := hl.1
        rw [huv] at hnd
        exact (List.nodup_append.1 hnd).2.2 b hb a List.mem_cons_self
      by_cases hat : a.1 = ⊤
      · -- `a = ⊤`
        have hno : ∀ z, ¬ a ⋖ z := fun z hz => (show a.1 < z.1 from hz.lt).ne_top hat
        exact ⟨[] ++ [], ih a ha.lt [] [] ⟨by simp, fun z => by simpa using hno z⟩ (.inl hat),
          [], [], rfl, by simp, by simp⟩
      have hxa : ¬ x ≤ a.1 := fun h => hat (a.2 h)
      rcases initial_segment hl.1 huv with ⟨haT, hUT⟩ | ⟨haT, hTU⟩
      · -- `a` belongs to the initial segment
        obtain ⟨l₁, l₂, l₃, hl', h₁, h₂, h₃⟩ := exists_isAtomList_three a
          (fun z => ∃ b ∈ U, b < z) fun z => z.1 ≤ H
        have hle : ∀ z ∈ l₁ ++ l₂, z.1 ≤ H := fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · obtain ⟨haz, b, hb, hbz⟩ := (h₁ z).1 hz
            rw [← eq_join a b z ha (hUy b hb) (hUa b hb) haz hbz]
            exact sup_le (hTH a haT) (hTH b (hUT b hb))
          · exact ((h₂ z).1 hz).2.2
        refine ⟨l₁ ++ (l₂ ++ l₃), ?_, l₁, l₂ ++ l₃, rfl, fun z hz => ((h₁ z).1 hz).2, ?_⟩
        · rw [← List.append_assoc]
          refine ih a ha.lt _ _ (by rwa [List.append_assoc]) (.inr ⟨H, hH, hxH, hTH a haT, hle,
            fun w hw hzw => hs w (le_trans (show y.1 ≤ a.1 from ha.le) hw)
            fun c hc => ?_⟩)
          by_cases hca : c = a
          · rwa [hca]
          · obtain ⟨z, hz, haz, hcz⟩ := join a c ha ((hl.2 c).1 (List.mem_append_left _ hc)) hca
              fun hx => hxH (hx.trans (sup_le (hTH a haT) (hTH c hc)))
            refine le_trans hcz.le (hzw z ?_)
            by_cases hU' : ∃ b ∈ U, b < z
            · exact List.mem_append_left _ ((h₁ z).2 ⟨haz, hU'⟩)
            · exact List.mem_append_right _ ((h₂ z).2 ⟨haz, hU',
                hz ▸ sup_le (hTH a haT) (hTH c hc)⟩)
        · intro z hz b hb hbz
          rcases List.mem_append.1 hz with hz | hz
          · exact ((h₂ z).1 hz).2.1 ⟨b, hb, hbz⟩
          · exact ((h₃ z).1 hz).2.1 ⟨b, hb, hbz⟩
      · -- all elements of the initial segment are before `a`
        obtain ⟨K, haK, hxK, hK, hKs⟩ := exists_coatom_above (T := {c | ∃ z ∈ T, z.1 = c})
          (by rintro _ ⟨c, hc, rfl⟩; exact hTy c hc) hH hxH
          (fun w hw h => hs w hw fun z hz => h _ ⟨z, hz, rfl⟩) ha.le hxa
        obtain ⟨l₁, l₂, l₃, hl', h₁, h₂, h₃⟩ := exists_isAtomList_three a
          (fun z => z.1 ≤ K ∧ ∃ c ∈ T, c < z) fun z => ∃ b ∈ U, b < z
        refine ⟨l₁ ++ (l₂ ++ l₃), ih a ha.lt _ _ hl' (.inr ⟨K, hK, hxK, haK,
          fun z hz => ((h₁ z).1 hz).2.1, fun w hw hzw => hKs w hw ?_⟩), l₁ ++ l₂, l₃,
          (List.append_assoc _ _ _).symm, ?_, ?_⟩
        · rintro _ ⟨c, hc, rfl⟩ hcK
          obtain ⟨z, hz, haz, hcz⟩ := join a c ha ((hl.2 c).1 (List.mem_append_left _ hc))
            (fun e => haT (e ▸ hc)) fun hx => hxK (hx.trans (sup_le haK hcK))
          exact le_trans hcz.le (hzw z ((h₁ z).2 ⟨haz, hz ▸ sup_le haK hcK, c, hc, hcz⟩))
        · intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · obtain ⟨c, hc, hcz⟩ := ((h₁ z).1 hz).2.2
            exact ⟨c, hTU c hc, hcz⟩
          · exact ((h₂ z).1 hz).2.2
        · exact fun z hz b hb hbz => ((h₃ z).1 hz).2.2 ⟨b, hb, hbz⟩
    choose! n hn hm using next
    refine .intro n hl.1 hl.2 hn (fun u a v e => ?_) fun u a v e b hb Y haY hbY => ?_
    · have ha : y ⋖ a := (hl.2 a).1 (e ▸ by simp)
      have hu : (T ++ R).takeWhile (· ≠ a) = u := by
        have hnd := hl.1
        rw [e] at hnd ⊢
        have hau : ∀ b ∈ u, b ≠ a := fun b hb =>
          (List.nodup_append.1 hnd).2.2 b hb a List.mem_cons_self
        rw [List.takeWhile_append_of_pos (by simpa using hau)]
        simp
      have := hm a ha
      rwa [hu] at this
    · have ha : y ⋖ a := (hl.2 a).1 (e ▸ by simp)
      have huy : ∀ c ∈ u, y ⋖ c := fun c hc => (hl.2 c).1 (e ▸ List.mem_append_left _ hc)
      have hua : ∀ c ∈ u, c ≠ a := fun c hc => by
        have hnd := hl.1
        rw [e] at hnd
        exact (List.nodup_append.1 hnd).2.2 c hc a List.mem_cons_self
      have hle : a.1 ⊔ b.1 ≤ Y.1 := sup_le haY.le hbY.le
      by_cases hxab : x ≤ a.1 ⊔ b.1
      · have hY : Y.1 = ⊤ := Y.2 (hxab.trans hle)
        have hxa : ¬ x ≤ a.1 := fun h => (show a.1 < Y.1 from haY).ne ((a.2 h).trans hY.symm)
        have hTu : ∀ c ∈ T, c ∈ u := by
          rcases initial_segment hl.1 e with ⟨haT, huT⟩ | ⟨-, h⟩
          · exact absurd (hxab.trans (sup_le (hTH a haT) (hTH b (huT b hb)))) hxH
          · exact h
        by_cases hex : ∃ c ∈ u, ¬ x ≤ a.1 ⊔ c.1
        · obtain ⟨c, hc, hxc⟩ := hex
          obtain ⟨z, -, haz, hcz⟩ := join a c ha (huy c hc) (hua c hc) hxc
          exact ⟨z, haz, show z.1 ≤ Y.1 from le_trans le_top hY.ge, c, hc, hcz⟩
        · push Not at hex
          have ha' := covBy_filterComplementTop_iff.1 ha
          have hj : ∀ c ∈ u, a.1 ⋖ a.1 ⊔ c.1 ∧ a.1 ⊔ c.1 = a.1 ⊔ x := fun c hc => by
            have hc' := covBy_filterComplementTop_iff.1 (huy c hc)
            have hcov := covBy_sup_of_covBy hc' ha'.le fun hle => hua c hc (Subtype.ext
              ((ha'.eq_or_eq hc'.le hle).resolve_left hc'.ne'))
            exact ⟨hcov, ((hcov.eq_or_eq le_sup_left (sup_le le_sup_left (hex c hc))).resolve_left
              fun e => hxa (sup_eq_left.1 e)).symm⟩
          have hHx : H ≤ a.1 ⊔ x := hs _ (ha'.le.trans le_sup_left) fun c hc =>
            (hj c (hTu c hc)).2 ▸ le_sup_right
          have htop : a.1 ⊔ x = ⊤ := (hH.eq_or_eq hHx le_top).resolve_left fun e =>
            hxH (e ▸ le_sup_right)
          have hcov := (hj b hb).1
          rw [(hj b hb).2, htop] at hcov
          exact ⟨Y, covBy_filterComplementTop_iff.2 (by rw [hY]; exact hcov), le_rfl, b, hb, hbY⟩
      · obtain ⟨z, hz, haz, hbz⟩ := join a b ha (huy b hb) (hua b hb) hxab
        exact ⟨z, haz, show z.1 ≤ Y.1 from hz ▸ hle, b, hb, hbz⟩

/-- The poset `L ∖ [x, ⊤]`, with a greatest element added, has a recursive atom ordering. -/
theorem exists_isRecursiveAtomOrder_filterComplement (hx : x ≠ ⊥) :
    ∃ l, IsRecursiveAtomOrder (⟨⊥, fun h => absurd (le_bot_iff.1 h) hx⟩ : FilterComplementTop x)
      l := by
  obtain ⟨H, -, hxH, hH⟩ := exists_coatom_not_ge (x := x) (y := ⊥) fun h => hx (le_bot_iff.1 h)
  obtain ⟨T, R, hl, h₁, h₂⟩ := exists_isAtomList
    (⟨⊥, fun h => absurd (le_bot_iff.1 h) hx⟩ : FilterComplementTop x) fun z => z.1 ≤ H
  refine ⟨_, isRecursiveAtomOrder_filterComplement _ T R hl (.inr ⟨H, hH, hxH, bot_le, h₁,
    fun w _ hw => le_iff_atom_le_imp.2 fun c hc hcH => ?_⟩)⟩
  let c' : FilterComplementTop x := ⟨c, fun h => absurd (h.trans hcH) hxH⟩
  have hc' : c' ∈ T ++ R := (hl.2 c').2 (covBy_filterComplementTop_iff.2 (bot_covBy_iff.2 hc))
  exact hw c' ((List.mem_append.1 hc').resolve_right fun h => h₂ c' h hcH)

/-! ### Shellability -/

/-- The poset `L ∖ [x, ⊤]` is pure: if `L` has rank `d + 1`, its maximal chains have `d + 1`
elements. -/
theorem isPure_filterComplement (hx : x ≠ ⊥) {d : ℕ} (hd : Order.height (⊤ : L) = (d + 1 : ℕ)) :
    (orderComplex {y : L // ¬ x ≤ y}).toPreAbstractSimplicialComplex.IsPure d := by
  have hcov : ∀ {y z : {y : L // ¬ x ≤ y}}, y ⋖ z → y.1 ⋖ z.1 := fun {y z} h =>
    ⟨h.lt, fun w h₁ h₂ => h.2 (c := ⟨w, fun h => z.2 (h.trans h₂.le)⟩) h₁ h₂⟩
  have hfin : ∀ y : L, ((Order.height y).toNat : ℕ∞) = Order.height y := fun y =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (hd ▸ ENat.natCast_ne_top _)
      (Order.height_mono (le_top : y ≤ ⊤)))
  have hr : ∀ y z : L, y ⋖ z → (Order.height z).toNat = (Order.height y).toNat + 1 := by
    intro y z h
    have := height_covBy h
    rw [← hfin y, ← hfin z] at this
    exact_mod_cast this
  obtain ⟨g, hg⟩ := exists_gradeOrder (P := {y : L // ¬ x ≤ y})
    (r := fun y => (Order.height y.1).toNat) fun y z h => hr _ _ (hcov h)
  let g' : GradeMinOrder ℕ {y : L // ¬ x ≤ y} :=
    { g with
      isMin_grade := fun y hy => by
        have hy' : y.1 = ⊥ := le_bot_iff.1 (hy (b := ⟨⊥, fun h => hx (le_bot_iff.1 h)⟩)
          (show (⊥ : L) ≤ y.1 from bot_le))
        have : g.grade y = 0 := by rw [hg, hy']; simp
        rw [this]
        exact isMin_bot }
  refine Order.isPure_orderComplex_of_finite fun y hy => ?_
  obtain ⟨H, hyH, hxH, hH⟩ := exists_coatom_not_ge y.2
  have hyH' : y.1 = H := le_antisymm hyH (hy (b := ⟨H, hxH⟩) hyH)
  change g.grade y = d
  rw [hg, hyH']
  have := hr H ⊤ hH
  rw [hd, ENat.toNat_natCast] at this
  omega

/-- If the rank of `L` is at least two, there is an element different from `⊥` that is not above
`x`. -/
theorem nonempty_filterComplement_bot (hx : x ≠ ⊥) {d : ℕ}
    (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) : Nonempty {y : L // y ≠ ⊥ ∧ ¬ x ≤ y} := by
  obtain ⟨H, -, hxH, hH⟩ := exists_coatom_not_ge (x := x) (y := ⊥) fun h => hx (le_bot_iff.1 h)
  refine ⟨⟨H, ?_, hxH⟩⟩
  rintro rfl
  have := height_covBy hH
  rw [hd, Order.height_bot] at this
  have : d + 2 = 0 + 1 := by exact_mod_cast this
  omega

/-- **Geometric lattices without a principal filter are shellable** (Wachs and Walker), without the
least element: if `L` has rank `d + 2` and `x ≠ ⊥`, the order complex of `L ∖ ({⊥} ∪ [x, ⊤])` is
shellable of dimension `d`. -/
theorem isShellable_filterComplement_bot (hx : x ≠ ⊥) {d : ℕ}
    (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    (orderComplex {y : L // y ≠ ⊥ ∧ ¬ x ≤ y}).toPreAbstractSimplicialComplex.IsShellable d := by
  have hbot : x ≤ ⊥ → (⊥ : L) = ⊤ := fun h => absurd (le_bot_iff.1 h) hx
  let _ : BoundedOrder (FilterComplementTop x) :=
    { top := ⟨⊤, fun _ => rfl⟩
      le_top := fun y => show y.1 ≤ ⊤ from le_top
      bot := ⟨⊥, hbot⟩
      bot_le := fun y => show ⊥ ≤ y.1 from bot_le }
  let j : {y : L // y ≠ ⊥ ∧ ¬ x ≤ y} ↪o FilterComplementTop x :=
    ⟨⟨fun y => ⟨y.1, fun h => absurd h y.2.2⟩, fun y z h => Subtype.ext (by
      have := congrArg Subtype.val h
      exact this)⟩, Iff.rfl⟩
  have hj : ∀ y, (∃ p, j p = y) ↔ y ≠ ⊥ ∧ y ≠ ⊤ := by
    intro y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨fun h => p.2.1 (congrArg Subtype.val h),
        fun h => p.2.2 (le_top.trans (congrArg Subtype.val h).ge)⟩
    · rintro ⟨h₀, h₁⟩
      exact ⟨⟨y.1, fun h => h₀ (Subtype.ext h), fun h => h₁ (Subtype.ext (y.2 h))⟩, rfl⟩
  have hpure := isPure_filterComplement hx hd
  have := nonempty_filterComplement_bot hx hd
  obtain ⟨l, hl⟩ := exists_isRecursiveAtomOrder_filterComplement hx
  refine isShellable_iff_isNonpureShellable.2
    ⟨IsRecursiveAtomOrder.isNonpureShellable_orderComplex hj hl, ?_⟩
  exact isPure_orderComplex_compl_of_cone (b := ⟨⊥, fun h => hx (le_bot_iff.1 h)⟩)
    (ι := ⟨⟨fun y : {y : L // y ≠ ⊥ ∧ ¬ x ≤ y} => (⟨y.1, y.2.2⟩ : {y : L // ¬ x ≤ y}), fun y z h =>
      Subtype.ext (by
        have := congrArg Subtype.val h
        exact this)⟩, Iff.rfl⟩)
    (fun y => ⟨by rintro ⟨p, rfl⟩ h; exact p.2.1 (congrArg Subtype.val h),
      fun h => ⟨⟨y.1, fun e => h (Subtype.ext e), y.2⟩, rfl⟩⟩)
    (fun y => .inr (show (⊥ : L) ≤ y.1 from bot_le)) hpure

/-- **Geometric lattices without a principal filter are shellable** (Wachs and Walker): if `L` is a
finite geometric lattice of rank `d + 1` and `x ≠ ⊥`, the order complex of the poset `L ∖ [x, ⊤]` is
shellable of dimension `d`. -/
theorem isShellable_filterComplement (hx : x ≠ ⊥) {d : ℕ}
    (hd : Order.height (⊤ : L) = (d + 1 : ℕ)) :
    (orderComplex {y : L // ¬ x ≤ y}).toPreAbstractSimplicialComplex.IsShellable d := by
  classical
  have hb : ¬ x ≤ ⊥ := fun h => hx (le_bot_iff.1 h)
  cases d with
  | zero =>
    -- the poset has only one element
    have hpure := isPure_filterComplement hx hd
    have hone : ∀ y : {y : L // ¬ x ≤ y}, y = ⟨⊥, hb⟩ := fun y => by
      by_contra hne
      have hmem : ({⟨⊥, hb⟩, y} : Finset {y : L // ¬ x ≤ y}) ∈ orderComplex _ := by
        refine mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, fun a ha b hb' => ?_⟩
        have hle : ∀ z : {y : L // ¬ x ≤ y}, (⟨⊥, hb⟩ : {y : L // ¬ x ≤ y}) ≤ z := fun z =>
          show (⊥ : L) ≤ z.1 from bot_le
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact .inl (hle b)
        rcases Finset.mem_insert.1 hb' with rfl | hb'
        · exact .inr (hle a)
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb']
        exact .inl le_rfl
      have := hpure.card_le hmem
      rw [Finset.card_pair (Ne.symm hne)] at this
      omega
    have : Unique {y : L // ¬ x ≤ y} := ⟨⟨⟨⊥, hb⟩⟩, hone⟩
    exact isShellable_orderComplex_of_total Nat.card_unique fun y z =>
      .inl (Subsingleton.elim y z).le
  | succ d =>
    have h := isShellable_filterComplement_bot hx hd
    have := nonempty_filterComplement_bot hx hd
    exact isShellable_orderComplex_of_cone (b := ⟨⊥, hb⟩)
      (ι := ⟨⟨fun y : {y : L // y ≠ ⊥ ∧ ¬ x ≤ y} => (⟨y.1, y.2.2⟩ : {y : L // ¬ x ≤ y}),
        fun y z h => Subtype.ext (by
          have := congrArg Subtype.val h
          exact this)⟩, Iff.rfl⟩)
      (fun y => ⟨by rintro ⟨p, rfl⟩ h; exact p.2.1 (congrArg Subtype.val h),
        fun h => ⟨⟨y.1, fun e => h (Subtype.ext e), y.2⟩, rfl⟩⟩)
      (fun y => .inr (show (⊥ : L) ≤ y.1 from bot_le)) h

end Order

end TopComb.ShellableLattices
