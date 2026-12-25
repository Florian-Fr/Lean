module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Fintype.Powerset

/-!
# The theorem of de Bruijn and Erdős on pairs in blocks

N. G. de Bruijn and P. Erdős, *On a combinatorial problem*, Indag. Math. 10 (1948), 421–423.

Let `S` be a family of proper subsets of a set `X` with `n ≥ 2` elements, such that any two points
of `X` are in exactly one member of `S`. Then `S` has at least `n` members. If it has exactly `n`
members, one of the following holds.

* There is a point `x` such that `S` consists of the complement of `x` and the pairs `{x, y}`,
  `y ≠ x` (a near pencil).
* `S` is the set of lines of a projective plane with points `X`: there is `k ≥ 3` with
  `n = k (k - 1) + 1` such that all members of `S` have `k` points, every point is in `k` members
  and any two members have exactly one common point.

The inequality is Mathlib's `Configuration.HasLines.card_le`. In the case of equality any two lines
meet, by `Configuration.HasLines.hasPoints`. If the points are not covered by two lines, there are
three points in general position in the sense of Mathlib's `Configuration.ProjectivePlane`. If they
are covered by two lines, and both lines have two points that are not on the other one, then two of
the joining lines have no common point; hence one of the lines has only one such point.
-/

@[expose] public section

open Finset Configuration

namespace TopComb

/-- Let any two points of a finite nondegenerate configuration be on a line, and let the numbers of
points and lines be equal. Then all points but one are on a line, or the configuration is a
projective plane (N. G. de Bruijn and P. Erdős, *On a combinatorial problem*, 1948). -/
theorem nearPencil_or_projectivePlane {P L : Type*} [Membership P L] [HasLines P L] [Fintype P]
    [Fintype L] [Nonempty P] (h : Fintype.card P = Fintype.card L) :
    (∃ (p : P) (l : L), p ∉ l ∧ ∀ q, q ≠ p → q ∈ l) ∨ Nonempty (ProjectivePlane P L) := by
  let hpts := HasLines.hasPoints h
  have uniq : ∀ {p q : P} {l m : L}, p ∈ l → q ∈ l → p ∈ m → q ∈ m → p ≠ q → l = m :=
    fun h₁ h₂ h₃ h₄ hne => (Nondegenerate.eq_or_eq h₁ h₂ h₃ h₄).resolve_left hne
  have line : ∀ {p q : P}, p ≠ q → ∃ l : L, p ∈ l ∧ q ∈ l := fun hne =>
    ⟨HasLines.mkLine hne, HasLines.mkLine_ax hne⟩
  by_contra! hcon
  obtain ⟨hnp, hpp⟩ := hcon
  by_cases hcov : ∃ l₁ l₂ : L, ∀ q, q ∈ l₁ ∨ q ∈ l₂
  · -- Two points on each of two covering lines give two joining lines without a common point.
    obtain ⟨l₁, l₂, hcov⟩ := hcov
    obtain ⟨c, hc⟩ := Nondegenerate.exists_point (P := P) l₁
    obtain ⟨d, hdc, hd⟩ := hnp c l₁ hc
    obtain ⟨a, ha⟩ := Nondegenerate.exists_point (P := P) l₂
    obtain ⟨b, hba, hb⟩ := hnp a l₂ ha
    have hc₂ := (hcov c).resolve_left hc
    have hd₂ := (hcov d).resolve_left hd
    have ha₁ := (hcov a).resolve_right ha
    have hb₁ := (hcov b).resolve_right hb
    obtain ⟨m, ham, hcm⟩ := line (show a ≠ c from fun e => hc (e ▸ ha₁))
    obtain ⟨m', hbm, hdm⟩ := line (show b ≠ d from fun e => hd (e ▸ hb₁))
    have hmm : m ≠ m' := fun e => hc (uniq ham (e ▸ hbm) ha₁ hb₁ hba.symm ▸ hcm)
    obtain ⟨hp, hp'⟩ := HasPoints.mkPoint_ax (P := P) hmm
    generalize HasPoints.mkPoint (P := P) hmm = p at hp hp'
    rcases hcov p with hp₁ | hp₂
    · have hpa : p = a := by
        by_contra hne
        exact hc (uniq hp ham hp₁ ha₁ hne ▸ hcm)
      exact hd (uniq (hpa ▸ hp') hbm ha₁ hb₁ hba.symm ▸ hdm)
    · have hpc : p = c := by
        by_contra hne
        exact ha (uniq hp hcm hp₂ hc₂ hne ▸ ham)
      exact hb (uniq (hpc ▸ hp') hdm hc₂ hd₂ hdc.symm ▸ hbm)
  · -- Otherwise there are three points in general position.
    push Not at hcov
    obtain ⟨p₂⟩ := ‹Nonempty P›
    obtain ⟨l, hl⟩ := Nondegenerate.exists_line (L := L) p₂
    obtain ⟨p₃, hp₃₂, -⟩ := hnp p₂ l hl
    obtain ⟨l₂, h₂₂, h₃₂⟩ := line hp₃₂.symm
    obtain ⟨q, hq⟩ := Nondegenerate.exists_point (P := P) l₂
    obtain ⟨l₃, h₂₃, hq₃⟩ := line (show p₂ ≠ q from fun e => hq (e ▸ h₂₂))
    have h₃₃ : p₃ ∉ l₃ := fun h' => hq (uniq h₂₃ h' h₂₂ h₃₂ hp₃₂.symm ▸ hq₃)
    obtain ⟨p₁, h₁₂, h₁₃⟩ := hcov l₂ l₃
    have h12 : p₁ ≠ p₂ := fun e => h₁₂ (e ▸ h₂₂)
    have h13 : p₁ ≠ p₃ := fun e => h₁₂ (e ▸ h₃₂)
    obtain ⟨m, hm₁, hm₂⟩ := line h12
    obtain ⟨m', hm₁', hm₃⟩ := line h13
    obtain ⟨r, hr, hr'⟩ := hcov m m'
    obtain ⟨l₁, h₁₁, hr₁⟩ := line (show p₁ ≠ r from fun e => hr (e ▸ hm₁))
    exact hpp.elim
      { hpts, ‹HasLines P L› with
        exists_config := ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃,
          fun h' => hr (uniq h₁₁ h' hm₁ hm₂ h12 ▸ hr₁), h₂₂, h₂₃,
          fun h' => hr' (uniq h₁₁ h' hm₁' hm₃ h13 ▸ hr₁), h₃₂, h₃₃⟩ }

variable {X : Type*} [Fintype X] {S : Finset (Finset X)}

/-- The incidence relation between points and members of a family of finite sets. -/
@[instance_reducible]
def blockMembership (S : Finset (Finset X)) : Membership X S := ⟨fun A x => x ∈ A.1⟩

/-- Proper subsets of a set with at least two elements that contain any two points exactly once
form a nondegenerate configuration with a line through any two points. -/
@[instance_reducible]
noncomputable def blockHasLines [Nontrivial X] (hproper : ∀ A ∈ S, A ≠ univ)
    (hpair : ∀ x y, x ≠ y → ∃! A, A ∈ S ∧ x ∈ A ∧ y ∈ A) :
    @HasLines X S (blockMembership S) :=
  let _ := blockMembership S
  have huniq : ∀ {x y : X} {A B : S}, x ∈ A.1 → y ∈ A.1 → x ∈ B.1 → y ∈ B.1 → x ≠ y → A = B :=
    fun {_ _ A B} h₁ h₂ h₃ h₄ hne =>
      Subtype.ext ((hpair _ _ hne).unique ⟨A.2, h₁, h₂⟩ ⟨B.2, h₃, h₄⟩)
  have hline : ∀ {x y : X}, x ≠ y → ∃ A : S, x ∈ A.1 ∧ y ∈ A.1 := fun hne =>
    let ⟨A, ⟨hA, h⟩, _⟩ := hpair _ _ hne
    ⟨⟨A, hA⟩, h⟩
  have hpoint : ∀ A : S, ∃ x, x ∉ A.1 := fun A => by
    simpa [eq_univ_iff_forall] using hproper A.1 A.2
  { exists_point := hpoint
    exists_line := fun x => by
      obtain ⟨y, hyx⟩ := exists_ne x
      obtain ⟨A, hxA, hyA⟩ := hline hyx.symm
      obtain ⟨z, hz⟩ := hpoint A
      obtain ⟨B, hyB, hzB⟩ := hline (show y ≠ z from fun e => hz (e ▸ hyA))
      exact ⟨B, fun hxB => hz (huniq hxA hyA hxB hyB hyx.symm ▸ hzB)⟩
    eq_or_eq := fun {x y A B} h₁ h₂ h₃ h₄ => or_iff_not_imp_left.mpr (huniq h₁ h₂ h₃ h₄)
    mkLine := fun h => (hline h).choose
    mkLine_ax := fun h => (hline h).choose_spec }

/-- **The de Bruijn–Erdős theorem, inequality** (N. G. de Bruijn and P. Erdős, *On a combinatorial
problem*, 1948). If proper subsets of a set with `n ≥ 2` elements contain any two points exactly
once, there are at least `n` of them. -/
theorem card_le_card_of_existsUnique_pair [Nontrivial X] (hproper : ∀ A ∈ S, A ≠ univ)
    (hpair : ∀ x y, x ≠ y → ∃! A, A ∈ S ∧ x ∈ A ∧ y ∈ A) : Fintype.card X ≤ #S := by
  let _ := blockMembership S
  let _ := blockHasLines hproper hpair
  simpa using HasLines.card_le X S

/-- A family of more than one set with at least two points each, such that any two points are in
exactly one of the sets, consists of proper subsets. -/
theorem ne_univ_of_one_lt_card (hcard : 1 < #S) (htwo : ∀ A ∈ S, 2 ≤ #A)
    (hpair : ∀ x y, x ≠ y → ∃! A, A ∈ S ∧ x ∈ A ∧ y ∈ A) : ∀ A ∈ S, A ≠ univ := by
  rintro _ hA rfl
  obtain ⟨B, hB, hne⟩ := exists_mem_ne hcard univ
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (htwo B hB)
  exact hne ((hpair x y hxy).unique ⟨hB, hx, hy⟩ ⟨hA, mem_univ _, mem_univ _⟩)

/-- **The de Bruijn–Erdős theorem, case of equality** (N. G. de Bruijn and P. Erdős, *On a
combinatorial problem*, 1948). Let `S` consist of `n` proper subsets of a set `X` with `n ≥ 2`
elements, such that any two points are in exactly one member of `S`. Then `S` consists of the
complement of a point `x` and all pairs `{x, y}`, `y ≠ x`, or there is `k ≥ 3` such that
`n = k (k - 1) + 1`, every member of `S` has `k` points, every point is in `k` members of `S`, and
any two members have exactly one common point. -/
theorem nearPencil_or_projectivePlane_of_card_eq [DecidableEq X] [Nontrivial X]
    (hproper : ∀ A ∈ S, A ≠ univ)
    (hpair : ∀ x y, x ≠ y → ∃! A, A ∈ S ∧ x ∈ A ∧ y ∈ A) (hcard : #S = Fintype.card X) :
    (∃ x, S = insert {x}ᶜ (({x}ᶜ : Finset X).image fun y => {x, y})) ∨
      ∃ k, 3 ≤ k ∧ Fintype.card X = k * (k - 1) + 1 ∧ (∀ A ∈ S, #A = k) ∧
        (∀ x, #{A ∈ S | x ∈ A} = k) ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → #(A ∩ B) = 1 := by
  let _ := blockMembership S
  let _ := blockHasLines hproper hpair
  rcases nearPencil_or_projectivePlane (P := X) (L := S) (by simpa using hcard.symm) with
    ⟨x, A, hxA, hA⟩ | hpp
  · refine Or.inl ⟨x, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · -- The near pencil at `x` is contained in `S`.
      have hAx : A.1 = {x}ᶜ := by
        ext y
        rw [mem_compl, mem_singleton]
        exact ⟨fun hy e => hxA (show x ∈ A.1 from e ▸ hy), hA y⟩
      intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact hAx ▸ A.2
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
      have hyx : y ≠ x := by simpa using hy
      obtain ⟨B, ⟨hBS, hxB, hyB⟩, -⟩ := hpair x y hyx.symm
      convert hBS
      ext z
      rw [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> assumption
      · intro hz
        by_contra! hne
        have hBA := (hpair z y hne.2).unique ⟨hBS, hz, hyB⟩ ⟨A.2, hA z hne.1, hA y hyx⟩
        exact hxA (show x ∈ A.1 from hBA ▸ hxB)
    · rw [hcard, card_insert_of_notMem, card_image_of_injOn, card_compl, card_singleton]
      · have := Fintype.card_pos (α := X)
        omega
      · intro y hy z hz hyz
        have hyx : y ≠ x := by simpa using hy
        have : y ∈ ({x, z} : Finset X) := (show ({x, y} : Finset X) = {x, z} from hyz) ▸ by simp
        simpa [hyx] using this
      · intro h
        obtain ⟨y, -, hy⟩ := mem_image.mp h
        have : x ∈ ({x}ᶜ : Finset X) := hy ▸ by simp
        simp at this
  · let _ : ProjectivePlane X S := hpp.some
    refine Or.inr ⟨ProjectivePlane.order X S + 1, ?_, ?_, fun A hA => ?_, fun x => ?_,
      fun A hA B hB hne => ?_⟩
    · have := ProjectivePlane.one_lt_order X S
      omega
    · rw [ProjectivePlane.card_points X S, Nat.add_sub_cancel]
      ring
    · rw [← ProjectivePlane.pointCount_eq (P := X) (L := S) ⟨A, hA⟩]
      exact (Nat.card_eq_finsetCard A).symm
    · rw [← ProjectivePlane.lineCount_eq (P := X) (L := S) x, lineCount, ← Nat.card_eq_finsetCard]
      refine Nat.card_congr
        { toFun := fun B => ⟨⟨B.1, (mem_filter.mp B.2).1⟩, (mem_filter.mp B.2).2⟩
          invFun := fun B => ⟨B.1.1, mem_filter.mpr ⟨B.1.2, B.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · obtain ⟨p, hp, hpu⟩ := HasPoints.existsUnique_point X S ⟨A, hA⟩ ⟨B, hB⟩
        fun e => hne (Subtype.ext_iff.mp e)
      refine card_eq_one.mpr ⟨p, ?_⟩
      ext q
      rw [mem_inter, mem_singleton]
      exact ⟨fun hq => hpu q hq, fun hq => hq ▸ hp⟩

end TopComb
