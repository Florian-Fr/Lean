module

public import TopComb.BigradedAlgorithm.Double

/-! # Sorting and support in the two coordinate orders -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

/-- Lexicographic order on grades with a fixed last tie breaker. -/
def byGrade [Fintype I] (a : I → Grade) : OrderKey I :=
  ⟨LinearOrder.lift' (fun i => toLex (toLex (a i), Fintype.equivFin I i)) (by
    intro i j he
    exact (Fintype.equivFin I).injective
      (congrArg (fun z => (ofLex z).2) he))⟩

/-- Total comparison used for rows in a reduction. -/
def Earlier (o : OrderKey I) (i j : I) := @LE.le I o.ord.toLE i j

theorem earlier [Fintype I] {a : I → Grade} {i j : I}
    (h : Earlier (byGrade a) i j) : toLex (a i) ≤ toLex (a j) := by
  change toLex (toLex (a i), Fintype.equivFin I i) ≤
    toLex (toLex (a j), Fintype.equivFin I j) at h
  exact (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt (fun he => he.1.le)

theorem sorted_first [Fintype I] {a : I → Grade} {i j : I}
    (h : Earlier (byGrade a) i j) : (a i).1 ≤ (a j).1 :=
  (Prod.Lex.toLex_le_toLex.mp (earlier h)).elim le_of_lt (fun he => he.1.le)

theorem sorted_strict [Fintype I] {a : I → Grade} {i j : I} (h : a i < a j) :
    ¬ Earlier (byGrade a) j i := by
  intro he
  have hl : toLex (a i) < toLex (a j) := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases h.le.1.eq_or_lt with h₁ | h₁
    · exact .inr ⟨h₁, lt_of_le_of_ne h.le.2 (fun h₂ => h.ne (Prod.ext h₁ h₂))⟩
    exact .inl h₁
  exact hl.not_ge (earlier he)

namespace OrderKey

variable {o : OrderKey I} {M : Matrix I J K} {i r : I} {j : J}

theorem before (hp : @Pivot I J K o.ord _ M r j) (hi : M i j ≠ 0) : Earlier o i r := by
  let _ := o.ord
  exact le_of_not_gt (fun h => hi (hp.2 i h))

theorem survives [Fintype I] [Fintype J] {x : J → K}
    (hr : @Reduced I J K o.ord _ M) (hp : @Pivot I J K o.ord _ M i j) (hx : x j ≠ 0) :
    ∃ r, Earlier o i r ∧ (M *ᵥ x) r ≠ 0 := by
  let _ := o.ord
  exact last_survives hr hp hx

end OrderKey

/-- A chosen row for each column in both orders. -/
structure Tips (M : Matrix I J K) (a : I → Grade) [Fintype I] where
  /-- Last row in lexicographic order. -/
  lx : J → I
  /-- Last row in colexicographic order. -/
  cx : J → I
  lex : ∀ j, @Pivot I J K (byGrade a).ord _ M (lx j) j
  colex : ∀ j, @Pivot I J K (byGrade (Prod.swap ∘ a)).ord _ M (cx j) j
  left : @Reduced I J K (byGrade a).ord _ M
  right : @Reduced I J K (byGrade (Prod.swap ∘ a)).ord _ M

namespace Tips

variable [Fintype I] {M : Matrix I J K} {a : I → Grade} (t : Tips M a)

/-- The join of the support grades, computed from the two pivots. -/
def deg (j : J) : Grade := ((a (t.lx j)).1, (a (t.cx j)).2)

theorem graded : Graded a t.deg M := by
  intro j i hi
  by_contra h
  exact hi ⟨sorted_first (OrderKey.before (t.lex j) h),
    sorted_first (OrderKey.before (t.colex j) h)⟩

theorem reflects [Fintype J] {g : Grade} {x : J → K} (hx : M *ᵥ x ∈ piece K a g) :
    x ∈ piece K t.deg g := by
  intro j hj
  by_contra h
  obtain ⟨i, hi, he⟩ := OrderKey.survives t.left (t.lex j) h
  obtain ⟨l, hl, hl'⟩ := OrderKey.survives t.right (t.colex j) h
  have hi' : a i ≤ g := by by_contra hn; exact he (hx i hn)
  have hl'' : a l ≤ g := by by_contra hn; exact hl' (hx l hn)
  exact hj ⟨(sorted_first hi).trans hi'.1, (sorted_first hl).trans hl''.2⟩

end Tips

end TopComb.BigradedAlgorithm
