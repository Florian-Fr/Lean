module

public import TopComb.Index.Invariants
public import TopComb.Index.JoinQuotient
public import TopComb.Index.JoinValues
public import TopComb.Spaces.GeometricJoin

/-!
# The `ℤ₂`-index of the join of two `ℤ₂`-spaces

A group acting on spaces `X` and `Y` acts on their join `X ∗ Y` (`QuotientJoin X Y`, the quotient
of `X × Y × [0, 1]` of Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*) by
`g • [x, y, t] = [g • x, g • y, t]`. For two `ℤ₂`-spaces this is the `ℤ₂`-space `X ∗ Y` of
Proposition 5.3.2(iii) of the book, and `ind (X ∗ Y) ≤ ind X + ind Y + 1`
(`Z2.ind_quotientJoin_succ_le`, in the additive form through `WithBot.succ`, which sends the index
`-1` of the empty space to `0`). The proof descends the join of two sphere maps through the
quotient (`indexLE_of_joinQuotient`).
-/

@[expose] public section

noncomputable section

open Topology unitInterval

namespace TopComb

namespace QuotientJoin

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Action

variable [Monoid G] [MulAction G X] [MulAction G Y]

/-- The diagonal action on the join: `g • [x, y, t] = [g • x, g • y, t]`. -/
instance : SMul G (QuotientJoin X Y) where
  smul g := Quotient.map (fun p : X × Y × I => (g • p.1, g • p.2.1, p.2.2)) fun a b h => by
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2, congrArg (g • ·) h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, congrArg (g • ·) h3⟩)

theorem smul_mk (g : G) (p : X × Y × I) :
    g • mk p = mk (g • p.1, g • p.2.1, p.2.2) :=
  rfl

theorem exists_mk (z : QuotientJoin X Y) : ∃ p, mk p = z :=
  Quotient.exists_rep z

instance : MulAction G (QuotientJoin X Y) where
  one_smul z := by
    obtain ⟨p, rfl⟩ := exists_mk z
    rw [smul_mk, one_smul, one_smul]
  mul_smul g h z := by
    obtain ⟨p, rfl⟩ := exists_mk z
    rw [smul_mk, smul_mk, smul_mk, mul_smul, mul_smul]

end Action

/-- The join of an empty space with any space is empty. -/
theorem isEmpty_left [IsEmpty X] : IsEmpty (QuotientJoin X Y) :=
  ⟨fun z => by obtain ⟨p, -⟩ := exists_mk z; exact isEmptyElim p.1⟩

/-- The join of any space with an empty space is empty. -/
theorem isEmpty_right [IsEmpty Y] : IsEmpty (QuotientJoin X Y) :=
  ⟨fun z => by obtain ⟨p, -⟩ := exists_mk z; exact isEmptyElim p.2.1⟩

/-- The quotient map with the reversed join parameter, `(x, y, t) ↦ [x, y, 1 - t]`: at `t = 1`
the first point does not matter, at `t = 0` the second (the parametrization of
`indexLE_of_joinQuotient`). -/
def reversedMk : C(X × Y × I, QuotientJoin X Y) :=
  ⟨fun p => mk (p.1, p.2.1, σ p.2.2),
    continuous_quotient_mk'.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (continuous_symm.comp continuous_snd.snd)))⟩

theorem isQuotientMap_reversedMk : IsQuotientMap (reversedMk : X × Y × I → QuotientJoin X Y) := by
  let e : X × Y × I ≃ₜ X × Y × I :=
    { toFun := fun p => (p.1, p.2.1, σ p.2.2)
      invFun := fun p => (p.1, p.2.1, σ p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_symm.comp continuous_snd.snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_symm.comp continuous_snd.snd)) }
  exact isQuotientMap_quotient_mk'.comp e.isQuotientMap

theorem reversedMk_fibers (p p' : X × Y × I) (h : reversedMk p = reversedMk p') :
    (p.2.2 : ℝ) = p'.2.2 ∧ (p.2.2.val < 1 → p.1 = p'.1) ∧ (0 < p.2.2.val → p.2.1 = p'.2.1) := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  have hσ {s : I} {c : I} (hs : σ s = c) : s = σ c := by rw [← hs, symm_symm]
  rcases Quotient.exact h with he | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    rw [hσ he.symm, symm_symm]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · dsimp only at h1 h2 h3
    have ht : t = 1 := by rw [hσ h1, symm_zero]
    have ht' : t' = 1 := by rw [hσ h2, symm_zero]
    subst ht ht'
    exact ⟨rfl, fun h => absurd h (lt_irrefl _), fun _ => h3⟩
  · dsimp only at h1 h2 h3
    have ht : t = 0 := by rw [hσ h1, symm_one]
    have ht' : t' = 0 := by rw [hσ h2, symm_one]
    subst ht ht'
    exact ⟨rfl, fun _ => h3, fun h => absurd h (lt_irrefl _)⟩

end QuotientJoin

namespace Z2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction ℤˣ X]
  [MulAction ℤˣ Y]

/-- **Index bound for the join of two `ℤ₂`-spaces.** If `ind X ≤ a` and `ind Y ≤ b`, then
`ind (X ∗ Y) ≤ a + b + 1`. -/
theorem indexLE_quotientJoin {a b : ℕ} (hX : IndexLE X a) (hY : IndexLE Y b) :
    IndexLE (QuotientJoin X Y) (a + b + 1) :=
  indexLE_of_joinQuotient QuotientJoin.reversedMk QuotientJoin.isQuotientMap_reversedMk
    (fun _ => rfl) QuotientJoin.reversedMk_fibers hX hY

/-- **The index of a join of `ℤ₂`-spaces is at most the sum of the indices plus one.**
Proposition 5.3.2(iii) of J. Matoušek, *Using the Borsuk–Ulam Theorem*: for `ℤ₂`-spaces `X` and
`Y`, `ind (X ∗ Y) ≤ ind X + ind Y + 1`, in the additive form
`ind (X ∗ Y) + 1 ≤ (ind X + 1) + (ind Y + 1)` through `WithBot.succ` (`-1 ↦ 0`, `∞ ↦ ∞`), which
includes empty and infinite-index factors. -/
theorem ind_quotientJoin_succ_le :
    WithBot.succ (ind (QuotientJoin X Y)) ≤ WithBot.succ (ind X) + WithBot.succ (ind Y) := by
  apply withBotSucc_le_add_of_nat_bounds
  · intro hX
    have : IsEmpty X := ind_eq_bot_iff.mp hX
    have : IsEmpty (QuotientJoin X Y) := QuotientJoin.isEmpty_left
    rw [ind_eq_bot_iff.mpr this]
    exact bot_le
  · intro hY
    have : IsEmpty Y := ind_eq_bot_iff.mp hY
    have : IsEmpty (QuotientJoin X Y) := QuotientJoin.isEmpty_right
    rw [ind_eq_bot_iff.mpr this]
    exact bot_le
  · intro a b ha hb
    exact ind_le_iff.mpr (indexLE_quotientJoin (ind_le_iff.mp ha) (ind_le_iff.mp hb))

end Z2

end TopComb
