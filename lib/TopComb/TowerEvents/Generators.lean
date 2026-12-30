module

public import TopComb.TowerEvents.Chains
public import TopComb.TowerBases.Generator
public import TopComb.TowerBases.Simplices

/-!
# The row labels of a minimal presentation

For the simplicial chains, the generator indices of the algebraic
construction in §5 coincide with the simplex generators in Definition 2.
Consequently the number of rows is the cardinality of the corresponding
stratum of the compact representation.
-/

@[expose] public section

noncomputable section

open TopComb.PosetTowers Finset
open scoped Classical

universe u v

namespace TopComb.TowerEvents

variable {P : Type u} [PartialOrder P] {α : Type v}
    {V : P → Type u} [∀ x, LinearOrder (V x)]
    (T : Tower V) (lab : ∀ x, V x ↪ α)

open TauCeti AbstractSimplicialComplex TopComb.TowerBases

variable (k : Type) [Field k] [CharP k 2] {x : P} {d : ℕ}

/-- Birth as a simplex is equivalent to birth as a basis vector in degree `d`. -/
theorem born_iff (i : RealizationCell (T.K x) d) :
    Born T x i.1.1 ↔ Fresh (simplices k T d) x i := by
  constructor
  · intro hb y h j he
    exact hb.2 y h _ j.1.2 ((column_iff T k h.le j i).mp he)
  · refine fun hf => ⟨i.1.2,?_⟩
    intro y h τ ht he
    obtain ⟨ρ,hr,hc,he'⟩ := trim T h.le ht he
    let j : RealizationCell (T.K y) d := ⟨⟨ρ,hr⟩,hc.trans i.2⟩
    exact hf y h j ((column_iff T k h.le j i).mpr he')

variable [Finite P] [∀ x, Finite (V x)]

/-- Bijection between fresh basis vectors and the list of simplex births. -/
def stratumEquiv (d : ℕ) :
    (Σ x, {i // Fresh (simplices k T d) x i}) ≃ ↥((encode T lab).stratum d) := by
  let f : (Σ x, {i // Fresh (simplices k T d) x i}) → ↥((encode T lab).stratum d) :=
    fun p =>
      let i : RealizationCell (T.K p.1) d := p.2.val
      ⟨(p.1,i.1.1.image (lab p.1)),mem_filter.mpr
        ⟨(mem_generators T lab).mpr ⟨_,(born_iff T k i).mpr p.2.2,rfl⟩,
          (card_image_of_injective _ (lab p.1).injective).trans i.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,i⟩ ⟨t,j⟩ he
    have hp := congrArg (fun q : ↥((encode T lab).stratum d) => q.val.1) he
    change s = t at hp
    subst t
    refine congrArg (Sigma.mk s) (Subtype.ext (RealizationCell.ext ?_))
    exact image_injective (lab s).injective (congrArg (fun q => q.val.2) he)
  · rintro ⟨⟨x,σ⟩,hσ⟩
    obtain ⟨hg,hc⟩ := mem_filter.mp hσ
    obtain ⟨τ,hτ,rfl⟩ := (mem_generators T lab).mp hg
    let i : RealizationCell (T.K x) d :=
      ⟨⟨τ,hτ.1⟩,(card_image_of_injective τ (lab x).injective).symm.trans hc⟩
    exact ⟨⟨x,i,(born_iff T k i).mp hτ⟩,rfl⟩

variable {k} (R : Resolution (T.chains k d))

/-- Reading the row labels of a graphic resolution from the stored generators. -/
def rowEquiv (h : Graphic (simplices k T d) R) :
    R.graded.Labels ≃ ↥((encode T lab).stratum d) := by
  let A := (representative (simplices k T d) R.toGenerators h.2.1).some
  let g := A.generators ⟨R.onto,h.1.1⟩ h.2.1
  exact (Equiv.sigmaFiberEquiv R.graded.birth).symm.trans
    ((Equiv.sigmaCongrRight (fun x => (g x).symm)).trans (stratumEquiv T lab k d))

/-- Exact count of the graded generator labels of the chain module. -/
theorem row_count (h : Graphic (simplices k T d) R) :
    Nat.card R.graded.Labels = ((encode T lab).stratum d).card := by
  rw [Nat.card_congr (rowEquiv T lab R h), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem row_bound (h : Graphic (simplices k T d) R) :
    Nat.card R.graded.Labels ≤ (encode T lab).S.card := by
  rw [row_count T lab R h]
  exact card_filter_le _ _

end TopComb.TowerEvents
