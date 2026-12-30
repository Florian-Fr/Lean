module

public import TopComb.TowerSize.Layers
public import TopComb.TowerSize.Bounds
public import TopComb.PosetTowers.Tower

/-!
# A tower consisting of one vertex in each grade

In Proposition 48 the chains in degree zero are one-dimensional. Their
minimal generators occur exactly in the bottom layer, despite all maps
between nonempty vertex sets being identities.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

open TauCeti TopComb.TowerBases PreAbstractSimplicialComplex

variable {m : ℕ} {k : Type} [Field k]

namespace Level

/-- The tower of Proposition 48 with one vertex and no changes along edges. -/
def oneVertex (m : ℕ) : Tower (fun _ : Level m => Fin 1) where
  K _ := ⊤
  transition _ := SimplicialMap.id _
  refl _ := rfl
  trans _ _ := (SimplicialMap.comp_id _).symm

/-- The unaugmented degree-zero module of the one-vertex tower. -/
abbrev chains (m : ℕ) (k : Type) [Field k] := (oneVertex m).chains k 0

theorem one_dim (s : Level m) : finrank k ((chains m k).obj s) = 1 := by
  let K := (⊤ : AbstractSimplicialComplex (Fin 1))
  change finrank k (K.RealizationCell 0 →₀ k) = 1
  rw [finrank_eq_card_basis Finsupp.basisSingleOne]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨{0},Finset.singleton_nonempty _⟩,rfl⟩,?_⟩
  rintro ⟨⟨F,_⟩,hf⟩
  change F.card = 1 at hf
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hf
  have : x = 0 := Subsingleton.elim _ _
  subst x
  rfl

theorem rank_fresh {P : Type} [PartialOrder P] (X : Diagram P k) (s : P)
    (hx : IsPointwiseFinite X)
    (h : ∀ t, t < s → finrank k (X.obj t) = 0) :
    finrank k (X.obj s ⧸ rad X s) = finrank k (X.obj s) := by
  have hb : rad X s = ⊥ := by
    refine bot_unique (rad_le.mpr fun t ht x => ?_)
    have := hx t
    have := Module.finrank_zero_iff.mp (h t ht)
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _
  have := hx s
  have hf := (rad X s).finrank_quotient_add_finrank
  rw [hb, finrank_bot, add_zero] at hf
  rw [hb]
  exact hf

theorem rank_old {P : Type} [PartialOrder P] {X : Diagram P k} {s t : P}
    [Module.Finite k (X.obj s)] (h : t < s) (he : Function.Surjective (structureMap X h.le)) :
    finrank k (X.obj s ⧸ rad X s) = 0 := by
  have ht : rad X s = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨x,rfl⟩ := he x
    exact from_below h x
  have hf := (rad X s).finrank_quotient_add_finrank
  rw [ht, finrank_top] at hf
  rw [ht]
  exact Nat.add_right_cancel (hf.trans (zero_add _).symm)

variable {R : Resolution (chains m k)} (h : Minimal R)
include h

theorem generator (s : Level m) :
    born R.graded s = if s.row = 0 then 1 else 0 := by
  have := (oneVertex m).chains_finite k 0 s
  rw [born, Cover.count (f := R.α) ⟨R.onto,h.1⟩]
  split
  · rename_i he
    rw [rank_fresh _ _ ((oneVertex m).chains_finite k 0) ?_, one_dim]
    intro t ht
    exact (not_lt_of_ge (Fin.zero_le _) (show t.row < 0 by rw [← he]; exact ht)).elim
  · rename_i he
    have hb : (⟨0,s.index⟩ : Level m) < s := show (0 : Fin 3) < s.row by omega
    apply rank_old hb
    change Function.Surjective (OrderedSimplicialChain.map
      (K := (⊤ : AbstractSimplicialComplex (Fin 1))) k (SimplicialMap.id _) 0)
    rw [OrderedSimplicialChain.map_id]
    exact Function.surjective_id

theorem generators : Nat.card R.graded.Labels = m := by
  rw [← sum_born, sum]
  simp [generator h]

theorem rank_G (s : Level m) : finrank k (R.G.obj s) = if s.row = 0 then 1 else m := by
  rcases s with ⟨r,j⟩
  rw [rank_at R.graded, sum]
  fin_cases r <;> simp [generator h, le_iff]

end Level

end TopComb.TowerSize
