module

public import TopComb.TowerSize.Example

/-!
# First and second relations in the three-level example

The relations at a middle grade form a space of dimension `m - 1`.
Their contributions reach each top grade, so no additional first
relations are born there. All second relations are born at the top.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

open TopComb.TowerBases

/-- Once all generators have appeared, each outgoing map is onto. -/
theorem onto_of_all {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
    (A : Grading X) {s t : P} (h : s ≤ t) (ha : ∀ i, A.birth i ≤ s) :
    Function.Surjective (structureMap X h) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (A.columns.basis t).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  exact ⟨A.columns.basis s ⟨i,ha i⟩,A.columns.map_basis_of_mem h i (ha i) hi⟩

namespace Level

variable {m : ℕ} {k : Type} [Field k] {R : Resolution (chains m k)}
variable (h : Minimal R)
include h

theorem rank_ker (s : Level m) :
    finrank k ((ker R.α).obj s) = if s.row = 0 then 0 else m-1 := by
  have := R.graded.pointwise s
  have hr := (R.α.app s).hom.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (R.onto s), finrank_top, one_dim, rank_G h] at hr
  change finrank k (LinearMap.ker (R.α.app s).hom) = _
  split_ifs at * <;> omega

theorem born_below (i : R.graded.Labels) : (R.graded.birth i).row = 0 := by
  have := R.graded.finite
  have hp : 0 < born R.graded (R.graded.birth i) := Nat.card_pos_iff.mpr
    ⟨⟨⟨i,rfl⟩⟩,inferInstance⟩
  rw [generator h] at hp
  split at hp <;> first | assumption | omega

theorem from_middle (i : Fin m) :
    Function.Surjective (structureMap (ker R.α) (s := ⟨1,i⟩) (t := ⟨2,i⟩)
      (le_iff.mpr (.inr (by decide)))) := by
  have he : (⟨1,i⟩ : Level m) ≤ ⟨2,i⟩ := le_iff.mpr (.inr (by decide))
  have ha (j) : R.graded.birth j ≤ (⟨1,i⟩ : Level m) :=
    Or.inr (show (R.graded.birth j).row < 1 by rw [born_below h]; decide)
  have hi : Function.Injective (structureMap (chains m k) he) := by
    change Function.Injective (TauCeti.OrderedSimplicialChain.map
      (K := (⊤ : AbstractSimplicialComplex (Fin 1))) k
      (PreAbstractSimplicialComplex.SimplicialMap.id _) 0)
    rw [TauCeti.OrderedSimplicialChain.map_id]
    exact Function.injective_id
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := onto_of_all R.graded he ha x
  refine ⟨⟨y,LinearMap.mem_ker.mpr (hi ?_)⟩,rfl⟩
  rw [← app_structureMap, map_zero]
  exact LinearMap.mem_ker.mp hx

theorem relation (s : Level m) : born R.rel s = if s.row = 1 then m-1 else 0 := by
  have hf := ker_finite R.α R.graded.pointwise
  have := hf s
  rw [born, kernel_count R.first h.2.1]
  by_cases ht : s.row = 2
  · rcases s with ⟨r,j⟩
    change r = 2 at ht
    subst r
    exact rank_old (s := ⟨2,j⟩) (t := ⟨1,j⟩) (X := ker R.α)
      (show (1 : Fin 3) < 2 by decide) (from_middle h j)
  rw [rank_fresh _ _ hf ?_, rank_ker h]
  · split_ifs <;> omega
  · intro t hts
    change t.row < s.row at hts
    rw [rank_ker h, ite_eq_left (show t.row = 0 by omega)]

theorem rank_R (s : Level m) :
    finrank k (R.R.obj s) =
      if s.row = 0 then 0 else if s.row = 1 then m-1 else m*(m-1) := by
  rcases s with ⟨r,j⟩
  rw [rank_at R.rel, sum]
  fin_cases r <;> simp [relation h, le_iff]

theorem rank_cycles (s : Level m) :
    finrank k ((ker R.p).obj s) = if s.row = 2 then (m-1)^2 else 0 := by
  have := R.rel.pointwise s
  have hr := (R.p.app s).hom.finrank_range_add_finrank_ker
  rw [R.first s, rank_R h] at hr
  have eq : finrank k (LinearMap.ker (R.α.app s).hom) = _ := rank_ker h s
  rw [eq] at hr
  change finrank k (LinearMap.ker (R.p.app s).hom) = _
  have hp := s.index.isLt
  have hh : m*(m-1) = (m-1) + (m-1)^2 := by
    calc
      _ = (m-1+1)*(m-1) := congrArg (· * (m-1)) (by omega)
      _ = _ := by ring
  split_ifs at * <;> omega

theorem syzygy (s : Level m) : born R.syz s = if s.row = 2 then (m-1)^2 else 0 := by
  have hf := ker_finite R.p R.rel.pointwise
  have := hf s
  rw [born, kernel_count R.second h.2.2, rank_fresh _ _ hf ?_, rank_cycles h]
  intro t ht
  change t.row < s.row at ht
  rw [rank_cycles h, ite_eq_right (show t.row ≠ 2 by omega)]

end Level

end TopComb.TowerSize
