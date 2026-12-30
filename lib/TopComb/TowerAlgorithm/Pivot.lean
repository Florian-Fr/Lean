module

public import TopComb.TowerAlgorithm.Algorithm

/-!
# A pivot operation for Reduce

Test the coordinates of a residual in order. When the first nonzero
coordinate is found, scale its column to make that coordinate one.
Each stored row and normalized column specifies one elimination.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

namespace Elimination

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- A fixed row order for scanning residuals. -/
def rows (ι : Type u) [Finite ι] : List ι :=
  let _ := Fintype.ofFinite ι
  Finset.univ.toList

theorem rows_length : (rows ι).length = Nat.card ι := by
  let _ := Fintype.ofFinite ι
  simp [rows,Nat.card_eq_fintype_card]

/-- First nonzero coordinate and number of row probes. -/
def locate (y : W) : List ι → Option ι × ℕ
  | [] => (none,0)
  | i :: l => if B.coord i y = 0 then
      let a := locate y l
      (a.1, a.2 + 1)
    else (some i,1)

omit [Finite ι] in
theorem probes (y : W) (l : List ι) : (locate B y l).2 ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [locate,List.length_cons]
    split <;> simp [ih]

omit [Finite ι] in
theorem locate_spec (y : W) (l : List ι) :
    ((locate B y l).1 = none → ∀ i ∈ l, B.coord i y = 0) ∧
    (∀ i, (locate B y l).1 = some i → B.coord i y ≠ 0) := by
  induction l with
  | nil => simp [locate]
  | cons i l ih =>
    rw [locate]
    split
    · rename_i h
      refine ⟨?_,ih.2⟩
      intro hn j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact h
      exact ih.1 hn j hj
    rename_i h
    simpa using h

theorem no_pivot (y : W) (h : (locate B y (rows ι)).1 = none) : y = 0 := by
  let _ := Fintype.ofFinite ι
  apply B.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply,← Basis.coord_apply]
  exact (locate_spec B y _).1 h i (by simp [rows])

/-- A normalized column, stored beside its pivot index. -/
def normalized (i : ι) (y : W) := (i,(B.coord i y)⁻¹ • y)

/-- Apply a stored pivot to a column. -/
def clear (e : ι × W) : W →ₗ[k] W :=
  LinearMap.id - (B.coord e.1).smulRight e.2

omit [Finite ι] in
theorem kernel_step (F : V →ₗ[k] W) (x : V) (i : ι) (hi : B.coord i (F x) ≠ 0) :
    LinearMap.ker ((clear B (normalized B i (F x))).comp F) =
      LinearMap.ker F ⊔ k ∙ x := by
  apply le_antisymm
  · intro v hv
    let t := B.coord i (F v) * (B.coord i (F x))⁻¹
    refine Submodule.mem_sup.mpr ⟨v - t • x,?_,t • x,Submodule.mem_span_singleton.mpr
      ⟨t,rfl⟩,sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub,map_smul]
    rw [LinearMap.mem_ker] at hv
    change F v - B.coord i (F v) • (B.coord i (F x))⁻¹ • F x = 0 at hv
    rw [smul_smul] at hv
    exact hv
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero]
  intro y hy
  have : y = x := hy
  subst y
  change F x - B.coord i (F x) • (B.coord i (F x))⁻¹ • F x = 0
  rw [smul_smul,mul_inv_cancel₀ hi,one_smul,sub_self]

end Elimination

end TopComb.TowerAlgorithm
