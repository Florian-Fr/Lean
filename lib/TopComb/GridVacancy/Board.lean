module

public import TopComb.GridVacancy.Footprints
public import TopComb.SquareSnap.Quotient

/-!
# The graph model for a crowded board

When there are at most two vacancies, no particle lies in the interior
of a square. The inverse map uses the tent coordinates of the centers.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

open TopComb.SquareBraids TopComb.GridWire TopComb.SquareSnap

variable {p q n : ℕ}

/-- Draw disjoint simplicial carriers on the cubical board. -/
def drawBoard (n p q : ℕ) : C(Layout (grid p q) (Fin n),Discrete n p q) where
  toFun x := ⟨fun i => draw (x.val i).val,fun i => (range_draw (x.val i)).1,
    fun i j hij => apart _ _ (x.property i j hij)⟩
  continuous_toFun := (continuous_pi fun i => continuous_draw.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

variable (hc : (p+1)*(q+1)-2 ≤ n)

/-- The wire position of a tile. -/
def center (hc : (p+1)*(q+1)-2 ≤ n) (x : Discrete n p q) (i : Fin n) : ↥(Wire p q) :=
  ⟨x.val i,x.property.1 i,skeleton x hc i⟩

include hc in
theorem separated (x : Discrete n p q) (i j : Fin n) (hij : i ≠ j) (v : Site p q) :
    ((homeo p q).symm (center hc x i)).val v = 0 ∨
    ((homeo p q).symm (center hc x j)).val v = 0 := by
  rw [homeo_inverse,homeo_inverse]
  by_contra! he
  exact hij (Vacancy.exclusive x (nearby he.1) (nearby he.2))

/-- Lift each tile to its simplex on the grid. -/
def readBoard (hc : (p+1)*(q+1)-2 ≤ n) : C(Discrete n p q,Layout (grid p q) (Fin n)) where
  toFun x := ⟨fun i => (homeo p q).symm (center hc x i),separated hc x⟩
  continuous_toFun := (continuous_pi fun i => (homeo p q).symm.continuous.comp
    (((continuous_apply i).comp continuous_subtype_val).subtype_mk _)).subtype_mk _

include hc in
theorem read_draw (x : Layout (grid p q) (Fin n)) :
    readBoard hc (drawBoard n p q x) = x := by
  apply Subtype.ext
  funext i
  exact (homeo p q).symm_apply_apply (x.val i)

include hc in
theorem draw_read (x : Discrete n p q) :
    drawBoard n p q (readBoard hc x) = x := by
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val ((homeo p q).apply_symm_apply (center hc x i))

/-- Remark 4.2 for the unordered quotient with the quotient topology. -/
def crowded (hc : (p+1)*(q+1)-2 ≤ n) : UX n p q ≃ₜ UD (grid p q) n :=
  let f : C(UX n p q,UD (grid p q) n) := descend (readBoard hc) (by
    rintro x y ⟨e,he⟩
    exact ⟨e,fun i => congrArg (homeo p q).symm (Subtype.ext (he i))⟩)
  let g : C(UD (grid p q) n,UX n p q) := descend (drawBoard n p q) (by
    rintro x y ⟨e,he⟩
    exact ⟨e,fun i => congrArg (fun z : (grid p q).Realization => draw z.val) (he i)⟩)
  { toFun := f
    invFun := g
    left_inv := by
      rintro ⟨x⟩
      exact congrArg (Quotient.mk _) (draw_read hc x)
    right_inv := by
      rintro ⟨x⟩
      exact congrArg (Quotient.mk _) (read_draw hc x)
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

end TopComb.GridVacancy
