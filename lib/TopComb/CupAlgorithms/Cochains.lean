module

public import TopComb.CupAlgorithms.Simplices

/-!
# Ordered cochains on a finite filtered simplicial complex

A simplex is the list of its vertices in the fixed order. The family of simplices
at the filtration indices is antitone in the direction of the cohomology maps.
The coboundary squares to zero and satisfies the Leibniz identity for the
Alexander–Whitney product.
-/

@[expose] public section

noncomputable section

open Finsupp
open scoped Classical

namespace TopComb.CupAlgorithms

open Word

/-- Ordered nonempty simplices of a filtered complex, with the order on the
parameter reversed as in Section 2.1 of arXiv:2212.01633. -/
structure Filtration (V τ : Type*) [LinearOrder V] [LinearOrder τ] where
  /-- Finite set of ordered nonempty simplices. -/
  cells : Finset (List V)
  ordered : ∀ x ∈ cells, x.Pairwise (· < ·)
  nonempty : ∀ x ∈ cells, x ≠ []
  faces : ∀ x ∈ cells, ∀ y : List V, y.Sublist x → y ≠ [] → y ∈ cells
  /-- Subcomplex at each parameter. -/
  level : τ → Set cells
  decreasing : Antitone level
  closed : ∀ t x, x ∈ level t → ∀ y : cells, y.val.Sublist x.val → y ∈ level t

namespace Filtration

variable {V τ : Type*} [LinearOrder V] [LinearOrder τ] (F : Filtration V τ)

/-- The total simplicial cochain space. -/
abbrev Cochain := F.cells →₀ F₂

/-- Extend a column by zero on words outside the complex, including the empty list. -/
def eval (x : F.Cochain) (s : List V) : F₂ :=
  if h : s ∈ F.cells then x ⟨s, h⟩ else 0

theorem eval_cell (x : F.Cochain) (i : F.cells) : F.eval x i.val = x i :=
  dite_eq_left i.property

theorem eval_nil (x : F.Cochain) : F.eval x [] = 0 :=
  dite_eq_right fun h => F.nonempty _ h rfl

theorem eval_add (x y : F.Cochain) : F.eval (x + y) = F.eval x + F.eval y := by
  funext s
  simp only [Pi.add_apply, eval]
  split <;> simp

theorem eval_smul (a : F₂) (x : F.Cochain) : F.eval (a • x) = a • F.eval x := by
  funext s
  simp only [Pi.smul_apply, eval]
  split <;> simp

/-- Restrict a word function to the simplex coordinates. -/
def column (f : List V → F₂) : F.Cochain := equivFunOnFinite.symm fun i => f i.val

theorem column_apply (f : List V → F₂) (i : F.cells) : F.column f i = f i.val := by
  exact congrFun (equivFunOnFinite.apply_symm_apply (fun i : F.cells => f i.val)) i

theorem on_face (f : List V → F₂) (hf : f [] = 0) (x : F.cells)
    (s : List V) (hs : s.Sublist x.val) : F.eval (F.column f) s = f s := by
  by_cases he : s = []
  · rw [he, eval_nil, hf]
  have hm := F.faces _ x.property _ hs he
  exact (F.eval_cell _ ⟨s, hm⟩).trans (F.column_apply _ _)

/-- The mod-two simplicial coboundary. -/
def coboundary : F.Cochain →ₗ[F₂] F.Cochain where
  toFun x := F.column (delta (F.eval x))
  map_add' x y := by ext i; simp [column_apply, eval_add, delta_add]
  map_smul' a x := by ext i; simp [column_apply, eval_smul, delta_smul]

theorem coboundary_apply (x : F.Cochain) (i : F.cells) :
    F.coboundary x i = delta (F.eval x) i.val := F.column_apply _ _

/-- Equation (1) of arXiv:2212.01633, extended bilinearly to total cochains. -/
def product : F.Cochain →ₗ[F₂] F.Cochain →ₗ[F₂] F.Cochain :=
  LinearMap.mk₂ F₂ (fun x y => F.column (aw (F.eval x) (F.eval y)))
    (by intros; ext i; simp [column_apply, eval_add, aw_add_left])
    (by intros; ext i; simp [column_apply, eval_smul, aw_smul_left])
    (by intros; ext i; simp [column_apply, eval_add, aw_add_right])
    (by intros; ext i; simp [column_apply, eval_smul, aw_smul_right])

theorem product_apply (x y : F.Cochain) (i : F.cells) :
    F.product x y i = aw (F.eval x) (F.eval y) i.val := F.column_apply _ _

theorem square (x : F.Cochain) : F.coboundary (F.coboundary x) = 0 := by
  ext i
  rw [coboundary_apply]
  exact (delta_congr _ (F.on_face (delta (F.eval x)) rfl i)).trans (Word.square _ _)

theorem leibniz (x y : F.Cochain) :
    F.coboundary (F.product x y) =
      F.product (F.coboundary x) y + F.product x (F.coboundary y) := by
  ext i
  rw [coboundary_apply, Finsupp.add_apply, product_apply, product_apply]
  have hx := F.on_face (delta (F.eval x)) rfl i
  have hy := F.on_face (delta (F.eval y)) rfl i
  have hp := F.on_face (aw (F.eval x) (F.eval y)) rfl i
  change delta (F.eval (F.column _)) _ = _
  refine (delta_congr _ hp).trans ?_
  rw [Word.leibniz _ _ _ (F.eval_nil y), F.eval_nil, zero_mul, zero_add]
  exact congrArg₂ (· + ·)
    (aw_congr _ hx (fun _ _ => rfl)).symm (aw_congr _ (fun _ _ => rfl) hy).symm

theorem split_product (x y : F.Cochain) (i : F.cells) (h : F.product x y i ≠ 0) :
    ∃ a b : F.cells, a.val.Sublist i.val ∧ b.val.Sublist i.val ∧
      x a ≠ 0 ∧ y b ≠ 0 ∧ a.val.length + b.val.length = i.val.length + 1 := by
  rw [product_apply] at h
  obtain ⟨a, b, ha, hb, han, hbn, hx, hy, hl⟩ := split_of_ne _ _ _ h
  let u : F.cells := ⟨a, F.faces _ i.property _ ha han⟩
  let v : F.cells := ⟨b, F.faces _ i.property _ hb hbn⟩
  exact ⟨u, v, ha, hb, (F.eval_cell x u) ▸ hx, (F.eval_cell y v) ▸ hy, hl⟩

/-- Cochains zero on the given filtration level. -/
def vanishing (t : τ) := supported F₂ F₂ (F.level t)ᶜ

theorem vanishing_iff (t : τ) (x : F.Cochain) :
    x ∈ F.vanishing t ↔ ∀ i ∈ F.level t, x i = 0 := by
  simp [vanishing, mem_supported']

theorem coboundary_vanishes {t : τ} {x : F.Cochain} (hx : x ∈ F.vanishing t) :
    F.coboundary x ∈ F.vanishing t := by
  apply (F.vanishing_iff _ _).mpr
  intro i hi
  have hz : ∀ s : List V, s.Sublist i.val → F.eval x s = F.eval 0 s := by
    intro s hs
    by_cases he : s = []
    · rw [he, eval_nil, eval_nil]
    let j : F.cells := ⟨s, F.faces _ i.property _ hs he⟩
    exact (F.eval_cell x j).trans (((F.vanishing_iff _ _).mp hx j
      (F.closed t i hi j hs)).trans (F.eval_cell 0 j).symm)
  rw [coboundary_apply, delta_congr _ hz, ← coboundary_apply, map_zero]
  rfl

theorem product_vanishes {t : τ} {x y : F.Cochain}
    (h : x ∈ F.vanishing t ∨ y ∈ F.vanishing t) : F.product x y ∈ F.vanishing t := by
  apply (F.vanishing_iff _ _).mpr
  intro i hi
  by_contra hn
  obtain ⟨a, b, ha, hb, hx, hy, -⟩ := F.split_product _ _ i hn
  rcases h with h | h
  · exact hx ((F.vanishing_iff _ _).mp h a (F.closed _ _ hi _ ha))
  · exact hy ((F.vanishing_iff _ _).mp h b (F.closed _ _ hi _ hb))

end Filtration

end TopComb.CupAlgorithms
