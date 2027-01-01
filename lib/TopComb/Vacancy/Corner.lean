module

public import TopComb.Vacancy.Footprint

/-!
# The single unused lower vertex

For one vacancy there is exactly one site omitted by the lower
corners. Every other footprint vertex must be this site.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

open Finset

variable (t : Discrete n p q) (h : n+1 = (p+1)*(q+1))

/-- Complement of the lower corners. -/
def empty := (univ.image (base t))ᶜ

include h in
theorem one_empty : ∃ v, empty t = {v} := by
  apply card_eq_one.mp
  rw [empty,card_compl,card_image_of_injective _ (injective t),card_univ,
    Fintype.card_fin,sites,← h]
  omega

/-- The unique vertex left out by the assignment of lower corners. -/
def hole (h : n+1 = (p+1)*(q+1)) (t : Discrete n p q) : Site p q :=
  (one_empty t h).choose

theorem missing (v : Site p q) : v = hole h t ↔ ¬ ∃ i, base t i = v := by
  have he : empty t = {hole h t} := (one_empty t h).choose_spec
  rw [← mem_singleton,← he]
  simp [empty]

theorem other (i : Fin n) {v : Site p q} (hv : Near (t.val i) v) (hn : base t i ≠ v) :
    v = hole h t := by
  apply (missing t h v).mpr
  rintro ⟨j,rfl⟩
  exact hn (congrArg _ (exclusive t hv (near_base t j)))

theorem coordinates :
    ∑ v : Site p q, xy v = xy (hole h t) + ∑ i, xy (base t i) := by
  have he : empty t = {hole h t} := (one_empty t h).choose_spec
  have H := sum_compl_add_sum (univ.image (base t)) xy
  rw [show (univ.image (base t))ᶜ = _ from he,sum_singleton,
    sum_image (injective t).injOn] at H
  exact H.symm

theorem xy_inj : Function.Injective (xy (p := p) (q := q)) := by
  intro u v h
  apply ofLex.injective
  apply Prod.ext <;> apply Fin.ext
  · exact_mod_cast (show ((ofLex u).1.val : ℝ) = (ofLex v).1.val from congrArg Prod.fst h)
  exact_mod_cast (show ((ofLex u).2.val : ℝ) = (ofLex v).2.val from congrArg Prod.snd h)

end TopComb.Vacancy
