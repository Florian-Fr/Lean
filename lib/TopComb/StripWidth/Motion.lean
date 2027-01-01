module

public import TopComb.SquareSnap.Quotient

/-!
# Equivariant criterion for strip stabilization

A deformation of the ambient layout space that preserves both configuration
spaces and ends in the smaller one gives the inclusion as a homotopy equivalence.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap TopComb.PuzzleStability unitInterval ContinuousMap

namespace TopComb.StripWidth

variable {n : ℕ} {P Q R : Layout n → Prop}

/-- Motion of a layout from a packed configuration to its initial position. -/
structure Motion (P Q : Layout n → Prop) where
  sub : ∀ p, P p → Q p
  /-- Motion on the underlying ordered layouts. -/
  move : I → Layout n → Layout n
  cont : Continuous (fun z : I × Layout n => move z.1 z.2)
  perm : ∀ t p q (e : Equiv.Perm (Fin n)), (∀ i, p i = q (e i)) →
    ∀ i, move t p i = move t q (e i)
  start : ∀ p, Q p → P (move 0 p)
  finish : ∀ p, move 1 p = p
  small : ∀ t p, P p → P (move t p)
  large : ∀ t p, Q p → Q (move t p)

namespace Motion

variable (D : Motion P Q)

/-- Inclusion on ordered configurations. -/
def inc : C(Subtype P, Subtype Q) where
  toFun x := ⟨_,D.sub _ x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Packing map on ordered configurations. -/
def pack : C(Subtype Q, Subtype P) where
  toFun x := ⟨_,D.start _ x.property⟩
  continuous_toFun := (D.cont.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- The restriction of the motion to an invariant subspace. -/
def restrict (f : C(Subtype R, Subtype R)) (hf : ∀ p, (f p).val = D.move 0 p.val)
    (hr : ∀ t p, R p → R (D.move t p)) : f.Homotopy (ContinuousMap.id _) where
  toFun z := ⟨_,hr z.1 _ z.2.property⟩
  continuous_toFun := (D.cont.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (hf x).symm
  map_one_left x := Subtype.ext (D.finish x.val)

/-- The ordered inclusion is a homotopy equivalence. -/
def labeled : Subtype P ≃ₕ Subtype Q where
  toFun := D.inc
  invFun := D.pack
  left_inv := ⟨D.restrict _ (fun _ => rfl) D.small⟩
  right_inv := ⟨D.restrict _ (fun _ => rfl) D.large⟩

/-- The quotient inclusion is a homotopy equivalence. -/
def unlabeled : Quotient (orbit P) ≃ₕ Quotient (orbit Q) where
  toFun := descend D.inc (fun _ _ h => h)
  invFun := descend D.pack (by
    rintro x y ⟨e,he⟩
    exact ⟨e,D.perm _ _ _ e he⟩)
  left_inv := by
    refine ⟨descendMotion _ _ _ _ (D.restrict _ (fun _ => rfl) D.small) ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,D.perm _ _ _ e he⟩
  right_inv := by
    refine ⟨descendMotion _ _ _ _ (D.restrict _ (fun _ => rfl) D.large) ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,D.perm _ _ _ e he⟩

end Motion
end TopComb.StripWidth
