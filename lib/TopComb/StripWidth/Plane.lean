module

public import TopComb.StripWidth.Main
public import TopComb.SquareSnap.Coordinates
public import TopComb.PuzzleStability.Deformation
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Unordered configurations in the plane

The two-coordinate ranking deformation of a configuration of points
is equivariant under permutations. Quotienting gives the stable range
for the inclusion of a sufficiently large rectangle into the plane.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability ContinuousMap unitInterval
open TopComb.SquareSnap (orbit descend descendMotion Board UC inward twice coordinates)

namespace TopComb.StripWidth

variable {n w h : ℕ}

/-- Unordered configurations of distinct points in the plane. -/
abbrev UPoints (n : ℕ) := Quotient (orbit (n := n) Function.Injective)

/-- Unordered squares in north-east coordinates. -/
abbrev USquares (n w h : ℕ) := Quotient (orbit (n := n) (Fits w h))

theorem radius_mono (p q : Points n) (f : Fin n ↪ Fin n) (hf : ∀ i, p.val (f i) = q.val i) :
    radius p ≤ radius q := by
  apply Finset.le_inf'
  rintro (_|⟨i,j⟩) _
  · exact radius_le _
  by_cases hij : i = j
  · simpa [sample,hij] using radius_le p
  simpa [sample,hij,hf] using radius_gap p (f.injective.ne hij)

theorem motion_perm (t : I) (p q : Points n) (e : Equiv.Perm (Fin n))
    (he : ∀ i, p.val i = q.val (e i)) (i : Fin n) :
    motion t p i = motion t q (e i) := by
  have hr : radius p = radius q := by
    refine le_antisymm (radius_mono p q e.symm.toEmbedding ?_)
      (radius_mono q p e.toEmbedding (fun j => (he j).symm))
    intro j
    exact (he _).trans (congrArg _ (e.apply_symm_apply j))
  have hm (a : ℝ × ℝ → ℝ) :
      mix t (radius p) (fun j => a (p.val j)) i =
        mix t (radius q) (fun j => a (q.val j)) (e i) := by
    unfold mix axis
    rw [hr]
    simp only [he]
    have hs : ∑ j, weight (radius q) (a (q.val (e j)) - a (q.val (e i))) =
        ∑ j, weight (radius q) (a (q.val j) - a (q.val (e i))) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hs]
  exact Prod.ext (hm Prod.fst) (hm Prod.snd)

/-- Proposition 2.1 of arXiv:2602.21300, after forgetting labels. -/
def unorderedPlane (hw : n ≤ w) (hh : n ≤ h) : USquares n w h ≃ₕ UPoints n where
  toFun := descend (inclusion n w h) (fun _ _ h => h)
  invFun := descend (pack hw hh) (by
    rintro x y ⟨e,he⟩
    exact ⟨e,motion_perm 0 x y e he⟩)
  left_inv := by
    refine ⟨descendMotion _ _ _ _ {
      toFun := fun ⟨t,p⟩ => ⟨_,motion_square hw hh p t⟩
      continuous_toFun := (motion_continuous.comp
        (continuous_fst.prodMk ((inclusion n w h).continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun p => Subtype.ext (motion_one (inclusion n w h p)) } ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,motion_perm t (inclusion n w h x) (inclusion n w h y) e he⟩
  right_inv := by
    refine ⟨descendMotion _ _ _ _ {
      toFun := fun ⟨t,p⟩ => ⟨_,motion_point t p⟩
      continuous_toFun := motion_continuous.subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun p => Subtype.ext (motion_one p) } ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,motion_perm t x y e he⟩

/-- The same change of coordinates on centers without a board. -/
def pointFlip (n : ℕ) : Points n ≃ₜ Points n where
  toFun p := ⟨inward ∘ p.val,(show Function.Involutive inward from twice).injective.comp
    p.property⟩
  invFun p := ⟨inward ∘ p.val,(show Function.Involutive inward from twice).injective.comp
    p.property⟩
  left_inv _ := Subtype.ext (funext fun _ => twice _)
  right_inv _ := Subtype.ext (funext fun _ => twice _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => SquareSnap.inward_continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => SquareSnap.inward_continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)

/-- Quotient homeomorphism for a simultaneous reflection and translation. -/
def quotientFlip {P Q : Layout n → Prop} (f : Subtype P ≃ₜ Subtype Q)
    (hf : ∀ p i, (f p).val i = inward (p.val i)) : Quotient (orbit P) ≃ₜ Quotient (orbit Q) :=
  Homeomorph.Quotient.congr f (by
    intro x y
    constructor
    · rintro ⟨e,he⟩
      exact ⟨e,fun i => by rw [hf,hf,he]⟩
    rintro ⟨e,he⟩
    refine ⟨e,fun i => (show Function.Involutive inward from twice).injective ?_⟩
    rw [← hf,← hf,he])

/-- Inclusion into the plane in translated coordinates, with labels. -/
def boardPlane (hw : n ≤ w+1) (hh : n ≤ h+1) : Board n w h ≃ₕ Points n :=
  ((coordinates _ _ _).toHomotopyEquiv.trans (boardEquiv hw hh)).trans
    (pointFlip n).toHomotopyEquiv

/-- Inclusion into the plane in translated coordinates, without labels. -/
def plane (hw : n ≤ w+1) (hh : n ≤ h+1) : UC n w h ≃ₕ UPoints n :=
  ((quotientFlip (coordinates n w h) (fun _ _ => rfl)).toHomotopyEquiv.trans
    (unorderedPlane hw hh)).trans (quotientFlip (pointFlip n) (fun _ _ => rfl)).toHomotopyEquiv

theorem boardPlane_val (hw : n ≤ w+1) (hh : n ≤ h+1) (p : Board n w h) :
    (boardPlane hw hh p).val = p.val := funext fun i => twice (p.val i)

theorem plane_val (hw : n ≤ w+1) (hh : n ≤ h+1) (p : Board n w h) :
    plane hw hh (Quotient.mk _ p) = Quotient.mk _ (boardPlane hw hh p) := rfl

end TopComb.StripWidth
