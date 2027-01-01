module

public import TopComb.SquareFix.Retraction

/-!
# Equivariant strong deformation retraction of the ordered square space

González, Kahle and Wawrykow, Proposition 2.6. In the rectangle
with w+1 columns and h+1 rows the deformation is relative to the
whole cubical space, including nonintegral placements.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap unitInterval
open scoped Classical

namespace TopComb.SquareFix

variable {n w h : ℕ}

open TopComb.PuzzleStability (Squares)

/-- The relative homotopy in grid coordinates. -/
def relative (n w h : ℕ) :
    (ContinuousMap.id _).HomotopyRel ((inclusion n w h).comp (retract n w h))
      (Set.range (inclusion n w h)) where
  toContinuousMap := move n w h
  map_zero_left x := start (by simp [width])
  map_one_left x := (end_mem x).choose_spec
  prop' t := by
    rintro _ ⟨y,rfl⟩
    exact fixed y t

theorem retract_perm (x : Board n w h) (e : Equiv.Perm (Fin n)) :
    retract n w h (relabelB e x) = relabelD e (retract n w h x) := by
  have hu := (end_mem (relabelB e x)).choose_spec.symm.trans
    ((equivariant x 1 e).trans (congrArg (relabelB e) (end_mem x).choose_spec))
  exact Subtype.ext (congrArg (fun z : Board n w h => z.val) hu)

/-- Inclusion of the cubical model in the paper's coordinates. -/
def embed (n w h : ℕ) : C(Discrete n w h,Squares n (w+1) (h+1)) :=
  ⟨fun y => coordinates n w h (inclusion n w h y),
    (coordinates n w h).continuous.comp (inclusion n w h).continuous⟩

/-- The retraction in the paper's coordinates. -/
def project (n w h : ℕ) : C(Squares n (w+1) (h+1),Discrete n w h) :=
  ⟨fun x => retract n w h ((coordinates n w h).symm x),
    (retract n w h).continuous.comp (coordinates n w h).symm.continuous⟩

theorem section_eq (y : Discrete n w h) : project n w h (embed n w h y) = y := by
  change retract n w h ((coordinates n w h).symm (coordinates n w h (inclusion n w h y))) = _
  rw [Homeomorph.symm_apply_apply,left_inverse]

/-- Proposition 2.6, with the cubical space fixed pointwise at every time. -/
def proposition26 (n w h : ℕ) :
    (ContinuousMap.id _).HomotopyRel ((embed n w h).comp (project n w h))
      (Set.range (embed n w h)) where
  toFun u := coordinates n w h
    (move n w h (u.1,(coordinates n w h).symm u.2))
  continuous_toFun := (coordinates n w h).continuous.comp
    ((move n w h).continuous.comp
      (continuous_fst.prodMk ((coordinates n w h).symm.continuous.comp continuous_snd)))
  map_zero_left x := by
    exact (congrArg (coordinates n w h)
      (start (u := (0,(coordinates n w h).symm x)) (by simp [width]))).trans
        ((coordinates n w h).apply_symm_apply x)
  map_one_left x := congrArg (coordinates n w h)
    (end_mem ((coordinates n w h).symm x)).choose_spec
  prop' t := by
    rintro _ ⟨y,rfl⟩
    change coordinates n w h
      (move n w h (t,(coordinates n w h).symm (coordinates n w h (inclusion n w h y)))) = _
    rw [Homeomorph.symm_apply_apply,fixed]
    rfl

theorem symmetry (e : Equiv.Perm (Fin n)) (t : I)
    (x y : Squares n (w+1) (h+1)) (he : y.val = x.val ∘ e) :
    (proposition26 n w h (t,y)).val = (proposition26 n w h (t,x)).val ∘ e := by
  have hy : (coordinates n w h).symm y = relabelB e ((coordinates n w h).symm x) := by
    apply Subtype.ext
    change inward ∘ y.val = _
    rw [he]
    rfl
  change (coordinates n w h (move n w h (t,(coordinates n w h).symm y))).val = _
  rw [hy,equivariant]
  rfl

end TopComb.SquareFix
