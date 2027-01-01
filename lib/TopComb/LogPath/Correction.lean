module

public import TopComb.LogPath.Lifts

/-!
# The three syzygy corrections of diagram (10)

Lemma 6 and Equations (11)–(12) of arXiv:2512.08652v2. The three
defect maps land in the cycle space. Filling each column defines
linear lifts respecting both gradings.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction

namespace TopComb.LogPath

variable {I J : Type} {A : Staircase I}

/-- A matrix whose columns are cycles, homogeneous of the indicated
degree and available by their prescribed grades. -/
structure Cyclic (d : J → ℤ) (b : J → Grade) (m : ℤ) (f : Vec J →ₗ[K] Vec (Edge A)) :
    Prop where
  cycle (x : Vec J) : p₁ A (f x) = 0
  grade {i s} {x : Vec J} : x ∈ piece d b i s → f x ∈ edges A (i-m) s

/-- Columnwise triangle filling. -/
def lift (f : Vec J →ₗ[K] Vec (Edge A)) := columns fun j => fill (f (unit j))

namespace Cyclic

variable {d : J → ℤ} {b : J → Grade} {m : ℤ} {f : Vec J →ₗ[K] Vec (Edge A)}
    (h : Cyclic d b m f)

include h

theorem column (j : J) :
    p₂ A (lift f (unit j)) = f (unit j) ∧
    lift f (unit j) ∈ triangles A (d j - m) (b j) ∧
    size (lift f (unit j)) ≤ size (f (unit j)) - 2 := by
  rw [lift,columns_unit]
  exact fill_spec (h.grade (unit_mem_piece rfl le_rfl)) (h.cycle _)

theorem p₂_lift (x : Vec J) : p₂ A (lift f x) = f x := by
  suffices (p₂ A).comp (lift f) = f from LinearMap.congr_fun this x
  exact eq_of_unit fun j => (h.column j).1

theorem lift_mem {i s} {x : Vec J} (hx : x ∈ piece d b i s) :
    lift f x ∈ triangles A (i-m) s := by
  refine map_supported _ (fun j hj => ?_) hx
  rw [← hj.1]
  exact piece_mono _ _ _ hj.2 (h.column j).2.1

theorem sparse {n : ℕ} (hs : Sparse f n) : Sparse (lift f) n :=
  fun j => (h.column j).2.2.trans ((Nat.sub_le _ _).trans (hs j))

end Cyclic

variable {B : Bifiltration I} (P : B.Selection)

/-- The defect on triangle columns. -/
def onTri := (first P).comp (p₂ B.shape)

/-- The defect on edge columns. -/
def onEdge := (first P).comp (first P) + (correct P).comp (p₁ B.shape)

/-- The defect on generator columns. -/
def onGen := (correct P).comp P.zeroth + (first P).comp (correct P)

/-- Lemma 6, first map. -/
theorem tri_cycles : Cyclic Tri.degree Tri.birth 1 (onTri P) where
  cycle x := by simp [onTri]
  grade hx := first_mem P (p₂_mem _ hx)

/-- Lemma 6, second map. -/
theorem edge_cycles : Cyclic Edge.degree Edge.birth 2 (onEdge P) where
  cycle x := by simp [onEdge,twice]
  grade {i s x} hx := by
    rw [show i-2 = i-1-1 by omega]
    exact Submodule.add_mem _ (first_mem P (first_mem P hx)) (correct_mem P (p₁_mem _ hx))

/-- Lemma 6, third map. -/
theorem gen_cycles : Cyclic B.shape.genDegree B.shape.birth 3 (onGen P) where
  cycle x := by simp [onGen,twice]
  grade {i s x} hx := by
    rw [show i-3 = i-1-1-1 by omega]
    exact Submodule.add_mem _ (correct_mem P (P.zeroth_mem hx)) (first_mem P (correct_mem P hx))

/-- The bottom row of (13), consisting of `H⁰`, `h¹` and `f²`. -/
def lower (x : Vec B.shape.Gen) (y : Vec (Edge B.shape)) (z : Vec (Tri B.shape)) :=
  lift (onGen P) x + lift (onEdge P) y + lift (onTri P) z

/-- Equations (11) and (12) combined. -/
theorem p₂_lower (x : Vec B.shape.Gen) (y : Vec (Edge B.shape)) (z : Vec (Tri B.shape)) :
    p₂ B.shape (lower P x y z) =
      correct P (P.zeroth x + p₁ B.shape y) +
      first P (correct P x + first P y + p₂ B.shape z) := by
  rw [lower,map_add,map_add,(gen_cycles P).p₂_lift,(edge_cycles P).p₂_lift,
    (tri_cycles P).p₂_lift]
  simp only [onGen,onEdge,onTri,LinearMap.add_apply,LinearMap.comp_apply,map_add]
  ac_rfl

end TopComb.LogPath
