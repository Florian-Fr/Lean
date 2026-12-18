module

public import GeodesicComplexity.OctaFold
public import GeodesicComplexity.OctaSurface
public import GeodesicComplexity.OctaContacts

@[expose] public section

/-!
# Folding the octahedron onto the positive face

In the opposite-face calculation of Section 3.3 of arXiv:2508.19362, taking absolute values
sends all eight faces to one triangle. A broken line visiting each side in order lifts to a
path on the surface by changing a sign at each visit. Conversely, folding never increases
distance. These two estimates allow a comparison with arbitrary shortest paths.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set Filter Topology unitInterval

/-- Three signed coordinates used to detect a crossing. -/
def coord (x : Surface) : Fin 3 → ℝ := fun i => pos x i

@[continuity, fun_prop]
lemma continuous_coord : Continuous coord := by
  unfold coord
  fun_prop

/-- Absolute values fold all eight faces onto one triangle. -/
def fold (x : Surface) : Vec := WithLp.toLp 2 (fun i => |pos x i|)

lemma fold_apply (x : Surface) (i : Fin 3) : fold x i = |pos x i| := rfl

lemma sum_fold (x : Surface) : ∑ i, fold x i = Real.sqrt 6 := sum_abs_pos x

lemma fold_nonneg (x : Surface) (i : Fin 3) : 0 ≤ fold x i := abs_nonneg _

lemma fold_zero {x : Surface} {i : Fin 3} (h : coord x i = 0) : fold x i = 0 :=
  abs_eq_zero.mpr h

lemma dist_fold_le (x y : Surface) : dist (fold x) (fold y) ≤ dist x y := by
  refine le_trans ?_ (dist_pos_le x y)
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, fold_apply]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)

/-- Adjacent pieces of a folded path have their planar lengths on the surface. -/
lemma dist_fold_same (x y : Surface) (h : ∀ i, 0 ≤ pos x i * pos y i) :
    dist x y = dist (fold x) (fold y) := by
  rw [dist_eq_of_same x y h]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, fold_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases mul_nonneg_iff.mp (h i) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [abs_of_nonneg a, abs_of_nonneg b]
  · rw [abs_of_nonpos a, abs_of_nonpos b]
    ring

/-- A point in a prescribed face, specified by its absolute coordinates. -/
def liftFace (s : Fin 3 → Prop) [DecidablePred s] (x : Vec)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = Real.sqrt 6) : Surface :=
  ⟨WithLp.toLp 2 (fun i => if s i then -x i else x i), by
    change ∑ i, |if s i then -x i else x i| = Real.sqrt 6
    simpa only [apply_ite abs, abs_neg, ite_self, abs_of_nonneg (hx _)] using hs⟩

lemma pos_liftFace (s : Fin 3 → Prop) [DecidablePred s] (x : Vec)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = Real.sqrt 6) (i : Fin 3) :
    pos (liftFace s x hx hs) i = if s i then -x i else x i := rfl

lemma fold_liftFace (s : Fin 3 → Prop) [DecidablePred s] (x : Vec)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = Real.sqrt 6) :
    fold (liftFace s x hx hs) = x := by
  ext i
  simp only [fold_apply, pos_liftFace, apply_ite abs, abs_neg, ite_self, abs_of_nonneg (hx _)]

/-- Any triple of edge contacts bounds the intrinsic distance from above (Section 3.3). -/
theorem dist_le_broken (x y : Surface) (hx : ∀ i, 0 ≤ pos x i) (hy : ∀ i, pos y i ≤ 0)
    (p : Equiv.Perm (Fin 3)) (u v w : Vec)
    (hu : ∑ i, u i = Real.sqrt 6) (hv : ∑ i, v i = Real.sqrt 6)
    (hw : ∑ i, w i = Real.sqrt 6)
    (hu' : ∀ i, 0 ≤ u i) (hv' : ∀ i, 0 ≤ v i) (hw' : ∀ i, 0 ≤ w i)
    (hu0 : u (p 0) = 0) (hv0 : v (p 1) = 0) (hw0 : w (p 2) = 0) :
    dist x y ≤ dist (fold x) u + dist u v + dist v w + dist w (fold y) := by
  let a := liftFace (fun _ => False) u hu' hu
  let b := liftFace (fun i => i = p 0) v hv' hv
  let c := liftFace (fun i => i ≠ p 2) w hw' hw
  have hxa (i : Fin 3) : 0 ≤ pos x i * pos a i := by
    simpa [a, pos_liftFace] using mul_nonneg (hx i) (hu' i)
  have hab (i : Fin 3) : 0 ≤ pos a i * pos b i := by
    by_cases e : i = p 0
    · simp [a, pos_liftFace, e, hu0]
    · simpa [a, b, pos_liftFace, e] using mul_nonneg (hu' i) (hv' i)
  have hbc (i : Fin 3) : 0 ≤ pos b i * pos c i := by
    obtain ⟨k, rfl⟩ := p.surjective i
    fin_cases k
    · simpa [b, c, pos_liftFace] using mul_nonneg (hv' (p 0)) (hw' (p 0))
    · simp [b, pos_liftFace, hv0]
    · simp [c, pos_liftFace, hw0]
  have hcy (i : Fin 3) : 0 ≤ pos c i * pos y i := by
    by_cases e : i = p 2
    · simp [c, pos_liftFace, e, hw0]
    · apply mul_nonneg_of_nonpos_of_nonpos _ (hy i)
      simpa [c, pos_liftFace, e] using hw' i
  have h : dist x y ≤ dist x a + dist a b + dist b c + dist c y :=
    (dist_triangle x c y).trans (add_le_add_left
      ((dist_triangle x b c).trans (add_le_add_left (dist_triangle x a b) _)) _)
  rw [dist_fold_same x a hxa, dist_fold_same a b hab, dist_fold_same b c hbc,
    dist_fold_same c y hcy] at h
  simpa only [a, b, c, fold_liftFace] using h

end GeodesicComplexity.Octahedron
