module

public import TopComb.PLTop.PLKit.PLOps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Straightening the marked ray of a cube

The tube in the relative local model has a distinguished ray through the corner with
all coordinates equal to one. To put the annulus parameter on a separate axis, we
rotate pairs of coordinates by one eighth of the boundary of the square, extending
homogeneously on the cones over its eight sides and half-sides. The rotations
preserve the sup norm and are piecewise affine in both directions.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Plane := ℝ × ℝ

/-- The signed maximum on an octant of the plane. -/
private def peak (a b : ℝ) : ℝ := max 0 (max a b) + min 0 (min a b)

private def turn (z : Plane) : Plane := (peak z.1 z.2, peak (-z.1) z.2)

private def unturn (z : Plane) : Plane := (turn z.swap).swap

local macro "square_linear" : tactic => `(tactic|
  first
    | (simp only [turn, peak, Prod.mk.injEq, max_def, min_def]; split_ifs <;> constructor <;> linarith)
    | (simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith))

set_option maxHeartbeats 3000000 in
private theorem turn_spec (z : Plane) :
    unturn (turn z) = z ∧ ‖turn z‖ = ‖z‖ := by
  obtain ⟨a, b⟩ := z
  have check (u v : ℝ) (h : turn (a,b) = (u,v)) (h' : turn (v,u) = (b,a))
      (hn : max |u| |v| = max |a| |b|) : unturn (turn (a,b)) = (a,b) ∧
        ‖turn (a,b)‖ = ‖(a,b)‖ := by
    rw [h]
    refine ⟨?_, hn⟩
    change (turn (v,u)).swap = (a,b)
    rw [h']
    rfl
  -- On each of the eight cones the forward and reverse maps are linear.
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rcases le_total a b with h | h
    · apply check b (b-a) <;> square_linear
    · apply check a (b-a) <;> square_linear
  · rcases le_total (-a) b with h | h
    · apply check (a+b) (-a) <;> square_linear
    · apply check (a+b) b <;> square_linear
  · rcases le_total (-a) b with h | h
    · apply check (a+b) b <;> square_linear
    · apply check (a+b) (-a) <;> square_linear
  · rcases le_total a b with h | h
    · apply check a (b-a) <;> square_linear
    · apply check b (b-a) <;> square_linear


private def turnEquiv : Plane ≃ Plane where
  toFun := turn
  invFun := unturn
  left_inv z := (turn_spec z).1
  right_inv z := by
    have h := congrArg Prod.swap (turn_spec z.swap).1
    simpa only [unturn, Prod.swap_swap] using h

private theorem turn_diag (t : ℝ) : turn (t, t) = (t, 0) := by
  simp only [turn, peak, Prod.mk.injEq, max_def, min_def]
  split_ifs <;> constructor <;> linarith

private theorem linear_pa {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    IsPiecewiseAffineOn (⇑L) univ :=
  isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap _

private theorem turn_pa : IsPiecewiseAffineOn turn univ := by
  have hp {f g : Plane → ℝ} (hf : IsPiecewiseAffineOn f univ)
      (hg : IsPiecewiseAffineOn g univ) : IsPiecewiseAffineOn (fun z => peak (f z) (g z)) univ :=
    ((isPiecewiseAffineOn_const 0 univ).max (hf.max hg)).add
      ((isPiecewiseAffineOn_const 0 univ).min (hf.min hg))
  have hx := linear_pa (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hy := linear_pa (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (hp hx hy).prodMk (hp hx.neg hy)

private theorem unturn_pa : IsPiecewiseAffineOn unturn univ := by
  have h : IsPiecewiseAffineOn (Prod.swap : Plane → Plane) univ :=
    (linear_pa (ContinuousLinearMap.snd ℝ ℝ ℝ)).prodMk (linear_pa (ContinuousLinearMap.fst ℝ ℝ ℝ))
  exact h.comp (turn_pa.comp h (mapsTo_univ _ _)) (mapsTo_univ _ _)

variable {n : ℕ}

/-- Apply a square map to the distinguished axis and the coordinate indexed by `i`. -/
private def move (i : Fin n) (f : Plane → Plane) (z : ℝ × Vec n) : ℝ × Vec n :=
  let v := f (z.1, z.2 i)
  (v.1, Function.update z.2 i v.2)

private theorem move_inv {f g : Plane → Plane} (h : Function.LeftInverse g f) (i : Fin n) :
    Function.LeftInverse (move i g) (move i f) := by
  intro z
  simp [move, h (z.1, z.2 i), Function.update_idem]

private theorem move_pa (i : Fin n) {f : Plane → Plane} (hf : IsPiecewiseAffineOn f univ) :
    IsPiecewiseAffineOn (move i f) univ := by
  have hs := linear_pa (ContinuousLinearMap.snd ℝ ℝ (Vec n))
  have hi := hs.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  have hv := hf.comp ((linear_pa (ContinuousLinearMap.fst ℝ ℝ (Vec n))).prodMk hi)
    (mapsTo_univ _ _)
  have hy := hv.clm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  apply (hv.clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prodMk
  refine (hs.vadd ((hy.sub hi).smul_const (Pi.single i (1 : ℝ)))).congr ?_
  rintro ⟨s, v⟩ _
  ext j
  by_cases hj : j = i
  · subst j
    simp [Function.update]
  · simp [Function.update, hj]

private theorem move_norm_le (i : Fin n) {f : Plane → Plane} (hf : ∀ z, ‖f z‖ = ‖z‖)
    (z : ℝ × Vec n) : ‖move i f z‖ ≤ ‖z‖ := by
  have h : ‖f (z.1, z.2 i)‖ ≤ ‖z‖ := by
    rw [hf]
    exact norm_prod_le_iff.2 ⟨norm_fst_le z, (norm_le_pi_norm z.2 i).trans (norm_snd_le z)⟩
  obtain ⟨ha, hb⟩ := norm_prod_le_iff.1 h
  refine norm_prod_le_iff.2 ⟨ha, (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simpa [move] using hb
  · simpa [move, Function.update_of_ne hj] using (norm_le_pi_norm z.2 j).trans (norm_snd_le z)

private def turnAt (i : Fin n) : (ℝ × Vec n) ≃ (ℝ × Vec n) where
  toFun := move i turn
  invFun := move i unturn
  left_inv := move_inv turnEquiv.left_inv i
  right_inv := move_inv turnEquiv.right_inv i

private theorem turnAt_norm (i : Fin n) (z : ℝ × Vec n) : ‖turnAt i z‖ = ‖z‖ := by
  apply le_antisymm (move_norm_le i (fun w => (turn_spec w).2) z)
  have hu : ∀ w, ‖unturn w‖ = ‖w‖ := by
    intro w
    have h := (turn_spec (turnEquiv.symm w)).2
    change ‖turnEquiv (turnEquiv.symm w)‖ = ‖turnEquiv.symm w‖ at h
    change ‖turnEquiv.symm w‖ = ‖w‖
    simpa using h.symm
  have h : ‖(turnAt i).symm ((turnAt i) z)‖ ≤ ‖(turnAt i) z‖ := move_norm_le i hu _
  change ‖z‖ ≤ ‖(turnAt i) z‖
  simpa only [Equiv.symm_apply_apply] using h

/-- Rotate the selected coordinates, starting with the distinguished coordinate.
On the diagonal the distinguished coordinate stays fixed at every stage. -/
private theorem exists_turnAxes (s : Finset (Fin n)) :
    ∃ e : (ℝ × Vec n) ≃ (ℝ × Vec n), IsPiecewiseAffineOn (⇑e) univ ∧
      IsPiecewiseAffineOn (⇑e.symm) univ ∧ (∀ z, ‖e z‖ = ‖z‖) ∧
      ∀ t : ℝ, e (t, fun _ => t) = (t, fun j => if j ∈ s then 0 else t) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : IsPiecewiseAffineOn (id : (ℝ × Vec n) → _) univ :=
      linear_pa (ContinuousLinearMap.id ℝ _)
    exact ⟨Equiv.refl _, h, h, fun _ => rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨e, he, hei, hn, hr⟩ := ih
    refine ⟨e.trans (turnAt i), (move_pa i turn_pa).comp he (mapsTo_univ _ _),
      hei.comp (move_pa i unturn_pa) (mapsTo_univ _ _), fun z => (turnAt_norm i (e z)).trans (hn z),
      ?_⟩
    intro t
    simp only [Equiv.trans_apply, hr]
    change move i turn (t, fun j : Fin n => if j ∈ s then 0 else t) = _
    simp only [move, ite_eq_right hi, turn_diag]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj, Function.update, Finset.mem_insert]

/-- Split the first coordinate from the remaining coordinates with their sup norm. -/
private def splitAxes (n : ℕ) : Vec (n + 1) ≃ₗᵢ[ℝ] ℝ × Vec n where
  __ := (Fin.consEquiv (fun _ : Fin (n+1) => ℝ)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine le_antisymm (norm_prod_le_iff.2 ⟨norm_le_pi_norm x 0, ?_⟩) ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_le_pi_norm x i.succ
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      refine Fin.cases (norm_fst_le (x 0, Fin.tail x)) fun i => ?_
      exact (norm_le_pi_norm (Fin.tail x) i).trans (norm_snd_le (x 0, Fin.tail x))

/-- A PL coordinate system for the marked cube. It takes the diagonal to the time
axis pointwise and restricts to a bijection from each closed cube of radius `r` to
the product of the interval and transverse cube of that radius. -/
theorem exists_rayCoordinates (q : ℕ) (hq : 0 < q) :
    ∃ e : (Fin q → ℝ) ≃ ℝ × (Fin (q - 1) → ℝ), IsPiecewiseAffineOn (⇑e) univ ∧
      IsPiecewiseAffineOn (⇑e.symm) univ ∧ (∀ z, ‖e z‖ = ‖z‖) ∧
      ∀ t : ℝ, e (fun _ => t) = (t, 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨e, he, hei, hn, hr⟩ := exists_turnAxes (Finset.univ : Finset (Fin n))
  let L := splitAxes n
  refine ⟨L.toEquiv.trans e, he.comp (linear_pa L.toContinuousLinearMap) (mapsTo_univ _ _),
    (linear_pa L.symm.toContinuousLinearMap).comp hei (mapsTo_univ _ _),
    fun z => (hn _).trans (L.norm_map z), ?_⟩
  intro t
  change e (t, fun _ => t) = (t, fun _ => 0)
  simpa only [Finset.mem_univ, ite_true] using hr t

end TopComb.MW.LinearFrame.LML
