module

public import AdmissiblePrescribable.RegNbhd.Compare
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic
public import AdmissiblePrescribable.PLTop.PolyBasic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Model PL balls (C3(b))

* Boxes `Icc a b` (`a < b` in every coordinate) are PL balls (`isPLBall_Icc`), and PL balls are
  carried to PL balls by continuous affine equivalences (`IsPLBall.image_affineEquiv`).
* The *box function* `boxFn T c x = max (0, maxᵢ (|T x i| - c i))`, for an affine equivalence `T`
  and half-widths `c ≥ 0`, is PL, nonnegative, vanishes exactly on `T⁻¹ (Icc (-c) c)`, and its
  sublevel sets are the boxes `T⁻¹ (Icc (-c-ε) (c+ε))`. If its zero set lies in the interior of a
  cube, its small sublevel sets are balls there (`sublevelBalls_boxFn`). This gives the models for a
  point (`c = 0`) and for a straight segment.
* A homogeneous PL gauge `γ` positive off `0` has a PL ball `{γ ≤ 1}` with interior `{γ < 1}`
  (`isPLBall_gauge`): compare `γ` with the sup norm, then rescale.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable.RegNbhd

variable {m : ℕ}

/-- **Boxes are PL balls.** -/
theorem isPLBall_Icc {a b : Fin m → ℝ} (h : ∀ i, a i < b i) : IsPLBall m (Icc a b) := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => (b i - a i) • ContinuousLinearMap.proj i
  let φ : (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ a
  have hφ : ∀ u i, φ u i = a i + (b i - a i) * u i := fun u i => by
    simp [φ, L, add_comm]
  have hne : ∀ i, b i - a i ≠ 0 := fun i => (sub_pos.2 (h i)).ne'
  -- membership in images, through the explicit inverse
  have hmem : ∀ (S : Set (Fin m → ℝ)) (x : Fin m → ℝ),
      x ∈ φ '' S ↔ (fun i => (x i - a i) / (b i - a i)) ∈ S := by
    intro S x
    constructor
    · rintro ⟨u, hu, rfl⟩
      convert hu using 1
      ext i
      have hi := hne i
      rw [hφ]
      field_simp
      ring
    · intro hx
      refine ⟨_, hx, funext fun i => ?_⟩
      have hi := hne i
      rw [hφ]
      field_simp
      ring
  have hcoord : ∀ i (t : ℝ), (0 ≤ (t - a i) / (b i - a i) ↔ a i ≤ t) ∧
      ((t - a i) / (b i - a i) ≤ 1 ↔ t ≤ b i) ∧ (0 < (t - a i) / (b i - a i) ↔ a i < t) ∧
      ((t - a i) / (b i - a i) < 1 ↔ t < b i) := fun i t => by
    have hp := sub_pos.2 (h i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_nonneg_iff]; constructor
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩); linarith; linarith
      · intro h1; exact Or.inl ⟨by linarith, hp.le⟩
    · rw [div_le_one hp]; constructor <;> intro <;> linarith
    · rw [div_pos_iff_of_pos_right hp]; constructor <;> intro <;> linarith
    · rw [div_lt_one hp]; constructor <;> intro <;> linarith
  refine ⟨φ, TauCeti.isPiecewiseAffineOn_continuousAffineMap φ _, fun u _ v _ huv => ?_, ?_, ?_⟩
  · funext i
    have := congrFun huv i
    rw [hφ, hφ] at this
    exact mul_left_cancel₀ (hne i) (by linarith)
  · ext x
    rw [hmem, unitCube]
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (hcoord i (x i)).1.1 (h1 i), fun i => (hcoord i (x i)).2.1.1 (h2 i)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (hcoord i (x i)).1.2 (h1 i), fun i => (hcoord i (x i)).2.1.2 (h2 i)⟩
  · ext x
    rw [hmem, interior_unitCube, ← pi_univ_Icc, interior_pi_set finite_univ]
    simp only [interior_Icc, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
    constructor
    · intro hx i
      exact ⟨(hcoord i (x i)).2.2.1.1 (hx i).1, (hcoord i (x i)).2.2.2.1 (hx i).2⟩
    · intro hx i
      exact ⟨(hcoord i (x i)).2.2.1.2 (hx i).1, (hcoord i (x i)).2.2.2.2 (hx i).2⟩

/-- PL balls are carried to PL balls by continuous affine equivalences. -/
theorem IsPLBall.image_affineEquiv {B : Set (Fin m → ℝ)} (hB : IsPLBall m B)
    (T : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)) : IsPLBall m (T '' B) := by
  obtain ⟨φ, hφ, hinj, him, hint⟩ := hB
  refine ⟨T ∘ φ, (TauCeti.isPiecewiseAffineOn_continuousAffineMap T.toContinuousAffineMap
    univ).comp hφ (mapsTo_univ _ _), T.injective.comp_injOn hinj, by rw [image_comp, him], ?_⟩
  rw [image_comp, hint]
  exact T.toHomeomorph.image_interior B

/-! ### Box functions -/

/-- The box function of `T` and half-widths `c`. -/
def boxFn (T : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)) (c : Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).fold max 0 fun i => |T x i| - c i

variable (T : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)) (c : Fin m → ℝ)

theorem boxFn_nonneg (x : Fin m → ℝ) : 0 ≤ boxFn T c x :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem boxFn_le_iff {x : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    boxFn T c x ≤ ε ↔ T x ∈ Icc (-c - fun _ => ε) (c + fun _ => ε) := by
  rw [boxFn, Finset.fold_max_le]
  simp only [hε, Finset.mem_univ, true_implies, true_and, Set.mem_Icc, Pi.le_def,
    Pi.neg_apply, Pi.add_apply, sub_le_iff_le_add]
  constructor
  · intro h
    exact ⟨fun i => by have := abs_le.1 (show |T x i| ≤ c i + ε by linarith [h i]); linarith,
      fun i => by have := abs_le.1 (show |T x i| ≤ c i + ε by linarith [h i]); linarith⟩
  · rintro ⟨h1, h2⟩ i
    have := abs_le.2 (show -(c i + ε) ≤ T x i ∧ T x i ≤ c i + ε from
      ⟨by linarith [h1 i], by linarith [h2 i]⟩)
    linarith

theorem boxFn_eq_zero_iff {x : Fin m → ℝ} : boxFn T c x = 0 ↔ T x ∈ Icc (-c) c := by
  have h := boxFn_le_iff T c (x := x) le_rfl
  have e1 : (-c - fun _ => (0 : ℝ)) = -c := by funext i; simp
  have e2 : (c + fun _ => (0 : ℝ)) = c := by funext i; simp
  rw [e1, e2] at h
  rw [← h]
  exact ⟨fun h => h.le, fun h => le_antisymm h (boxFn_nonneg T c x)⟩

/-- Box functions are PL. -/
theorem isPiecewiseAffineOn_boxFn (V : Set (Fin m → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (boxFn T c) V := by
  have hcoord : ∀ i, TauCeti.IsPiecewiseAffineOn (fun x => |T x i| - c i) V := fun i => by
    have hlin : TauCeti.IsPiecewiseAffineOn (fun x => T x i) V :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).toContinuousAffineMap.comp
          T.toContinuousAffineMap) V
    rw [show (fun x => |T x i| - c i) = fun x => max (T x i) (-T x i) - c i from rfl]
    exact (hlin.max hlin.neg).sub (TauCeti.isPiecewiseAffineOn_const _ _)
  unfold boxFn
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using TauCeti.isPiecewiseAffineOn_const 0 V
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hcoord i).max ih

/-- **Box functions have ball sublevel sets** in a cube containing their zero set in its
interior. -/
theorem sublevelBalls_boxFn (hc : ∀ i, 0 ≤ c i)
    (hZ : ∀ x, T x ∈ Icc (-c) c → x ∈ interior (unitCube m)) :
    SublevelBalls (unitCube m) (boxFn T c) := by
  -- the boxes shrink into the interior of the cube
  have hK : IsCompact (Icc (-c) c) := isCompact_Icc
  have hU : IsOpen (T.symm ⁻¹' interior (unitCube m)) :=
    isOpen_interior.preimage T.symm.toHomeomorph.continuous
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU fun y hy => by
    have := hZ (T.symm y) (by rwa [T.apply_symm_apply])
    exact this
  have hbox : ∀ ε, 0 < ε → ε < δ → ∀ x, boxFn T c x ≤ ε → x ∈ interior (unitCube m) := by
    intro ε hε hεδ x hx
    rw [boxFn_le_iff T c hε.le] at hx
    set y := T x
    -- the nearest point of the small box
    set k : Fin m → ℝ := fun i => max (-c i) (min (c i) (y i))
    have hk : k ∈ Icc (-c) c := ⟨fun i => le_max_left _ _,
      fun i => max_le (by linarith [hc i]) (min_le_left _ _)⟩
    have hdist : dist y k ≤ ε := by
      refine (dist_pi_le_iff hε.le).2 fun i => ?_
      rw [Real.dist_eq, abs_le]
      have h1 := hx.1 i
      have h2 := hx.2 i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h1 h2
      simp only [k]
      constructor
      · rcases le_total (c i) (y i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith [hc i])]; linarith
        · rw [min_eq_right h]
          rcases le_total (-c i) (y i) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
      · rcases le_total (c i) (y i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith [hc i])]; linarith
        · rw [min_eq_right h]
          rcases le_total (-c i) (y i) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
    have := hsub (mem_thickening_iff.2 ⟨k, hk, lt_of_le_of_lt hdist hεδ⟩)
    simpa [y] using this
  have hP := TauCeti.isConvexPolyhedron_pi_Icc (0 : Fin m → ℝ) 1
  have hPc : IsCompact (unitCube m) := isCompact_unitCube m
  have hPp : TauCeti.IsConvexPolyhedron (unitCube m) := by
    rw [unitCube, ← pi_univ_Icc]
    exact hP
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
    eventually_interior_sublevel hPc hPp (isPiecewiseAffineOn_boxFn T c _)
      (fun x _ => boxFn_nonneg T c x) fun x _ h0 => hZ x ((boxFn_eq_zero_iff T c).1 h0)] with ε (hε : 0 < ε) hεδ hint
  refine ⟨?_, hint⟩
  have hset : {x | x ∈ unitCube m ∧ boxFn T c x ≤ ε} =
      T.symm '' Icc (-c - fun _ => ε) (c + fun _ => ε) := by
    ext x
    rw [T.image_symm]
    simp only [mem_ofPred_eq, mem_preimage]
    rw [← boxFn_le_iff T c hε.le]
    exact ⟨fun h => h.2, fun h => ⟨interior_subset (hbox ε hε hεδ x h), h⟩⟩
  rw [hset]
  have hlt : ∀ i, (-c - fun _ => ε : Fin m → ℝ) i < (c + fun _ => ε : Fin m → ℝ) i := fun i => by
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
    linarith [hc i]
  exact IsPLBall.image_affineEquiv (isPLBall_Icc hlt) T.symm

end AdmissiblePrescribable.RegNbhd
