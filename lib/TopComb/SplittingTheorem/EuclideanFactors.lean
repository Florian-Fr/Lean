module

public import TopComb.SplittingTheorem.Splitting
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean factors of spaces of nonnegative curvature

The splitting theorem is applied several times. Let `X` be a complete geodesic space of nonnegative
curvature in the sense of Alexandrov.

* If `X` contains an isometric copy of a finite-dimensional Euclidean space `E`, then `X` is
  isometric to `E × Y` with the Euclidean product metric, where `Y` is again a complete geodesic
  space of nonnegative curvature (`exists_isometryEquiv_euclidean_prod`).
* If `X` is proper and nonempty, then `X` is isometric to `ℝⁿ × Y` for some `n`, where `Y` does not
  contain a line (`exists_isometryEquiv_prod_without_lines`).
-/

@[expose] public section

open Set TauCeti Metric Filter
open scoped Topology

universe u

namespace TopComb.SplittingTheorem

/-! ### The first coordinate of `ℝⁿ⁺¹` -/

/-- The point of `ℝⁿ⁺¹` with the first coordinate `t` and the other coordinates `v`. -/
def consPoint {n : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons t v.ofLp)

theorem dist_consPoint_sq {n : ℕ} (t t' : ℝ) (v v' : EuclideanSpace ℝ (Fin n)) :
    dist (consPoint t v) (consPoint t' v') ^ 2 = (t - t') ^ 2 + dist v v' ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  simp [consPoint, Real.dist_eq, sq_abs]

theorem exists_consPoint_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ t v, consPoint t v = w :=
  ⟨w.ofLp 0, WithLp.toLp 2 (Fin.tail w.ofLp), WithLp.ofLp_injective 2 (Fin.cons_self_tail _)⟩

/-- The isometry from `ℝⁿ⁺¹ × Y` to `ℝ × (ℝⁿ × Y)`. -/
noncomputable def consProdEquiv (n : ℕ) (Y : Type*) [PseudoMetricSpace Y] :
    WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × Y) ≃ᵢ
      WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin n) × Y)) where
  toFun x := WithLp.toLp 2 (x.fst.ofLp 0,
    WithLp.toLp 2 (WithLp.toLp 2 (Fin.tail x.fst.ofLp), x.snd))
  invFun x := WithLp.toLp 2 (consPoint x.fst x.snd.fst, x.snd.snd)
  left_inv x := WithLp.ofLp_injective 2
    (Prod.ext (WithLp.ofLp_injective 2 (Fin.cons_self_tail _)) rfl)
  right_inv x := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [prod_dist_sq, prod_dist_sq, prod_dist_sq x y, ← add_assoc]
    congr 1
    have hc (w : EuclideanSpace ℝ (Fin (n + 1))) :
        consPoint (w.ofLp 0) (WithLp.toLp 2 (Fin.tail w.ofLp)) = w :=
      WithLp.ofLp_injective 2 (Fin.cons_self_tail _)
    rw [← hc x.fst, ← hc y.fst, dist_consPoint_sq, Real.dist_eq, sq_abs]
    rfl

theorem consProdEquiv_apply {n : ℕ} {Y : Type*} [PseudoMetricSpace Y] (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (y : Y) : consProdEquiv n Y (WithLp.toLp 2 (consPoint t v, y)) =
      WithLp.toLp 2 (t, WithLp.toLp 2 (v, y)) := rfl

/-! ### Splitting off Euclidean spaces -/

private theorem exists_isometryEquiv_fin_prod (n : ℕ) : ∀ {X : Type u} [MetricSpace X]
    [CompleteSpace X] [IsCBBZeroSpace X] {f : EuclideanSpace ℝ (Fin n) → X}, Isometry f →
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCBBZeroSpace Y)
      (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin n) × Y)) (y : Y),
      ∀ v, e (f v) = WithLp.toLp 2 (v, y) := by
  induction n with
  | zero =>
    intro X _ _ _ f _
    refine ⟨X, inferInstance, inferInstance, inferInstance,
      { toFun := fun x => WithLp.toLp 2 (0, x)
        invFun := fun x => x.snd
        left_inv := fun _ => rfl
        right_inv := fun x => WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)
        isometry_toFun := isometry_toLp_mk_left _ }, f 0, fun v => ?_⟩
    obtain rfl := Subsingleton.elim v 0
    rfl
  | succ n ih =>
    intro X _ _ _ f hf
    have hd (t t' : ℝ) (v v' : EuclideanSpace ℝ (Fin n)) :
        dist (f (consPoint t v)) (f (consPoint t' v')) ^ 2 = (t - t') ^ 2 + dist v v' ^ 2 := by
      rw [hf.dist_eq, dist_consPoint_sq]
    -- Split along the first coordinate line.
    set γ : ℝ → X := fun t => f (consPoint t 0)
    have hγ : Isometry γ := Isometry.of_dist_eq fun s t =>
      (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by simp [γ, hd, Real.dist_eq])
    have hfst (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : footParam γ (f (consPoint t v)) = t :=
      footParam_eq (c := dist v 0 ^ 2) fun s => by
        rw [hd]
        ring
    set e := (splitting hγ).symm
    set g : EuclideanSpace ℝ (Fin n) → Slice γ := fun v => (e (f (consPoint 0 v))).snd
    have he (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
        e (f (consPoint t v)) = WithLp.toLp 2 (t, g v) := by
      have h1 (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : (e (f (consPoint t v))).fst = t := hfst t v
      refine WithLp.ofLp_injective 2 (Prod.ext (h1 t v) ?_)
      have h2 := hd t 0 v v
      rw [← e.isometry.dist_eq, prod_dist_sq, h1, h1, Real.dist_eq, sq_abs, dist_self] at h2
      refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      change dist (e (f (consPoint t v))).snd (g v) ^ 2 = 0
      linear_combination h2
    have hg : Isometry g := Isometry.of_dist_eq fun v v' =>
      (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
        have h2 := hd 0 0 v v'
        rw [← e.isometry.dist_eq, he, he, prod_dist_sq] at h2
        simpa using h2)
    have := isCBBZeroSpace_slice hγ
    obtain ⟨Y, i1, i2, i3, e', y, hy⟩ := ih hg
    have hid : Isometry fun x : WithLp 2 (ℝ × Slice γ) => WithLp.toLp 2 (x.fst, e' x.snd) :=
      Isometry.of_dist_eq fun x x' => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
        rw [prod_dist_sq, prod_dist_sq x x']
        exact congrArg (_ + · ^ 2) (e'.isometry.dist_eq _ _))
    let E : WithLp 2 (ℝ × Slice γ) ≃ᵢ
        WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin n) × Y)) :=
      { toFun := fun x => WithLp.toLp 2 (x.fst, e' x.snd)
        invFun := fun x => WithLp.toLp 2 (x.fst, e'.symm x.snd)
        left_inv := fun x => WithLp.ofLp_injective 2 (Prod.ext rfl (e'.symm_apply_apply _))
        right_inv := fun x => WithLp.ofLp_injective 2 (Prod.ext rfl (e'.apply_symm_apply _))
        isometry_toFun := hid }
    refine ⟨Y, i1, i2, i3, (e.trans E).trans (consProdEquiv n Y).symm, y, fun w => ?_⟩
    obtain ⟨t, v, rfl⟩ := exists_consPoint_eq w
    change (consProdEquiv n Y).symm (E (e (f (consPoint t v)))) = _
    rw [he, IsometryEquiv.symm_apply_eq, consProdEquiv_apply]
    exact congrArg (fun z => WithLp.toLp 2 (t, z)) (hy v)

/-- **Splitting off Euclidean spaces.** If a complete geodesic space `X` of nonnegative curvature
contains an isometric copy `f(E)` of a finite-dimensional Euclidean space `E`, then `X` is isometric
to the product `E × Y` with the Euclidean product metric, where `Y` is a complete geodesic space of
nonnegative curvature, such that `f(E)` corresponds to `E × {y}`. -/
theorem exists_isometryEquiv_euclidean_prod {X : Type u} [MetricSpace X] [CompleteSpace X]
    [IsCBBZeroSpace X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → X} (hf : Isometry f) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCBBZeroSpace Y)
      (e : X ≃ᵢ WithLp 2 (E × Y)) (y : Y), ∀ v, e (f v) = WithLp.toLp 2 (v, y) := by
  let b := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨Y, i1, i2, i3, e, y, h⟩ := exists_isometryEquiv_fin_prod _ (hf.comp b.symm.isometry)
  refine ⟨Y, i1, i2, i3, e.trans
    { toFun := fun x => WithLp.toLp 2 (b.symm x.fst, x.snd)
      invFun := fun x => WithLp.toLp 2 (b x.fst, x.snd)
      left_inv := fun x => WithLp.ofLp_injective 2 (Prod.ext (b.apply_symm_apply _) rfl)
      right_inv := fun x => WithLp.ofLp_injective 2 (Prod.ext (b.symm_apply_apply _) rfl)
      isometry_toFun := Isometry.of_dist_eq fun x x' =>
        (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
          rw [prod_dist_sq, prod_dist_sq x x']
          exact congrArg (· ^ 2 + _) (b.symm.isometry.dist_eq _ _)) }, y, fun v => ?_⟩
  have h1 := h (b v)
  rw [Function.comp_apply, b.symm_apply_apply] at h1
  change WithLp.toLp 2 (b.symm (e (f v)).fst, (e (f v)).snd) = _
  rw [h1]
  exact congrArg (fun z => WithLp.toLp 2 (z, y)) (b.symm_apply_apply v)

/-- The dimension of the Euclidean spaces that embed isometrically into a proper space of
nonnegative curvature is bounded. -/
private theorem exists_dim_le {X : Type u} [MetricSpace X] [ProperSpace X] [IsCBBZeroSpace X]
    (p : X) :
    ∃ N : ℕ, ∀ n (f : EuclideanSpace ℝ (Fin n) → X), Isometry f → n ≤ N := by
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall p 1).finite_cover_balls (e := 1 / 2)
    (by norm_num)
  refine ⟨ht.toFinset.card, fun n f hf => ?_⟩
  -- The Euclidean space may be moved to one through `p`.
  obtain ⟨Y, _, _, _, e, y, -⟩ := exists_isometryEquiv_fin_prod n hf
  set g : EuclideanSpace ℝ (Fin n) → X := fun v =>
    e.symm (WithLp.toLp 2 ((e p).fst + v, (e p).snd))
  have hg : Isometry g := Isometry.of_dist_eq fun v w => by
    rw [e.symm.isometry.dist_eq]
    exact ((isometry_toLp_mk_right (e p).snd).dist_eq ((e p).fst + v) ((e p).fst + w)).trans
      (dist_add_left _ _ _)
  have hg0 : g 0 = p := by
    rw [IsometryEquiv.symm_apply_eq, add_zero]
    rfl
  have hmem (i : Fin n) : ∃ x ∈ t, dist (g (EuclideanSpace.single i 1)) x < 1 / 2 := by
    have h1 : g (EuclideanSpace.single i 1) ∈ closedBall p 1 := by
      rw [mem_closedBall, ← hg0, hg.dist_eq, dist_zero_right]
      simp
    simpa using hcov h1
  choose c hc hcd using hmem
  have hinj : Function.Injective c := fun i j hij => by
    by_contra hne
    have h1 := dist_triangle_right (g (EuclideanSpace.single i 1)) (g (EuclideanSpace.single j 1))
      (c i)
    have h2 := hcd j
    rw [← hij] at h2
    have h3 := hcd i
    have h4 := PiLp.norm_apply_le
      (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) i
    rw [← dist_eq_norm, ← hg.dist_eq] at h4
    have h5 : (1 : ℝ) ≤ dist (g (EuclideanSpace.single i 1)) (g (EuclideanSpace.single j 1)) := by
      simpa [hne] using h4
    linarith
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) c
    (fun i _ => ht.mem_toFinset.2 (hc i)) hinj.injOn

/-- **The Euclidean factor.** A nonempty proper geodesic space `X` of nonnegative curvature is
isometric to a product `ℝⁿ × Y` with the Euclidean product metric, where `Y` is a nonempty complete
geodesic space of nonnegative curvature that does not contain a line. -/
theorem exists_isometryEquiv_prod_without_lines (X : Type u) [MetricSpace X] [ProperSpace X]
    [IsCBBZeroSpace X] [Nonempty X] :
    ∃ (n : ℕ) (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCBBZeroSpace Y),
      Nonempty Y ∧ Nonempty (X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin n) × Y)) ∧
        ∀ γ : ℝ → Y, ¬ Isometry γ := by
  classical
  let p : X := Classical.arbitrary X
  obtain ⟨N, hN⟩ := exists_dim_le p
  have h0 : ∃ f : EuclideanSpace ℝ (Fin 0) → X, Isometry f :=
    ⟨fun _ => p, isometry_subsingleton⟩
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec
    (P := fun n => ∃ f : EuclideanSpace ℝ (Fin n) → X, Isometry f) (Nat.zero_le N) h0
  set n := Nat.findGreatest (fun n => ∃ f : EuclideanSpace ℝ (Fin n) → X, Isometry f) N with hn
  obtain ⟨Y, i1, i2, i3, e, y, -⟩ := exists_isometryEquiv_fin_prod n hf
  refine ⟨n, Y, i1, i2, i3, ⟨y⟩, ⟨e⟩, fun γ hγ => ?_⟩
  -- A line in `Y` gives an isometric copy of `ℝⁿ⁺¹` in `X`.
  have hg : Isometry fun w : EuclideanSpace ℝ (Fin (n + 1)) => e.symm
      (WithLp.toLp 2 (WithLp.toLp 2 (Fin.tail w.ofLp), γ (w.ofLp 0))) :=
    Isometry.of_dist_eq fun w w' => by
      obtain ⟨t, v, rfl⟩ := exists_consPoint_eq w
      obtain ⟨t', v', rfl⟩ := exists_consPoint_eq w'
      refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [e.symm.isometry.dist_eq, prod_dist_sq, dist_consPoint_sq, add_comm]
      change dist (γ t) (γ t') ^ 2 + _ = _
      rw [hγ.dist_eq, Real.dist_eq, sq_abs]
      rfl
  have h1 := Nat.le_findGreatest (hN _ _ hg)
    (P := fun n => ∃ f : EuclideanSpace ℝ (Fin n) → X, Isometry f) ⟨_, hg⟩
  rw [← hn] at h1
  exact absurd h1 (by simp)

end TopComb.SplittingTheorem
