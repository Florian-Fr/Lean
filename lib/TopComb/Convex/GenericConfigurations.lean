module

public import PaperLib.Topology.Dimension.GeneralPosition
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TopComb.Convex.GeneralPositionBisection
public import TopComb.LinAlg.StrongGenPosPolynomial
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Generic configurations of points

A finite configuration of points `p : ι → ℝ^d` is described by the vector of its coordinates. A
condition that holds whenever finitely or countably many given nonzero polynomials do not vanish at
this vector holds for almost all configurations, and hence for configurations that are arbitrarily
close to a given one.

* `TopComb.ae_forall_eval_ne_zero`, `TopComb.dense_forall_eval_ne_zero`: almost every `t ∈ ℝ^σ`
  avoids the zero sets of countably many nonzero polynomials, and these `t` are dense.
* `TopComb.ae_forall_eval_config_ne_zero`: the same for configurations of points.
* `TopComb.ae_inGeneralPosition`: **almost every configuration is in general position**
  (`EuclideanSpace.InGeneralPosition`: any at most `d + 1` of the points are affinely independent).
* `TopComb.ae_injective_inner`, `TopComb.ae_injective_coord`: for almost every configuration the
  points have distinct heights in a given direction; for instance distinct first coordinates.
* `TopComb.ae_strongGenPos`: almost every configuration is in strong general position.
* `TopComb.exists_dist_lt_of_ae`: a property of almost all configurations holds for some
  configuration arbitrarily close to a given one. Several properties are combined with
  `Filter.Eventually.and`, for example in
  `TopComb.exists_inGeneralPosition_injective_coord_dist_lt`.
* `TopComb.affineIndependent_iff_det_ne_zero`: the determinant criterion for `d + 1` points.
* `TopComb.inGeneralPosition_iff_of_card`: with at least `d + 1` points it is enough that any
  `d + 1` of them are affinely independent.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 1.1.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TopComb

/-! ### Points outside of zero sets of polynomials -/

section Polynomials

variable {σ κ : Type*} [Fintype σ] [Countable κ]

/-- Almost every point avoids the zero sets of countably many nonzero polynomials. -/
theorem ae_forall_eval_ne_zero {P : κ → MvPolynomial σ ℝ} (hP : ∀ k, P k ≠ 0) :
    ∀ᵐ t : σ → ℝ, ∀ k, eval t (P k) ≠ 0 :=
  ae_all_iff.2 fun k => by simpa [ae_iff] using volume_setOfPred_eval_eq_zero (P k) (hP k)

/-- The points that avoid the zero sets of countably many nonzero polynomials are dense. -/
theorem dense_forall_eval_ne_zero {P : κ → MvPolynomial σ ℝ} (hP : ∀ k, P k ≠ 0) :
    Dense {t : σ → ℝ | ∀ k, eval t (P k) ≠ 0} :=
  Measure.dense_of_ae (ae_forall_eval_ne_zero hP)

end Polynomials

/-! ### Properties of almost all configurations -/

section Configurations

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The passage from a configuration of points to the vector of its coordinates preserves the
volume. -/
theorem measurePreserving_config_coords : MeasurePreserving
    (fun (p : ι → EuclideanSpace ℝ (Fin d)) (e : ι × Fin d) => p e.1 e.2) := by
  have h1 : MeasurePreserving
      (fun (p : ι → EuclideanSpace ℝ (Fin d)) (i : ι) => (WithLp.ofLp (p i) : Fin d → ℝ)) :=
    volume_preserving_pi fun _ => PiLp.volume_preserving_ofLp (Fin d)
  have h2 : MeasurePreserving (fun (q : ι → Fin d → ℝ) (e : ι × Fin d) => q e.1 e.2) := by
    refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
    have hpre : (fun (q : ι → Fin d → ℝ) (e : ι × Fin d) => q e.1 e.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext q
      simp [Set.mem_pi]
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre, volume_pi_pi]
    simp only [volume_pi_pi, Fintype.prod_prod_type]
  exact h2.comp h1

/-- For almost every configuration of points the vector of its coordinates avoids the zero sets of
countably many nonzero polynomials. -/
theorem ae_forall_eval_config_ne_zero {κ : Type*} [Countable κ]
    {P : κ → MvPolynomial (ι × Fin d) ℝ} (hP : ∀ k, P k ≠ 0) :
    ∀ᵐ p : ι → EuclideanSpace ℝ (Fin d), ∀ k, eval (fun e => p e.1 e.2) (P k) ≠ 0 :=
  measurePreserving_config_coords.quasiMeasurePreserving.ae (ae_forall_eval_ne_zero hP)

/-- A property of almost all configurations of points holds for some configuration that is
arbitrarily close to a given one. -/
theorem exists_dist_lt_of_ae {Q : (ι → EuclideanSpace ℝ (Fin d)) → Prop} (hQ : ∀ᵐ p, Q p)
    (p₀ : ι → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, Q p ∧ ∀ i, dist (p i) (p₀ i) < ε := by
  obtain ⟨p, hp, hd⟩ := (Measure.dense_of_ae hQ).exists_dist_lt p₀ hε
  exact ⟨p, hp, fun i => (dist_le_pi_dist p p₀ i).trans_lt (dist_comm p₀ p ▸ hd)⟩

/-- A polynomial that does not vanish at the coordinates of some configuration, and whose
nonvanishing implies that given points `p i`, `i ∈ s`, are affinely independent. -/
private theorem exists_mvPolynomial_affineIndependent (s : Finset ι) (hs : #s ≤ d + 1) :
    ∃ P : MvPolynomial (ι × Fin d) ℝ, P ≠ 0 ∧ ∀ p : ι → EuclideanSpace ℝ (Fin d),
      eval (fun e => p e.1 e.2) P ≠ 0 → AffineIndependent ℝ fun i : s => p i := by
  classical
  let A : Matrix (Unit ⊕ Fin d) s (MvPolynomial (ι × Fin d) ℝ) :=
    .of (Sum.elim (fun _ _ => 1) fun j i => MvPolynomial.X (i.1, j))
  have hA : ∀ p : ι → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ (fun i : s => p i) ↔
      ∀ v, (A.map (eval fun e => p e.1 e.2)).mulVec v = 0 → v = 0 := by
    intro p
    have hv : ∀ v : s → ℝ, (A.map (eval fun e => p e.1 e.2)).mulVec v = 0 ↔
        ∑ i, v i = 0 ∧ ∑ i, v i • p i = 0 := by
      intro v
      rw [_root_.funext_iff, Sum.forall]
      refine and_congr ?_ ⟨fun h => ?_, fun h j => ?_⟩
      · simp [A, Matrix.mulVec, dotProduct]
      · ext j
        simpa [A, Matrix.mulVec, dotProduct, mul_comm] using h j
      · simpa [A, Matrix.mulVec, dotProduct, mul_comm] using
          congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) h
    rw [affineIndependent_iff_of_fintype]
    simp only [hv]
    refine forall_congr' fun v =>
      ⟨fun h h' => funext (h h'.1 ?_), fun h h1 h2 => congrFun (h ⟨h1, ?_⟩)⟩
    · rw [Finset.weightedVSub_eq_linear_combination (s := univ) h'.1, h'.2]
    · rwa [Finset.weightedVSub_eq_linear_combination (s := univ) h1] at h2
  obtain ⟨t⟩ : Nonempty (ι ↪ ℝ) := by
    refine ⟨⟨fun i => (Fintype.equivFin ι i : ℕ), fun i j h => ?_⟩⟩
    exact (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  let q : ι → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.momentCurve d (t i)
  obtain ⟨P, hP, h⟩ := StrongGP.exists_mvPolynomial_forall_injective A (fun e => q e.1 e.2)
    ((hA q).1 (EuclideanSpace.inGeneralPosition_momentCurve t.injective s hs))
  exact ⟨P, fun h0 => hP (by rw [h0, map_zero]), fun p hp => (hA p).2 (h _ hp)⟩

variable (ι d) in
/-- **Almost every configuration of points in `ℝ^d` is in general position**: any at most `d + 1`
of the points are affinely independent. -/
theorem ae_inGeneralPosition :
    ∀ᵐ p : ι → EuclideanSpace ℝ (Fin d), EuclideanSpace.InGeneralPosition p := by
  classical
  choose P hP h using fun s : {s : Finset ι // #s ≤ d + 1} =>
    exists_mvPolynomial_affineIndependent s.1 s.2
  filter_upwards [ae_forall_eval_config_ne_zero hP] with p hp s hs
  exact h ⟨s, hs⟩ p (hp ⟨s, hs⟩)

variable (ι d) in
/-- The configurations in general position are dense. -/
theorem dense_inGeneralPosition :
    Dense {p : ι → EuclideanSpace ℝ (Fin d) | EuclideanSpace.InGeneralPosition p} :=
  Measure.dense_of_ae (ae_inGeneralPosition ι d)

variable (ι) in
/-- For almost every configuration of points the values `⟪u, p i⟫` are distinct, where `u ≠ 0` is a
given vector. -/
theorem ae_injective_inner {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    ∀ᵐ p : ι → EuclideanSpace ℝ (Fin d), Function.Injective fun i => ⟪u, p i⟫ := by
  classical
  let P : {e : ι × ι // e.1 ≠ e.2} → MvPolynomial (ι × Fin d) ℝ := fun e =>
    ∑ j, C (u j) * (MvPolynomial.X (e.1.1, j) - MvPolynomial.X (e.1.2, j))
  have hev : ∀ (p : ι → EuclideanSpace ℝ (Fin d)) e,
      eval (fun e => p e.1 e.2) (P e) = ⟪u, p e.1.1⟫ - ⟪u, p e.1.2⟫ := by
    intro p e
    simp [P, PiLp.inner_apply, mul_sub, mul_comm]
  have hP : ∀ e, P e ≠ 0 := by
    intro e h0
    have h := hev (Pi.single e.1.1 u) e
    rw [h0, map_zero, Pi.single_eq_same, Pi.single_eq_of_ne e.2.symm, inner_zero_right,
      sub_zero] at h
    exact hu (inner_self_eq_zero.1 h.symm)
  filter_upwards [ae_forall_eval_config_ne_zero hP] with p hp i i' h
  by_contra hne
  exact hp ⟨(i, i'), hne⟩ ((hev _ _).trans (sub_eq_zero.2 h))

variable (ι) in
/-- For almost every configuration of points the `j`-th coordinates are distinct. -/
theorem ae_injective_coord (j : Fin d) :
    ∀ᵐ p : ι → EuclideanSpace ℝ (Fin d), Function.Injective fun i => p i j := by
  have h := ae_injective_inner ι (u := EuclideanSpace.single j (1 : ℝ)) (by simp)
  simpa [EuclideanSpace.inner_single_left] using h

/-- Every configuration of points is a limit of configurations in general position with distinct
`j`-th coordinates. -/
theorem exists_inGeneralPosition_injective_coord_dist_lt (j : Fin d)
    (p₀ : ι → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, EuclideanSpace.InGeneralPosition p ∧ (Function.Injective fun i => p i j) ∧
      ∀ i, dist (p i) (p₀ i) < ε := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ :=
    exists_dist_lt_of_ae ((ae_inGeneralPosition ι d).and (ae_injective_coord ι j)) p₀ hε
  exact ⟨p, h1, h2, h3⟩

/-- **Almost every configuration of `n` points in `ℝ^d`, `d ≥ 1`, is in strong general
position**. -/
theorem ae_strongGenPos (hd : 0 < d) (n : ℕ) :
    ∀ᵐ p : Fin n → EuclideanSpace ℝ (Fin d),
      StrongGenPos fun i => (WithLp.ofLp (p i) : Fin d → ℝ) := by
  obtain ⟨P, hP, h⟩ := exists_mvPolynomial_strongGenPos hd n
  filter_upwards [ae_forall_eval_config_ne_zero fun _ : Unit => hP] with p hp
  exact (h (fun i => WithLp.ofLp (p i)) (hp ())).2

end Configurations

/-! ### Criteria for general position -/

section Criteria

variable {d : ℕ}

/-- **The determinant criterion**: the points `a_0, …, a_d` of `ℝ^d` are affinely independent if and
only if the matrix with the columns `a_i - a_d`, `i < d`, has a nonzero determinant. -/
theorem affineIndependent_iff_det_ne_zero (a : Fin (d + 1) → Fin d → ℝ) :
    AffineIndependent ℝ a ↔
      (Matrix.of fun i j => a (Fin.castSucc j) i - a (Fin.last d) i).det ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ a (Fin.last d), ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  exact (linearIndependent_equiv' (finSuccAboveEquiv (Fin.last d)) (by
    ext j i
    simp [finSuccAboveEquiv_apply, Matrix.col])).symm

/-- A family of at least `d + 1` points of `ℝ^d` is in general position if any `d + 1` of its points
are affinely independent. -/
theorem inGeneralPosition_iff_of_card {ι : Type*} [Fintype ι] (hι : d + 1 ≤ Fintype.card ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} : EuclideanSpace.InGeneralPosition p ↔
      ∀ s : Finset ι, #s = d + 1 → AffineIndependent ℝ fun i : s => p i := by
  classical
  refine ⟨fun h s hs => h s hs.le, fun h s hs => ?_⟩
  obtain ⟨t, hst, -, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs hι
  exact (h t ht).comp_embedding (Subtype.impEmbedding _ _ fun i hi => hst hi)

/-- A finite set of points is in general position if and only if the family of its elements is. -/
theorem inGeneralPosition_iff_family {U : Finset (EuclideanSpace ℝ (Fin d))} :
    Transversal.InGeneralPosition U ↔
      EuclideanSpace.InGeneralPosition ((↑) : U → EuclideanSpace ℝ (Fin d)) := by
  classical
  refine ⟨fun h s hs => ?_, fun h S hS hcard => ?_⟩
  · have hS : s.map (Function.Embedding.subtype _) ⊆ U := fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    let f : s ↪ s.map (Function.Embedding.subtype (· ∈ U)) :=
      ⟨fun i => ⟨i.1.1, mem_map_of_mem _ i.2⟩, fun i j hij =>
        by
        have h' := congrArg Subtype.val hij
        exact Subtype.ext (Subtype.ext h')⟩
    have h1 := (h _ hS (by rwa [card_map])).comp_embedding f
    exact h1
  · let g : S ↪ U := ⟨fun x => ⟨x, hS x.2⟩, fun x y hxy => Subtype.ext (by simpa using hxy)⟩
    let f : S ↪ S.attach.map g := ⟨fun i => ⟨g i, mem_map_of_mem _ (mem_attach _ i)⟩, fun i j hij =>
      g.injective (Subtype.ext_iff.1 hij)⟩
    have h1 := (h (S.attach.map g) (by rwa [card_map, card_attach])).comp_embedding f
    exact h1

end Criteria

end TopComb
