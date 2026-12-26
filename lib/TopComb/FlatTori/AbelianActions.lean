module

public import TopComb.FlatTori.CommutingIsometries
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.GroupTheory.Finiteness

/-!
# The flat torus theorem for abelian groups of isometries

Let a finitely generated abelian group `A` act by isometries on a nonempty complete CAT(0) space `E`
such that for every `a ∈ A` the displacement `d(x, a x)` attains its minimum.

* `exists_prod_of_commGroup`: the set of the common minimum points is isometric to a product
  `ℝᵐ × Y`, and `a ∈ A` acts by `(v, y) ↦ (v + τ a, y)` for a homomorphism `τ` from `A` to `ℝᵐ`, the
  image of which spans `ℝᵐ`.
* `exists_prod_isZLattice`: **the flat torus theorem**. If the action is free with discrete orbits,
  then `τ` is injective, its image is a lattice in `ℝᵐ`, and `m` is the rank of `A`. So `A` acts on
  each of the flat subspaces `ℝᵐ × {y}` as a lattice of translations, and the quotient is a flat
  torus.

In this case `A` is a free abelian group (`nonempty_mulEquiv_of_isZLattice`).

## References

* D. Gromoll, J. Wolf, *Some relations between the metric structure and the algebraic structure of
  the fundamental group in manifolds of nonpositive curvature* (1971).
* H. B. Lawson, S. T. Yau, *Compact manifolds of nonpositive curvature* (1972).
* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Theorem II.7.1.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.SplittingTheorem
open Module

universe u

namespace TopComb.FlatTori

/-- The length of a translation in the factor `ℝᵐ` of the image of a product. -/
theorem dist_apply_add {X V Y : Type*} [MetricSpace X] [NormedAddCommGroup V] [MetricSpace Y]
    {F : WithLp 2 (V × Y) → X} (hF : Isometry F) (v w : V) (y : Y) :
    dist (F (WithLp.toLp 2 (v, y))) (F (WithLp.toLp 2 (v + w, y))) = ‖w‖ :=
  (hF.dist_eq _ _).trans
    (((isometry_toLp_mk_right y).dist_eq v (v + w)).trans (dist_self_add_right _ _))

section Actions

variable {A : Type*} [CommGroup A] {E : Type u} [MetricSpace E] [MulAction A E]
  [IsIsometricSMul A E]

/-- **Finitely generated abelian groups of isometries of CAT(0) spaces.** Let the finitely generated
abelian group `A` act by isometries on a nonempty complete CAT(0) space `E` such that for every
`a ∈ A` the displacement `d(x, a x)` attains its minimum. Then there are a number `m`, a nonempty
complete CAT(0) space `Y`, a map `F` from `ℝᵐ × Y` to `E` that preserves distances for the Euclidean
product metric, and a homomorphism `τ : A → ℝᵐ` whose image spans `ℝᵐ`, such that the image of `F`
is the set of the points where all displacement functions are minimal, and
`a (F (v, y)) = F (v + τ a, y)`. -/
theorem exists_prod_of_commGroup [Group.FG A] [CompleteSpace E] [IsCATZeroSpace E] [Nonempty E]
    (hs : ∀ a : A, (minDisplacementSet (a • · : E → E)).Nonempty) :
    ∃ (m : ℕ) (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCATZeroSpace Y)
      (_ : Nonempty Y) (F : WithLp 2 (EuclideanSpace ℝ (Fin m) × Y) → E)
      (τ : Additive A →+ EuclideanSpace ℝ (Fin m)),
      Isometry F ∧ range F = ⋂ a : A, minDisplacementSet (a • · : E → E) ∧
      (∀ a v y, a • F (WithLp.toLp 2 (v, y)) = F (WithLp.toLp 2 (v + τ (.ofMul a), y))) ∧
      Submodule.span ℝ (range τ) = ⊤ := by
  obtain ⟨-, S, -, hS⟩ := (Group.fg_iff' (G := A)).1 inferInstance
  let g (i : Fin S.card) : A := S.equivFin.symm i
  obtain ⟨m, Y, i1, i2, i3, i4, F, a, h1, h2, h3, h4⟩ := exists_prod_of_commute S.card
    (fun i => IsometryEquiv.constSMul (X := E) (g i)) (fun i j x => smul_comm (g i) (g j) x)
    fun i => hs (g i)
  obtain ⟨y₀⟩ := id i4
  -- all elements of the group act by translations
  have key (b : A) : ∃ w, ∀ v y, b • F (WithLp.toLp 2 (v, y)) = F (WithLp.toLp 2 (v + w, y)) := by
    have hb : b ∈ Subgroup.closure (S : Set A) := hS ▸ Subgroup.mem_top b
    induction hb using Subgroup.closure_induction with
    | mem b hb =>
      refine ⟨a (S.equivFin ⟨b, hb⟩), fun v y => ?_⟩
      have h := h3 (S.equivFin ⟨b, hb⟩) v y
      have h5 : g (S.equivFin ⟨b, hb⟩) = b := by simp [g]
      rwa [IsometryEquiv.constSMul_apply, h5] at h
    | one => exact ⟨0, fun v y => by rw [one_smul, add_zero]⟩
    | mul b c _ _ hb hc =>
      obtain ⟨w, hw⟩ := hb
      obtain ⟨w', hw'⟩ := hc
      exact ⟨w' + w, fun v y => by rw [mul_smul, hw', hw, add_assoc]⟩
    | inv b _ hb =>
      obtain ⟨w, hw⟩ := hb
      exact ⟨-w, fun v y => by rw [inv_smul_eq_iff, hw, neg_add_cancel_right]⟩
  choose t ht using key
  have hinj {v w : EuclideanSpace ℝ (Fin m)}
      (h : F (WithLp.toLp 2 (v, y₀)) = F (WithLp.toLp 2 (w, y₀))) : v = w :=
    congrArg (fun x => x.fst) (h1.injective h)
  let τ : Additive A →+ EuclideanSpace ℝ (Fin m) :=
    AddMonoidHom.mk' (fun b => t b.toMul) fun b c => hinj (by
      have h := ht (b.toMul * c.toMul) 0 y₀
      rwa [mul_smul, ht, ht, zero_add, zero_add, add_comm, eq_comm] at h)
  refine ⟨m, Y, i1, i2, i3, i4, F, τ, h1, ?_, ht, ?_⟩
  · refine Subset.antisymm ?_ (h2 ▸ subset_iInter fun i => iInter_subset _ (g i))
    set C := range F
    have hC : IsGeodConvex C := h2 ▸ fun x hx y hy z hz => mem_iInter.2 fun i =>
      isGeodConvex_isMinOn_displacement (IsometryEquiv.constSMul (g i)).isometry
        (mem_iInter.1 hx i) (mem_iInter.1 hy i) hz
    have hcl : IsClosed C := h2 ▸ isClosed_iInter fun i =>
      isClosed_isMinOn_displacement (IsometryEquiv.constSMul (g i)).isometry
    rintro _ ⟨x, rfl⟩
    refine mem_iInter.2 fun b => ?_
    have hb : IsometryEquiv.constSMul b '' C = C := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨_, (ht b z.fst z.snd).symm⟩
      · rintro _ ⟨z, rfl⟩
        refine ⟨_, ⟨WithLp.toLp 2 (z.fst - t b, z.snd), rfl⟩, ?_⟩
        rw [IsometryEquiv.constSMul_apply, ht, sub_add_cancel]
        rfl
    refine (mem_minDisplacementSet_iff_of_mem hC hcl.isComplete (g := .constSMul b) hb ⟨x, rfl⟩).2
      ?_
    rintro _ ⟨z, rfl⟩
    have hdisp (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × Y)) :
        dist (F z) (IsometryEquiv.constSMul b (F z)) = ‖t b‖ := by
      have h : b • F z = F (WithLp.toLp 2 (z.fst + t b, z.snd)) := ht b z.fst z.snd
      rw [IsometryEquiv.constSMul_apply, h]
      exact dist_apply_add h1 _ _ _
    rw [hdisp, hdisp]
  · refine top_le_iff.1 (h4 ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨.ofMul (g i), hinj ?_⟩
    have h := h3 i 0 y₀
    rw [IsometryEquiv.constSMul_apply, ht, zero_add, zero_add] at h
    exact h

end Actions

/-! ### Lattices -/

/-- A subgroup of a normed space in which the nonzero vectors have norm at least `r > 0` is
discrete. -/
theorem discreteTopology_of_forall_le_norm {V : Type*} [NormedAddCommGroup V] (L : Submodule ℤ V)
    {r : ℝ} (hr : 0 < r) (h : ∀ w ∈ L, w ≠ 0 → r ≤ ‖w‖) : DiscreteTopology L := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  convert Metric.isOpen_ball (x := (0 : L)) (ε := r)
  ext w
  rw [mem_singleton_iff, mem_ball_zero_iff]
  refine ⟨fun h0 => by rwa [h0, norm_zero], fun hw => ?_⟩
  by_contra h0
  exact (h w w.2 fun h1 => h0 (Subtype.ext h1)).not_gt hw

/-- An abelian group with an injective homomorphism onto a lattice in a vector space of dimension
`m` is isomorphic to `ℤᵐ`. -/
theorem nonempty_mulEquiv_of_isZLattice {A : Type*} [CommGroup A] {m : ℕ}
    {τ : Additive A →+ EuclideanSpace ℝ (Fin m)} (hτ : Function.Injective τ)
    [DiscreteTopology τ.toIntLinearMap.range] [IsZLattice ℝ τ.toIntLinearMap.range] :
    Nonempty (A ≃* Multiplicative (Fin m → ℤ)) := by
  have := ZLattice.module_finite ℝ τ.toIntLinearMap.range
  have := ZLattice.module_free ℝ τ.toIntLinearMap.range
  have h1 : finrank ℤ τ.toIntLinearMap.range = finrank ℤ (Fin m → ℤ) := by
    rw [ZLattice.rank ℝ, finrank_euclideanSpace_fin, finrank_fin_fun]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h1
  exact ⟨((LinearEquiv.ofInjective τ.toIntLinearMap hτ).trans e).toAddEquiv.toMultiplicativeRight⟩

/-- **The flat torus theorem** (D. Gromoll, J. Wolf, 1971; H. B. Lawson, S. T. Yau, 1972; M.
Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, Theorem II.7.1). Let the
finitely generated abelian group `A` act by isometries on a nonempty complete CAT(0) space `E`,
freely and with discrete orbits, such that for every `a ∈ A` the displacement `d(x, a x)` attains
its minimum. Let `m` be the rank of `A`. Then the set of the points where all displacement functions
are minimal is isometric to `ℝᵐ × Y` for a nonempty complete CAT(0) space `Y`, and `a ∈ A` acts by
`(v, y) ↦ (v + τ a, y)`, where `τ` is an injective homomorphism onto a lattice in `ℝᵐ`. -/
theorem exists_prod_isZLattice {A : Type*} [CommGroup A] [Group.FG A] {E : Type u} [MetricSpace E]
    [MulAction A E] [IsIsometricSMul A E] [CompleteSpace E] [IsCATZeroSpace E] [Nonempty E]
    (hs : ∀ a : A, (minDisplacementSet (a • · : E → E)).Nonempty)
    (hd : ∀ x : E, ∃ r > 0, ∀ a : A, a ≠ 1 → r ≤ dist x (a • x)) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCATZeroSpace Y)
      (_ : Nonempty Y) (F : WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℤ (Additive A))) × Y) → E)
      (τ : Additive A →+ EuclideanSpace ℝ (Fin (finrank ℤ (Additive A)))),
      Isometry F ∧ range F = ⋂ a : A, minDisplacementSet (a • · : E → E) ∧
      (∀ a v y, a • F (WithLp.toLp 2 (v, y)) = F (WithLp.toLp 2 (v + τ (.ofMul a), y))) ∧
      Function.Injective τ ∧ ∃ _ : DiscreteTopology τ.toIntLinearMap.range,
        IsZLattice ℝ τ.toIntLinearMap.range := by
  obtain ⟨m, Y, i1, i2, i3, ⟨y₀⟩, F, τ, h1, h2, h3, h4⟩ := exists_prod_of_commGroup hs
  obtain ⟨r, hr, hr'⟩ := hd (F (WithLp.toLp 2 (0, y₀)))
  have hnorm (a : Additive A) (ha : a ≠ 0) : r ≤ ‖τ a‖ := by
    refine (hr' a.toMul ha).trans_eq ?_
    rw [h3]
    exact dist_apply_add h1 _ _ _
  have hinj : Function.Injective τ := (injective_iff_map_eq_zero τ).2 fun a ha => by
    by_contra h
    have := hnorm a h
    rw [ha, norm_zero] at this
    linarith
  have hdisc : DiscreteTopology τ.toIntLinearMap.range := by
    refine discreteTopology_of_forall_le_norm _ hr ?_
    rintro _ ⟨a, rfl⟩ h
    exact hnorm a fun h0 => h (by rw [h0]; exact map_zero τ)
  have hlat : IsZLattice ℝ τ.toIntLinearMap.range := ⟨h4⟩
  obtain rfl : finrank ℤ (Additive A) = m := by
    rw [(LinearEquiv.ofInjective τ.toIntLinearMap hinj).finrank_eq, ZLattice.rank ℝ,
      finrank_euclideanSpace_fin]
  exact ⟨Y, i1, i2, i3, ⟨y₀⟩, F, τ, h1, h2, h3, hinj, hdisc, hlat⟩

end TopComb.FlatTori
