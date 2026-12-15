module

public import TopComb.Polytope.BoundaryCx
public import TopComb.Nerve.Polyhedron
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Realizations of boundary complexes

* `polyHomeomorphSpace`: for a precomplex `P` on `Fin (N + 1)` and a complex `K : Cx N` with the
  same faces, barycentric coordinates identify the polyhedron `TopComb.Nerve.Poly P` (inside the
  weak realization of the full simplex) with the realization `K.space ⊆ ℝ^{N+1}`.
* `frontierHomotopyEquiv`: for a bounded convex set `C` that is a neighbourhood of `0` in a real
  normed space `E`, the inclusion of the frontier of `C` into `E ∖ {0}` is a homotopy
  equivalence, with homotopy inverse the radial projection `y ↦ y / gauge C y`.
* `exists_homotopyEquiv_bary`: for a simplicial polytope with `0` in its interior, the barycentric
  map is a homotopy equivalence from the realization of its boundary complex to `E ∖ {0}`.
-/

@[expose] public section

noncomputable section

open Topology ContinuousMap

namespace TopComb.Polytope

variable {N : ℕ}

/-! ### Polyhedra of precomplexes and realizations in coordinates -/

theorem supp_coe_finsupp (y : Fin (N + 1) →₀ ℝ) : supp (y : Fin (N + 1) → ℝ) = y.support := by
  ext v
  simp [supp]

/-- The coordinate function of a point of the polyhedron of `P` lies in the realization of a
complex with the same faces. -/
theorem coe_mem_space_of_mem_poly (P : PreAbstractSimplicialComplex (Fin (N + 1))) (K : Cx N)
    (h : ∀ σ, σ ∈ P ↔ σ ∈ K.faces) (x : TopComb.Nerve.Poly P) :
    ((x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin (N + 1)))).1 :
      Fin (N + 1) → ℝ) ∈ K.space := by
  refine ⟨fun v => AbstractSimplicialComplex.Realization.nonneg _ _ v, ?_, ?_⟩
  · have := AbstractSimplicialComplex.Realization.sum_eq_one _ x.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  · rw [supp_coe_finsupp]
    exact (h _).1 x.2

/-- A point of the realization of `K`, as a point of the polyhedron of a precomplex with the
same faces. -/
def polyOfSpace (P : PreAbstractSimplicialComplex (Fin (N + 1))) (K : Cx N)
    (h : ∀ σ, σ ∈ P ↔ σ ∈ K.faces) (x : K.space) : TopComb.Nerve.Poly P :=
  let y : Fin (N + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm x.1
  have hsupp : y.support ∈ K.faces := by
    rw [← supp_coe_finsupp]
    exact x.2.2.2
  ⟨⟨y, AbstractSimplicialComplex.mem_realization_iff.2 ⟨y.support, K.nonempty_of_mem _ hsupp, by
    simpa only [Finset.coe_image] using AbstractSimplicialComplex.mem_standardSimplex_iff.2
      ⟨fun v => x.2.1 v, by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact x.2.2.1,
        subset_rfl⟩⟩⟩, (h _).2 hsupp⟩

@[simp] theorem coe_polyOfSpace (P : PreAbstractSimplicialComplex (Fin (N + 1))) (K : Cx N)
    (h : ∀ σ, σ ∈ P ↔ σ ∈ K.faces) (x : K.space) :
    (((polyOfSpace P K h x : TopComb.Nerve.Poly P) :
      AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin (N + 1)))).1 :
        Fin (N + 1) → ℝ) = x :=
  rfl

/-- Coordinates identify the polyhedron of a precomplex on `Fin (N + 1)` with the realization of
the complex with the same faces. -/
def polyHomeomorphSpace (P : PreAbstractSimplicialComplex (Fin (N + 1))) (K : Cx N)
    (h : ∀ σ, σ ∈ P ↔ σ ∈ K.faces) : TopComb.Nerve.Poly P ≃ₜ K.space :=
  have : CompactSpace (TopComb.Nerve.Poly P) :=
    isCompact_iff_compactSpace.mp (TopComb.Nerve.isClosed_poly_top P).isCompact
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun x => ⟨_, coe_mem_space_of_mem_poly P K h x⟩
            invFun := polyOfSpace P K h
            left_inv := fun x => Subtype.ext (Subtype.ext (Finsupp.ext fun _ => rfl))
            right_inv := fun _ => rfl })
    (by
      refine Continuous.subtype_mk ?_ _
      exact (AbstractSimplicialComplex.continuous_realization_coe _).comp continuous_subtype_val)

theorem coe_polyHomeomorphSpace_apply (P : PreAbstractSimplicialComplex (Fin (N + 1)))
    (K : Cx N) (h : ∀ σ, σ ∈ P ↔ σ ∈ K.faces) (x : TopComb.Nerve.Poly P) :
    (polyHomeomorphSpace P K h x : Fin (N + 1) → ℝ) =
      ((x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin (N + 1)))).1 :
        Fin (N + 1) → ℝ) :=
  rfl

/-! ### The frontier of a convex body and the punctured space -/

section Frontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- The radial projection `y ↦ y / gauge C y` of `E ∖ {0}` onto the frontier of a bounded convex
neighbourhood `C` of `0`. -/
def radialFrontier (hc : Convex ℝ C) (h0 : C ∈ 𝓝 0) (hb : Bornology.IsBounded C) :
    C({y : E // y ≠ 0}, frontier C) where
  toFun y := ⟨(gauge C y)⁻¹ • (y : E), by
    have hpos := (gauge_pos (absorbent_nhds_zero h0) ((NormedSpace.isVonNBounded_iff ℝ).2 hb)).2 y.2
    rw [← gauge_eq_one_iff_mem_frontier hc h0, gauge_smul_of_nonneg (inv_nonneg.2 hpos.le),
      smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
    exact ((continuous_gauge hc h0).comp continuous_subtype_val).inv₀ fun y =>
      ((gauge_pos (absorbent_nhds_zero h0) ((NormedSpace.isVonNBounded_iff ℝ).2 hb)).2 y.2).ne'

theorem ne_zero_of_mem_frontier (hc : Convex ℝ C) (h0 : C ∈ 𝓝 0) {y : E}
    (hy : y ∈ frontier C) : y ≠ 0 := by
  rintro rfl
  rw [← gauge_eq_one_iff_mem_frontier hc h0, gauge_zero] at hy
  exact zero_ne_one hy

/-- The inclusion of the frontier of a convex neighbourhood of `0` into `E ∖ {0}`. -/
def inclFrontier (hc : Convex ℝ C) (h0 : C ∈ 𝓝 0) : C(frontier C, {y : E // y ≠ 0}) :=
  ⟨fun y => ⟨y, ne_zero_of_mem_frontier hc h0 y.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of the frontier of a bounded convex neighbourhood `C` of `0` into `E ∖ {0}`
is a homotopy equivalence; the straight-line homotopy from the radial projection to the identity
avoids `0`. -/
def frontierHomotopyEquiv (hc : Convex ℝ C) (h0 : C ∈ 𝓝 0) (hb : Bornology.IsBounded C) :
    frontier C ≃ₕ {y : E // y ≠ 0} where
  toFun := inclFrontier hc h0
  invFun := radialFrontier hc h0 hb
  left_inv := by
    have : (radialFrontier hc h0 hb).comp (inclFrontier hc h0) =
        ContinuousMap.id (frontier C) := by
      ext y
      have h1 : gauge C y = 1 := (gauge_eq_one_iff_mem_frontier hc h0).2 y.2
      simp [radialFrontier, inclFrontier, h1]
    rw [this]
  right_inv := by
    have hpos : ∀ y : {y : E // y ≠ 0}, 0 < gauge C y := fun y =>
      (gauge_pos (absorbent_nhds_zero h0) ((NormedSpace.isVonNBounded_iff ℝ).2 hb)).2 y.2
    have hcoef : ∀ (s : unitInterval) (y : {y : E // y ≠ 0}),
        0 < (1 - (s : ℝ)) * (gauge C y)⁻¹ + s := by
      intro s y
      have h1 : 0 ≤ (1 - (s : ℝ)) * (gauge C y)⁻¹ :=
        mul_nonneg (sub_nonneg.2 s.2.2) (inv_nonneg.2 (hpos y).le)
      rcases s.2.1.eq_or_lt with h | h
      · rw [← h, sub_zero, one_mul, add_zero]
        exact inv_pos.2 (hpos y)
      · linarith
    refine ⟨{ toFun := fun q => ⟨((1 - (q.1 : ℝ)) * (gauge C q.2)⁻¹ + q.1) • (q.2 : E),
                smul_ne_zero (hcoef q.1 q.2).ne' q.2.2⟩
              continuous_toFun := ?_
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_ }⟩
    · refine Continuous.subtype_mk (Continuous.smul ?_ (continuous_subtype_val.comp
        continuous_snd)) _
      refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (((continuous_gauge hc h0).comp (continuous_subtype_val.comp continuous_snd)).inv₀
          fun q => (hpos q.2).ne')).add (continuous_subtype_val.comp continuous_fst)
    · apply Subtype.ext
      simp [radialFrontier, inclFrontier]
    · apply Subtype.ext
      simp

end Frontier

/-- For a simplicial polytope with `0` in its interior, the barycentric map is a homotopy
equivalence from the realization of the boundary complex to `E ∖ {0}`. -/
theorem exists_homotopyEquiv_bary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p) (h0 : (0 : E) ∈ interior (hull p)) :
    ∃ e : (boundaryCx p).space ≃ₕ {y : E // y ≠ 0}, ∀ x, (e x : E) = bary p x :=
  ⟨(baryHomeomorph hsimp ⟨0, h0⟩).toHomotopyEquiv.trans
    (frontierHomotopyEquiv (convex_convexHull ℝ _) (mem_interior_iff_mem_nhds.1 h0)
      (isCompact_hull p).isBounded), fun _ => rfl⟩

end TopComb.Polytope
