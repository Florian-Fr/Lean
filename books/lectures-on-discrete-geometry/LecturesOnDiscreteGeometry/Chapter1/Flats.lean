module

public import TopComb.Convex.GenericConfigurations
public import TopComb.LinAlg.LiftedFlats

/-!
# Chapter 1: Linear and affine subspaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.1, pp. 2–3.

A `k`-flat is a nonempty affine subspace of dimension `k`. Finite sequences of points are families.
-/

@[expose] public section

open Module Set

namespace LecturesOnDiscreteGeometry

/-- **Lifting** (p. 2). Points `a_i` of `ℝ^d` are affinely independent if and only if the vectors
`(a_i, 1)` of `ℝ^{d+1}` are linearly independent. -/
theorem section_1_1_lifting {d : ℕ} {ι : Type*} (a : ι → Fin d → ℝ) :
    AffineIndependent ℝ a ↔
      LinearIndependent ℝ fun i => (Fin.snoc (a i) 1 : Fin (d + 1) → ℝ) := by
  rw [← TopComb.linearIndependent_prod_one_iff]
  let f : ((Fin d → ℝ) × ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun w => Fin.snoc w.1 w.2
      map_add' := fun x y => by
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      map_smul' := fun c x => by
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun x y h => ?_
    have h' : (Fin.snoc x.1 x.2 : Fin (d + 1) → ℝ) = Fin.snoc y.1 y.2 := h
    exact Prod.ext (Fin.snoc_injective2 h').1 (Fin.snoc_injective2 h').2
  exact (f.linearIndependent_iff hf (v := fun i => (a i, (1 : ℝ)))).symm

/-- The part of a linear subspace `W` of `ℝ^{d+1}` in the hyperplane `x_{d+1} = 1` (p. 2), as an
affine subspace of `ℝ^d`: the points `x` with `(x, 1) ∈ W`. -/
def hyperplaneSlice {d : ℕ} (W : Submodule ℝ (Fin (d + 1) → ℝ)) : AffineSubspace ℝ (Fin d → ℝ) where
  carrier := {x | (Fin.snoc x 1 : Fin (d + 1) → ℝ) ∈ W}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    have h := W.add_mem (W.smul_mem c (W.sub_mem hx hy)) hz
    refine (congrArg (· ∈ W) ?_).mp h
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

private def snocEquiv (d : ℕ) : ((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun w := Fin.snoc w.1 w.2
  invFun x := (Fin.init x, x (Fin.last d))
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  left_inv w := by simp
  right_inv x := by simp

private theorem finrank_comap_equiv {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (e : V ≃ₗ[ℝ] V') (W : Submodule ℝ V') :
    finrank ℝ (W.comap e.toLinearMap) = finrank ℝ W := by
  have h := LinearEquiv.finrank_map_eq e.symm W
  rwa [← Submodule.comap_equiv_eq_map_symm] at h

private theorem hyperplaneSlice_eq {d : ℕ} (W : Submodule ℝ (Fin (d + 1) → ℝ)) :
    hyperplaneSlice W = TopComb.affineSlice (W.comap (snocEquiv d).toLinearMap) := by
  ext x
  rw [TopComb.mem_affineSlice]
  exact Iff.rfl

/-- **Linear and affine subspaces** (p. 2). The part in the hyperplane `x_{d+1} = 1` gives a
bijection of the linear subspaces of `ℝ^{d+1}` of dimension `k + 1` that are not contained in the
hyperplane `x_{d+1} = 0` with the `k`-flats of `ℝ^d`. -/
theorem section_1_1_subspaces (d k : ℕ) :
    BijOn (hyperplaneSlice (d := d)) {W | finrank ℝ W = k + 1 ∧ ∃ w ∈ W, w (Fin.last d) ≠ 0}
      {F | (F : Set (Fin d → ℝ)).Nonempty ∧ finrank ℝ F.direction = k} := by
  let e := snocEquiv d
  have hcomap : ∀ W : Submodule ℝ (Fin (d + 1) → ℝ), (∃ w ∈ W, w (Fin.last d) ≠ 0) →
      ∃ w ∈ W.comap e.toLinearMap, w.2 ≠ 0 := by
    rintro W ⟨w, hw, h⟩
    exact ⟨e.symm w, by simpa using hw, h⟩
  have hrank : ∀ W : Submodule ℝ (Fin (d + 1) → ℝ),
      finrank ℝ (W.comap e.toLinearMap) = finrank ℝ W := fun W =>
    finrank_comap_equiv e W
  refine ⟨fun W hW => ?_, fun W hW W' hW' h => ?_, fun F hF => ?_⟩
  · have h1 := TopComb.finrank_affineSlice_direction_add_one (hcomap W hW.2)
    rw [hrank, hW.1] at h1
    refine ⟨?_, ?_⟩
    · rw [hyperplaneSlice_eq]
      exact TopComb.affineSlice_nonempty_iff.2 (hcomap W hW.2)
    · rw [hyperplaneSlice_eq]
      exact Nat.succ_injective h1
  · rw [hyperplaneSlice_eq, hyperplaneSlice_eq] at h
    have h1 := congrArg TopComb.liftedSpan h
    rw [TopComb.liftedSpan_affineSlice (hcomap W hW.2),
      TopComb.liftedSpan_affineSlice (hcomap W' hW'.2)] at h1
    exact Submodule.comap_injective_of_surjective e.surjective h1
  · refine ⟨(TopComb.liftedSpan F).comap e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
    · rw [finrank_comap_equiv, TopComb.finrank_liftedSpan hF.1, hF.2]
    · obtain ⟨p, hp⟩ := hF.1
      refine ⟨e (p, 1), ?_, ?_⟩
      · rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact Submodule.subset_span ⟨p, hp, rfl⟩
      · have : e (p, 1) (Fin.last d) = 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
        rw [this]
        exact one_ne_zero
    · rw [hyperplaneSlice_eq]
      have h1 : ((TopComb.liftedSpan F).comap e.symm.toLinearMap).comap e.toLinearMap =
          TopComb.liftedSpan F := by
        ext x
        simp
      exact (congrArg TopComb.affineSlice h1).trans (TopComb.affineSlice_liftedSpan F)

/-- **The determinant criterion** (p. 3). The points `a_1, …, a_{d+1}` of `ℝ^d` are affinely
independent if and only if the matrix with the columns `a_i - a_{d+1}`, `i ≤ d`, has a nonzero
determinant. -/
theorem section_1_1_determinant {d : ℕ} (a : Fin (d + 1) → Fin d → ℝ) :
    AffineIndependent ℝ a ↔
      (Matrix.of fun i j => a (Fin.castSucc j) i - a (Fin.last d) i).det ≠ 0 :=
  TopComb.affineIndependent_iff_det_ne_zero a

/-- **Flats as intersections of hyperplanes** (p. 3). The flats of dimension `d - m` of `ℝ^d` are
the intersections of `m` hyperplanes `⟨a_i, x⟩ = b_i` with linearly independent normal vectors
`a_i`, and hence the sets of solutions of `m` linear equations of rank `m`. -/
theorem page_3_equations {d m : ℕ} (F : AffineSubspace ℝ (Fin d → ℝ)) :
    ((F : Set (Fin d → ℝ)).Nonempty ∧ finrank ℝ F.direction + m = d) ↔
      ∃ (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ), LinearIndependent ℝ a ∧
        (F : Set (Fin d → ℝ)) = ⋂ i, {x | a i ⬝ᵥ x = b i} := by
  have hset : ∀ (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
      (TopComb.solutionSubspace M b : Set (Fin d → ℝ)) = ⋂ i, {x | M i ⬝ᵥ x = b i} := by
    intro M b
    ext x
    rw [SetLike.mem_coe, TopComb.mem_solutionSubspace, mem_iInter]
    exact funext_iff
  have hrank : ∀ M : Matrix (Fin m) (Fin d) ℝ, M.rank = m ↔ LinearIndependent ℝ M.row := by
    intro M
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, eq_comm]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨M, b, hM, rfl⟩ := TopComb.exists_solutionSubspace_eq h1 h2
    exact ⟨M, b, (hrank M).1 hM, hset M b⟩
  · rintro ⟨a, b, ha, hF⟩
    let M : Matrix (Fin m) (Fin d) ℝ := .of a
    have hM : M.rank = m := (hrank M).2 ha
    obtain rfl : F = TopComb.solutionSubspace M b :=
      SetLike.coe_injective (hF.trans (hset M b).symm)
    have hne : (TopComb.solutionSubspace M b : Set (Fin d → ℝ)).Nonempty := by
      have h1 : LinearMap.range M.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hM.trans (finrank_fin_fun ℝ).symm)
      obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 h1 b
      exact ⟨x, TopComb.mem_solutionSubspace.2 hx⟩
    refine ⟨hne, ?_⟩
    have := TopComb.finrank_direction_solutionSubspace_add_rank hne
    rwa [hM] at this

/-- **Affine images** (p. 3). The image of the affine map `y ↦ B y + c` from `ℝ^k` to `ℝ^d` is a
flat of dimension `rank B`, and `rank B ≤ min k d`. -/
theorem page_3_affine_image {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) (c : Fin d → ℝ) :
    ∃ F : AffineSubspace ℝ (Fin d → ℝ), (F : Set (Fin d → ℝ)) = range (fun y => B.mulVec y + c) ∧
      finrank ℝ F.direction = B.rank ∧ B.rank ≤ min k d :=
  ⟨TopComb.parametricSubspace B c, TopComb.coe_parametricSubspace B c,
    TopComb.finrank_direction_parametricSubspace B c, le_min B.rank_le_width B.rank_le_height⟩

/-- **Flats by parameters** (p. 3). Every `k`-flat of `ℝ^d` is the image of an affine map
`y ↦ B y + c` from `ℝ^k` with a matrix `B` of rank `k`. -/
theorem page_3_parameters {d k : ℕ} (F : AffineSubspace ℝ (Fin d → ℝ))
    (hF : (F : Set (Fin d → ℝ)).Nonempty) (hk : finrank ℝ F.direction = k) :
    ∃ (B : Matrix (Fin d) (Fin k) ℝ) (c : Fin d → ℝ), B.rank = k ∧
      (F : Set (Fin d → ℝ)) = range fun y => B.mulVec y + c := by
  obtain ⟨B, c, hB, rfl⟩ := TopComb.exists_parametricSubspace_eq hF hk
  exact ⟨B, c, hB, TopComb.coe_parametricSubspace B c⟩

end LecturesOnDiscreteGeometry
