module

public import TopComb.PseudosphereArrangements.Model
public import TopComb.PseudosphereArrangements.SignHomeomorphism
public import TopComb.PseudosphereArrangements.Covectors

/-!
# Every oriented matroid is represented by an arrangement of pseudospheres

`exists_isArrangement`: let `M` be an oriented matroid on a finite set whose rank is at most `n +
1`. There is an arrangement of pseudospheres in the unit sphere of `ℝ^{n+1}` whose sign vectors are
the covectors of `M`; the zero vector occurs if and only if the rank is less than `n + 1`. All
closed cells are balls.

If the rank is `n + 1`, then this is the arrangement on the sphere of the cells of `M`. Otherwise
the arrangement of a larger oriented matroid is used, which is obtained from `M` by adjoining free
elements (`TopComb.OrientedMatroid.adjoin`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb

open SignVector

namespace OrientedMatroid

variable {E : Type*} (M : OrientedMatroid E)

/-- The oriented matroid with one more element, whose sign does not depend on the other signs. -/
def adjoin : OrientedMatroid (Option E) where
  covectors := {X | X ∘ some ∈ M.covectors}
  zero_mem := M.zero_mem
  neg_mem := fun h => M.neg_mem h
  comp_mem := fun h h' => M.comp_mem h h'
  elim := by
    intro X Y hX hY e he
    rcases e with _ | e
    · refine ⟨fun a => a.elim 0 fun a => (X ∘ₛ Y) (some a), M.comp_mem hX hY, rfl, fun f hf => ?_⟩
      rcases f with _ | f
      · exact absurd he hf
      · rfl
    · obtain ⟨Z, hZ, h0, h1⟩ := M.elim (e := e) hX hY he
      refine ⟨fun a => a.elim ((X ∘ₛ Y) none) Z, hZ, h0, fun f hf => ?_⟩
      rcases f with _ | f
      · rfl
      · exact h1 f hf

theorem mem_covectors_adjoin {X : Option E → SignType} :
    X ∈ M.adjoin.covectors ↔ X ∘ some ∈ M.covectors := Iff.rfl

theorem restrict_adjoin : M.adjoin.restrict some = M := by
  ext X
  rw [mem_covectors_restrict]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact hY
  · exact fun h => ⟨fun a => a.elim 0 X, h, rfl⟩

theorem rank_adjoin [Finite E] : M.adjoin.rank = M.rank + 1 := by
  let Z : Option E → SignType := fun a => a.elim 1 0
  have hZ : Z ∈ M.adjoin.covectors := M.zero_mem
  have h1 : zeros Z = range some := by
    ext a
    rcases a with _ | a <;> simp [Z, zeros]
  have h2 := rk_insert_zeros hZ (e := none) (by simp [Z])
  rw [h1] at h2
  have h3 : insert none (range (some : E → Option E)) = univ := by
    ext a
    rcases a with _ | a <;> simp
  rw [h3, rk_univ] at h2
  rw [h2, Nat.add_right_cancel_iff, rk, rank, ← Matroid.eRk_univ_eq]
  conv_rhs => rw [← M.restrict_adjoin, toMatroid_restrict, Matroid.eRk_comap, image_univ]

end OrientedMatroid

namespace PseudosphereArrangements

/-- **Representation of oriented matroids.** Let `M` be an oriented matroid of rank at most `n + 1`
on a finite set. There is an arrangement of pseudospheres in the unit sphere of `ℝ^{n+1}` with
closed cells that are balls, whose sign vectors are the covectors of `M`. The zero vector is a sign
vector if and only if the rank is less than `n + 1`. -/
theorem exists_isArrangement {E : Type*} [Finite E] (M : OrientedMatroid E) {n : ℕ}
    (hr : M.rank ≤ n + 1) : ∃ σ : UnitSphere n → E → SignType, IsArrangement univ σ ∧
      HasBallCells univ σ ∧
      ∀ X, (∃ x, σ x = X) ↔ X ∈ M.covectors ∧ (M.rank = n + 1 → X ≠ 0) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  induction k generalizing E with
  | zero =>
    have hM := isArrangement_cellSpace M
    have hs : IsTopSphere n (cellSpace M univ) := by
      have h0 : M.rk ∅ = 0 := by simpa using M.coe_rk ∅
      have := isTopSphere_cellSpace (M := M) (A := ∅) (j := n) (by omega)
      rwa [flat_empty] at this
    obtain ⟨e⟩ := hs
    have hne : (cellSpace M univ).Nonempty := IsTopSphere.nonempty ⟨e⟩
    let σ : UnitSphere n → E → SignType := fun x => cellSign M (e x)
    have : Nonempty (UnitSphere n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    obtain ⟨g, h1, h2, h3⟩ := exists_bijOn_of_homeomorph (e.symm.trans (Homeomorph.Set.univ _).symm)
      univ_nonempty
    have hg : IsSignHomeomorph (cellSpace M univ) (cellSign M) univ σ g := by
      refine ⟨h1, h2, fun x hx => ?_⟩
      have h4 : g x = e.symm ⟨x, hx⟩ := h3 ⟨x, hx⟩
      simp only [σ, h4, e.apply_symm_apply]
    refine ⟨σ, hg.isArrangement hM, hg.hasBallCells (IsTopSphere.isCompact ⟨e⟩)
      (hasBallCells_cellSpace M), fun X => ?_⟩
    have h4 := exists_cellSpace_eq_iff (M := M) (X := X)
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨h5, h6⟩ := h4.1 ⟨e x, (e x).2, hx⟩
      exact ⟨h5, fun _ => h6⟩
    · rintro ⟨h5, h6⟩
      obtain ⟨p, hp, hpX⟩ := h4.2 ⟨h5, h6 (by omega)⟩
      exact ⟨e.symm ⟨p, hp⟩, by simpa only [σ, e.apply_symm_apply] using hpX⟩
  | succ k ih =>
    have h1 := M.rank_adjoin
    obtain ⟨σ, h2, h3, h4⟩ := ih M.adjoin (by omega) (by omega)
    refine ⟨fun x e => σ x (some e), h2.comp some, h3.comp (Option.some_injective E),
      fun X => ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨((h4 _).1 ⟨x, rfl⟩).1, fun h => by omega⟩
    · rintro ⟨hX, -⟩
      obtain ⟨x, hx⟩ := (h4 fun a => a.elim 1 X).2 ⟨hX, fun _ h => by
        have := congrFun h none
        simp at this⟩
      exact ⟨x, funext fun e => congrFun hx (some e)⟩

end PseudosphereArrangements

end TopComb
