module

public import TopComb.BurnsideRing.Idempotents
public import TopComb.BurnsideRing.Rational
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The semisimple rational Burnside algebra

In the setting of L. Solomon, *The Burnside algebra of a finite group* (1967). Under the
rational mark isomorphism the primitive idempotents are precisely the coordinate functions
supported on a single conjugacy class of subgroups.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [Finite G]

/-- The rational Burnside algebra of a finite group is semisimple. -/
theorem isSemisimpleRing_rationalBurnside (G : Type*) [Group G] [Finite G] :
    IsSemisimpleRing (ℚ ⊗[ℤ] BurnsideRing G) :=
  (rationalGhostEquiv (G := G)).symm.toRingEquiv.isSemisimpleRing

/-- The idempotent for the orbit type `o`, specified by all its rational marks. -/
def rationalIdempotent (o : OrbitType G) : ℚ ⊗[ℤ] BurnsideRing G :=
  rationalGhostEquiv.symm (fun t => if t = o then 1 else 0)

/-- The rational marks are the entries of the identity matrix. -/
@[simp] theorem rationalGhost_idempotent (o t : OrbitType G) :
    rationalGhostEquiv (rationalIdempotent o) t = if t = o then 1 else 0 := by
  rw [rationalIdempotent, AlgEquiv.apply_symm_apply]

/-- The mark at a subgroup depends only on its conjugacy class. -/
theorem rationalMark_idempotent (o : OrbitType G) (H : Subgroup G) :
    rationalMark H (rationalIdempotent o) = if OrbitType.mk H = o then 1 else 0 :=
  rationalGhost_idempotent _ _

/-- Distinct conjugacy classes give orthogonal idempotents. -/
theorem rationalIdempotent_orthogonal {o t : OrbitType G} (h : o ≠ t) :
    rationalIdempotent o * rationalIdempotent t = 0 := by
  apply rationalGhostEquiv.injective
  ext i
  by_cases hi : i = o <;> simp [hi, h]

/-- The rational idempotents sum to the identity. -/
theorem sum_rationalIdempotent [Fintype (OrbitType G)] :
    ∑ o : OrbitType G, rationalIdempotent o = 1 := by
  apply rationalGhostEquiv.injective
  ext i
  simp [map_sum, Finset.sum_apply]

private theorem coordinate_zero_or_one {e : ℚ ⊗[ℤ] BurnsideRing G}
    (he : IsIdempotentElem e) (o : OrbitType G) :
    rationalGhostEquiv e o = 0 ∨ rationalGhostEquiv e o = 1 := by
  apply IsIdempotentElem.iff_eq_zero_or_one.mp
  have h := congrArg (rationalGhostEquiv (G := G)) he.eq
  rw [map_mul] at h
  exact congrFun h o

private theorem coordinate_idempotent (o : OrbitType G) :
    IsIdempotentElem (rationalIdempotent o) := by
  apply isIdempotentElem_iff.mpr
  apply rationalGhostEquiv.injective
  ext i
  by_cases h : i = o <;> simp [h]

private theorem coordinate_nonzero (o : OrbitType G) :
    rationalIdempotent o ≠ 0 := by
  intro h
  have ht := rationalGhost_idempotent o o
  simp [h] at ht

/-- No nonzero proper idempotent lies below a coordinate idempotent. -/
theorem rationalIdempotent_primitive (o : OrbitType G) :
    IsIndecomposableIdempotent (rationalIdempotent o) := by
  refine ⟨coordinate_idempotent o, coordinate_nonzero o, fun e he h => ?_⟩
  have hv := congrArg (rationalGhostEquiv (G := G)) h
  rw [map_mul] at hv
  have hoff (i : OrbitType G) (hi : i ≠ o) : rationalGhostEquiv e i = 0 := by
    simpa [hi] using (congrFun hv i).symm
  rcases coordinate_zero_or_one he o with ho | ho
  · left
    apply rationalGhostEquiv.injective
    ext i
    rcases eq_or_ne i o with rfl | hi
    · simpa using ho
    · simpa using hoff i hi
  · right
    apply rationalGhostEquiv.injective
    ext i
    rcases eq_or_ne i o with rfl | hi
    · simpa using ho
    · simpa [hi] using hoff i hi

/-- Every primitive idempotent is the coordinate of a unique orbit type. -/
theorem rational_primitive_iff (e : ℚ ⊗[ℤ] BurnsideRing G) :
    IsIndecomposableIdempotent e ↔ ∃! o : OrbitType G, rationalIdempotent o = e := by
  constructor
  · rintro ⟨he, hn, hp⟩
    obtain ⟨o, ho⟩ : ∃ o, rationalGhostEquiv e o ≠ 0 := by
      by_contra! hz
      exact hn (rationalGhostEquiv.injective (by rw [map_zero]; exact funext hz))
    have hone := (coordinate_zero_or_one he o).resolve_left ho
    have hm : rationalIdempotent o * e = rationalIdempotent o := by
      apply rationalGhostEquiv.injective
      ext i
      by_cases hi : i = o <;> simp [hi, hone]
    refine ⟨o, (hp _ (coordinate_idempotent o) hm).resolve_left (coordinate_nonzero o), ?_⟩
    intro t ht
    by_contra h
    rw [← ht, rationalGhost_idempotent, ite_eq_right (Ne.symm h)] at ho
    exact ho rfl
  · rintro ⟨o, rfl, _⟩
    exact rationalIdempotent_primitive o

end TopComb.BurnsideRing
