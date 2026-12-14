module

public import ColorfulBU.Simplex
public import ColorfulBU.Core

@[expose] public section

/-!
# Maxima of face-preserving simplex maps

Theorem 4.4 of arXiv:2309.14539 follows from the colorful Borsuk–Ulam theorem by taking
the deleted join of each map. Every column has a consistent sign. A positive transversal
then forces the negative part of the join parameter to vanish.
-/

noncomputable section

open Set TopComb TopComb.Examples
open scoped BigOperators

namespace ColorfulBU

/-- A simplex map preserves each face, including the full and empty faces. -/
def FacePreserving {d : ℕ} (f : SimplexPoint d → SimplexPoint d) : Prop :=
  ∀ J, MapsTo f (simplexFace J) (simplexFace J)

theorem FacePreserving.coord_eq_zero {d : ℕ} {f : SimplexPoint d → SimplexPoint d}
    (hf : FacePreserving f) {x : SimplexPoint d} {j : Fin (d + 1)} (hx : x.val j = 0) :
    (f x).val j = 0 := by
  classical
  have hxface : x ∈ simplexFace (Finset.univ.erase j) := by
    intro i hi
    have hij : i = j := by simpa using hi
    simpa [hij] using hx
  exact hf (Finset.univ.erase j) hxface j (by simp)

/-- Images of complementary faces under a face-preserving map are disjoint. -/
theorem FacePreserving.not_hasRadonPartition {d : ℕ}
    {f : SimplexPoint d → SimplexPoint d} (hf : FacePreserving f) :
    ¬HasRadonPartition f := by
  classical
  rintro ⟨J, x, hx, y, hy, hxy⟩
  have hzero : ∀ j, (f x).val j = 0 := by
    intro j
    by_cases hj : j ∈ J
    · rw [hxy]
      exact hf Jᶜ hy j (by simpa using hj)
    · exact hf J hx j hj
  have hs := (f x).property.2
  simp only [hzero, Finset.sum_const_zero] at hs
  norm_num at hs

private theorem halfJoin_coord_zero {d : ℕ}
    (f : C(SimplexPoint d, SimplexPoint d)) (hf : FacePreserving f)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (hj : z j ≤ 0) :
    simplexHalfJoin (simplexExtension f) z j = 0 := by
  by_cases hp : 0 < posMass z
  · let u : SimplexPoint d :=
      ⟨(posMass z)⁻¹ • posCoords z, inv_posMass_smul_mem_Simplex hp⟩
    have hu : u.val j = 0 := by simp [u, posCoords, max_eq_right hj]
    have hfu : (f u).val j = 0 := hf.coord_eq_zero hu
    rw [simplexHalfJoin, ite_eq_left hp]
    change posMass z * simplexExtension f u.val j = 0
    rw [simplexExtension_apply, hfu, mul_zero]
  · simp [simplexHalfJoin, hp]

private theorem join_coord_nonneg {d : ℕ}
    (f : C(SimplexPoint d, SimplexPoint d)) (hf : FacePreserving f)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (hj : 0 ≤ z j) :
    0 ≤ (simplexJoinMap (simplexExtension f) z).1 j := by
  change 0 ≤ simplexHalfJoin (simplexExtension f) z j -
    simplexHalfJoin (simplexExtension f) (-z) j
  rw [halfJoin_coord_zero f hf (-z) j (by simpa using neg_nonpos.mpr hj), sub_zero]
  exact simplexHalfJoin_nonneg f z j

private theorem join_coord_nonpos {d : ℕ}
    (f : C(SimplexPoint d, SimplexPoint d)) (hf : FacePreserving f)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (hj : z j ≤ 0) :
    (simplexJoinMap (simplexExtension f) z).1 j ≤ 0 := by
  change simplexHalfJoin (simplexExtension f) z j -
    simplexHalfJoin (simplexExtension f) (-z) j ≤ 0
  rw [halfJoin_coord_zero f hf z j hj, zero_sub]
  exact neg_nonpos.mpr (simplexHalfJoin_nonneg f (-z) j)

private theorem join_max_ne_zero {d : ℕ}
    (f : C(SimplexPoint d, SimplexPoint d)) (hf : FacePreserving f)
    (x : Sphere d) (j : Fin (d + 1))
    (hmax : ∀ i, |simplexJoinSphereMap f x i| ≤ |simplexJoinSphereMap f x j|) :
    simplexJoinSphereMap f x j ≠ 0 := by
  intro hj
  apply hf.not_hasRadonPartition
  apply hasRadonPartition_of_join_zero f (sphere_coords_ne_zero x)
  ext i
  have hi := hmax i
  rw [hj, abs_zero] at hi
  exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))

/-- Theorem 4.4 of arXiv:2309.14539: face-preserving simplex maps have a common point
with a permutation of coordinate maxima. -/
theorem theorem_4_4 {d : ℕ}
    (α : Fin (d + 1) → C(SimplexPoint d, SimplexPoint d))
    (hface : ∀ i, FacePreserving (α i)) :
    ∃ x : SimplexPoint d, ∃ π : Equiv.Perm (Fin (d + 1)),
      ∀ i j, (α i x).val j ≤ (α i x).val (π i) := by
  classical
  let F : C(Sphere d, Fin (d + 1) → Fin (d + 1) → ℝ) :=
    ⟨fun x i => simplexJoinSphereMap (α i) x,
      continuous_pi fun i => (simplexJoinSphereMap (α i)).continuous⟩
  have hodd (x : Sphere d) : F (-x) = -F x := by
    funext i
    exact simplexJoinSphereMap_odd (α i) x
  have hicf (x : Sphere d) : RowsICF (F x) := by
    intro a b _ j ha hb
    have hna := join_max_ne_zero (α a) (hface a) x j ha
    have hnb := join_max_ne_zero (α b) (hface b) x j hb
    by_cases hj : 0 ≤ x.val j
    · have hpa := join_coord_nonneg (α a) (hface a) (fun k => x.val k) j hj
      have hpb := join_coord_nonneg (α b) (hface b) (fun k => x.val k) j hj
      exact mul_pos (lt_of_le_of_ne hpa (Ne.symm hna))
        (lt_of_le_of_ne hpb (Ne.symm hnb))
    · have hpa := join_coord_nonpos (α a) (hface a) (fun k => x.val k) j
        (le_of_not_ge hj)
      have hpb := join_coord_nonpos (α b) (hface b) (fun k => x.val k) j
        (le_of_not_ge hj)
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hpa hna) (lt_of_le_of_ne hpb hnb)
  obtain ⟨x, hx⟩ := theorem_1_1 F hodd
  rcases hx with hbad | ⟨π, hπ⟩
  · exact (hbad (hicf x)).elim
  let z : Fin (d + 1) → ℝ := fun i => x.val i
  have hz (j : Fin (d + 1)) : 0 < z j := by
    have hnonzero := join_max_ne_zero (α (π j)) (hface (π j)) x j (hπ j).2
    have hpositive : 0 < F x (π j) j := lt_of_le_of_ne (hπ j).1 (Ne.symm hnonzero)
    by_contra h
    have hn := join_coord_nonpos (α (π j)) (hface (π j)) z j (le_of_not_gt h)
    exact (not_lt_of_ge hn) hpositive
  have hp : 0 < posMass z := by
    apply Finset.sum_pos' (fun i _ => le_max_right (z i) 0)
    exact ⟨0, Finset.mem_univ _, lt_of_lt_of_le (hz 0) (le_max_left _ _)⟩
  have hn : posMass (-z) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact max_eq_right (by simpa using (neg_nonpos.mpr (hz i).le))
  let u : SimplexPoint d :=
    ⟨(posMass z)⁻¹ • posCoords z, inv_posMass_smul_mem_Simplex hp⟩
  have he (i j : Fin (d + 1)) : F x i j = posMass z * (α i u).val j := by
    change (simplexJoinMap (simplexExtension (α i)) z).1 j = _
    simp only [simplexJoinMap, simplexHalfJoin, ite_eq_left hp, hn, lt_self_iff_false,
      ↓reduceIte, sub_zero, Pi.smul_apply, smul_eq_mul]
    change posMass z * simplexExtension (α i) u.val j = _
    rw [simplexExtension_apply]
  refine ⟨u, π.symm, fun i j => ?_⟩
  have hm := (hπ (π.symm i)).2 j
  simp only [Equiv.apply_symm_apply] at hm
  rw [he i j, he i (π.symm i),
    abs_of_nonneg (mul_nonneg hp.le ((α i u).property.1 j)),
    abs_of_nonneg (mul_nonneg hp.le ((α i u).property.1 (π.symm i)))] at hm
  nlinarith

end ColorfulBU
