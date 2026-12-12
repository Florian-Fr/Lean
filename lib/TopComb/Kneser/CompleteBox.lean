module

public import TopComb.Kneser.Box
public import PaperLib.Geometry.Convex.Tverberg

/-!
# Affine maps from complete-hypergraph box complexes

The affine obstruction in Example 5.3 of arXiv:1710.09434 follows from colorful
Carathéodory in the reduced permutation representation.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- A vertex of a deleted join, with unit mass in one part and at one ground vertex. -/
def deletedJoinVertex {r N : ℕ} (i : Fin r) (v : Fin (N + 1)) :
    Fin r → Fin (N + 1) → ℝ := fun j w => if j = i ∧ w = v then 1 else 0

theorem deletedJoinVertex_mem_J {r N : ℕ} (i : Fin r) (v : Fin (N + 1)) :
    deletedJoinVertex i v ∈ J r N := by
  refine ⟨fun _ _ => by simp [deletedJoinVertex]; positivity, ?_, ?_⟩
  · simp only [deletedJoinVertex, ite_and]
    simp
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    simp only [supp, deletedJoinVertex] at hwa hwb
    by_cases hai : a = i
    · have hbi : b ≠ i := fun h => hab (hai.trans h.symm)
      simp [hbi] at hwb
    · simp [hai] at hwa

theorem tupAct_deletedJoinVertex {r N : ℕ} (π : Equiv.Perm (Fin r))
    (i : Fin r) (v : Fin (N + 1)) :
    tupAct π (deletedJoinVertex i v) = deletedJoinVertex (π i) v := by
  ext j w
  simp [tupAct_apply, deletedJoinVertex, Equiv.symm_apply_eq]

/-- Choosing at most one copy of each ground vertex gives a face of the deleted join. -/
theorem convexHull_deletedJoinVertex_subset_J {r N : ℕ} (row : Fin (N + 1) → Fin r) :
    convexHull ℝ (Set.range fun v => deletedJoinVertex (row v) v) ⊆ J r N := by
  let S : Set (Fin r → Fin (N + 1) → ℝ) :=
    {x | (∀ i v, 0 ≤ x i v) ∧ (∑ i, ∑ v, x i v) = 1 ∧
      ∀ i v, i ≠ row v → x i v = 0}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i v => add_nonneg (mul_nonneg ha (hx.1 i v))
      (mul_nonneg hb (hy.1 i v)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1]
      simpa using hab
    · intro i v hiv
      simp [hx.2.2 i v hiv, hy.2.2 i v hiv]
  have hsub : (Set.range fun v => deletedJoinVertex (row v) v) ⊆ S := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(deletedJoinVertex_mem_J (row v) v).1, (deletedJoinVertex_mem_J (row v) v).2.1, ?_⟩
    intro i w hiw
    by_cases hw : w = v
    · subst w
      simp [deletedJoinVertex, hiw]
    · simp [deletedJoinVertex, hw]
  intro x hx
  have hxS := convexHull_min hsub hconv hx
  refine ⟨hxS.1, hxS.2.1, ?_⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hiv hjv
  have hi : i = row v := by
    by_contra h
    simp [supp, hxS.2.2 i v h] at hiv
  have hj : j = row v := by
    by_contra h
    simp [supp, hxS.2.2 j v h] at hjv
  exact hij (hi.trans hj.symm)

/-- The sum of the images of all copies of a vertex is zero for an equivariant map
to the reduced permutation representation. -/
theorem sum_map_deletedJoinVertex_eq_zero {r N d : ℕ}
    (g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ)
    (hg : IsSrMap tupAct tupAct (J r N) (Wne r d) g) (v : Fin (N + 1)) :
    ∑ i, g (deletedJoinVertex i v) = 0 := by
  let y := ∑ i, g (deletedJoinVertex i v)
  have hyW : y ∈ W r d := sum_mem_W univ
    (fun i _ => (hg.mapsTo (deletedJoinVertex_mem_J i v)).1)
  have hfix (π : Equiv.Perm (Fin r)) : tupAct π y = y := by
    have heq : ∀ i, tupAct π (g (deletedJoinVertex i v)) = g (deletedJoinVertex (π i) v) := by
      intro i
      rw [← hg.equivariant π (deletedJoinVertex_mem_J i v), tupAct_deletedJoinVertex]
    calc
      tupAct π y = ∑ i, tupAct π (g (deletedJoinVertex i v)) := by
        ext j k
        simp [y, tupAct_apply]
      _ = ∑ i, g (deletedJoinVertex (π i) v) := Finset.sum_congr rfl fun i _ => heq i
      _ = y := Equiv.sum_comp π (fun i => g (deletedJoinVertex i v))
  have hconst : ∀ i j, y i = y j := by
    intro i j
    have h := congrFun (hfix (Equiv.swap i j)) j
    simpa [tupAct_apply] using h
  exact (pr_of_mem_W hyW).symm.trans (pr_eq_zero_iff.mpr hconst)

/-- Colorful Carathéodory obstructs affine equivariant maps from the critical deleted join
to the nonzero reduced permutation representation, as used in Example 5.3 of arXiv:1710.09434. -/
theorem not_exists_affine_J_map_Wne {r N d : ℕ} (hr : 1 ≤ r)
    (hN : (r - 1) * d ≤ N) :
    ¬ ∃ g : (Fin r → Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin r → Fin d → ℝ),
      IsSrMap tupAct tupAct (J r N) (Wne r d) g := by
  rintro ⟨g, hg⟩
  let p : Fin (N + 1) → Fin r → Wsub r d := fun v i =>
    ⟨g (deletedJoinVertex i v), mem_Wsub.mpr (hg.mapsTo (deletedJoinVertex_mem_J i v)).1⟩
  have hpzero (v : Fin (N + 1)) : ∑ i, p v i = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_zero] using
      sum_map_deletedJoinVertex_eq_zero g hg v
  have hpconv (v : Fin (N + 1)) :
      (0 : Wsub r d) ∈ convexHull ℝ (Set.range (p v)) := by
    have h := (univ : Finset (Fin r)).centerMass_mem_convexHull
      (w := fun _ => (1 : ℝ)) (z := p v) (s := Set.range (p v))
      (fun _ _ => by norm_num)
      (by simp; exact_mod_cast (show 0 < r by omega)) (fun i _ => Set.mem_range_self i)
    simpa [Finset.centerMass, hpzero v] using h
  obtain ⟨z, hz, hzero⟩ := Convex.colorful_caratheodory_fintype
    (E := Wsub r d) (ι := Fin (N + 1))
    (by rw [finrank_Wsub hr]; simpa using Nat.add_le_add_right hN 1) hpconv
  choose row hrow using hz
  have hzero' : (0 : Fin r → Fin d → ℝ) ∈
      convexHull ℝ (Set.range fun v => g (deletedJoinVertex (row v) v)) := by
    have hm : (0 : Fin r → Fin d → ℝ) ∈
        (Wsub r d).subtype '' convexHull ℝ (Set.range z) := ⟨0, hzero, rfl⟩
    rw [LinearMap.image_convexHull, ← Set.range_comp] at hm
    have heq : (Wsub r d).subtype ∘ z =
        (fun v => g (deletedJoinVertex (row v) v)) := by
      funext v
      exact (congrArg Subtype.val (hrow v)).symm
    rwa [heq] at hm
  rw [show (Set.range fun v => g (deletedJoinVertex (row v) v)) =
      g '' (Set.range fun v => deletedJoinVertex (row v) v) by rw [← Set.range_comp]; rfl,
    ← g.image_convexHull] at hzero'
  obtain ⟨x, hx, hgx⟩ := hzero'
  exact (hg.mapsTo (convexHull_deletedJoinVertex_subset_J row hx)).2 hgx

/-- The affine obstruction in Example 5.3 of arXiv:1710.09434, with target
`W_r^{⊕(c-1)}`. -/
theorem not_exists_affine_complete_boxMap {r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (c - 1) + 1) → ℝ) →ᵃ[ℝ]
        (Fin r → Fin (c - 1) → ℝ),
      IsSrMap tupAct tupAct
        (boxSpace r {e : Finset (Fin ((r - 1) * (c - 1) + 1)) | e.card = r})
        (Wne r (c - 1)) g := by
  have hN : r ≤ (r - 1) * (c - 1) + 1 := by
    have hm := Nat.mul_le_mul_left (r - 1) (show 1 ≤ c - 1 by omega)
    omega
  rw [boxSpace_complete_eq_J hN]
  exact not_exists_affine_J_map_Wne (by omega) le_rfl

end TopComb
