module

public import TopComb.Polytope.Skeleton
public import TopComb.Basic.Action

@[expose] public section

/-!
# The configuration polytope of `n` points with prescribed sum

For a polytope `P` and a point `p`, `config P n p = {x ∈ Pⁿ | ∑ xᵢ = n • p}` is a polytope with
an action of `𝔖_n` permuting the coordinates. This is the configuration space of the proof of
arXiv:1411.4417, Theorem 2, and arXiv:1510.07984, Theorem 2.1 (P. V. M. Blagojević, F. Frick,
G. M. Ziegler).

* `isPolytope_config`: `config P n p` is a polytope (a compact convex polyhedron; Minkowski–Weyl);
* `tupAct_mem_skeleton_config`: its skeleta are `𝔖_n`-invariant;
* `sum_affineDim_minimalFace_le`: **the dimension count.** If `x` lies in a face `G` of
  `config P n p` and `σᵢ` is the minimal face of `P` containing `xᵢ`, then
  `∑ dim σᵢ ≤ dim G + dim P`. The tuples `v` with `vᵢ` in the direction of `σᵢ` and `∑ vᵢ = 0`
  form a space of dimension at least `∑ dim σᵢ − dim P`; since each `xᵢ` is in the relative
  interior of `σᵢ`, the points `x ± t v` lie in `config P n p` for small `t`, and since `G` is
  an extreme subset containing their midpoint `x`, they lie in `G`.
* `exists_mem_skeleton_of_mem_skeleton_config`: if `dim P ≤ n k`, every point of the
  `(n−1)`-skeleton of `config P n p` has a coordinate in the `k`-skeleton of `P`.
-/

noncomputable section

open Set Finset

namespace TopComb.Polytope

section Defs

variable {E : Type*} [AddCommMonoid E]

/-- The configuration polytope `{x ∈ Pⁿ | ∑ xᵢ = n • p}`. -/
def config (P : Set E) (n : ℕ) (p : E) : Set (Fin n → E) :=
  {x | (∀ i, x i ∈ P) ∧ ∑ i, x i = n • p}

theorem mem_config {P : Set E} {n : ℕ} {p : E} {x : Fin n → E} :
    x ∈ config P n p ↔ (∀ i, x i ∈ P) ∧ ∑ i, x i = n • p :=
  Iff.rfl

theorem tupAct_mem_config {P : Set E} {n : ℕ} {p : E} (π : Equiv.Perm (Fin n))
    {x : Fin n → E} (hx : x ∈ config P n p) : tupAct π x ∈ config P n p :=
  ⟨fun i => hx.1 _, by rw [← hx.2]; exact Equiv.sum_comp π.symm x⟩

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {n : ℕ} {p : E}

/-- A polytope is a convex polyhedron. -/
theorem isConvexPolyhedron_of_isPolytope (hP : Convex.IsPolytope P) :
    TauCeti.IsConvexPolyhedron P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · convert TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ E (1 : ℝ)) using 1
    ext
    simp
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne, hP⟩).isConvexPolyhedron

theorem isPolytope_config (hP : Convex.IsPolytope P) (n : ℕ) (p : E) :
    Convex.IsPolytope (config P n p) := by
  rcases (config P n p).eq_empty_or_nonempty with h | hne
  · rw [h]
    exact Convex.isPolytope_empty
  let S : (Fin n → E) →L[ℝ] E := ∑ i, ContinuousLinearMap.proj i
  have hS : ∀ x, S x = ∑ i, x i := fun x => by simp [S]
  have hpoly : TauCeti.IsConvexPolyhedron (config P n p) := by
    have h := (isConvexPolyhedron_setOf_forall_mem (ι := Fin n)
      (isConvexPolyhedron_of_isPolytope hP)).inter
      (isConvexPolyhedron_preimage_singleton S (n • p))
    convert h using 1
    ext x
    simp [config, hS]
  have hcomp : IsCompact (config P n p) :=
    (isCompact_univ_pi fun _ => hP.isCompact).of_isClosed_subset hpoly.isClosed
      fun x hx => mem_univ_pi.2 hx.1
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.1 ⟨hne, hcomp, hpoly⟩).2

/-- The skeleta of `config P n p` are invariant under permutations of the coordinates. -/
theorem tupAct_mem_skeleton_config {m : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin n → E}
    (hx : x ∈ skeleton (config P n p) m) : tupAct π x ∈ skeleton (config P n p) m := by
  let e : (Fin n → E) ≃ᵃ[ℝ] (Fin n → E) := (tupActCLE π).toLinearEquiv.toAffineEquiv
  have he : e '' config P n p = config P n p := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact tupAct_mem_config π hy
    · exact ⟨tupAct π.symm y, tupAct_mem_config π.symm hy, tupAct_tupAct_symm π y⟩
  have := image_skeleton e (config P n p) m
  rw [he] at this
  exact this ▸ mem_image_of_mem e hx

omit [FiniteDimensional ℝ E] in
/-- Near a point of its relative interior, a set contains the segments in the directions of its
affine span. -/
theorem eventually_add_smul_mem_of_mem_intrinsicInterior {s : Set E} {y u : E}
    (hy : y ∈ intrinsicInterior ℝ s) (hu : u ∈ vectorSpan ℝ s) :
    ∀ᶠ t in nhds (0 : ℝ), y + t • u ∈ s := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hmem : ∀ t : ℝ, t • u + (z : E) ∈ affineSpan ℝ s := fun t =>
    AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ s).symm ▸ Submodule.smul_mem _ t hu) z.2
  let c : ℝ → affineSpan ℝ s := fun t => ⟨t • u + (z : E), hmem t⟩
  have hc : Continuous c :=
    ((continuous_id.smul continuous_const).add continuous_const).subtype_mk _
  have hc0 : c 0 = z := Subtype.ext (by simp [c])
  have := hc.continuousAt.preimage_mem_nhds (hc0.symm ▸ isOpen_interior.mem_nhds hz)
  filter_upwards [this] with t ht
  have h2 : c t ∈ ((↑) ⁻¹' s : Set (affineSpan ℝ s)) := interior_subset ht
  rw [add_comm]
  exact h2

/-- **The dimension count** of arXiv:1411.4417, proof of Theorem 2: if `x` lies in a face `G`
of `config P n p`, the dimensions of the minimal faces `σᵢ` of the coordinates `xᵢ` satisfy
`∑ dim σᵢ ≤ dim G + dim P`. -/
theorem sum_affineDim_minimalFace_le (hP : Convex.IsPolytope P) {x : Fin n → E}
    (hx : x ∈ config P n p) {G : Set (Fin n → E)} (hG : Convex.IsFace (config P n p) G)
    (hxG : x ∈ G) :
    ∑ i, Convex.affineDim (Convex.minimalFace P (x i)) ≤
      Convex.affineDim G + Convex.affineDim P := by
  set σ : Fin n → Set E := fun i => Convex.minimalFace P (x i) with hσ
  let Vs : Fin n → Submodule ℝ E := fun i => vectorSpan ℝ (σ i)
  let S : (Π i, Vs i) →ₗ[ℝ] E := ∑ i, (Vs i).subtype ∘ₗ LinearMap.proj i
  have hS : ∀ v, S v = ∑ i, (v i : E) := fun v => by simp [S]
  let ι : (Π i, Vs i) →ₗ[ℝ] (Fin n → E) := LinearMap.pi fun i => (Vs i).subtype ∘ₗ LinearMap.proj i
  have hι : ∀ v i, ι v i = v i := fun _ _ => rfl
  -- Tuples of directions with sum zero are directions of `G`.
  have key : ∀ v ∈ LinearMap.ker S, ι v ∈ vectorSpan ℝ G := by
    intro v hv
    rw [LinearMap.mem_ker, hS] at hv
    have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, x i + t • (v i : E) ∈ σ i :=
      Filter.eventually_all.2 fun i => eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP (hx.1 i)) (v i).2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : ∀ t : ℝ, |t| < ε → x + t • ι v ∈ config P n p := by
      intro t ht
      refine ⟨fun i => Convex.minimalFace_subset_self (hx.1 i)
        (hball (by simpa [Real.dist_eq] using ht) i), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, hι, Finset.sum_add_distrib, ← Finset.smul_sum, hv,
        smul_zero, add_zero]
      exact hx.2
    have ht : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    have ht' : |-(ε / 2)| < ε := by rwa [abs_neg]
    have hseg : x ∈ openSegment ℝ (x + (-(ε / 2)) • ι v) (x + (ε / 2) • ι v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [smul_add, smul_add, ← add_add_add_comm, ← add_smul, smul_smul, smul_smul,
          ← add_smul]
        norm_num⟩
    have hG' := hG.isExtreme.right_mem_of_mem_openSegment (hmem _ ht') (hmem _ ht) hxG hseg
    have hvs : (ε / 2) • ι v ∈ vectorSpan ℝ G := by
      simpa using vsub_mem_vectorSpan ℝ hG' hxG
    exact (Submodule.smul_mem_iff _ (half_pos hε).ne').1 hvs
  -- Rank–nullity for the sum map.
  have hrn := LinearMap.finrank_range_add_finrank_ker S
  have hpi : Module.finrank ℝ (Π i, Vs i) = ∑ i, Convex.affineDim (σ i) :=
    Module.finrank_pi_fintype ℝ
  have hrange : Module.finrank ℝ (LinearMap.range S) ≤ Convex.affineDim P := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    rw [hS]
    exact Submodule.sum_mem _ fun i _ =>
      vectorSpan_mono ℝ (Convex.minimalFace_subset_self (hx.1 i)) (v i).2
  have hker : Module.finrank ℝ (LinearMap.ker S) ≤ Convex.affineDim G := by
    let f : LinearMap.ker S →ₗ[ℝ] vectorSpan ℝ G :=
      LinearMap.codRestrict _ (ι ∘ₗ (LinearMap.ker S).subtype) fun v => key v v.2
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => ?_
    have h := congrArg Subtype.val hvw
    simp only [f] at h
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  rw [← hpi]
  omega

/-- If `dim P ≤ n k`, every point of the `(n−1)`-skeleton of `config P n p` has a coordinate in
the `k`-skeleton of `P` (arXiv:1411.4417, proof of Theorem 2). -/
theorem exists_mem_skeleton_of_mem_skeleton_config {k : ℕ} (hP : Convex.IsPolytope P)
    (hn : 1 ≤ n) (hd : Convex.affineDim P ≤ n * k) {x : Fin n → E}
    (hx : x ∈ skeleton (config P n p) (n - 1)) : ∃ i, x i ∈ skeleton P k := by
  obtain ⟨G, hG, -, hdimG, hxG⟩ := mem_skeleton.1 hx
  have hxC : x ∈ config P n p := hG.subset hxG
  by_contra h
  push Not at h
  have hlt : ∀ i, k + 1 ≤ Convex.affineDim (Convex.minimalFace P (x i)) := fun i => by
    have := (mem_skeleton_iff hP (hxC.1 i)).not.1 (h i)
    omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlt i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have := sum_affineDim_minimalFace_le hP hxC hG hxG
  rw [Nat.mul_succ] at hsum
  generalize n * k = q at *
  omega

end TopComb.Polytope
