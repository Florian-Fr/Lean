module

public import TopComb.Polytope.Cube
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.GraphDiameter
public import TopComb.Polytopes.IncreasingWalks
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytope.Image
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.InformationTheory.Hamming

/-!
# The graphs of cubes

An *affine cube* is the image of a cube `[0, 1]^k` under an injective affine map. The vertices are
the images of the vectors with entries `0` and `1`, and adjacent vertices differ in one coordinate.

* `TopComb.Polytopes.IsAffineCube P`; this means that `P` is affinely isomorphic to a cube:
  `TopComb.Polytopes.isAffineCube_iff_affinelyIsomorphic`.
* `TopComb.Polytopes.hammingDist_le_length`: a walk in the graph of an affine cube is at least as
  long as the number of the coordinates in which its ends differ.
* `TopComb.Polytopes.IsAffineCube.affineDim_le_diam`: the diameter of the graph of an affine cube is
  at least its dimension.
* `TopComb.Polytopes.IsAffineCube.affineDim_le_length`: a walk from the vertex with the smallest
  value of a linear functional to the vertex with the largest value is at least as long as the
  dimension.
* `TopComb.Polytopes.ncard_facets_unitCube`: the cube `[0, 1]^d` has `2 d` facets.
* `TopComb.Polytopes.le_maxDiam_two_mul`: hence `d ≤ maxDiam d (2 d)`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.3.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-- A set is an **affine cube** if it is the image of a cube `[0, 1]^k` under an injective affine
map. -/
def IsAffineCube {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  ∃ (k : ℕ) (f : (Fin k → ℝ) →ᵃ[ℝ] E), Function.Injective f ∧ P = f '' Icc 0 1

theorem isPolytope_unitCube (k : ℕ) : IsPolytope (Icc (0 : Fin k → ℝ) 1) :=
  Polytope.isPolytope_Icc zero_le_one

/-- The vertices of the cube are the vectors with the entries `0` and `1`. -/
theorem mem_extremePoints_unitCube_iff {k : ℕ} {a : Fin k → ℝ} :
    a ∈ (Icc (0 : Fin k → ℝ) 1).extremePoints ℝ ↔ ∀ i, a i = 0 ∨ a i = 1 := by
  rw [← pi_univ_Icc, extremePoints_pi]
  simp [Set.extremePoints_Icc]

theorem affineSpan_unitCube (k : ℕ) : affineSpan ℝ (Icc (0 : Fin k → ℝ) 1) = ⊤ := by
  have h : (interior (Icc (0 : Fin k → ℝ) 1)).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    intro i _
    simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, Set.mem_Ioo]
    norm_num
  exact affineSpan_eq_top_of_nonempty_interior (h.mono (interior_mono (subset_convexHull ℝ _)))

/-- The cube has full dimension. -/
theorem affineDim_unitCube (k : ℕ) : affineDim (Icc (0 : Fin k → ℝ) 1) = k := by
  have hne : (Icc (0 : Fin k → ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  rw [(affineSpan_eq_top_iff hne).1 (affineSpan_unitCube k), Module.finrank_fin_fun]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Image

variable {k : ℕ} {f : (Fin k → ℝ) →ᵃ[ℝ] E}

theorem affineDim_image_unitCube (hf : Function.Injective f) :
    affineDim (f '' Icc 0 1) = k := by
  rw [Polytope.affineDim_image_of_injective f hf, affineDim_unitCube]

theorem isPolytope_image_unitCube : IsPolytope (f '' Icc 0 1) :=
  Polytope.isPolytope_image_affineMap (isPolytope_unitCube k) f

/-- The images of the vectors with the entries `0` and `1` are the vertices of an affine cube. -/
theorem mem_extremePoints_image_unitCube_iff [FiniteDimensional ℝ E] (hf : Function.Injective f)
    {x : E} :
    x ∈ (f '' Icc 0 1).extremePoints ℝ ↔ ∃ a : Fin k → ℝ, (∀ i, a i = 0 ∨ a i = 1) ∧ f a = x := by
  have hP := isPolytope_unitCube k
  constructor
  · intro hx
    obtain ⟨a, -, rfl⟩ := hx.1
    refine ⟨a, mem_extremePoints_unitCube_iff.1 ((isFace_singleton_iff hP).1 ?_), rfl⟩
    have h := Polytope.isFace_inter_preimage hP f
      ((isFace_singleton_iff isPolytope_image_unitCube).2 hx)
    have h1 : Icc (0 : Fin k → ℝ) 1 ∩ f ⁻¹' {f a} = {a} := by
      obtain ⟨b, hb, hba⟩ := hx.1
      ext z
      refine ⟨fun hz => hf hz.2, ?_⟩
      rintro rfl
      exact ⟨hf hba ▸ hb, rfl⟩
    rwa [h1] at h
  · rintro ⟨a, ha, rfl⟩
    refine (isFace_singleton_iff isPolytope_image_unitCube).1 ?_
    rw [← image_singleton]
    exact Polytope.isFace_image_of_injective hP
      ((isFace_singleton_iff hP).2 (mem_extremePoints_unitCube_iff.2 ha)) f hf

/-- **Edges of a cube**: adjacent vertices of an affine cube differ in at most one coordinate. -/
theorem hammingDist_le_one_of_isFace (hf : Function.Injective f) {a b : Fin k → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (h : IsFace (f '' Icc 0 1) (segment ℝ (f a) (f b))) : hammingDist a b ≤ 1 := by
  classical
  rw [hammingDist, Finset.card_le_one]
  intro i hi j hj
  rw [Finset.mem_filter] at hi hj
  by_contra hij
  let a' := Function.update a i (b i)
  let b' := Function.update b i (a i)
  have hcube : ∀ {z : Fin k → ℝ}, (∀ i, z i = 0 ∨ z i = 1) → z ∈ Icc (0 : Fin k → ℝ) 1 :=
    fun h => ((mem_extremePoints_unitCube_iff).2 h).1
  have ha' : a' ∈ Icc (0 : Fin k → ℝ) 1 := hcube fun l => by
    by_cases hl : l = i
    · subst hl; simpa [a'] using hb l
    · simpa [a', hl] using ha l
  have hb' : b' ∈ Icc (0 : Fin k → ℝ) 1 := hcube fun l => by
    by_cases hl : l = i
    · subst hl; simpa [b'] using ha l
    · simpa [b', hl] using hb l
  have hsum : a' + b' = a + b := by
    ext l
    by_cases hl : l = i
    · subst hl; simp [a', b', add_comm]
    · simp [a', b', hl]
  -- the midpoint of the edge is also the midpoint of `a'` and `b'`
  have hmid : f (midpoint ℝ a' b') ∈ segment ℝ (f a) (f b) := by
    have h1 : midpoint ℝ a' b' = midpoint ℝ a b := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, hsum]
    rw [h1, AffineMap.map_midpoint]
    exact midpoint_mem_segment _ _
  have hopen : f (midpoint ℝ a' b') ∈ openSegment ℝ (f a') (f b') := by
    rw [AffineMap.map_midpoint]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv]
    norm_num
  have h1 : f a' ∈ segment ℝ (f a) (f b) :=
    h.isExtreme.left_mem_of_mem_openSegment (mem_image_of_mem f ha') (mem_image_of_mem f hb')
      hmid hopen
  rw [segment_eq_image_lineMap] at h1
  obtain ⟨t, -, ht⟩ := h1
  rw [← AffineMap.apply_lineMap] at ht
  have h2 := hf ht
  have h3 : ∀ l, a l + t * (b l - a l) = a' l := fun l => by
    rw [← h2, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h4 := h3 i
  have h5 := h3 j
  simp only [a', Function.update_self] at h4
  rw [show a' j = a j from Function.update_of_ne (Ne.symm hij) _ _] at h5
  have h6 : t = 0 := by
    have : t * (b j - a j) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hj.2))
  rw [h6] at h4
  exact hi.2 (by linarith)

/-- **Walks in the graph of a cube**: a walk between two vertices of an affine cube is at least as
long as the number of the coordinates in which they differ. -/
theorem hammingDist_le_length [FiniteDimensional ℝ E] (hf : Function.Injective f)
    {P : Set E} (hP : P = f '' Icc 0 1) {u v : P.extremePoints ℝ}
    (p : (graph P).Walk u v) {a b : Fin k → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hu : f a = u) (hv : f b = v) :
    hammingDist a b ≤ p.length := by
  subst hP
  induction p generalizing a with
  | nil =>
    rw [hf (hu.trans hv.symm), hammingDist_self]
    exact Nat.zero_le _
  | @cons u w v h p ih =>
    obtain ⟨z, hz, hzw⟩ := (mem_extremePoints_image_unitCube_iff hf).1 w.2
    have h1 : hammingDist a z ≤ 1 := by
      refine hammingDist_le_one_of_isFace hf ha hz ?_
      rw [hu, hzw]
      exact h.2
    have h2 := ih hz hzw hv
    have h3 := hammingDist_triangle a z b
    rw [SimpleGraph.Walk.length_cons]
    omega

end Image

variable {P : Set E}

theorem IsAffineCube.isPolytope (h : IsAffineCube P) : IsPolytope P := by
  obtain ⟨k, f, -, rfl⟩ := h
  exact isPolytope_image_unitCube

/-- An affine cube is a set that is affinely isomorphic to the cube of its dimension. -/
theorem isAffineCube_iff_affinelyIsomorphic :
    IsAffineCube P ↔ AffinelyIsomorphic (Icc (0 : Fin (affineDim P) → ℝ) 1) P := by
  constructor
  · rintro ⟨k, f, hf, rfl⟩
    rw [affineDim_image_unitCube hf]
    exact affinelyIsomorphic_image hf.injOn
  · rintro ⟨f, hf⟩
    refine ⟨_, f, injOn_univ.1 ?_, hf.image_eq.symm⟩
    have h := injOn_affineSpan_of_convex (convex_Icc 0 1) hf.injOn
    rwa [affineSpan_unitCube] at h

variable [FiniteDimensional ℝ E]

/-- **The diameter of the graph of a cube** is at least its dimension. -/
theorem IsAffineCube.affineDim_le_diam (h : IsAffineCube P) : affineDim P ≤ (graph P).diam := by
  have hP := h.isPolytope
  obtain ⟨k, f, hf, hPf⟩ := h
  have h0 : f 0 ∈ P.extremePoints ℝ := by
    rw [hPf]
    exact (mem_extremePoints_image_unitCube_iff hf).2 ⟨0, fun _ => Or.inl rfl, rfl⟩
  have h1 : f 1 ∈ P.extremePoints ℝ := by
    rw [hPf]
    exact (mem_extremePoints_image_unitCube_iff hf).2 ⟨1, fun _ => Or.inr rfl, rfl⟩
  obtain ⟨p, hp⟩ := (preconnected_graph hP ⟨_, h0⟩ ⟨_, h1⟩).exists_walk_length_eq_dist
  have h2 := hammingDist_le_length hf hPf p (a := 0) (b := 1) (fun _ => Or.inl rfl)
    rfl rfl
  have h3 : hammingDist (0 : Fin k → ℝ) 1 = k := by simp [hammingDist]
  rw [h3, hp] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (dist_graph_le_diam hP _ _))
  rw [hPf, affineDim_image_unitCube hf]

/-- **Walks from the bottom to the top of a cube**: if a linear functional on an affine cube takes
its smallest value only at the vertex `v` and its largest value only at the vertex `u`, then every
walk from `v` to `u` is at least as long as the dimension. -/
theorem IsAffineCube.affineDim_le_length (h : IsAffineCube P) {c : E →ₗ[ℝ] ℝ}
    {u v : P.extremePoints ℝ} (hv : ∀ x ∈ P, x ≠ v → c v < c x) (hu : ∀ x ∈ P, x ≠ u → c x < c u)
    (p : (graph P).Walk v u) : affineDim P ≤ p.length := by
  classical
  obtain ⟨k, f, hf, hPf⟩ := h
  have hvert : ∀ w : P.extremePoints ℝ, ∃ a : Fin k → ℝ, (∀ i, a i = 0 ∨ a i = 1) ∧ f a = w :=
    fun w => (mem_extremePoints_image_unitCube_iff hf).1 <| by
      rw [← hPf]
      exact w.2
  obtain ⟨a, ha, hav⟩ := hvert v
  obtain ⟨b, hb, hbu⟩ := hvert u
  have hne : ∀ i, a i ≠ b i := by
    intro i hi
    have hup : ∀ {z : Fin k → ℝ}, (∀ i, z i = 0 ∨ z i = 1) →
        f (Function.update z i (1 - z i)) ∈ P ∧ f (Function.update z i (1 - z i)) ≠ f z ∧
          c (f (Function.update z i (1 - z i))) =
            c (f z) + (1 - 2 * z i) * c (f.linear (Pi.single i 1)) := by
      intro z hz
      refine ⟨?_, fun h => ?_, ?_⟩
      · rw [hPf]
        refine mem_image_of_mem f (mem_extremePoints_unitCube_iff.2 fun l => ?_).1
        by_cases hl : l = i
        · subst hl
          rcases hz l with h | h <;> simp [h]
        · simpa [hl] using hz l
      · have h1 := congrFun (hf h) i
        rw [Function.update_self] at h1
        rcases hz i with h | h <;> rw [h] at h1 <;> norm_num at h1
      · have h1 : Function.update z i (1 - z i) = (1 - 2 * z i) • Pi.single i (1 : ℝ) +ᵥ z := by
          ext l
          by_cases hl : l = i
          · subst hl
            simp only [Function.update_self, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
              Pi.single_eq_same, smul_eq_mul]
            ring
          · simp [hl]
        rw [h1, f.map_vadd, vadd_eq_add, map_add, map_smul, map_smul, smul_eq_mul, add_comm]
    obtain ⟨h1, h2, h3⟩ := hup ha
    obtain ⟨h4, h5, h6⟩ := hup hb
    have h7 := hv _ h1 (hav ▸ h2)
    have h8 := hu _ h4 (hbu ▸ h5)
    rw [h3, hav] at h7
    rw [h6, hbu, ← hi] at h8
    linarith
  have h1 := hammingDist_le_length hf hPf p ha hav hbu
  have h2 : hammingDist a b = k := by simp [hammingDist, hne]
  have h3 : affineDim P = k := by rw [hPf, affineDim_image_unitCube hf]
  rwa [h3, ← h2]

/-! ### The number of facets -/

/-- The cube `[0, 1]^d` has `2 d` facets. -/
theorem ncard_facets_unitCube (d : ℕ) : {H | IsFacet (Icc (0 : Fin d → ℝ) 1) H}.ncard = 2 * d := by
  classical
  let π : Fin d → StrongDual ℝ (Fin d → ℝ) := fun i => ContinuousLinearMap.proj i
  let g : Fin d ⊕ Fin d → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i => functionalSub (-π i) 0) fun i => functionalSub (π i) 1
  have hg0 : ∀ i x, g (Sum.inl i) x = -x i := fun i x => by simp [g, π]
  have hg1 : ∀ i x, g (Sum.inr i) x = x i - 1 := fun i x => by simp [g, π]
  have h := ncard_facets_of_strict (P := Icc (0 : Fin d → ℝ) 1) (A := ⊤) (g := g) ?_ ?_ ?_
  · rw [h, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, two_mul]
  · ext x
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, mem_ofPred_eq,
      AffineSubspace.mem_top, true_and, Sum.forall, hg0, hg1, neg_nonpos, sub_nonpos]
  · refine ⟨fun _ => 1 / 2, AffineSubspace.mem_top _ _ _, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
    · rw [hg0]; norm_num
    · rw [hg1]; norm_num
  · refine Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩
    · refine ⟨Function.update (fun _ => 1 / 2) i 0, AffineSubspace.mem_top _ _ _, by simp [hg0],
        Sum.forall.2 ⟨fun j hj => ?_, fun j _ => ?_⟩⟩
      · have : j ≠ i := fun h => hj (h ▸ rfl)
        rw [hg0, Function.update_of_ne this]
        norm_num
      · rw [hg1]
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h]; norm_num
    · refine ⟨Function.update (fun _ => 1 / 2) i 1, AffineSubspace.mem_top _ _ _, by simp [hg1],
        Sum.forall.2 ⟨fun j _ => ?_, fun j hj => ?_⟩⟩
      · rw [hg0]
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h]; norm_num
      · have : j ≠ i := fun h => hj (h ▸ rfl)
        rw [hg1, Function.update_of_ne this]
        norm_num

/-- The cube is an affine cube. -/
theorem isAffineCube_unitCube (d : ℕ) : IsAffineCube (Icc (0 : Fin d → ℝ) 1) :=
  ⟨d, AffineMap.id ℝ _, Function.injective_id, by simp⟩

/-- **The lower bound from the cube**: the largest diameter of the graph of a polytope of dimension
`d` with at most `2 d` facets is at least `d`. -/
theorem le_maxDiam_two_mul (d : ℕ) : d ≤ maxDiam d (2 * d) := by
  have h := diam_graph_le_maxDiam (isPolytope_unitCube d) (ncard_facets_unitCube d).le
  have h1 := (isAffineCube_unitCube d).affineDim_le_diam
  rw [affineDim_unitCube] at h h1
  exact h1.trans h

end TopComb.Polytopes
