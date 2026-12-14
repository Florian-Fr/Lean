module

public import TopComb.PLTop.Star
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Generic target point

This file is step 3 of the finger-crossing proof of [paper, Lemma 5.1] (the steps are listed in
`PLTop/Finger.lean`): it chooses the target point `z*` so that the rays from the images `f yₖ` of
the barycentres towards `z*` miss `f(|K|)`.

Let `f` be PL on `|K|`, and let every face of `K` have at most `d - 1` vertices. On a PL piece
`P`, `f` agrees with an affine map `g_P`. A point `x ∈ P` lies in the affine span of the vertices
of its support `σ ∈ K` (`mem_affineSpan_vertices`), so `f x` lies in the affine span `E` of the
at most `d - 1` points `g_P(e_v)`, `v ∈ σ`. For finitely many points `cᵢ`, a ray
`cᵢ + t (z - cᵢ)`, `t > 0`, can meet `E` only if `z` lies in the affine span of `cᵢ` and `E`.
That span is spanned by at most `d` points, so it is a proper affine subspace of `ℝ^d` and
Lebesgue-null. A nonempty open set has positive measure, so it contains a point `z` off these
finitely many null sets (`exists_target_off_image`).

`exists_pos_dist_segment` gives the margin `η` of step 3: the parts of the rays with `t ∈ [a, 1]`
keep a positive distance from a closed set they miss.

`exists_face_of_convexHull_subset` records that a PL piece of `|K|` lies in a single face of `K`.
-/

noncomputable section

open Finset MeasureTheory

namespace TopComb

variable {N d : ℕ}

/-- A finite set whose convex hull lies in `|K|` lies in a single face of `K`. -/
theorem exists_face_of_convexHull_subset {K : Cx N} {P : Finset (Fin (N + 1) → ℝ)}
    (hP : convexHull ℝ (P : Set (Fin (N + 1) → ℝ)) ⊆ K.space) (hne : P.Nonempty) :
    ∃ σ ∈ K.faces, ∀ p ∈ P, p ∈ face σ := by
  have hPK : ∀ p ∈ P, p ∈ K.space := fun p hp => hP (subset_convexHull ℝ _ hp)
  set x := P.centerMass (fun _ => (1 : ℝ)) id with hx_def
  have hx : x ∈ K.space :=
    hP (P.centerMass_mem_convexHull (fun _ _ => zero_le_one) (by simpa using hne.card_pos)
      fun p hp => hp)
  refine ⟨supp x, hx.2.2, fun p hp => ⟨⟨(hPK p hp).1, (hPK p hp).2.1⟩, fun v hv => ?_⟩⟩
  have hpv : 0 < p v := lt_of_le_of_ne ((hPK p hp).1 v) (Ne.symm (by simpa [supp] using hv))
  have hsum : 0 < ∑ q ∈ P, q v :=
    hpv.trans_le (single_le_sum (fun q hq => (hPK q hq).1 v) hp)
  have hxv : x v = (#P : ℝ)⁻¹ * ∑ q ∈ P, q v := by
    simp [hx_def, Finset.centerMass, Finset.sum_apply]
  have : x v ≠ 0 := by
    rw [hxv]
    exact (mul_pos (inv_pos.2 (by exact_mod_cast hne.card_pos)) hsum).ne'
  simpa [supp] using this

/-- A point of the face `σ` is an affine combination of the vertices `v ∈ σ`. -/
theorem mem_affineSpan_vertices {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face σ) :
    x ∈ affineSpan ℝ ((fun v => (Pi.single v 1 : Fin (N + 1) → ℝ)) '' (σ : Set (Fin (N + 1)))) := by
  apply convexHull_subset_affineSpan
  have hzero : ∀ v ∉ σ, x v = 0 := fun v hv => by
    by_contra h
    exact hv (hx.2 (by simp [supp, h]))
  have h1 : ∑ v ∈ σ, x v = 1 := by
    rw [← hx.1.2]
    exact sum_subset (subset_univ _) fun v _ hv => hzero v hv
  have hcm : σ.centerMass x (fun v => (Pi.single v 1 : Fin (N + 1) → ℝ)) = x := by
    ext u
    by_cases hu : u ∈ σ
    · simp [Finset.centerMass, h1, Finset.sum_apply, Pi.single_apply, hu]
    · simp [Finset.centerMass, h1, Finset.sum_apply, Pi.single_apply, hu, hzero u hu]
  rw [← hcm]
  exact σ.centerMass_mem_convexHull (fun v _ => hx.1.1 v) (by rw [h1]; exact one_pos)
    fun v hv => Set.mem_image_of_mem _ hv

/-- **Generic target point.** Let `f` be PL on `|K|`, where every face of `K` has at most `d - 1`
vertices, and let `cᵢ` be finitely many points of `ℝ^d`. Every nonempty open set `O ⊆ ℝ^d`
contains a point `z` such that no ray `cᵢ + t (z - cᵢ)`, `t > 0`, meets `f(|K|)`. -/
theorem exists_target_off_image {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f)
    (hK : ∀ σ ∈ K.faces, #σ + 1 ≤ d) {ι : Type*} [Finite ι] (c : ι → Fin d → ℝ)
    {O : Set (Fin d → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ z ∈ O, ∀ i, ∀ t : ℝ, 0 < t → c i + t • (z - c i) ∉ f '' K.space := by
  classical
  obtain ⟨T, -, hTK, hTg⟩ := hf
  choose! g hg using hTg
  let e : Fin (N + 1) → Fin (N + 1) → ℝ := fun v => Pi.single v 1
  -- The affine span of `cᵢ` and the image under `g P` of the face `σ`.
  let A : ι → Finset (Fin (N + 1) → ℝ) → Finset (Fin (N + 1)) → AffineSubspace ℝ (Fin d → ℝ) :=
    fun i P σ => affineSpan ℝ (insert (c i) (g P '' (e '' (σ : Set (Fin (N + 1))))))
  have hA : ∀ i P σ, σ ∈ K.faces → volume (A i P σ : Set (Fin d → ℝ)) = 0 := by
    intro i P σ hσ
    apply Measure.addHaar_affineSubspace
    intro htop
    have h1 : Module.finrank ℝ
        (vectorSpan ℝ (insert (c i) (g P '' (e '' (σ : Set (Fin (N + 1))))))) = d := by
      rw [← direction_affineSpan]
      change Module.finrank ℝ (A i P σ).direction = d
      rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
    have h2 := finrank_vectorSpan_insert_le_set ℝ (g P '' (e '' (σ : Set (Fin (N + 1))))) (c i)
    have h5 := (K.nonempty_of_mem σ hσ).card_pos
    have h3 : Module.finrank ℝ (vectorSpan ℝ (g P '' (e '' (σ : Set (Fin (N + 1)))))) ≤ #σ - 1 := by
      have := finrank_vectorSpan_image_finset_le ℝ (g P ∘ e) σ (n := #σ - 1) (by omega)
      rwa [Finset.coe_image, Set.image_comp] at this
    have h4 := hK σ hσ
    omega
  let Z : Set (Fin d → ℝ) := ⋃ i, ⋃ P : T, ⋃ σ : K.faces, (A i P σ : Set (Fin d → ℝ))
  have hZ : volume Z = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun P => measure_iUnion_null fun σ =>
      hA i P σ σ.2
  obtain ⟨z, hzO, hzZ⟩ : ∃ z ∈ O, z ∉ Z := by
    by_contra h
    push Not at h
    exact (hO.measure_pos volume hne).ne' (measure_mono_null h hZ)
  refine ⟨z, hzO, fun i t ht hq => hzZ ?_⟩
  obtain ⟨x, hxK, hfx⟩ := hq
  have hxK' := hxK
  rw [← hTK] at hxK'
  obtain ⟨P, hPT, hxP⟩ : ∃ P ∈ T, x ∈ convexHull ℝ (P : Set (Fin (N + 1) → ℝ)) := by
    simpa using hxK'
  have hxa : x ∈ affineSpan ℝ (e '' (supp x : Set (Fin (N + 1)))) :=
    mem_affineSpan_vertices ⟨⟨hxK.1, hxK.2.1⟩, subset_rfl⟩
  have hfxA : f x ∈ A i P (supp x) := by
    rw [hg P hPT hxP]
    refine affineSpan_mono ℝ (Set.subset_insert _ _) ?_
    rw [← AffineSubspace.map_span]
    exact AffineSubspace.mem_map.2 ⟨x, hxa, rfl⟩
  have hc : c i ∈ A i P (supp x) := mem_affineSpan ℝ (Set.mem_insert _ _)
  have hz : z ∈ A i P (supp x) := by
    have := AffineMap.lineMap_mem t⁻¹ hc hfxA
    rw [hfx, AffineMap.lineMap_apply] at this
    convert this using 1
    simp [smul_smul, inv_mul_cancel₀ ht.ne']
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨⟨P, hPT⟩, Set.mem_iUnion.2 ⟨⟨supp x, hxK.2.2⟩, hz⟩⟩⟩

/-- The far parts of the rays keep a positive distance from a closed set they miss: if no ray
`cᵢ + t (z - cᵢ)`, `t > 0`, meets the closed set `S`, then for `a > 0` the points with
`t ∈ [a, 1]` have distance at least some `η > 0` from `S`. -/
theorem exists_pos_dist_segment {S : Set (Fin d → ℝ)} (hS : IsClosed S) {ι : Type*} [Finite ι]
    (c : ι → Fin d → ℝ) (z : Fin d → ℝ) (hz : ∀ i, ∀ t : ℝ, 0 < t → c i + t • (z - c i) ∉ S)
    {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∀ i, ∀ t ∈ Set.Icc a 1, ∀ q ∈ S, η ≤ dist (c i + t • (z - c i)) q := by
  let R : Set (Fin d → ℝ) := ⋃ i, (fun t : ℝ => c i + t • (z - c i)) '' Set.Icc a 1
  have hRc : IsCompact R := isCompact_iUnion fun i => isCompact_Icc.image (by fun_prop)
  have hdisj : Disjoint R S := by
    rw [Set.disjoint_left]
    intro y hy
    obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.1 hy
    exact hz i t (ha.trans_le ht.1)
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hRc hS hdisj
  refine ⟨r, by exact_mod_cast hr, fun i t ht q hq => ?_⟩
  have := h _ (Set.mem_iUnion.2 ⟨i, t, ht, rfl⟩) q hq
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at this
  exact this.le

end TopComb

end
