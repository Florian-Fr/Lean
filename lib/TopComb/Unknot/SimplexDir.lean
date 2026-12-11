module

public import TopComb.Unknot.SigmaRegion
public import TopComb.Unknot.Blister
public import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

@[expose] public section

/-!
# The direction `u = v − ŵ` in a top simplex of the cone (for the blisters and steps S3–S4)

In the simplex `Σ = conv (insert v D)` (`v ∉ D`, affinely independent) put
`u = v − ŵ`, `ŵ` the centroid of `D`. In barycentric coordinates `u` raises the weight of `v` by
`1` and lowers each weight of `D` by `1/#D`. Hence:
* `TopComb.Stage.uInterior_simplex`: a point strictly inside a `u`-segment of `Σ` has all weights
  positive, so it is interior to `Σ` relative to `aff Σ` (`UInterior Σ u V`): no face of `Σ` is
  parallel to `u`;
* `TopComb.Stage.add_smul_not_mem_simplex`: from a point with some weight of `D` equal to zero (a
  point of `v * Ḋ`), every upward step leaves `Σ`.

Both are computed with TauCeti's continuous barycentric coordinates
(`AffineIndependent.exists_continuousAffineMap_apply_affineCombination`).
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

namespace Stage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Coords

variable {s : Finset E} {f : s → E →ᴬ[ℝ] ℝ}

/-- Membership in the hull of an affinely independent finset, in barycentric coordinates. -/
theorem mem_convexHull_iff_coords (hf : ∀ w : s → ℝ, ∑ j, w j = 1 → ∀ i,
      f i (Finset.univ.affineCombination ℝ ((↑) : s → E) w) = w i)
    (hfi : ∀ i, f i i = 1) (hfj : ∀ i j, i ≠ j → f i j = 0) {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔ x ∈ affineSpan ℝ (s : Set E) ∧ ∀ i, 0 ≤ f i x := by
  have hr : (s : Set E) = range ((↑) : s → E) := by simp
  constructor
  · intro hx
    refine ⟨convexHull_subset_affineSpan _ hx, fun i => ?_⟩
    rw [hr] at hx
    refine (convexHull_min (range_subset_iff.2 fun j => ?_)
      ((convex_Ici 0).affine_preimage (f i).toAffineMap) hx : x ∈ _)
    rcases eq_or_ne i j with rfl | hij
    · simp [hfi]
    · simp [hfj i j hij]
  · rintro ⟨hx, hpos⟩
    rw [hr] at hx ⊢
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    exact affineCombination_mem_convexHull (fun i _ => (hf w hw i ▸ hpos i)) hw

end Coords

variable [DecidableEq E]

/-- **No face of the simplex is parallel to `u = v − ŵ`.** -/
theorem uInterior_simplex {v : E} {D : Finset E} (hvD : v ∉ D) (hDne : D.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : ↥(insert v D) → E)) :
    UInterior (convexHull ℝ (insert v D : Set E)) (v - finsetCentroid D)
      (vectorSpan ℝ (insert v D : Set E)) := by
  set S : Finset E := insert v D
  obtain ⟨f, hf, hfi, hfj⟩ := hind.exists_continuousAffineMap_apply_affineCombination
  set w := finsetCentroid D
  set c : ℝ := (D.card : ℝ)⁻¹
  have hc : 0 < c := by have := hDne.card_pos; positivity
  have hvS : v ∈ S := Finset.mem_insert_self v D
  -- the centroid as an affine combination of the vertices
  set w₀ : S → ℝ := fun i => if (i : E) = v then 0 else c
  have hDsum : ∀ g : E → E, ∑ y ∈ D, (if y = v then (0 : ℝ) else c) • g y = ∑ y ∈ D, c • g y :=
    fun g => Finset.sum_congr rfl fun y hy => by
      simp [show y ≠ v from fun (h : y = v) => hvD (h ▸ hy)]
  have hw₀ : ∑ i, w₀ i = 1 := by
    rw [Finset.sum_coe_sort S (fun y => if y = v then (0 : ℝ) else c), Finset.sum_insert hvD]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => c) (fun y hy => by
      simp [show y ≠ v from fun (h : y = v) => hvD (h ▸ hy)])]
    simp [c, Finset.sum_const, hDne.card_pos.ne']
  have hwcomb : Finset.univ.affineCombination ℝ ((↑) : S → E) w₀ = w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₀,
      Finset.sum_coe_sort S (fun y => (if y = v then (0 : ℝ) else c) • y), Finset.sum_insert hvD]
    simp only [↓reduceIte, zero_smul, zero_add]
    exact hDsum id
  have hfw : ∀ i, f i w = w₀ i := fun i => by rw [← hwcomb]; exact hf w₀ hw₀ i
  -- coordinates along `u`
  have hlin : ∀ i x (r : ℝ), f i (x + r • (v - w)) = f i x + r * (f i v - f i w) := by
    intro i x r
    have hx : x + r • (v - w) = (r • (v -ᵥ w)) +ᵥ x := by
      rw [vadd_eq_add, vsub_eq_sub, add_comm]
    rw [hx, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_vadd, LinearMap.map_smul,
      AffineMap.linear_apply_vsub]
    simp only [vadd_eq_add, vsub_eq_sub, smul_eq_mul, ContinuousAffineMap.coe_toAffineMap]
    ring
  have hκv : f ⟨v, hvS⟩ v - f ⟨v, hvS⟩ w = 1 := by
    rw [hfw, hfi ⟨v, hvS⟩]; simp [w₀]
  have hκd : ∀ i : S, (i : E) ≠ v → f i v - f i w = -c := by
    intro i hiv
    rw [hfw, hfj i ⟨v, hvS⟩ (fun h => hiv (congrArg Subtype.val h))]
    simp [w₀, hiv]
  have hmem := fun x => mem_convexHull_iff_coords (s := S) hf hfi hfj (x := x)
  have hcoe : ((S : Finset E) : Set E) = insert v (D : Set E) := Finset.coe_insert v D
  intro p hp t ht hpt r hr
  rw [← hcoe] at hp hpt ⊢
  obtain ⟨hpA, hp0⟩ := (hmem p).1 hp
  obtain ⟨-, hpt0⟩ := (hmem _).1 hpt
  -- all coordinates of `q = p + r u` are positive
  set q := p + r • (v - w)
  have hq : ∀ i, 0 < f i q := by
    intro i
    by_cases hiv : (i : E) = v
    · have : i = ⟨v, hvS⟩ := Subtype.ext hiv
      subst this
      rw [hlin, hκv]
      have := hp0 ⟨v, hvS⟩
      nlinarith [hr.1]
    · have h1 := hpt0 i
      rw [hlin, hκd i hiv] at h1
      rw [hlin, hκd i hiv]
      nlinarith [hr.2]
  have hopen : IsOpen (⋂ i, {y : E | 0 < f i y}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (f i).continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen q (mem_iInter.2 hq)
  refine ⟨ε, hε, fun y hy hyε => ?_⟩
  have huV : v - w ∈ vectorSpan ℝ (S : Set E) := by
    rw [← direction_affineSpan]
    have hvA : v ∈ affineSpan ℝ (S : Set E) := subset_affineSpan ℝ _ (Finset.mem_coe.2 hvS)
    have hwA : w ∈ affineSpan ℝ (S : Set E) := by
      rw [← hwcomb]
      have := affineCombination_mem_affineSpan (k := ℝ) hw₀ ((↑) : S → E)
      simpa using this
    exact AffineSubspace.vsub_mem_direction hvA hwA
  have hqA : q ∈ affineSpan ℝ (S : Set E) := by
    have := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ r ((direction_affineSpan ℝ (S : Set E)).symm ▸ huV)) hpA
    simpa [vadd_eq_add, add_comm] using this
  refine (hmem _).2 ⟨?_, fun i => (mem_iInter.1 (hball ?_) i).le⟩
  · have := AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ (S : Set E)).symm ▸ hy) hqA
    simpa [vadd_eq_add, add_comm] using this
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hyε

/-- **Moving up from `v * Ḋ` leaves the simplex**: if `x` lies in a facet `v * (D \ {d})` of `Σ`
through `v`, then `x + t u ∉ Σ` for every `t > 0`. -/
theorem add_smul_not_mem_simplex {v : E} {D : Finset E} (hvD : v ∉ D) (hDne : D.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : ↥(insert v D) → E)) {d : E} (hd : d ∈ D) {x : E}
    (hx : x ∈ convexHull ℝ (insert v (D.erase d) : Set E)) {t : ℝ} (ht : 0 < t) :
    x + t • (v - finsetCentroid D) ∉ convexHull ℝ (insert v D : Set E) := by
  set S : Finset E := insert v D
  obtain ⟨f, hf, hfi, hfj⟩ := hind.exists_continuousAffineMap_apply_affineCombination
  set w := finsetCentroid D
  set c : ℝ := (D.card : ℝ)⁻¹
  have hc : 0 < c := by have := hDne.card_pos; positivity
  have hvS : v ∈ S := Finset.mem_insert_self v D
  -- the centroid as an affine combination of the vertices
  set w₀ : S → ℝ := fun i => if (i : E) = v then 0 else c
  have hDsum : ∀ g : E → E, ∑ y ∈ D, (if y = v then (0 : ℝ) else c) • g y = ∑ y ∈ D, c • g y :=
    fun g => Finset.sum_congr rfl fun y hy => by
      simp [show y ≠ v from fun (h : y = v) => hvD (h ▸ hy)]
  have hw₀ : ∑ i, w₀ i = 1 := by
    rw [Finset.sum_coe_sort S (fun y => if y = v then (0 : ℝ) else c), Finset.sum_insert hvD]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => c) (fun y hy => by
      simp [show y ≠ v from fun (h : y = v) => hvD (h ▸ hy)])]
    simp [c, Finset.sum_const, hDne.card_pos.ne']
  have hwcomb : Finset.univ.affineCombination ℝ ((↑) : S → E) w₀ = w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₀,
      Finset.sum_coe_sort S (fun y => (if y = v then (0 : ℝ) else c) • y), Finset.sum_insert hvD]
    simp only [↓reduceIte, zero_smul, zero_add]
    exact hDsum id
  have hfw : ∀ i, f i w = w₀ i := fun i => by rw [← hwcomb]; exact hf w₀ hw₀ i
  -- coordinates along `u`
  have hlin : ∀ i x (r : ℝ), f i (x + r • (v - w)) = f i x + r * (f i v - f i w) := by
    intro i x r
    have hx : x + r • (v - w) = (r • (v -ᵥ w)) +ᵥ x := by
      rw [vadd_eq_add, vsub_eq_sub, add_comm]
    rw [hx, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_vadd, LinearMap.map_smul,
      AffineMap.linear_apply_vsub]
    simp only [vadd_eq_add, vsub_eq_sub, smul_eq_mul, ContinuousAffineMap.coe_toAffineMap]
    ring
  have hκv : f ⟨v, hvS⟩ v - f ⟨v, hvS⟩ w = 1 := by
    rw [hfw, hfi ⟨v, hvS⟩]; simp [w₀]
  have hκd : ∀ i : S, (i : E) ≠ v → f i v - f i w = -c := by
    intro i hiv
    rw [hfw, hfj i ⟨v, hvS⟩ (fun h => hiv (congrArg Subtype.val h))]
    simp [w₀, hiv]
  have hmem := fun x => mem_convexHull_iff_coords (s := S) hf hfi hfj (x := x)
  have hcoe : ((S : Finset E) : Set E) = insert v (D : Set E) := Finset.coe_insert v D
  have hdS : d ∈ S := Finset.mem_insert_of_mem hd
  have hdv : d ≠ v := fun h => hvD (h ▸ hd)
  have hfd : f ⟨d, hdS⟩ x = 0 := by
    have hsub : insert v ((D.erase d : Finset E) : Set E) ⊆ {y | f ⟨d, hdS⟩ y = 0} := by
      rintro y (rfl | hy)
      · exact hfj _ ⟨y, hvS⟩ (fun h => hdv (congrArg Subtype.val h))
      · have hyD := Finset.mem_of_mem_erase hy
        exact hfj _ ⟨y, Finset.mem_insert_of_mem hyD⟩
          (fun h => (Finset.ne_of_mem_erase hy) (congrArg Subtype.val h).symm)
    exact convexHull_min hsub ((convex_singleton (0 : ℝ)).affine_preimage
      (f ⟨d, hdS⟩).toAffineMap) hx
  intro hmemx
  rw [← hcoe] at hmemx
  have := ((hmem _).1 hmemx).2 ⟨d, hdS⟩
  rw [hlin, hfd, hκd ⟨d, hdS⟩ hdv] at this
  nlinarith

end Stage

end TopComb
