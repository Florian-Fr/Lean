module

public import TopComb.HW.SBGenPos
public import TopComb.HW.FKTCollar

@[expose] public section

/-!
# Step B by the single ball: the double set and its ends

For the single-ball proof of Step B: in the
situation `Prop7Sit`, with `P = f(σ)`, `Q = f(τ)`, `R = f(σ ∩ τ)` and `k = #σ + #τ - 2 - d`, the
double set `Σ` (`Sg`) of the bad pair is a compact polyhedron of dimension `≤ k` with
`P ∩ Q ⊆ Σ ∪ R`, lying off `R` in the open sheets, and its end `L₀ = Σ ∩ R` has dimension
`≤ k - 1`.

The dimension of `L₀` is not read off the frontier of `Σ`. Take a subdivision `L` of `K` on whose
simplices `f` is affine. For simplices `α ⊆ σ`, `β ⊆ τ` of `L`, `C = f(α) ∩ f(β)` is convex; if
`C ⊄ R`, its points off `R` are double points, covered by the affine subspaces of `GenPos f σ τ`,
so (a convex set covered by finitely many affine subspaces lies in one,
`Convex.exists_subset_of_subset_biUnion`) `C` lies in one affine subspace of dimension `≤ k`.
In the source, `C ∩ R` is cut out of the convex preimage by the linear form `ℓ` (the sum of the
coordinates of `σ \ τ`), which is positive somewhere on it; since `f` is affine and injective on
`α` (hence on its affine span, `eq_zero_of_injOn_convexHull`), `dim (C ∩ R) ≤ k - 1`
(`dimLE_of_convex_inter_face`).

* `Prop7Sit.shape`: `σ ∩ τ ≠ ∅`, the two faces are incomparable, and no face contains both.
* `exists_doubleSet`: the double set and its ends.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Convex sets and affine subspaces -/

/-- **A convex set covered by finitely many affine subspaces lies in one of them.** -/
theorem Convex.exists_subset_of_subset_biUnion {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} {C : Set F} (hC : Convex ℝ C)
    (hne : C.Nonempty) (s : Finset ι) (Q : ι → AffineSubspace ℝ F)
    (h : C ⊆ ⋃ i ∈ s, (Q i : Set F)) : ∃ i ∈ s, C ⊆ Q i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using h hx
  | insert j s _ ih =>
    by_cases hCj : C ⊆ Q j
    · exact ⟨j, Finset.mem_insert_self j s, hCj⟩
    obtain ⟨c, hcC, hcj⟩ := not_subset.1 hCj
    have hclosed : IsClosed (⋃ i ∈ s, (Q i : Set F)) :=
      isClosed_biUnion_finset fun i _ => (Q i).isClosed_of_finiteDimensional
    suffices hs : C ⊆ ⋃ i ∈ s, (Q i : Set F) by
      obtain ⟨i, hi, hCi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hCi⟩
    intro x hx
    have hx' := h hx
    rw [Finset.set_biUnion_insert] at hx'
    rcases hx' with hxj | hxs
    · -- `x ∈ Q j`: the points of `]x, c]` lie off `Q j`
      have hmem : ∀ t ∈ Ioo (0 : ℝ) 1,
          AffineMap.lineMap x c t ∈ ⋃ i ∈ s, (Q i : Set F) := by
        intro t ht
        have hC' : AffineMap.lineMap x c t ∈ C := hC.lineMap_mem hx hcC ⟨ht.1.le, ht.2.le⟩
        have := h hC'
        rw [Finset.set_biUnion_insert] at this
        rcases this with hj' | hs'
        · exfalso
          apply hcj
          have hdir := AffineSubspace.vsub_mem_direction hj' hxj
          rw [AffineMap.lineMap_vsub_left, Submodule.smul_mem_iff _ ht.1.ne'] at hdir
          have := AffineSubspace.vadd_mem_of_mem_direction hdir hxj
          rwa [vsub_vadd] at this
        · exact hs'
      have ht : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap x c t) (nhdsWithin 0 (Ioi 0))
          (nhds x) := by
        have := (AffineMap.lineMap_continuous (p := x) (q := c)).tendsto (0 : ℝ)
        rw [AffineMap.lineMap_apply_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact hclosed.mem_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) hmem)
    · exact hxs

/-- **An affine map injective on a simplex is injective on its affine span**: its linear part
kills no nonzero vector of the span of the differences (cancel the positive and negative parts
of the coefficients). -/
theorem eq_zero_of_injOn_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {s : Finset E} {A : E →ᵃ[ℝ] F} (hA : InjOn A (convexHull ℝ (s : Set E)))
    {v : E} (hv : v ∈ vectorSpan ℝ (s : Set E)) (h0 : A.linear v = 0) : v = 0 := by
  classical
  have hv' : v ∈ vectorSpan ℝ (Set.range fun e : (s : Set E) => (e : E)) := by
    rwa [Subtype.range_coe]
  obtain ⟨t, w, hw0, rfl⟩ := (mem_vectorSpan_iff_eq_weightedVSub ℝ).1 hv'
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 0,
    Finset.weightedVSubOfPoint_apply] at h0 ⊢
  simp only [vsub_eq_sub, sub_zero] at h0 ⊢
  set p : ↥(s : Set E) → E := fun e => (e : E)
  let wp : ↥(s : Set E) → ℝ := fun i => max (w i) 0
  let wn : ↥(s : Set E) → ℝ := fun i => max (-w i) 0
  have hw : ∀ i, w i = wp i - wn i := fun i => by
    simp only [wp, wn]
    rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have hwp0 : ∀ i, 0 ≤ wp i := fun i => le_max_right _ _
  have hwn0 : ∀ i, 0 ≤ wn i := fun i => le_max_right _ _
  have hsum : ∑ i ∈ t, wp i = ∑ i ∈ t, wn i := by
    have : ∑ i ∈ t, (wp i - wn i) = 0 := by rw [← hw0]; exact sum_congr rfl fun i _ => (hw i).symm
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hvsum : ∑ i ∈ t, w i • p i = ∑ i ∈ t, wp i • p i - ∑ i ∈ t, wn i • p i := by
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [hw i, sub_smul]
  set m := ∑ i ∈ t, wp i with hmdef
  rcases (sum_nonneg fun i _ => hwp0 i : (0 : ℝ) ≤ m).lt_or_eq with hm | hm
  · have hmem : ∀ g : ↥(s : Set E) → ℝ, (∀ i, 0 ≤ g i) → ∑ i ∈ t, g i = m →
        ∑ i ∈ t, (g i / m) • p i ∈ convexHull ℝ (s : Set E) := fun g hg hgm =>
      (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (hg i) hm.le)
        (by rw [← Finset.sum_div, hgm, div_self hm.ne']) fun i _ => subset_convexHull ℝ _ i.2
    have hpn := hA (hmem wp hwp0 rfl) (hmem wn hwn0 hsum.symm) (by
      rw [← vsub_eq_zero_iff_eq, ← AffineMap.linear_apply_vsub, vsub_eq_sub, sum_div_smul,
        sum_div_smul, ← smul_sub, ← hvsum, map_smul, h0, smul_zero])
    rw [sum_div_smul, sum_div_smul] at hpn
    have := smul_right_injective E (inv_ne_zero hm.ne') hpn
    rw [hvsum, this, sub_self]
  · have hp : ∀ i ∈ t, wp i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hwp0 i).1 hm.symm
    have hn : ∀ i ∈ t, wn i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hwn0 i).1 (hsum ▸ hm.symm)
    exact sum_eq_zero fun i hi => by rw [hw i, hp i hi, hn i hi, sub_zero, zero_smul]

/-! ### The dimension drop at the common face -/

/-- **The end of a convex piece of the double set** (risk R8). Let `f` be injective on the face
`σ`, `ρ ⊆ σ`, and affine on a simplex `α` in `σ`; let `B` be convex. If the points of
`C = f(α) ∩ B` off `R = f(ρ)` lie in a set of dimension `≤ k`, and `C ⊄ R`, then `C` has
dimension `≤ k` and `C ∩ R` dimension `≤ k - 1`. -/
theorem dimLE_of_convex_inter_face {σ ρ : Finset (Fin (N + 1))} (hρσ : ρ ⊆ σ)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hinj : InjOn f (face σ))
    {α : Finset (Fin (N + 1) → ℝ)} (hασ : convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ)
    {A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)}
    (hA : EqOn f A (convexHull ℝ (α : Set (Fin (N + 1) → ℝ))))
    {B : Set (Fin d → ℝ)} (hB : Convex ℝ B) {Z : Set (Fin d → ℝ)} {k : ℤ} (hZ : DimLE Z k)
    (hCZ : (f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∩ B) \ f '' face ρ ⊆ Z)
    (hCR : ¬ f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∩ B ⊆ f '' face ρ) :
    DimLE (f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∩ B) k ∧
      DimLE (f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∩ B ∩ f '' face ρ) (k - 1) := by
  classical
  -- the linear form cutting out `ρ` in `σ`
  let ℓ : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ v ∈ σ \ ρ, LinearMap.proj v
  have hℓ : ∀ x, ℓ x = ∑ v ∈ σ \ ρ, x v := fun x => by simp [ℓ]
  have hℓ0 : ∀ x ∈ face σ, 0 ≤ ℓ x := fun x hx => by
    rw [hℓ]; exact sum_nonneg fun v _ => hx.1.1 v
  have hℓρ : ∀ x ∈ face σ, (ℓ x = 0 ↔ x ∈ face ρ) := by
    intro x hx
    rw [hℓ]
    constructor
    · intro h0
      refine ⟨hx.1, fun v hv => ?_⟩
      by_contra hvρ
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx.1.1 v).1 h0 v
        (Finset.mem_sdiff.2 ⟨hx.2 hv, hvρ⟩)
      exact (Finset.mem_filter.1 hv).2 this
    · intro hxρ
      refine sum_eq_zero fun v hv => ?_
      by_contra hne
      exact (Finset.mem_sdiff.1 hv).2 (hxρ.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))
  -- the convex preimage `G` of `C`
  set G := convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∩ A ⁻¹' B with hGdef
  have hGc : Convex ℝ G := (convex_convexHull ℝ _).inter (hB.affine_preimage A)
  have hAG : f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∩ B = A '' G := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hzB⟩
      exact ⟨x, ⟨hx, by rw [Set.mem_preimage, ← hA hx]; exact hzB⟩, (hA hx).symm⟩
    · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
      exact ⟨⟨x, hx, hA hx⟩, hxB⟩
  have hR : ∀ x ∈ G, (A x ∈ f '' face ρ ↔ ℓ x = 0) := by
    intro x hx
    have hxσ := hασ hx.1
    rw [hℓρ x hxσ]
    constructor
    · rintro ⟨x', hx', hx'x⟩
      have : x' = x :=
        hinj (face_subset_face_of_subset hρσ hx') hxσ (hx'x.trans (hA hx.1).symm)
      exact this ▸ hx'
    · intro hxρ
      exact ⟨x, hxρ, hA hx.1⟩
  obtain ⟨z₀, hz₀C, hz₀R⟩ := not_subset.1 hCR
  rw [hAG] at hz₀C
  obtain ⟨c, hcG, rfl⟩ := hz₀C
  have hcℓ : 0 < ℓ c :=
    lt_of_le_of_ne (hℓ0 c (hασ hcG.1)) fun h => hz₀R ((hR c hcG).2 h.symm)
  -- the part off `R` lies in one affine subspace
  set Gp := G ∩ ℓ ⁻¹' Ioi 0 with hGpdef
  have hGpc : Convex ℝ (A '' Gp) :=
    (hGc.inter ((convex_Ioi (0 : ℝ)).linear_preimage ℓ)).affine_image A
  have hGpZ : A '' Gp ⊆ Z := by
    rintro _ ⟨x, ⟨hxG, hxℓ⟩, rfl⟩
    refine hCZ ⟨hAG ▸ ⟨x, hxG, rfl⟩, fun hxR => ?_⟩
    exact (ne_of_gt (mem_Ioi.1 hxℓ)) ((hR x hxG).1 hxR)
  obtain ⟨n, P, hZP, hP⟩ := hZ
  obtain ⟨i, -, hi⟩ := Convex.exists_subset_of_subset_biUnion hGpc ⟨A c, c, ⟨hcG, hcℓ⟩, rfl⟩
    Finset.univ P (by simpa using hGpZ.trans hZP)
  have hAc : A c ∈ P i := hi ⟨c, ⟨hcG, hcℓ⟩, rfl⟩
  -- all of `G` maps into `P i`
  have hGP : ∀ x ∈ G, A x ∈ P i := by
    intro x hx
    set y := AffineMap.lineMap x c (1 / 2 : ℝ) with hydef
    have hyG : y ∈ G := hGc.lineMap_mem hx hcG ⟨by norm_num, by norm_num⟩
    have hyℓ : 0 < ℓ y := by
      rw [hydef, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      have := hℓ0 x (hασ hx.1)
      nlinarith
    have hAy : A y ∈ P i := hi ⟨y, ⟨hyG, hyℓ⟩, rfl⟩
    have hx2 : x = AffineMap.lineMap c y (2 : ℝ) := by
      rw [hydef, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      module
    rw [hx2, AffineMap.apply_lineMap]
    exact AffineMap.lineMap_mem _ hAc hAy
  refine ⟨?_, ?_⟩
  · rw [hAG]
    refine dimLE_of_subset (P := P i) ?_ (hP i)
    rintro _ ⟨x, hx, rfl⟩
    exact hGP x hx
  -- the part on `R`
  by_cases hemp : ∃ u₀ ∈ G, ℓ u₀ = 0
  swap
  · refine (dimLE_empty _).mono ?_ le_rfl
    rintro z ⟨hzC, hzR⟩
    rw [hAG] at hzC
    obtain ⟨x, hx, rfl⟩ := hzC
    exact hemp ⟨x, hx, (hR x hx).1 hzR⟩
  obtain ⟨u₀, hu₀G, hu₀ℓ⟩ := hemp
  set V := vectorSpan ℝ (α : Set (Fin (N + 1) → ℝ)) with hVdef
  set Dir : Submodule ℝ (Fin (N + 1) → ℝ) := V ⊓ (P i).direction.comap A.linear with hDirdef
  set D₀ : Submodule ℝ (Fin (N + 1) → ℝ) := Dir ⊓ LinearMap.ker ℓ with hD₀def
  have hDir : ∀ x ∈ G, ∀ x' ∈ G, x - x' ∈ Dir := fun x hx x' hx' =>
    ⟨vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (convexHull_subset_affineSpan _ hx.1) (convexHull_subset_affineSpan _ hx'.1), by
      show A.linear (x - x') ∈ (P i).direction
      rw [← vsub_eq_sub, AffineMap.linear_apply_vsub]
      exact AffineSubspace.vsub_mem_direction (hGP x hx) (hGP x' hx')⟩
  have hAinj : InjOn A (convexHull ℝ (α : Set (Fin (N + 1) → ℝ))) := fun x hx y hy hxy =>
    hinj (hασ hx) (hασ hy) (by rw [hA hx, hA hy, hxy])
  have hrank : finrank ℝ Dir ≤ finrank ℝ (P i).direction := by
    let g : Dir →ₗ[ℝ] (P i).direction :=
      (A.linear.domRestrict Dir).codRestrict _ fun v => v.2.2
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun v w hvw => ?_
    have h1 : A.linear (v - w) = 0 := by
      have : A.linear v = A.linear w := congrArg Subtype.val hvw
      rw [map_sub, this, sub_self]
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_injOn_convexHull hAinj
      (V.sub_mem v.2.1 w.2.1) h1))
  have hlt : D₀ < Dir := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    have hm : c - u₀ ∈ Dir := hDir c hcG u₀ hu₀G
    rw [← heq] at hm
    have := (Submodule.mem_inf.1 hm).2
    rw [LinearMap.mem_ker, map_sub, hu₀ℓ, sub_zero] at this
    exact hcℓ.ne' this
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  have hmap := Submodule.finrank_map_le A.linear D₀
  refine dimLE_of_subset (P := AffineSubspace.mk' (A u₀) (D₀.map A.linear)) ?_ ?_
  · rintro z ⟨hzC, hzR⟩
    rw [hAG] at hzC
    obtain ⟨x, hx, rfl⟩ := hzC
    have hxℓ := (hR x hx).1 hzR
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', ← AffineMap.linear_apply_vsub, vsub_eq_sub]
    exact Submodule.mem_map_of_mem ⟨hDir x hx u₀ hu₀G,
      LinearMap.mem_ker.2 (by rw [map_sub, hxℓ, hu₀ℓ, sub_zero])⟩
  · rw [AffineSubspace.direction_mk']
    have := hP i
    omega

/-! ### The double set -/

namespace Prop7Sit

variable {n : ℕ} {K : Cx N} {S : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}
  {rank : Finset (Fin (N + 1)) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

/-- **The shape of the bad pair**: `σ ∩ τ ≠ ∅`, the faces are incomparable, and no
face of `K` contains both (otherwise the pair is clean). -/
theorem shape (h : Prop7Sit n d K S σ τ rank f) :
    (σ ∩ τ).Nonempty ∧ ¬ σ ⊆ τ ∧ ¬ τ ⊆ σ ∧ ∀ η ∈ K.faces, ¬ (σ ⊆ η ∧ τ ⊆ η) := by
  obtain ⟨x, hx, y, hy, hxy, hne, -⟩ := h.exists_double
  refine ⟨(h.mem_openFace hx hy hxy hne).2.2, fun hστ => ?_, fun hτσ => ?_, fun η hη hη' => ?_⟩
  · exact hne (h.inv.2.1 τ h.memτK (face_subset_face_of_subset hστ hx) hy hxy)
  · exact hne (h.inv.2.1 σ h.memσ hx (face_subset_face_of_subset hτσ hy) hxy)
  · exact hne (h.inv.2.1 η hη (face_subset_face_of_subset hη'.1 hx)
      (face_subset_face_of_subset hη'.2 hy) hxy)

/-- A point of the open face `τ` does not lie on a facet of `τ`, also after `f`, when `f` is
injective on `τ`. -/
theorem not_mem_facet_image (h : Prop7Sit n d K S σ τ rank f) {y : Fin (N + 1) → ℝ}
    (hy : y ∈ openFace τ) : f y ∉ ⋃ i ∈ τ, f '' face (τ.erase i) := by
  intro hmem
  obtain ⟨i, hi, y', hy', hy'y⟩ := mem_iUnion₂.1 hmem
  have hy'τ : y' ∈ face τ := face_subset_face_of_subset (Finset.erase_subset i τ) hy'
  have hyτ : y ∈ face τ := ⟨hy.1, hy.2.le⟩
  have := h.inv.2.1 τ h.memτK hy'τ hyτ hy'y
  subst this
  have hiy : i ∈ supp y' := hy.2 ▸ hi
  exact Finset.notMem_erase i τ (hy'.2 hiy)

end Prop7Sit

/-- The image of a simplex under a map affine on it is a compact polyhedron. -/
theorem isCompactPolyhedron_image_simplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f) {s : Finset E}
    (hs : s ∈ L.faces) : IsCompactPolyhedron (f '' convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨A, hA⟩ := hf s hs
  rw [hA.image_eq, AffineMap.image_convexHull, ← Finset.coe_image]
  exact isCompactPolyhedron_convexHull_finset _

/-- The image of a simplex under a map affine on it is convex. -/
theorem convex_image_simplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f) {s : Finset E}
    (hs : s ∈ L.faces) : Convex ℝ (f '' convexHull ℝ (s : Set E)) := by
  obtain ⟨A, hA⟩ := hf s hs
  rw [hA.image_eq]
  exact (convex_convexHull ℝ _).affine_image A

variable {n : ℕ} {K : Cx N} {S : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}
  {rank : Finset (Fin (N + 1)) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

/-- **The double set and its ends**. In the situation of one step,
with `P = f(σ)`, `Q = f(τ)`, `R = f(σ ∩ τ)`: there is a compact polyhedron `Σ ⊆ P ∩ Q` (`Sg`)
with `P ∩ Q ⊆ Σ ∪ R`, lying off `R` in the open sheets, of dimension `≤ #σ + #τ - 2 - d`
(which is `≥ 0`), whose end `L₀ = Σ ∩ R` has dimension `≤ #σ + #τ - 3 - d`; moreover
`σ ∩ τ ≠ ∅`, the faces are incomparable and no face contains both. -/
theorem exists_doubleSet (h : Prop7Sit n d K S σ τ rank f) :
    ∃ Sg L₀ : Set (Fin d → ℝ), IsCompactPolyhedron Sg ∧ IsCompactPolyhedron L₀ ∧
      Sg ⊆ f '' face σ ∩ f '' face τ ∧
      f '' face σ ∩ f '' face τ ⊆ Sg ∪ f '' face (σ ∩ τ) ∧
      Sg ∩ f '' face (σ ∩ τ) = L₀ ∧ Sg \ L₀ ⊆ f '' openFace σ ∩ f '' openFace τ ∧
      DimLE Sg ((#σ : ℤ) + #τ - 2 - d) ∧ DimLE L₀ ((#σ : ℤ) + #τ - 3 - d) ∧
      0 ≤ (#σ : ℤ) + #τ - 2 - d ∧ (σ ∩ τ).Nonempty ∧ ¬ σ ⊆ τ ∧ ¬ τ ⊆ σ ∧
      ∀ η ∈ K.faces, ¬ (σ ⊆ η ∧ τ ⊆ η) := by
  classical
  obtain ⟨hρne, hστ, hτσ, hcof⟩ := h.shape
  have hσK := h.memσ
  have hτK := h.memτK
  have hρK : σ ∩ τ ∈ K.faces := K.down_closed σ hσK _ Finset.inter_subset_left hρne
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn h.inv.1
  obtain ⟨Z, hZ, hZsub⟩ := h.gp σ hσK τ hτK hτσ
  set R := f '' face (σ ∩ τ) with hRdef
  let C : Finset (Fin (N + 1) → ℝ) × Finset (Fin (N + 1) → ℝ) → Set (Fin d → ℝ) := fun q =>
    f '' convexHull ℝ (q.1 : Set (Fin (N + 1) → ℝ)) ∩
      f '' convexHull ℝ (q.2 : Set (Fin (N + 1) → ℝ))
  set J := {q : Finset (Fin (N + 1) → ℝ) × Finset (Fin (N + 1) → ℝ) | q.1 ∈ L.faces ∧
    q.2 ∈ L.faces ∧ convexHull ℝ (q.1 : Set (Fin (N + 1) → ℝ)) ⊆ face σ ∧
    convexHull ℝ (q.2 : Set (Fin (N + 1) → ℝ)) ⊆ face τ ∧ ¬ C q ⊆ R} with hJdef
  have hJfin : J.Finite := (hL.finite.prod hL.finite).subset fun q hq => ⟨hq.1, hq.2.1⟩
  set Sg := ⋃ q ∈ J, C q with hSgdef
  -- the points of a piece off `R` are double points in the open sheets, and lie in `Z`
  have hdouble : ∀ q ∈ J, ∀ z ∈ C q, z ∉ R →
      z ∈ Z ∧ z ∈ f '' openFace σ ∩ f '' openFace τ := by
    rintro q ⟨-, -, h1σ, h2τ, -⟩ z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩ hzR
    have hxσ := h1σ hx
    have hyτ := h2τ hy
    have hne : x ≠ y := fun hxy => hzR ⟨x, by rw [face_inter]; exact ⟨hxσ, hxy ▸ hyτ⟩, rfl⟩
    obtain ⟨hxo, hyo, -⟩ := h.mem_openFace hxσ hyτ hyx.symm hne
    refine ⟨?_, ⟨x, hxo, rfl⟩, ⟨y, hyo, hyx⟩⟩
    rcases hZsub ⟨⟨x, hxσ, rfl⟩, ⟨y, hyτ, hyx⟩⟩ with hfac | hz
    · exact absurd (hyx ▸ hfac) (h.not_mem_facet_image hyo)
    · exact hz
  -- the dimension of each piece
  have hpiece : ∀ q ∈ J, DimLE (C q) ((#σ : ℤ) + #τ - 2 - d) ∧
      DimLE (C q ∩ R) ((#σ : ℤ) + #τ - 2 - d - 1) := by
    intro q hq
    obtain ⟨A, hA⟩ := hfL q.1 hq.1
    exact dimLE_of_convex_inter_face Finset.inter_subset_left (h.inv.2.1 σ hσK) hq.2.2.1 hA
      (convex_image_simplex hfL hq.2.1) hZ (fun z hz => (hdouble q hq z hz.1 hz.2).1) hq.2.2.2.2
  have hSgdim : DimLE Sg ((#σ : ℤ) + #τ - 2 - d) :=
    DimLE.biUnion hJfin fun q hq => (hpiece q hq).1
  have hcover : f '' face σ ∩ f '' face τ ⊆ Sg ∪ R := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    obtain ⟨α, hα, hxα, hασ⟩ := hL.exists_carrier hσK hx
    obtain ⟨β, hβ, hyβ, hβτ⟩ := hL.exists_carrier hτK hy
    have hz : f x ∈ C (α, β) := ⟨⟨x, hxα, rfl⟩, ⟨y, hyβ, hyx⟩⟩
    by_cases hCR : C (α, β) ⊆ R
    · exact Or.inr (hCR hz)
    · exact Or.inl (mem_iUnion₂.2 ⟨(α, β), ⟨hα, hβ, hασ, hβτ, hCR⟩, hz⟩)
  refine ⟨Sg, Sg ∩ R, ?_, ?_, ?_, hcover, rfl, ?_, hSgdim, ?_, ?_, hρne, hστ, hτσ, hcof⟩
  · -- `Σ` is a compact polyhedron
    have : Finite J := hJfin.to_subtype
    rw [hSgdef, biUnion_eq_iUnion]
    exact IsCompactPolyhedron.iUnion fun q =>
      (isCompactPolyhedron_image_simplex hfL q.2.1).inter
        (isCompactPolyhedron_image_simplex hfL q.2.2.1)
  · -- `L₀` is a compact polyhedron
    have : Finite J := hJfin.to_subtype
    refine IsCompactPolyhedron.inter ?_ (isCompactPolyhedron_image_of_isSubOf hL.finite hfL
      (hL.isSubOf _ hρK) (hL.space_eq ▸ face_subset_space hρK))
    rw [hSgdef, biUnion_eq_iUnion]
    exact IsCompactPolyhedron.iUnion fun q =>
      (isCompactPolyhedron_image_simplex hfL q.2.1).inter
        (isCompactPolyhedron_image_simplex hfL q.2.2.1)
  · -- `Σ ⊆ P ∩ Q`
    intro z hz
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact ⟨image_mono hq.2.2.1 hzq.1, image_mono hq.2.2.2.1 hzq.2⟩
  · -- off `R`, in the open sheets
    rintro z ⟨hzS, hzL⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hzS
    exact (hdouble q hq z hzq fun hzR => hzL ⟨hzS, hzR⟩).2
  · -- the end
    rw [hSgdef, iUnion₂_inter]
    refine DimLE.biUnion hJfin fun q hq => (hpiece q hq).2.mono subset_rfl ?_
    omega
  · -- `k ≥ 0`
    obtain ⟨x, hx, y, hy, hxy, -, hR⟩ := h.exists_double
    rcases hcover ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩ with hS | hR'
    · by_contra hneg
      have := hSgdim.eq_empty (by omega)
      rw [this] at hS
      exact hS
    · exact absurd hR' hR

end TopComb.HW
