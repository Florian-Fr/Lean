module

public import TopComb.HW.FKTChart

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 4 in the outer part of a face of `K` (W4, steps a–c)

`HW/FKTConvex.lean` shows that Weber's Lemmas 5 and 6 have content only for the faces of `K`, on
which `f` is PL but not affine. Weber's `B₂ᵖ` is then the outer part `face σ ∩ {G ∘ f ≥ 1}` of a
face `σ` of `K`, where `N = {G ≤ 1}` is the neighbourhood of the common face (W1). Its trace
(Lemma 4) is built in three steps.

* (a) `exists_trace_far` (`HW/FKTChart.lean`) takes any centre `b` of a face `γ` of the simplex
  (`IsCentre`: positive weights).
* (b) `homExt G f b ε`: the homogeneous extension `x ↦ G (f (b + ε (x - b))) / ε`. If `f` is radial
  on the segments from `b` to the points mapped into `N` (W1), then for small `ε` it is
  homogeneous along all segments from `b` (`homExt_lineMap`), agrees with `G ∘ f` on `f⁻¹ N`
  (`homExt_eq`), and has the same level sets `{· ≥ 1}`, `{· = 1}`, `{· > 1}` as `G ∘ f`
  (`one_le_homExt_iff`, `homExt_eq_one_iff`, `one_lt_homExt_iff`); it is PL if `f` and `G` are
  (`isPiecewiseAffineOn_homExt`).
* (c) `exists_trace_face`: the transport by `f`, PL and injective on `face σ`. A nonempty compact
  polyhedron `X ⊆ f(face σ) ∩ {G ≥ 1}` of dimension `≤ k`, `2k + 2 ≤ #{i ∈ σ | b i = 0}`, lies
  in a collapsible compact polyhedron `C ⊆ f(face σ) ∩ {G ≥ 1}` of dimension `≤ k + 1` meeting
  `{G = 1}` and the images of the facets of `σ` only in `X`. Here `b ∈ face σ` is the centre
  (the barycentre of the common simplex), the carrier of `b` in `σ` plays the role of `γ`, and `f`
  maps the facets of `σ` opposite the carrier outside `N`.
* `weberSlice T b Gf Λ`: Weber's slice of a face `T = face τ` for faces of `K`, the union of the
  rays in `T` from `b` through the link part `Λ = T ∩ f⁻¹ S` (`S` the link sphere of `∂N`).
  It is a cone from `b` (`lineMap_mem_weberSlice`) and meets `∂N` inside the link sphere
  (`image_weberSlice_inter_subset`).
-/

noncomputable section

open Set Finset

namespace TopComb.HW

/-! ### (b) The homogeneous extension -/

section HomExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
variable {G : (Fin d → ℝ) → ℝ} {f : E → Fin d → ℝ} {b : E} {X : Set E} {ε : ℝ}

/-- The homogeneous extension `x ↦ G (f (b + ε (x - b))) / ε` of `G ∘ f` from the centre `b`. -/
def homExt (G : (Fin d → ℝ) → ℝ) (f : E → Fin d → ℝ) (b : E) (ε : ℝ) (x : E) : ℝ :=
  G (f (AffineMap.lineMap b x ε)) / ε

/-- **The scale `ε`.** If `G ∘ f` is continuous on the compact convex set `X ∋ b` and
`G (f b) = 0`, the segments from `b` of relative length `ε` stay in `{G ∘ f ≤ 1}`. -/
theorem exists_homExt_eps (hXc : IsCompact X) (hXcv : Convex ℝ X) (hbX : b ∈ X)
    (hG : IsGaugeAt (f b) G) (hGf : ContinuousOn (fun x => G (f x)) X) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ X, G (f (AffineMap.lineMap b x ε)) ≤ 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.1 (hGf b hbX) 1 one_pos
  obtain ⟨R, hR⟩ := hXc.isBounded.subset_closedBall b
  have hR0 : 0 ≤ R := by
    have := hR hbX
    rw [Metric.mem_closedBall, dist_self] at this
    exact this
  set ε := min 1 (r / (R + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hr (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε0, hε1, fun x hx => ?_⟩
  have hy : AffineMap.lineMap b x ε ∈ X := hXcv.lineMap_mem hbX hx ⟨hε0.le, hε1⟩
  have hdist : dist (AffineMap.lineMap b x ε) b < r := by
    rw [dist_lineMap_left, Real.norm_of_nonneg hε0.le]
    have hxb : dist b x ≤ R := by
      have := hR hx
      rw [Metric.mem_closedBall, dist_comm] at this
      exact this
    have h1 : ε * dist b x ≤ r / (R + 1) * R :=
      mul_le_mul (min_le_right _ _) hxb dist_nonneg (div_pos hr (by linarith)).le
    have h2 : r / (R + 1) * R < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have h := hball hy hdist
  rw [hG.apply_centre, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

variable (hG : IsGaugeAt (f b) G)
  (hcone : ∀ x ∈ X, G (f x) ≤ 1 →
    ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t)
include hG hcone

/-- `homExt` agrees with `G ∘ f` on the points mapped into `{G ≤ 1}`. -/
theorem homExt_eq (hε0 : 0 < ε) (hε1 : ε ≤ 1) {x : E} (hx : x ∈ X) (hxG : G (f x) ≤ 1) :
    homExt G f b ε x = G (f x) := by
  rw [homExt, hcone x hx hxG ε ⟨hε0.le, hε1⟩, hG.lineMap _ _ hε0.le]
  field_simp

omit hcone in
theorem homExt_nonneg (hε0 : 0 < ε) (x : E) : 0 ≤ homExt G f b ε x :=
  div_nonneg (hG.nonneg _) hε0.le

/-- **Homogeneity.** For `ε` as in `exists_homExt_eps`, `homExt` is homogeneous along the segments
from `b`. -/
theorem homExt_lineMap (hXcv : Convex ℝ X) (hbX : b ∈ X) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεX : ∀ x ∈ X, G (f (AffineMap.lineMap b x ε)) ≤ 1) {x : E} (hx : x ∈ X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    homExt G f b ε (AffineMap.lineMap b x t) = t * homExt G f b ε x := by
  have hy : AffineMap.lineMap b x ε ∈ X := hXcv.lineMap_mem hbX hx ⟨hε0.le, hε1⟩
  have heq : AffineMap.lineMap b (AffineMap.lineMap b x t) ε =
      AffineMap.lineMap b (AffineMap.lineMap b x ε) t := by
    rw [AffineMap.lineMap_lineMap_right, AffineMap.lineMap_lineMap_right, mul_comm]
  rw [homExt, homExt, heq, hcone _ hy (hεX x hx) t ht, hG.lineMap _ _ ht.1, mul_div_assoc]

/-- **The level sets `{· > 1}` agree.** -/
theorem one_lt_homExt_iff (hXcv : Convex ℝ X) (hbX : b ∈ X) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεX : ∀ x ∈ X, G (f (AffineMap.lineMap b x ε)) ≤ 1)
    (hGf : ContinuousOn (fun x => G (f x)) X) {x : E} (hx : x ∈ X) :
    1 < homExt G f b ε x ↔ 1 < G (f x) := by
  constructor
  · intro h
    by_contra hle
    rw [homExt_eq hG hcone hε0 hε1 hx (not_lt.1 hle)] at h
    exact hle h
  · intro h
    -- the first point of `[b, x]` mapped to `{G = 1}`
    have hseg : MapsTo (fun t : ℝ => AffineMap.lineMap b x t) (Set.Icc 0 1) X :=
      fun t ht => hXcv.lineMap_mem hbX hx ht
    have hφ : ContinuousOn (fun t : ℝ => G (f (AffineMap.lineMap b x t))) (Set.Icc 0 1) :=
      hGf.comp (AffineMap.lineMap_continuous.continuousOn) hseg
    have h0 : G (f (AffineMap.lineMap b x (0 : ℝ))) = 0 := by
      rw [AffineMap.lineMap_apply_zero, hG.apply_centre]
    have h1 : G (f (AffineMap.lineMap b x (1 : ℝ))) = G (f x) := by
      rw [AffineMap.lineMap_apply_one]
    obtain ⟨t₀, ht₀, ht₀1⟩ := intermediate_value_Icc zero_le_one hφ
      (show (1 : ℝ) ∈ Set.Icc _ _ by rw [h0, h1]; exact ⟨zero_le_one, h.le⟩)
    have hz : AffineMap.lineMap b x t₀ ∈ X := hseg ht₀
    have hzG : G (f (AffineMap.lineMap b x t₀)) = 1 := ht₀1
    have hGz := homExt_eq hG hcone hε0 hε1 hz hzG.le
    rw [hzG, homExt_lineMap hG hcone hXcv hbX hε0 hε1 hεX hx ht₀] at hGz
    have ht0 : t₀ ≠ 0 := by
      rintro rfl
      rw [h0] at hzG
      exact zero_ne_one hzG
    have ht1 : t₀ ≠ 1 := by
      rintro rfl
      rw [h1] at hzG
      linarith
    have hlt : t₀ < 1 := lt_of_le_of_ne ht₀.2 ht1
    have hpos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht0)
    by_contra hle
    have := homExt_nonneg hG hε0 x
    nlinarith

/-- **The level sets `{· = 1}` agree.** -/
theorem homExt_eq_one_iff (hXcv : Convex ℝ X) (hbX : b ∈ X) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεX : ∀ x ∈ X, G (f (AffineMap.lineMap b x ε)) ≤ 1)
    (hGf : ContinuousOn (fun x => G (f x)) X) {x : E} (hx : x ∈ X) :
    homExt G f b ε x = 1 ↔ G (f x) = 1 := by
  constructor
  · intro h
    by_cases hle : G (f x) ≤ 1
    · rwa [homExt_eq hG hcone hε0 hε1 hx hle] at h
    · have := (one_lt_homExt_iff hG hcone hXcv hbX hε0 hε1 hεX hGf hx).2 (not_le.1 hle)
      linarith
  · intro h
    rw [homExt_eq hG hcone hε0 hε1 hx h.le, h]

/-- **The level sets `{· ≥ 1}` agree.** -/
theorem one_le_homExt_iff (hXcv : Convex ℝ X) (hbX : b ∈ X) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεX : ∀ x ∈ X, G (f (AffineMap.lineMap b x ε)) ≤ 1)
    (hGf : ContinuousOn (fun x => G (f x)) X) {x : E} (hx : x ∈ X) :
    1 ≤ homExt G f b ε x ↔ 1 ≤ G (f x) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, one_lt_homExt_iff hG hcone hXcv hbX hε0 hε1 hεX hGf hx,
    eq_comm, homExt_eq_one_iff hG hcone hXcv hbX hε0 hε1 hεX hGf hx, eq_comm]

omit hG hcone

/-- `homExt` is PL where `f` and `G` are. -/
theorem isPiecewiseAffineOn_homExt {T : Set E} (hf : TauCeti.IsPiecewiseAffineOn f T)
    (hGpl : TauCeti.IsPiecewiseAffineOn G univ)
    (hmaps : MapsTo (fun x => AffineMap.lineMap b x ε) X T) :
    TauCeti.IsPiecewiseAffineOn (homExt G f b ε) X := by
  have hl : TauCeti.IsPiecewiseAffineOn (fun x => AffineMap.lineMap b x ε) X :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ε • ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ E ((1 - ε) • b)) X).congr fun x _ => by
      simp [AffineMap.lineMap_apply_module, add_comm]
  have hc := hGpl.comp (hf.comp hl hmaps) (mapsTo_univ _ _)
  exact (hc.clm_comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℝ)).congr fun x _ => by
    simp [homExt, div_eq_inv_mul]

end HomExt

/-! ### (c) The faces of `K` as simplices, and the transport by `f` -/

section Face

variable {N d : ℕ}

/-- The vertices `eᵢ`, `i ∈ σ`, of the face `σ` of the standard simplex. -/
def vtx (σ : Finset (Fin (N + 1))) : Finset (Fin (N + 1) → ℝ) :=
  σ.image fun i => (Pi.single i 1 : Fin (N + 1) → ℝ)

theorem single_injective :
    Function.Injective fun i : Fin (N + 1) => (Pi.single i 1 : Fin (N + 1) → ℝ) := by
  intro i j h
  have := congrFun h i
  by_contra hij
  simp [hij] at this

theorem convexHull_vtx (σ : Finset (Fin (N + 1))) :
    convexHull ℝ (vtx σ : Set (Fin (N + 1) → ℝ)) = face σ := by
  rw [face_eq_convexHull, vtx, Finset.coe_image]

theorem affineIndependent_vtx (σ : Finset (Fin (N + 1))) :
    AffineIndependent ℝ ((↑) : vtx σ → Fin (N + 1) → ℝ) := by
  have h : AffineIndependent ℝ fun j : Fin (N + 1) => (Pi.single j 1 : Fin (N + 1) → ℝ) := by
    convert (Pi.basisFun ℝ (Fin (N + 1))).linearIndependent.affineIndependent using 1
    funext j
    simp
  refine h.range.mono ?_
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, rfl⟩

theorem vtx_erase (σ : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    (vtx σ).erase (Pi.single i 1) = vtx (σ.erase i) :=
  (Finset.image_erase single_injective σ i).symm

theorem vtx_sdiff (σ γ : Finset (Fin (N + 1))) : vtx σ \ vtx γ = vtx (σ \ γ) :=
  (Finset.image_sdiff σ γ single_injective).symm

theorem face_erase_subset (σ : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    face (σ.erase i) ⊆ face σ := fun _ hx => ⟨hx.1, hx.2.trans (Finset.erase_subset i σ)⟩

theorem mem_farSet_vtx {σ γ : Finset (Fin (N + 1))} {y : Fin (N + 1) → ℝ} :
    y ∈ farSet (vtx σ) (vtx γ) ↔ ∃ i ∈ γ, y ∈ face (σ.erase i) := by
  constructor
  · intro hy
    obtain ⟨⟨e, he⟩, hye⟩ := mem_iUnion.1 hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact ⟨i, hi, by rwa [vtx_erase, convexHull_vtx] at hye⟩
  · rintro ⟨i, hi, hy⟩
    refine mem_iUnion.2 ⟨⟨Pi.single i 1, Finset.mem_image_of_mem _ hi⟩, ?_⟩
    rwa [vtx_erase, convexHull_vtx]

theorem mem_sideSet_vtx {σ γ : Finset (Fin (N + 1))} {y : Fin (N + 1) → ℝ} :
    y ∈ sideSet (vtx σ) (vtx γ) ↔ ∃ i ∈ σ \ γ, y ∈ face (σ.erase i) := by
  constructor
  · intro hy
    obtain ⟨⟨e, he⟩, hye⟩ := mem_iUnion.1 hy
    rw [vtx_sdiff] at he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact ⟨i, hi, by rwa [vtx_erase, convexHull_vtx] at hye⟩
  · rintro ⟨i, hi, hy⟩
    refine mem_iUnion.2 ⟨⟨Pi.single i 1, ?_⟩, ?_⟩
    · rw [vtx_sdiff]; exact Finset.mem_image_of_mem _ hi
    · rwa [vtx_erase, convexHull_vtx]

/-- The carrier `{i ∈ σ | b i ≠ 0}` of a point `b` of `face σ`. -/
def carrier (σ : Finset (Fin (N + 1))) (b : Fin (N + 1) → ℝ) : Finset (Fin (N + 1)) :=
  σ.filter fun i => b i ≠ 0

/-- A point of `face σ` is a centre of the face spanned by its carrier. -/
theorem isCentre_carrier {σ : Finset (Fin (N + 1))} {b : Fin (N + 1) → ℝ} (hb : b ∈ face σ) :
    IsCentre (vtx (carrier σ b)) b fun y => ∑ i, y i * b i := by
  have hβ : ∀ i : Fin (N + 1), ∑ j, (Pi.single i 1 : Fin (N + 1) → ℝ) j * b j = b i := by
    intro i
    simp [Pi.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    simp only [hβ]
    exact lt_of_le_of_ne (hb.1.1 i) (Ne.symm (Finset.mem_filter.1 hi).2)
  · rw [vtx, Finset.sum_image fun i _ j _ h => single_injective h]
    simp only [hβ, carrier]
    rw [Finset.sum_filter_ne_zero]
    exact sum_face hb
  · rw [vtx, Finset.sum_image fun i _ j _ h => single_injective h]
    simp only [hβ, carrier]
    rw [Finset.sum_filter_of_ne fun i _ h => by
      intro h0; rw [h0, zero_smul] at h; exact h rfl]
    exact sum_smul_single_eq fun v hv => zero_of_mem_face hb hv

/-- **(c) Lemma 4 for the outer part of a face of `K`, in the image.** Let `f` be PL and injective
on `face σ`, `b ∈ face σ`, `G` a PL gauge about `f b`, `f` radial on the segments from `b` to the
points mapped into `N = {G ≤ 1}`, and `f` map the facets of `σ` opposite the carrier of `b` outside
`N`. Let `X ⊆ f(face σ) ∩ {G ≥ 1}` be a nonempty compact polyhedron of dimension `≤ k`, with
`2k + 2 ≤ #{i ∈ σ | b i = 0}`. Then `X` lies in a collapsible compact polyhedron
`C ⊆ f(face σ) ∩ {G ≥ 1}` of dimension `≤ k + 1` that meets `∂N = {G = 1}` and the images of all
facets of `σ` only in `X`. -/
theorem exists_trace_face {σ : Finset (Fin (N + 1))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hfpl : TauCeti.IsPiecewiseAffineOn f (face σ)) (hinj : InjOn f (face σ))
    {b : Fin (N + 1) → ℝ} (hbσ : b ∈ face σ) {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt (f b) G)
    (hGpl : TauCeti.IsPiecewiseAffineOn G univ)
    (hcone : ∀ x ∈ face σ, G (f x) ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t)
    (hfar : ∀ i ∈ σ, b i ≠ 0 → ∀ y ∈ face (σ.erase i), 1 < G (f y)) {k : ℤ}
    {X : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 2 ≤ #(σ.filter fun i => b i = 0))
    (hXB : X ⊆ f '' face σ ∩ {z | 1 ≤ G z}) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ C ⊆ f '' face σ ∩ {z | 1 ≤ G z} ∧
      C ∩ ({z | G z = 1} ∪ ⋃ i ∈ σ, f '' face (σ.erase i)) ⊆ X := by
  classical
  set γ := carrier σ b with hγ_def
  have hσc : face σ = convexHull ℝ (vtx σ : Set (Fin (N + 1) → ℝ)) := (convexHull_vtx σ).symm
  have hσcv : Convex ℝ (face σ) := hσc ▸ convex_convexHull ℝ _
  have hσp : IsCompactPolyhedron (face σ) := hσc ▸ isCompactPolyhedron_convexHull_finset _
  have hGf : ContinuousOn (fun x => G (f x)) (face σ) :=
    hGpl.continuousOn.comp hfpl.continuousOn (mapsTo_univ _ _)
  obtain ⟨ε, hε0, hε1, hεX⟩ := exists_homExt_eps hσp.isCompact hσcv hbσ hG hGf
  set Gf := homExt G f b ε with hGf_def
  have hmemσ : ∀ {x}, x ∈ convexHull ℝ (vtx σ : Set (Fin (N + 1) → ℝ)) → x ∈ face σ :=
    fun hx => by rwa [convexHull_vtx] at hx
  have hlev : ∀ x ∈ face σ, 1 ≤ Gf x ↔ 1 ≤ G (f x) := fun x hx =>
    one_le_homExt_iff hG hcone hσcv hbσ hε0 hε1 hεX hGf hx
  have hlev1 : ∀ x ∈ face σ, Gf x = 1 ↔ G (f x) = 1 := fun x hx =>
    homExt_eq_one_iff hG hcone hσcv hbσ hε0 hε1 hεX hGf hx
  -- `k ≥ 0`, so the link part of `σ` is nonempty
  have hk0 : 0 ≤ k := by
    obtain ⟨z, hz⟩ := hXne
    obtain ⟨n, P, hSP, hP⟩ := hXk
    obtain ⟨i, -⟩ := mem_iUnion.1 (hSP hz)
    exact le_trans (Int.natCast_nonneg _) (hP i)
  have hsd : σ \ γ = σ.filter fun i => b i = 0 := by
    rw [hγ_def, carrier, ← Finset.filter_not]
    simp
  have hA : (vtx σ \ vtx γ).Nonempty := by
    rw [vtx_sdiff, vtx, Finset.image_nonempty, hsd, ← Finset.card_pos]
    omega
  have hcard : #(vtx σ \ vtx γ) = #(σ.filter fun i => b i = 0) := by
    rw [vtx_sdiff, vtx, Finset.card_image_of_injective _ single_injective, hsd]
  -- the PL inverse of `f` on `face σ`
  have hhPL : TauCeti.IsPLOn f (face σ) := hfpl.isPLOn
  let Φe := PLEquiv.ofInjOn' hσp hhPL hinj (rfl : f '' face σ = f '' face σ)
  obtain ⟨-, g, -, hg, -, hge⟩ := Φe.exists_maps
  have hgM : ∀ y ∈ f '' face σ, g y ∈ face σ ∧ f (g y) = y := fun y hy => by
    have h1 := hge ⟨y, hy⟩
    refine ⟨h1 ▸ (Φe.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
    rw [h1]
    have h2 := PLEquiv.ofInjOn'_apply hσp hhPL hinj rfl (Φe.toHomeomorph.symm ⟨y, hy⟩)
    rw [← h2]
    simp [Φe]
  have hXhM : X ⊆ f '' face σ := fun z hz => (hXB hz).1
  have hgPA : TauCeti.IsPiecewiseAffineOn g (f '' face σ) :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hσp.isCompact.image_of_continuousOn hhPL.continuousOn)
  set XD := g '' X with hXD_def
  have hXD : XD ⊆ face σ := by rintro _ ⟨x, hx, rfl⟩; exact (hgM x (hXhM hx)).1
  have hfXD : f '' XD = X := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [(hgM x (hXhM hx)).2]
      exact hx
    · intro hz
      exact ⟨g z, ⟨z, hz, rfl⟩, (hgM z (hXhM hz)).2⟩
  have hXDp : IsCompactPolyhedron XD := hXp.image (hg.mono hXhM)
  have hXDk : DimLE XD k := DimLE.image_of_isPiecewiseAffineOn hgPA hXk hXhM
  have hXDB : XD ⊆ convexHull ℝ (vtx σ : Set (Fin (N + 1) → ℝ)) ∩ {x | 1 ≤ Gf x} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hgM z (hXhM hz)
    refine ⟨by rw [convexHull_vtx]; exact h1, (hlev _ h1).2 ?_⟩
    rw [h2]
    exact (hXB hz).2
  -- Lemma 4 in the domain
  obtain ⟨C, ⟨x₀, hcol⟩, hCp, hCk, hXC, hCB, hCbd⟩ := exists_trace_far (affineIndependent_vtx σ)
    (isCentre_carrier hbσ) (Finset.image_subset_image (Finset.filter_subset _ σ)) hA
    (Gf := Gf) (by
      rw [convexHull_vtx]
      exact isPiecewiseAffineOn_homExt hfpl hGpl fun x hx =>
        hσcv.lineMap_mem hbσ hx ⟨hε0.le, hε1⟩)
    (fun x hx t ht => homExt_lineMap hG hcone hσcv hbσ hε0 hε1 hεX (hmemσ hx) ht)
    (fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_farSet_vtx.1 hy
      obtain ⟨hiσ, hbi⟩ := Finset.mem_filter.1 hi
      exact (one_lt_homExt_iff hG hcone hσcv hbσ hε0 hε1 hεX hGf
        (face_erase_subset σ i hyi)).2 (hfar i hiσ hbi y hyi))
    hXDp (hXne.image g) hXDk (hcard ▸ hk) hXDB
  -- the transport by `f`
  have hCσ : C ⊆ face σ := fun x hx => hmemσ (hCB hx).1
  refine ⟨f '' C, ⟨f x₀, ?_⟩, hCp.image (hhPL.mono hCσ),
    DimLE.image_of_isPiecewiseAffineOn hfpl hCk hCσ, ?_, ?_, ?_⟩
  · have := hcol.image isCompact_singleton (hfpl.mono hCσ) (hinj.mono hCσ)
    rwa [Set.image_singleton] at this
  · rw [← hfXD]; exact Set.image_mono hXC
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, hCσ hc, rfl⟩, (hlev c (hCσ hc)).1 (hCB hc).2⟩
  · rintro _ ⟨⟨c, hc, rfl⟩, hz⟩
    have hcσ := hCσ hc
    suffices hcX : c ∈ XD by rw [← hfXD]; exact ⟨c, hcX, rfl⟩
    refine hCbd ⟨hc, ?_⟩
    rcases hz with hz | hz
    · exact Or.inl (Or.inl ((hlev1 c hcσ).2 hz))
    · obtain ⟨i, hi, y, hy, hyc⟩ := mem_iUnion₂.1 hz
      obtain rfl : c = y := hinj hcσ (face_erase_subset σ i hy) hyc.symm
      by_cases hbi : b i ≠ 0
      · exact Or.inl (Or.inr (mem_farSet_vtx.2 ⟨i, Finset.mem_filter.2 ⟨hi, hbi⟩, hy⟩))
      · exact Or.inr (mem_sideSet_vtx.2
          ⟨i, Finset.mem_sdiff.2 ⟨hi, fun h => hbi (Finset.mem_filter.1 h).2⟩, hy⟩)

end Face

/-! ### Weber's slice of a face -/

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial projection `b + (x - b) / Gf x` onto the level set `{Gf = 1}`. -/
def radProj (Gf : E → ℝ) (b x : E) : E := AffineMap.lineMap b x (Gf x)⁻¹

/-- **Weber's slice** of `T` (a face of `K`) through `Λ` (its link part `T ∩ f⁻¹ S`): the union
of the rays in `T` from the centre `b` through `Λ`, for a function `Gf` homogeneous about `b`
whose level set `{Gf = 1}` is `T ∩ f⁻¹ ∂N`. -/
def weberSlice (T : Set E) (b : E) (Gf : E → ℝ) (Λ : Set E) : Set E :=
  {x | x ∈ T ∧ (x = b ∨ radProj Gf b x ∈ Λ)}

variable {T Λ : Set E} {b : E} {Gf : E → ℝ}
  (hT : Convex ℝ T) (hbT : b ∈ T)
  (hhom : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
include hT hbT hhom

omit hT in
theorem apply_centre_of_hom : Gf b = 0 := by
  have := hhom b hbT 0 ⟨le_rfl, zero_le_one⟩
  rwa [AffineMap.lineMap_apply_zero, zero_mul] at this

omit hT in
/-- **The slice meets the level set `{Gf = 1}` only in `Λ`.** -/
theorem mem_of_mem_weberSlice {x : E} (hx : x ∈ weberSlice T b Gf Λ) (hx1 : Gf x = 1) : x ∈ Λ := by
  rcases hx.2 with rfl | h
  · rw [apply_centre_of_hom hbT hhom] at hx1
    exact absurd hx1 zero_ne_one
  · rwa [radProj, hx1, inv_one, AffineMap.lineMap_apply_one] at h

omit hT hbT hhom in
/-- The link part lies in the slice. -/
theorem subset_weberSlice (hΛ : Λ ⊆ T ∩ {x | Gf x = 1}) : Λ ⊆ weberSlice T b Gf Λ := by
  intro x hx
  refine ⟨(hΛ hx).1, Or.inr ?_⟩
  rwa [radProj, (hΛ hx).2, inv_one, AffineMap.lineMap_apply_one]

/-- **The slice is a cone from `b`.** -/
theorem lineMap_mem_weberSlice (hpos : ∀ x ∈ T, x ≠ b → 0 < Gf x) {x : E}
    (hx : x ∈ weberSlice T b Gf Λ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    AffineMap.lineMap b x t ∈ weberSlice T b Gf Λ := by
  refine ⟨hT.lineMap_mem hbT hx.1 ⟨ht.1.le, ht.2⟩, ?_⟩
  rcases hx.2 with rfl | h
  · left; exact AffineMap.lineMap_same_apply _ _
  · by_cases hxb : x = b
    · left; rw [hxb]; exact AffineMap.lineMap_same_apply _ _
    right
    have hG := hpos x hx.1 hxb
    have ht0 := ht.1.ne'
    have heq : t⁻¹ * (Gf x)⁻¹ * t = (Gf x)⁻¹ := by field_simp
    rw [radProj, hhom x hx.1 t ⟨ht.1.le, ht.2⟩, AffineMap.lineMap_lineMap_right, mul_inv, heq]
    exact h

omit hT hbT hhom

/-- **The slice meets `∂N` inside the link sphere** (in the image): if `{Gf = 1}` is
`T ∩ f⁻¹ {G = 1}` and `Λ = T ∩ f⁻¹ S`, then `f(slice) ∩ {G = 1} ⊆ S`. -/
theorem image_weberSlice_inter_subset {d : ℕ} {f : E → Fin d → ℝ} {G : (Fin d → ℝ) → ℝ}
    {S : Set (Fin d → ℝ)} (hbT : b ∈ T)
    (hhom : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hlev : ∀ x ∈ T, Gf x = 1 ↔ G (f x) = 1) :
    f '' weberSlice T b Gf {x | x ∈ T ∧ f x ∈ S} ∩ {z | G z = 1} ⊆ S := by
  rintro _ ⟨⟨x, hx, rfl⟩, hz⟩
  exact (mem_of_mem_weberSlice hbT hhom hx ((hlev x hx.1).2 hz)).2

end Slice

end TopComb.HW
