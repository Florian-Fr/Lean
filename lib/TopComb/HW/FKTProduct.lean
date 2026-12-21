module

public import TopComb.HW.FKTWeberGP
public import TopComb.MW.PLB.GenPos

@[expose] public section

/-!
# Step B of Weber's theorem: the traces `C₁`, `C₂` as products along the collar of `∂N` (W4)

The relative sublevel balls of `PLTop/RelRegNbhd.lean` need the zero set to be a product along
the lines of a two-sided collar of `∂N`. The traces of
Lemma 4 built in `HW/FKTFace.lean` (`C₂`, in `f(B₂ᵖ)`) and `HW/FKTSliceWeber.lean` (`C₁`, in
`f(τ₂)`) are cones in charts, not products. Here they are rebuilt as a **collar cylinder plus a
trace beyond the collar**: `C = κ (A × [0,1]) ∪ C'`, where `κ` is the collar of
`eventually_weberCollar`, `A ⊆ ∂N` is a given base (Weber's `X ∩ ∂N`, or any compact polyhedron
in the face on `∂N` over which the double set is a product), and `C'` is the trace (Lemma 4) of
the part beyond the top `{G = (1-θ)⁻¹}` of the collar, for the rescaled gauge
`G' = G / (1-θ)⁻¹ = Φ.gauge (λ (1-θ)⁻¹) (δ (1-θ)⁻¹)` (`TubeFrame.gauge_div`).

* `dimLE_prod_Icc`, `dimLE_prod_singleton`: dimensions of cylinders and levels.
* `cylCap`, `cylCap_props`, `dimLE_cylCap`: for a two-sided collar `(κ, ρ, g)` of `L`, a base
  `A ⊆ L` and a cap `C' ⊆ {g ≥ 1}` meeting the top `{g = 1}` in `κ (A × 1)`: the union
  `κ (A × [0,1]) ∪ C'` collapses whenever `C'` does, meets each collar line `κ (y × [0,1])`
  entirely or not at all (according as `y ∈ A`), and meets `L` in `A`.
* `exists_trace_face_product`: **Weber's `C₂` in product form** (`f(B₂ᵖ)`, face `σ`).
* `exists_radial_slice`, `slice_rescale_subset`, `slice_subset_rescale`, `projR_mem_slice`: the
  outer part of Weber's slice is radial in the collar region, and its part beyond the top of the
  collar is the outer slice for the rescaled gauge.
* `exists_trace_slice_product`: **Weber's `C₁` in product form** (`f(τ₂)`, face `τ`).
-/

noncomputable section

open Set Finset Module Metric Geometry

namespace TopComb.HW

/-! ### Dimensions of cylinders -/

section Cyl

variable {s : ℕ}

/-- A cylinder over a set of dimension `≤ k` has dimension `≤ k + 1`. -/
theorem dimLE_prod_Icc {A : Set (Fin s → ℝ)} {k : ℤ} (h : DimLE A k) (u v : ℝ) :
    DimLE (A ×ˢ Icc u v) (k + 1) := by
  have h1 := MW.L4.GP.dimLE_prod h (univ : Set (Fin 1 → ℝ))
  let φ : (Fin s → ℝ) × (Fin 1 → ℝ) →ᵃ[ℝ] (Fin s → ℝ) × ℝ :=
    (LinearMap.prodMap LinearMap.id
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)).toAffineMap
  refine (h1.image φ).mono ?_ (by norm_num)
  rintro ⟨y, t⟩ ⟨hy, -⟩
  exact ⟨(y, fun _ => t), ⟨hy, mem_univ _⟩, by simp [φ]⟩

/-- A level of a cylinder has the dimension of its base. -/
theorem dimLE_prod_singleton {A : Set (Fin s → ℝ)} {k : ℤ} (h : DimLE A k) (t : ℝ) :
    DimLE (A ×ˢ ({t} : Set ℝ)) k := by
  let φ : (Fin s → ℝ) →ᵃ[ℝ] (Fin s → ℝ) × ℝ :=
    ⟨fun y => (y, t), LinearMap.inl ℝ (Fin s → ℝ) ℝ, fun p v => by simp⟩
  refine (h.image φ).mono ?_ le_rfl
  rintro ⟨y, u⟩ ⟨hy, hu⟩
  rw [mem_singleton_iff] at hu
  subst hu
  exact ⟨y, hy, rfl⟩

theorem isCompactPolyhedron_singleton_real (t : ℝ) : IsCompactPolyhedron ({t} : Set ℝ) := by
  simpa using UKCollar.isCompactPolyhedron_Icc t t

/-- **A cylinder in a collar with a cap above it.** -/
def cylCap (κ : (Fin s → ℝ) × ℝ → Fin s → ℝ) (A C' : Set (Fin s → ℝ)) : Set (Fin s → ℝ) :=
  κ '' (A ×ˢ Icc (0 : ℝ) 1) ∪ C'

variable {Q L : Set (Fin s → ℝ)} {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ}
  {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ} {g : (Fin s → ℝ) → ℝ}

/-- **The cylinder with a cap.** Let `(κ, ρ, g)` be a two-sided collar of `L` in `Q`, `A ⊆ L` a
compact polyhedron, and `C' ⊆ Q ∩ {g ≥ 1}` with `C' ∩ {g = 1} = κ (A × 1)`. Then
`κ (A × [0,1]) ∪ C'` collapses to a point whenever `C'` does, is a compact polyhedron whenever
`C'` is, lies in `Q ∩ {g ≥ 0}`, contains the collar segment `κ (y × [0,1])` for `y ∈ A` and
misses it for `y ∈ L ∖ A`, and meets `L` in `A`. -/
theorem cylCap_props (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) {A C' : Set (Fin s → ℝ)}
    (hA : IsCompactPolyhedron A) (hAL : A ⊆ L) (hC'Q : C' ⊆ Q) (hC'g : ∀ x ∈ C', 1 ≤ g x)
    (hC'top : ∀ x ∈ C', g x = 1 → x ∈ κ '' (A ×ˢ {(1 : ℝ)}))
    (htop : κ '' (A ×ˢ {(1 : ℝ)}) ⊆ C') :
    (∀ z, Collapses C' {z} → Collapses (cylCap κ A C') {z}) ∧
      (IsCompactPolyhedron C' → IsCompactPolyhedron (cylCap κ A C')) ∧
      cylCap κ A C' ⊆ Q ∧ (∀ x ∈ cylCap κ A C', 0 ≤ g x) ∧
      (∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ cylCap κ A C' ↔ y ∈ A)) ∧
      cylCap κ A C' ∩ L = A := by
  have hAI : A ×ˢ Icc (0 : ℝ) 1 ⊆ L ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨hAL hp.1, by linarith [hp.2.1], hp.2.2⟩
  have hinj : InjOn κ (L ×ˢ Icc (-1 : ℝ) 1) := fun p hp q hq h => by
    rw [← hc.ρκ p hp, ← hc.ρκ q hq, h]
  have hmem : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ cylCap κ A C' ↔ y ∈ A) := by
    intro y hy t ht
    have hyt : (y, t) ∈ L ×ˢ Icc (-1 : ℝ) 1 := ⟨hy, by linarith [ht.1], ht.2⟩
    constructor
    · rintro (⟨q, hq, hqe⟩ | hC)
      · have := hinj (hAI hq) hyt hqe
        subst this; exact hq.1
      · have hg := hC'g _ hC
        rw [hc.gκ _ hyt] at hg
        have ht1 : t = 1 := le_antisymm ht.2 hg
        obtain ⟨q, hq, hqe⟩ := hC'top _ hC (by rw [hc.gκ _ hyt, ht1])
        have hq2 : q.2 = 1 := hq.2
        have hq' : q ∈ L ×ˢ Icc (-1 : ℝ) 1 := ⟨hAL hq.1, by rw [hq2]; norm_num, by rw [hq2]⟩
        have := hinj hq' hyt hqe
        subst this; exact hq.1
    · intro hyA
      exact Or.inl ⟨(y, t), ⟨hyA, ht⟩, rfl⟩
  refine ⟨fun z hz => ?_, fun hC'p => ?_, ?_, ?_, hmem, ?_⟩
  · -- the cylinder collapses onto its top, then the union onto the cap
    have hcyl := MW.LinearFrame.LML.collapses_prod_interval hA (show (-1 : ℝ) < 0 by norm_num)
    have hGmaps : MapsTo (fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2)) (A ×ˢ Set.Icc (-1 : ℝ) 0)
        (L ×ˢ Icc (-1 : ℝ) 1) := by
      rintro ⟨y, t⟩ ⟨hy, ht0, ht1⟩
      exact ⟨hAL hy, by simp only; linarith, by simp only; linarith⟩
    have hlin : TauCeti.IsPiecewiseAffineOn (fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2))
        (A ×ˢ Set.Icc (-1 : ℝ) 0) :=
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (((ContinuousLinearMap.fst ℝ (Fin s → ℝ) ℝ).prod
          (-ContinuousLinearMap.snd ℝ (Fin s → ℝ) ℝ)).toContinuousAffineMap) _).congr
        fun p _ => by simp
    have hGpl := hc.plκ.comp hlin hGmaps
    have hGinj : InjOn (κ ∘ fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2)) (A ×ˢ Set.Icc (-1 : ℝ) 0) := by
      rintro ⟨y, t⟩ hp ⟨y', t'⟩ hp' h
      have h3 := hinj (hGmaps hp) (hGmaps hp') h
      simp only [Prod.mk.injEq, neg_inj] at h3
      rw [h3.1, h3.2]
    have hcol' := hcyl.image_of_isPLOn (hA.isCompact.prod isCompact_singleton) hGpl.isPLOn
      hGinj
    have e1 : (κ ∘ fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2)) '' (A ×ˢ Set.Icc (-1 : ℝ) 0) =
        κ '' (A ×ˢ Icc (0 : ℝ) 1) := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, rfl⟩
        exact ⟨(y, -t), ⟨hy, by simp only; linarith, by simp only; linarith⟩, rfl⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, rfl⟩
        exact ⟨(y, -t), ⟨hy, by linarith, by linarith⟩, by simp⟩
    have e2 : (κ ∘ fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2)) '' (A ×ˢ {(-1 : ℝ)}) =
        κ '' (A ×ˢ {(1 : ℝ)}) := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
        rw [mem_singleton_iff] at ht
        subst ht
        exact ⟨(y, 1), ⟨hy, rfl⟩, by simp⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
        rw [mem_singleton_iff] at ht
        subst ht
        exact ⟨(y, -1), ⟨hy, rfl⟩, by simp⟩
    rw [e1, e2] at hcol'
    have hC'c : IsClosed C' := (isCompactPolyhedron_of_collapses_point hz).isClosed
    have h1 := hcol'.union_right hC'c (by
      rintro x ⟨hxC, ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, rfl⟩⟩
      have hg := hC'g _ hxC
      rw [hc.gκ _ ⟨hAL hy, by linarith, ht2⟩] at hg
      have ht : t = 1 := le_antisymm ht2 hg
      subst ht
      exact ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩)
    rw [union_eq_right.2 htop] at h1
    exact h1.trans hz
  · exact ((UKCollar.isCompactPolyhedron_prod hA (UKCollar.isCompactPolyhedron_Icc 0 1)).image
      (hc.plκ.mono hAI).isPLOn).union hC'p
  · rintro _ (⟨p, hp, rfl⟩ | hx)
    · exact hc.mapsTo (hAI hp)
    · exact hC'Q hx
  · rintro _ (⟨p, hp, rfl⟩ | hx)
    · rw [hc.gκ _ (hAI hp)]; exact hp.2.1
    · linarith [hC'g _ hx]
  · ext x
    constructor
    · rintro ⟨hxC, hxL⟩
      refine (hmem x hxL 0 ⟨le_rfl, zero_le_one⟩).1 ?_
      rwa [hc.zero x hxL]
    · intro hxA
      have := (hmem x (hAL hxA) 0 ⟨le_rfl, zero_le_one⟩).2 hxA
      rw [hc.zero x (hAL hxA)] at this
      exact ⟨this, hAL hxA⟩

/-- The cylinder with a cap has dimension `≤ k + 1` if the base has dimension `≤ k` and the cap
dimension `≤ k + 1`. -/
theorem dimLE_cylCap (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) {A C' : Set (Fin s → ℝ)}
    (hAL : A ⊆ L) {k : ℤ} (hAk : DimLE A k) (hC'k : DimLE C' (k + 1)) :
    DimLE (cylCap κ A C') (k + 1) :=
  (DimLE.image_of_isPiecewiseAffineOn hc.plκ (dimLE_prod_Icc hAk 0 1) fun p hp =>
    ⟨hAL hp.1, by linarith [hp.2.1], hp.2.2⟩).union hC'k

end Cyl

/-! ### The outer slice in the collar region -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
  {T : Set E} {b : E} {f : E → Fin d → ℝ} {G : (Fin d → ℝ) → ℝ} {B : ℝ}

theorem lineMap_lineMap_left' {V : Type*} [AddCommGroup V] [Module ℝ V] (p q : V) (u s : ℝ) :
    AffineMap.lineMap p (AffineMap.lineMap p q u) s = AffineMap.lineMap p q (u * s) := by
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul, mul_comm]

/-- **Radial extension.** Let `f` be radial on the segments from `b` in `T` to the points with
`G ∘ f ≤ B` (`B ≥ 1`), each of which lies on such a segment ending in `{G ∘ f = B}`. Then every
point `z ∈ T` with `G (f z) = 1` extends along its ray: for `1 ≤ s ≤ B` some `x ∈ T` has
`f x = c + s (f z - c)`, `G (f x) = s` and `z` on `[b, x]` at parameter `s⁻¹`. -/
theorem exists_radial_point (hG : IsGaugeAt (f b) G) (hB : 1 ≤ B)
    (hseg : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap b x t ∈ T)
    (hrad : ∀ x ∈ T, G (f x) ≤ B → ∀ t ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t)
    (hext : ∀ x ∈ T, G (f x) ≤ B → x ≠ b →
      ∃ y ∈ T, G (f y) = B ∧ ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y t)
    {z : E} (hzT : z ∈ T) (hz1 : G (f z) = 1) {s : ℝ} (hs1 : 1 ≤ s) (hsB : s ≤ B) :
    ∃ x ∈ T, f x = AffineMap.lineMap (f b) (f z) s ∧ AffineMap.lineMap b x s⁻¹ = z ∧
      G (f x) = s := by
  have hB0 : 0 < B := by linarith
  have hs0 : 0 < s := by linarith
  have hzb : z ≠ b := by rintro rfl; rw [hG.apply_centre] at hz1; exact zero_ne_one hz1
  obtain ⟨y, hyT, hyB, t₀, ht₀, rfl⟩ := hext z hzT (by rw [hz1]; exact hB) hzb
  have hfz := hrad y hyT hyB.le t₀ ⟨ht₀.1.le, ht₀.2⟩
  have ht₀B : t₀ = B⁻¹ := by
    have := hG.lineMap (f y) t₀ ht₀.1.le
    rw [← hfz, hz1, hyB] at this
    field_simp
    linarith
  subst ht₀B
  have hsB' : s / B ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hB0).2 hsB⟩
  refine ⟨AffineMap.lineMap b y (s / B), hseg y hyT _ hsB', ?_, ?_, ?_⟩
  · rw [hrad y hyT hyB.le _ hsB', hfz, lineMap_lineMap_left']
    congr 1
    field_simp
  · rw [lineMap_lineMap_left']
    congr 1
    field_simp
  · rw [hrad y hyT hyB.le _ hsB', hG.lineMap _ _ hsB'.1, hyB]
    field_simp

end Radial

namespace TubeFrame

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ}
  (Φ : TubeFrame a m)

/-- Scaling about the barycentre moves the link sphere. -/
theorem lineMap_mem_link {δ s : ℝ} (hs : 0 ≤ s) {z : Fin d → ℝ} (hz : z ∈ Φ.link δ) :
    AffineMap.lineMap (vcentre a) z s ∈ Φ.link (s * δ) :=
  ⟨fun i => by rw [Φ.μ_lineMap, hz.1 i, sub_self, mul_zero, add_zero], by
    rw [Φ.ω_lineMap, norm_smul, Real.norm_of_nonneg hs, hz.2]⟩

end TubeFrame

section SliceRescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
  {T : Set E} {b : E} {f : E → Fin d → ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m) {lam δ B : ℝ}

/-- The radial hypotheses of `exists_radial_point` for Weber's gauge `G = Φ.gauge λ δ` and
`B ≥ 1`, as given by `exists_tube_nbhd` at the scale `(λ B, δ B)`. -/
structure SliceRadial (T : Set E) (b : E) (f : E → Fin d → ℝ) (lam δ B : ℝ) : Prop where
  centre : f b = vcentre a
  hB : 1 ≤ B
  hδ : 0 < δ
  hlam : 0 < lam
  seg : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap b x t ∈ T
  rad : ∀ x ∈ T, Φ.gauge lam δ (f x) ≤ B → ∀ t ∈ Icc (0 : ℝ) 1,
    f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t
  ext : ∀ x ∈ T, Φ.gauge lam δ (f x) ≤ B → x ≠ b →
    ∃ y ∈ T, Φ.gauge lam δ (f y) = B ∧ ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y t

variable {Φ}

theorem SliceRadial.gauge (h : SliceRadial Φ T b f lam δ B) : IsGaugeAt (f b) (Φ.gauge lam δ) := by
  rw [h.centre]; exact Φ.isGaugeAt h.hlam h.hδ

theorem SliceRadial.gauge' (_h : SliceRadial Φ T b f lam δ B) (y : Fin d → ℝ) :
    Φ.gauge (lam * B) (δ * B) y = Φ.gauge lam δ y / B :=
  (Φ.gauge_div lam δ B y).symm

/-- **The outer slice is radial in the collar region**: the ray points `c + s (f z - c)`,
`z` in the link part, `1 ≤ s ≤ B`, lie in the image of the outer slice. -/
theorem SliceRadial.mem_slice (h : SliceRadial Φ T b f lam δ B) {z : E}
    (hz : z ∈ {x | x ∈ T ∧ f x ∈ Φ.link δ}) {s : ℝ} (hs1 : 1 ≤ s) (hsB : s ≤ B) :
    AffineMap.lineMap (f b) (f z) s ∈
      f '' outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link δ} (fun x => Φ.gauge lam δ (f x)) := by
  obtain ⟨x, hxT, hfx, hxz, hGx⟩ := exists_radial_point h.gauge h.hB h.seg h.rad h.ext hz.1
    (Φ.gauge_of_mem_link h.hδ hz.2) hs1 hsB
  refine ⟨x, ⟨hxT, by show 1 ≤ Φ.gauge lam δ (f x); rw [hGx]; exact hs1, s⁻¹,
    ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hs1⟩, by rw [hxz]; exact hz⟩, hfx⟩

/-- The ray points at the top `s = B` lie in the image of the outer slice for the rescaled gauge
`Φ.gauge (λ B) (δ B)`, through the link part at `δ B`. -/
theorem SliceRadial.mem_slice_top (h : SliceRadial Φ T b f lam δ B) {z : E}
    (hz : z ∈ {x | x ∈ T ∧ f x ∈ Φ.link δ}) :
    AffineMap.lineMap (f b) (f z) B ∈ f '' outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link (δ * B)}
      (fun x => Φ.gauge (lam * B) (δ * B) (f x)) := by
  have hB0 : 0 < B := by linarith [h.hB]
  obtain ⟨x, hxT, hfx, -, hGx⟩ := exists_radial_point h.gauge h.hB h.seg h.rad h.ext hz.1
    (Φ.gauge_of_mem_link h.hδ hz.2) h.hB le_rfl
  have hxΛ : f x ∈ Φ.link (δ * B) := by
    rw [hfx, h.centre, mul_comm]; exact Φ.lineMap_mem_link hB0.le hz.2
  refine ⟨x, ⟨hxT, ?_, 1, ⟨one_pos, le_rfl⟩, by rw [AffineMap.lineMap_apply_one]; exact ⟨hxT, hxΛ⟩⟩,
    hfx⟩
  show 1 ≤ Φ.gauge (lam * B) (δ * B) (f x)
  rw [h.gauge', hGx, div_self hB0.ne']

/-- **The outer slice for the rescaled gauge lies in the outer slice.** -/
theorem SliceRadial.slice_rescale_subset (h : SliceRadial Φ T b f lam δ B) :
    outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link (δ * B)}
        (fun x => Φ.gauge (lam * B) (δ * B) (f x)) ⊆
      outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link δ} (fun x => Φ.gauge lam δ (f x)) := by
  have hB0 : 0 < B := by linarith [h.hB]
  rintro x ⟨hxT, hx1, t, ht, hz⟩
  have hGB : B ≤ Φ.gauge lam δ (f x) := by
    have := hx1; simp only at this; rw [h.gauge', le_div_iff₀ hB0, one_mul] at this; exact this
  have hz1 : Φ.gauge lam δ (f (AffineMap.lineMap b x t)) = B := by
    have := Φ.gauge_of_mem_link (lam := lam * B) (mul_pos h.hδ hB0) hz.2
    rw [h.gauge', div_eq_one_iff_eq hB0.ne'] at this
    exact this
  have hBinv : B⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 hB0.le, inv_le_one_of_one_le₀ h.hB⟩
  have hf' := h.rad _ hz.1 hz1.le B⁻¹ hBinv
  refine ⟨hxT, h.hB.trans hGB, t * B⁻¹, ⟨mul_pos ht.1 (inv_pos.2 hB0), ?_⟩, ?_⟩
  · calc t * B⁻¹ ≤ 1 * 1 := mul_le_mul ht.2 hBinv.2 hBinv.1 zero_le_one
      _ = 1 := one_mul 1
  · rw [← lineMap_lineMap_left']
    refine ⟨h.seg _ hz.1 _ hBinv, ?_⟩
    rw [hf', h.centre]
    have := Φ.lineMap_mem_link (inv_nonneg.2 hB0.le) hz.2
    rwa [← mul_assoc, mul_comm B⁻¹ δ, mul_assoc, inv_mul_cancel₀ hB0.ne', mul_one]
      at this

/-- **The part of the outer slice beyond the top of the collar is the outer slice for the
rescaled gauge.** -/
theorem SliceRadial.subset_slice_rescale (h : SliceRadial Φ T b f lam δ B) {x : E}
    (hx : x ∈ outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link δ} (fun x => Φ.gauge lam δ (f x)))
    (hxB : B ≤ Φ.gauge lam δ (f x)) :
    x ∈ outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link (δ * B)}
      (fun x => Φ.gauge (lam * B) (δ * B) (f x)) := by
  have hB0 : 0 < B := by linarith [h.hB]
  obtain ⟨hxT, -, t, ht, hz⟩ := hx
  obtain ⟨x', hx'T, hfx', hx'z, hGx'⟩ := exists_radial_point h.gauge h.hB h.seg h.rad h.ext hz.1
    (Φ.gauge_of_mem_link h.hδ hz.2) h.hB le_rfl
  have hx'Λ : f x' ∈ Φ.link (δ * B) := by
    rw [hfx', h.centre, mul_comm]; exact Φ.lineMap_mem_link hB0.le hz.2
  -- `x'` is on the ray from `b` through `x`, at the parameter `t B`
  have h1 : B⁻¹ • (x' - b) = t • (x - b) := by
    have := hx'z
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at this
    exact add_right_cancel this
  have h2 : x' - b = (t * B) • (x - b) := by
    rw [mul_comm, ← smul_smul, ← h1, smul_smul, mul_inv_cancel₀ hB0.ne', one_smul]
  have htB : t * B ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < t * B := by linarith
    have hxx' : x = AffineMap.lineMap b x' (t * B)⁻¹ := by
      rw [AffineMap.lineMap_apply_module', h2, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
        sub_add_cancel]
    have hI : (t * B)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 hpos.le, inv_le_one_of_one_le₀ hlt.le⟩
    have hfx := h.rad x' hx'T hGx'.le _ hI
    rw [← hxx'] at hfx
    have hG := h.gauge.lineMap (f x') _ hI.1
    rw [← hfx, hGx'] at hG
    rw [hG] at hxB
    have : (t * B)⁻¹ * B < 1 * B := by
      refine mul_lt_mul_of_pos_right ?_ hB0
      exact inv_lt_one_of_one_lt₀ hlt
    linarith
  refine ⟨hxT, ?_, t * B, ⟨mul_pos ht.1 hB0, htB⟩, ?_⟩
  · show 1 ≤ Φ.gauge (lam * B) (δ * B) (f x)
    rw [h.gauge', le_div_iff₀ hB0, one_mul]; exact hxB
  · have : AffineMap.lineMap b x (t * B) = x' := by
      rw [AffineMap.lineMap_apply_module', ← h2, sub_add_cancel]
    rw [this]
    exact ⟨hx'T, hx'Λ⟩

end SliceRescale

/-! ### Weber's `C₂` in product form -/

section Weber

variable {N d : ℕ}

/-- The facets of `τ` opposite the carrier of `b` are mapped outside `{G ≤ 1}` by the far
condition. -/
theorem farFacet_of_farCond {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {τ : Finset (Fin (N + 1))}
    (hτK : τ ∈ K.faces) {b : Fin (N + 1) → ℝ} {G : (Fin d → ℝ) → ℝ}
    (hfar : FarCond L₁ f (face τ) b G) :
    ∀ i ∈ τ, b i ≠ 0 → ∀ y ∈ face (τ.erase i), 1 < G (f y) := by
  intro i hi hbi y hy
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hne : (τ.erase i).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sum_face hy]; exact one_ne_zero)
  have hK' := K.down_closed τ hτK _ (Finset.erase_subset i τ) hne
  obtain ⟨s, ⟨hs, hys⟩, -⟩ :=
    SimplicialComplex.existsUnique_mem_intrinsicInterior (hτL (face_erase_subset τ i hy))
  have hsF : convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ face (τ.erase i) :=
    hL₁.isSubOf _ hK' s hs ⟨y, hys, hy⟩
  have hbs : b ∉ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) := fun h =>
    hbi (zero_of_mem_face (hsF h) (Finset.notMem_erase i τ))
  exact hfar s hs hbs y (intrinsicInterior_subset hys) (face_erase_subset τ i hy)

/-- The zero coordinates of the barycentre of a top-dimensional simplex `γ` of `face ρ`, in a
face `τ ⊇ ρ`, are those of `τ ∖ ρ`. -/
theorem filter_bary_eq_zero {τ ρ : Finset (Fin (N + 1))}
    {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)} {γ : Finset (Fin (N + 1) → ℝ)}
    (hγ : γ ∈ L₁.faces) (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ)
    (hcard : #γ = #ρ) : τ.filter (fun i => bary γ i = 0) = τ \ ρ := by
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hbiff := bary_ne_zero_iff hγne hγρ (face_subset_affineSpan (L₁.indep hγ) hγne hγρ hcard)
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  refine ⟨fun h => ⟨h.1, fun hiρ => (hbiff i).2 hiρ h.2⟩, fun h => ⟨h.1, ?_⟩⟩
  by_contra h0
  exact h.2 ((hbiff i).1 h0)

/-- The part of a compact polyhedron above a level of a PL function is a compact polyhedron. -/
theorem isCompactPolyhedron_inter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX : IsCompactPolyhedron X) {φ : E → ℝ}
    (hφ : TauCeti.IsPiecewiseAffineOn φ X) (B : ℝ) : IsCompactPolyhedron (X ∩ {x | B ≤ φ x}) := by
  obtain ⟨M, hM⟩ := (hX.isCompact.image_of_continuousOn hφ.continuousOn).isBounded.bddAbove
  have heq : X ∩ {x | B ≤ φ x} = X ∩ φ ⁻¹' Icc B M := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2, hM ⟨x, h.1, rfl⟩⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [heq]
  exact hX.inter_preimage hφ.isPLOn (UKCollar.isCompactPolyhedron_Icc B M)

/-- **Weber's `C₂` in product form** ([We67, §6], (iii) of the proof of Lemma 5, with the
product structure along the collar needed for the ball `J`). In the situation of
`exists_trace_slice_weber` for a face `σ ⊇ ρ` (Weber's `σ^p`), with `0 < θ`, `λ < 1 - θ` and
`B = (1-θ)⁻¹`, for all small `δ` (`G = Φ.gauge λ δ`, `∂N = {G = 1}`): let `(κ, ρ', g)` be a
two-sided collar of `∂N` in `Q` with outer side `{G ≥ 1}`, top `{G = B}`, in which `f(σ)` is a
product (as given by `eventually_weberCollar`). Let `X ⊆ f(σ) ∩ {G ≥ 1}` (Weber's double set,
in `f(B₂ᵖ)`) and `A ⊆ f(σ) ∩ ∂N` be compact polyhedra of dimension `≤ k`,
`2k + 2 ≤ #(σ ∖ ρ)`, with `X ∩ {G ≤ B} ⊆ κ (A × [0,1])`. Then some collapsible compact
polyhedron `C ⊇ X ∪ A` in `f(σ) ∩ {G ≥ 1} ∩ Q`, of dimension `≤ k + 1`, is a product along the
collar with base `A` (`κ (y, t) ∈ C ↔ y ∈ A` for `t ∈ [0,1]`), meets `∂N` in `A`, and meets the
images of the facets of `σ` only in `X ∪ κ (A × [0,1])`. -/
theorem exists_trace_face_product {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    (hf : WInv K f) {σ ρ : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hρσ : ρ ⊆ σ)
    {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) (hcard : #γ = #ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam θ : ℝ} (hlam0 : 0 < lam)
    (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ {Q : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
        {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ},
      RelRegNbhd.IsTwoSidedCollar Q {z | Φ.gauge lam δ z = 1} κ ρ' g →
      (∀ x ∈ Q, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x)) →
      (∀ x ∈ Q, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ Φ.gauge lam δ x) ∧
        (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹)) →
      κ '' ((f '' face σ ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 : ℝ) 1) ⊆ f '' face σ →
      f '' face σ ⊆ Q →
      ∀ {k : ℤ} {X A : Set (Fin d → ℝ)}, IsCompactPolyhedron X → X.Nonempty → DimLE X k →
      IsCompactPolyhedron A → DimLE A k → 2 * k + 2 ≤ #(σ \ ρ) →
      X ⊆ f '' face σ ∩ {z | 1 ≤ Φ.gauge lam δ z} →
      A ⊆ f '' face σ ∩ {z | Φ.gauge lam δ z = 1} →
      (∀ x ∈ X, Φ.gauge lam δ x ≤ (1 - θ)⁻¹ → x ∈ κ '' (A ×ˢ Icc (0 : ℝ) 1)) →
      ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
        DimLE C (k + 1) ∧ X ⊆ C ∧ A ⊆ C ∧ C ⊆ f '' face σ ∩ {z | 1 ≤ Φ.gauge lam δ z} ∧
        C ⊆ Q ∧
        (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ A)) ∧
        C ∩ {z | Φ.gauge lam δ z = 1} = A ∧
        C ∩ ⋃ i ∈ σ, f '' face (σ.erase i) ⊆ X ∪ κ '' (A ×ˢ Icc (0 : ℝ) 1) := by
  classical
  have hθ1 : θ < 1 := by linarith
  set B : ℝ := (1 - θ)⁻¹ with hB
  have hB1 : 1 < B := (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hB0 : 0 < B := by linarith
  have hlamB : lam * B < 1 := by
    rw [hB, ← div_eq_mul_inv, div_lt_one (by linarith)]; exact hlamθ
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hinjσ : InjOn f (face σ) := hf.2.1 σ hσK
  have hσL : face σ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hσK
  have hγσ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face σ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρσ⟩
  obtain ⟨δ₁, hδ₁, htube⟩ := exists_tube_nbhd hL₁.finite hfL (hL₁.isSubOf σ hσK) hσL
    (isCompact_face σ).isClosed hγ Φ (fun x hx y hy h => hinjσ hx (hγσ hy) h)
    (mul_pos hlam0 hB0) hlamB
  refine ⟨δ₁ / B, div_pos hδ₁ hB0, fun δ hδ hδδ₀ Q κ ρ' g hc hg0 hg1 hκσ hσQ k X A hXp hXne
    hXk hAp hAk hk hXσ hAσ hXA => ?_⟩
  have hδB : δ * B ≤ δ₁ := (le_div_iff₀ hB0).1 hδδ₀
  obtain ⟨hfar, hcone⟩ := htube (δ * B) (mul_pos hδ hB0) hδB
  set G := Φ.gauge lam δ with hG_def
  set G' := Φ.gauge (lam * B) (δ * B) with hG'_def
  have hGG' : ∀ z, G' z = G z / B := fun z => (Φ.gauge_div lam δ B z).symm
  have hG'1 : ∀ z, 1 ≤ G' z ↔ B ≤ G z := fun z => by rw [hGG', le_div_iff₀ hB0, one_mul]
  have hfpl : TauCeti.IsPiecewiseAffineOn f (face σ) :=
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space hσK)
  have hb : bary γ ∈ face σ := hγσ (bary_mem hγne)
  have hG'at : IsGaugeAt (f (bary γ)) G' := by
    rw [f_bary hfL hγ]; exact Φ.isGaugeAt (mul_pos hlam0 hB0) (mul_pos hδ hB0)
  have hAL : A ⊆ {z | G z = 1} := fun y hy => (hAσ hy).2
  have hκQ : ∀ y ∈ A, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∈ Q ∧ g (κ (y, t)) = t ∧
      κ (y, t) ∈ f '' face σ := fun y hy t ht =>
    ⟨hc.mapsTo ⟨hAL hy, ht⟩, hc.gκ _ ⟨hAL hy, ht⟩, hκσ ⟨(y, t), ⟨hAσ hy, ht⟩, rfl⟩⟩
  -- the part beyond the collar, with the top of the cylinder
  set X₂ := (X ∩ {z | B ≤ G z}) ∪ κ '' (A ×ˢ {(1 : ℝ)}) with hX₂
  have hAone : A ×ˢ {(1 : ℝ)} ⊆ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨hAL hp.1, by rw [show p.2 = 1 from hp.2]; norm_num, by rw [show p.2 = 1 from hp.2]⟩
  have hX₂p : IsCompactPolyhedron X₂ :=
    (isCompactPolyhedron_inter_le hXp ((Φ.isPiecewiseAffineOn_gauge lam δ univ).mono
      (subset_univ _)) B).union
      ((UKCollar.isCompactPolyhedron_prod hAp (isCompactPolyhedron_singleton_real 1)).image
        (hc.plκ.mono hAone).isPLOn)
  have hX₂k : DimLE X₂ k := (hXk.mono inter_subset_left le_rfl).union
    (DimLE.image_of_isPiecewiseAffineOn hc.plκ (dimLE_prod_singleton hAk 1) hAone)
  have hX₂ne : X₂.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    by_cases hxB : G x ≤ B
    · obtain ⟨⟨y, t⟩, ⟨hy, -⟩, -⟩ := hXA x hx hxB
      exact ⟨κ (y, 1), Or.inr ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩⟩
    · exact ⟨x, Or.inl ⟨hx, (not_le.1 hxB).le⟩⟩
  have hX₂B : X₂ ⊆ f '' face σ ∩ {z | 1 ≤ G' z} := by
    rintro x (⟨hx, hxB⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩)
    · exact ⟨(hXσ hx).1, (hG'1 x).2 hxB⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      obtain ⟨hQ1, hg1', hσ1⟩ := hκQ y hy 1 ⟨by norm_num, le_rfl⟩
      exact ⟨hσ1, (hG'1 _).2 (((hg1 _ hQ1).1).1 hg1'.ge)⟩
  obtain ⟨C', ⟨z, hcol⟩, hC'p, hC'k, hXC', hC'σ, hC'Z⟩ := exists_trace_face hfpl hinjσ hb hG'at
    (Φ.isPiecewiseAffineOn_gauge _ _ univ)
    (fun x hx hxG t ht => by
      obtain ⟨s, -, -, -, -, hrad, -⟩ := hcone x hx hxG
      exact hrad t ht)
    (farFacet_of_farCond hL₁ hσK hfar) hX₂p hX₂ne hX₂k
    (by rw [filter_bary_eq_zero hγ hγρ hcard]; exact hk) hX₂B
  -- the cap lies beyond the top of the collar
  have hC'Q : C' ⊆ Q := fun x hx => hσQ (hC'σ hx).1
  have hC'g : ∀ x ∈ C', 1 ≤ g x := fun x hx =>
    ((hg1 x (hC'Q hx)).1).2 ((hG'1 x).1 (hC'σ hx).2)
  have hC'top : ∀ x ∈ C', g x = 1 → x ∈ κ '' (A ×ˢ {(1 : ℝ)}) := by
    intro x hx hgx
    have hGx : G x = B := le_antisymm (((hg1 x (hC'Q hx)).2).1 hgx.le) ((hG'1 x).1 (hC'σ hx).2)
    have hG'x : G' x = 1 := by rw [hGG', hGx, div_self hB0.ne']
    rcases hC'Z ⟨hx, Or.inl hG'x⟩ with ⟨hxX, -⟩ | hxt
    · obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hXA x hxX hGx.le
      have ht1 : t = 1 := by rw [← (hκQ y hy t ⟨by linarith [ht.1], ht.2⟩).2.1]; exact hgx
      subst ht1
      exact ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩
    · exact hxt
  obtain ⟨hcolC, hpC, hCQ, hCg, hprod, hCL⟩ := cylCap_props hc hAp hAL hC'Q hC'g hC'top
    (subset_union_right.trans hXC')
  refine ⟨cylCap κ A C', ⟨z, hcolC z hcol⟩, hpC hC'p, dimLE_cylCap hc hAL hAk hC'k,
    fun x hx => ?_, fun y hy => ?_, ?_, hCQ, hprod, hCL, ?_⟩
  · by_cases hxB : G x ≤ B
    · exact Or.inl (hXA x hx hxB)
    · exact Or.inr (hXC' (Or.inl ⟨hx, (not_le.1 hxB).le⟩))
  · have := (hprod y (hAL hy) 0 ⟨le_rfl, zero_le_one⟩).2 hy
    rwa [hc.zero y (hAL hy)] at this
  · rintro x (⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | hx)
    · obtain ⟨hQ1, hgt, hσ1⟩ := hκQ y hy t ⟨by linarith [ht.1], ht.2⟩
      exact ⟨hσ1, (hg0 _ hQ1).1 (by rw [hgt]; exact ht.1)⟩
    · exact ⟨(hC'σ hx).1, hB1.le.trans ((hG'1 x).1 (hC'σ hx).2)⟩
  · rintro x ⟨hxC | hxC, hxF⟩
    · exact Or.inr hxC
    · rcases hC'Z ⟨hxC, Or.inr hxF⟩ with ⟨hxX, -⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact Or.inl hxX
      · rw [mem_singleton_iff] at ht
        subst ht
        exact Or.inr ⟨(y, 1), ⟨hy, zero_le_one, le_rfl⟩, rfl⟩

/-- **Weber's `C₁` in product form** ([We67, §6], (ii) of the proof of Lemma 5, with the product
structure along the collar needed for the ball `J`). In the situation of
`exists_trace_slice_weber` (face `τ ⊇ ρ`, Weber's `σ^q`), with `0 < θ`, `λ < 1 - θ` and
`B = (1-θ)⁻¹`, for all small `δ` (`G = Φ.gauge λ δ`, `∂N = {G = 1}`, `Λ = face τ ∩ f⁻¹ S` the link
part, `τ₂` the outer part of Weber's slice through `Λ`): let `(κ, ρ', g)` be a two-sided collar
of `∂N` in `Q` with outer side `{G ≥ 1}` and top `{G = B}` that agrees with the projective
collar on `f(Λ) × [-1,1]` (as given by `eventually_weberCollar`). Let `X ⊆ f(τ₂)` (Weber's
double set) and `A ⊆ f(Λ)` be compact polyhedra of dimension `≤ k`, `2k + 2 ≤ #(τ ∖ ρ)`, with
`X ∩ {G ≤ B} ⊆ κ (A × [0,1])`. Then some collapsible compact polyhedron `C ⊇ X ∪ A` in
`f(τ₂) ∩ Q`, of dimension `≤ k + 1`, is a product along the collar with base `A`, meets `∂N` in
`A`, and meets the images of the facets of `τ`, and each of finitely many sets `Yⱼ` of dimension
`≤ mⱼ` with `k + mⱼ + 2 ≤ #(τ ∖ ρ)`, only in `X ∪ κ (A × [0,1])`. -/
theorem exists_trace_slice_product {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    (hf : WInv K f) {τ ρ : Finset (Fin (N + 1))} (hτK : τ ∈ K.faces) (hρK : ρ ∈ K.faces)
    (hρτ : ρ ⊆ τ) {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) (hcard : #γ = #ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam θ : ℝ} (hlam0 : 0 < lam)
    (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ {Q : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
        {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ},
      RelRegNbhd.IsTwoSidedCollar Q {z | Φ.gauge lam δ z = 1} κ ρ' g →
      (∀ x ∈ Q, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x)) →
      (∀ x ∈ Q, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ Φ.gauge lam δ x) ∧
        (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹)) →
      κ '' ((f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ×ˢ Icc (-1 : ℝ) 1) ⊆
        ProjCollar.projR (f (bary γ)) θ ''
          ((f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ×ˢ Icc (-1 : ℝ) 1) →
      f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) ⊆ Q →
      ∀ {k : ℤ} {X A : Set (Fin d → ℝ)}, IsCompactPolyhedron X → X.Nonempty → DimLE X k →
      IsCompactPolyhedron A → DimLE A k → 2 * k + 2 ≤ #(τ \ ρ) →
      X ⊆ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) →
      A ⊆ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} →
      (∀ x ∈ X, Φ.gauge lam δ x ≤ (1 - θ)⁻¹ → x ∈ κ '' (A ×ˢ Icc (0 : ℝ) 1)) →
      ∀ {r : ℕ} (Y : Fin r → Set (Fin d → ℝ)) (mY : Fin r → ℤ), (∀ j, DimLE (Y j) (mY j)) →
        (∀ j, k + mY j + 2 ≤ #(τ \ ρ)) →
      ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
        DimLE C (k + 1) ∧ X ⊆ C ∧ A ⊆ C ∧
        C ⊆ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x)) ∧ C ⊆ Q ∧
        (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ A)) ∧
        C ∩ {z | Φ.gauge lam δ z = 1} = A ∧
        C ∩ ⋃ i ∈ τ, f '' face (τ.erase i) ⊆ X ∪ κ '' (A ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ j, C ∩ Y j ⊆ X ∪ κ '' (A ×ˢ Icc (0 : ℝ) 1) := by
  classical
  have hθ1 : θ < 1 := by linarith
  set B : ℝ := (1 - θ)⁻¹ with hB
  have hB1 : 1 < B := (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hB0 : 0 < B := by linarith
  have hlamB : lam * B < 1 := by
    rw [hB, ← div_eq_mul_inv, div_lt_one (by linarith)]; exact hlamθ
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hinjτ : InjOn f (face τ) := hf.2.1 τ hτK
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρτ⟩
  obtain ⟨δ₁, hδ₁, htube⟩ := exists_tube_nbhd hL₁.finite hfL (hL₁.isSubOf τ hτK) hτL
    (isCompact_face τ).isClosed hγ Φ (fun x hx y hy h => hinjτ hx (hγτ hy) h)
    (mul_pos hlam0 hB0) hlamB
  obtain ⟨δ₂, hδ₂, htrace⟩ := exists_trace_slice_weber hL₁ hfL hf hτK hρK hρτ hγ hγρ hcard Φ
    (mul_pos hlam0 hB0) hlamB
  refine ⟨min δ₁ δ₂ / B, div_pos (lt_min hδ₁ hδ₂) hB0, fun δ hδ hδδ₀ Q κ ρ' g hc hg0 hg1 hκΛ
    hSQ k X A hXp hXne hXk hAp hAk hk hXS hAΛ hXA r Y mY hY hYk => ?_⟩
  have hδB : δ * B ≤ min δ₁ δ₂ := (le_div_iff₀ hB0).1 hδδ₀
  obtain ⟨-, hcone⟩ := htube (δ * B) (mul_pos hδ hB0) (hδB.trans (min_le_left _ _))
  set G := Φ.gauge lam δ with hG_def
  set Λ := {x | x ∈ face τ ∧ f x ∈ Φ.link δ} with hΛ_def
  set S := outerSlice (face τ) (bary γ) Λ (fun x => G (f x)) with hS_def
  have hGG' : ∀ z, Φ.gauge (lam * B) (δ * B) z = G z / B := fun z => (Φ.gauge_div lam δ B z).symm
  have hG'1 : ∀ z, 1 ≤ Φ.gauge (lam * B) (δ * B) z ↔ B ≤ G z := fun z => by
    rw [hGG', le_div_iff₀ hB0, one_mul]
  have hb : bary γ ∈ face τ := hγτ (bary_mem hγne)
  have hGat : IsGaugeAt (f (bary γ)) G := by rw [f_bary hfL hγ]; exact Φ.isGaugeAt hlam0 hδ
  -- the radial structure of the slice up to the top of the collar
  have hR : SliceRadial Φ (face τ) (bary γ) f lam δ B := by
    refine ⟨f_bary hfL hγ, hB1.le, hδ, hlam0, fun x hx t ht =>
      (isConvexPolyhedron_face τ).convex.lineMap_mem hb hx ht, fun x hx hxB t ht => ?_,
      fun x hx hxB hxb => ?_⟩
    · obtain ⟨s, -, -, -, -, hrad, -⟩ := hcone x hx (by rw [hGG', div_le_one hB0]; exact hxB)
      exact hrad t ht
    · obtain ⟨s, -, -, -, hsτ, -, hbd⟩ := hcone x hx (by rw [hGG', div_le_one hB0]; exact hxB)
      obtain ⟨y, hys, hyG, t, ht, hxt⟩ := hbd hxb
      refine ⟨y, hsτ hys, ?_, t, ht, hxt⟩
      rw [hGG', div_eq_one_iff_eq hB0.ne'] at hyG
      exact hyG
  have hAL : A ⊆ {z | G z = 1} := by
    rintro _ hy
    obtain ⟨z, hz, rfl⟩ := hAΛ hy
    exact Φ.gauge_of_mem_link hδ hz.2
  -- collar points over `A` are ray points of the link part
  have hκray : ∀ y ∈ A, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Λ, ∃ t' ∈ Icc (-1 : ℝ) 1,
      κ (y, t) = AffineMap.lineMap (f (bary γ)) (f z) (1 - θ * t')⁻¹ ∧
      G (κ (y, t)) = (1 - θ * t')⁻¹ := by
    intro y hy t ht
    obtain ⟨⟨y', t'⟩, ⟨⟨z, hz, rfl⟩, ht'⟩, he⟩ := hκΛ ⟨(y, t), ⟨hAΛ hy, ht⟩, rfl⟩
    have hpos : 0 < 1 - θ * t' := by nlinarith [ht'.1, ht'.2]
    refine ⟨z, hz, t', ht', ?_, ?_⟩
    · rw [← he, ProjCollar.projR_eq_smul, IsGaugeAt.lineMap_eq]
    · rw [← he]
      exact ProjCollar.gauge_projR (fun y t ht => hGat.hom y t ht)
        (Φ.gauge_of_mem_link hδ hz.2) hpos
  have hκQ : ∀ y ∈ A, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∈ Q ∧ g (κ (y, t)) = t :=
    fun y hy t ht => ⟨hc.mapsTo ⟨hAL hy, ht⟩, hc.gκ _ ⟨hAL hy, ht⟩⟩
  -- the cylinder lies in the image of the slice
  have hcylS : ∀ y ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, κ (y, t) ∈ f '' S := by
    intro y hy t ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨z, hz, t', ht'', he, hGe⟩ := hκray y hy t ht'
    obtain ⟨hQ1, hgt⟩ := hκQ y hy t ht'
    have hG1 : 1 ≤ G (κ (y, t)) := (hg0 _ hQ1).1 (by rw [hgt]; exact ht.1)
    have hpos : 0 < 1 - θ * t' := by nlinarith [ht''.1, ht''.2]
    have hGB : G (κ (y, t)) ≤ B := ((hg1 _ hQ1).2).1 (by rw [hgt]; exact ht.2)
    rw [he]
    rw [hGe] at hG1 hGB
    exact hR.mem_slice hz hG1 hGB
  -- the part beyond the collar, with the top of the cylinder
  set X₂ := (X ∩ {z | B ≤ G z}) ∪ κ '' (A ×ˢ {(1 : ℝ)}) with hX₂
  have hAone : A ×ˢ {(1 : ℝ)} ⊆ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨hAL hp.1, by rw [show p.2 = 1 from hp.2]; norm_num, by rw [show p.2 = 1 from hp.2]⟩
  have hX₂p : IsCompactPolyhedron X₂ :=
    (isCompactPolyhedron_inter_le hXp ((Φ.isPiecewiseAffineOn_gauge lam δ univ).mono
      (subset_univ _)) B).union
      ((UKCollar.isCompactPolyhedron_prod hAp (isCompactPolyhedron_singleton_real 1)).image
        (hc.plκ.mono hAone).isPLOn)
  have hX₂k : DimLE X₂ k := (hXk.mono inter_subset_left le_rfl).union
    (DimLE.image_of_isPiecewiseAffineOn hc.plκ (dimLE_prod_singleton hAk 1) hAone)
  have hX₂ne : X₂.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    by_cases hxB : G x ≤ B
    · obtain ⟨⟨y, t⟩, ⟨hy, -⟩, -⟩ := hXA x hx hxB
      exact ⟨κ (y, 1), Or.inr ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩⟩
    · exact ⟨x, Or.inl ⟨hx, (not_le.1 hxB).le⟩⟩
  have hX₂S : X₂ ⊆ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link (δ * B)}
      (fun x => Φ.gauge (lam * B) (δ * B) (f x)) := by
    rintro x (⟨hx, hxB⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := hXS hx
      exact ⟨w, hR.subset_slice_rescale hw hxB, rfl⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      obtain ⟨z, hz, t', ht', he, hGe⟩ := hκray y hy 1 ⟨by norm_num, le_rfl⟩
      obtain ⟨hQ1, hg1'⟩ := hκQ y hy 1 ⟨by norm_num, le_rfl⟩
      have hGB : G (κ (y, 1)) = B :=
        le_antisymm (((hg1 _ hQ1).2).1 hg1'.le) (((hg1 _ hQ1).1).1 hg1'.ge)
      have ht'1 : (1 - θ * t')⁻¹ = B := hGe.symm.trans hGB
      rw [he, ht'1]
      exact hR.mem_slice_top hz
  obtain ⟨C', ⟨z, hcol⟩, hC'p, hC'k, hXC', hC'S, hC'Z, hC'Y⟩ :=
    htrace (δ * B) (mul_pos hδ hB0) (hδB.trans (min_le_right _ _)) hX₂p hX₂ne hX₂k hk hX₂S Y mY
      hY hYk
  have hC'S' : C' ⊆ f '' S := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hC'S hx
    exact ⟨w, hR.slice_rescale_subset hw, rfl⟩
  have hC'B : ∀ x ∈ C', B ≤ G x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hC'S hx
    exact (hG'1 _).1 hw.2.1
  -- the cap lies beyond the top of the collar
  have hC'Q : C' ⊆ Q := fun x hx => hSQ (hC'S' hx)
  have hC'g : ∀ x ∈ C', 1 ≤ g x := fun x hx => ((hg1 x (hC'Q hx)).1).2 (hC'B x hx)
  have hC'top : ∀ x ∈ C', g x = 1 → x ∈ κ '' (A ×ˢ {(1 : ℝ)}) := by
    intro x hx hgx
    have hGx : G x = B := le_antisymm (((hg1 x (hC'Q hx)).2).1 hgx.le) (hC'B x hx)
    have hG'x : Φ.gauge (lam * B) (δ * B) x = 1 := by rw [hGG', hGx, div_self hB0.ne']
    rcases hC'Z ⟨hx, Or.inl hG'x⟩ with ⟨hxX, -⟩ | hxt
    · obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hXA x hxX hGx.le
      have ht1 : t = 1 := by rw [← (hκQ y hy t ⟨by linarith [ht.1], ht.2⟩).2]; exact hgx
      subst ht1
      exact ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩
    · exact hxt
  obtain ⟨hcolC, hpC, hCQ, -, hprod, hCL⟩ := cylCap_props hc hAp hAL hC'Q hC'g hC'top
    (subset_union_right.trans hXC')
  refine ⟨cylCap κ A C', ⟨z, hcolC z hcol⟩, hpC hC'p, dimLE_cylCap hc hAL hAk hC'k,
    fun x hx => ?_, fun y hy => ?_, ?_, hCQ, hprod, hCL, ?_, fun j => ?_⟩
  · by_cases hxB : G x ≤ B
    · exact Or.inl (hXA x hx hxB)
    · exact Or.inr (hXC' (Or.inl ⟨hx, (not_le.1 hxB).le⟩))
  · have := (hprod y (hAL hy) 0 ⟨le_rfl, zero_le_one⟩).2 hy
    rwa [hc.zero y (hAL hy)] at this
  · rintro x (⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | hx)
    · exact hcylS y hy t ht
    · exact hC'S' hx
  · rintro x ⟨hxC | hxC, hxF⟩
    · exact Or.inr hxC
    · rcases hC'Z ⟨hxC, Or.inr hxF⟩ with ⟨hxX, -⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact Or.inl hxX
      · rw [mem_singleton_iff] at ht
        subst ht
        exact Or.inr ⟨(y, 1), ⟨hy, zero_le_one, le_rfl⟩, rfl⟩
  · rintro x ⟨hxC | hxC, hxY⟩
    · exact Or.inr hxC
    · rcases hC'Y j ⟨hxC, hxY⟩ with ⟨hxX, -⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact Or.inl hxX
      · rw [mem_singleton_iff] at ht
        subst ht
        exact Or.inr ⟨(y, 1), ⟨hy, zero_le_one, le_rfl⟩, rfl⟩

end Weber

end TopComb.HW
