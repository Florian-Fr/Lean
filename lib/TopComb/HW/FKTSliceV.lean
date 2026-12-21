module

public import TopComb.HW.FKTSliceImage
public import TopComb.HW.FKTLemma5Traces

@[expose] public section

/-!
# Step B of Weber's theorem: the collared manifolds of b), c) of Lemma 5 (W4)

In the situation of Lemma 5 (`f` affine on a subdivision `L₁` of `K` with Weber's invariant, the
common simplex `γ ∈ L₁` top-dimensional in a face `ρ`, a frame `Φ` of `f(γ)`), for all small `δ`:

* `exists_sliceV_weber`: the image `V` of Weber's slice of a face `τ ⊇ ρ` is a PL
  `#(τ ∖ ρ)`-ball, its points off the images of the facets of `τ` are not on its boundary, it meets
  `∂N` in `f(Λ_τ)` and `{G ≥ 1}` in `f(τ₂)`, and every two-sided collar of `∂N` that agrees with
  the projective collar on `∂N` and on `f(Λ_τ)` (as `eventually_weberCollar` gives) restricts to
  a collar of `∂N ∩ V` in `V`;
* `faceV_collar`: the same restriction for `V = f(face σ)` when `f(face σ)` is a product in the
  collar.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

section Weber

variable {N d : ℕ} {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
  {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {τ ρ : Finset (Fin (N + 1))}
  {γ : Finset (Fin (N + 1) → ℝ)}

/-- **Weber's slice as a collared manifold** ([We67, §6], for b) of Lemma 5). In the situation of
`exists_trace_slice_weber` with `#(τ ∖ ρ) = n + 2`, `0 < θ`, `0 < λ < 1 - θ`: for all small `δ`
(`G = Φ.gauge λ δ`, `∂N = {G = 1}`, `Λ_τ = face τ ∩ f⁻¹ (Φ.link δ)`, `τ₂` the outer slice) there is
`V ⊆ f(face τ)`, a PL `(n + 2)`-ball whose points off the images of the facets of `τ` are not on
its boundary, with `V ∩ ∂N = f(Λ_τ)` and `V ∩ {G ≥ 1} = f(τ₂)`, such that every two-sided collar
`(κ, ρ', g)` of `∂N` in `Q ⊇ V` that agrees as a map of sets with the projective collar from
`f(b)` on `∂N × [-1,1]` and on `f(Λ_τ) × [-1,1]` restricts to a collar of `∂N ∩ V` in `V`. -/
theorem exists_sliceV_weber (hL₁ : IsSubdiv K L₁) (hfL : AffOn L₁ f) (hf : WInv K f)
    (hτK : τ ∈ K.faces) (hρK : ρ ∈ K.faces) (hρτ : ρ ⊆ τ) (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) (hcard : #γ = #ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam θ : ℝ} (hlam0 : 0 < lam)
    (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) {n : ℕ} (hn : #(τ \ ρ) = n + 2) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ V : Set (Fin d → ℝ), V ⊆ f '' face τ ∧
      IsPLBallE (n + 2) V ∧
      (∀ y ∈ V, (∀ i ∈ τ, y ∉ f '' face (τ.erase i)) → y ∉ plBoundary (n + 2) V) ∧
      V ∩ {z | Φ.gauge lam δ z = 1} = f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} ∧
      V ∩ {z | 1 ≤ Φ.gauge lam δ z} = f '' outerSlice (face τ) (bary γ)
        {x | x ∈ face τ ∧ f x ∈ Φ.link δ} (fun x => Φ.gauge lam δ (f x)) ∧
      ∀ {Q : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
        {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ},
      RelRegNbhd.IsTwoSidedCollar Q {z | Φ.gauge lam δ z = 1} κ ρ' g →
      κ '' ({z | Φ.gauge lam δ z = 1} ×ˢ Icc (-1 : ℝ) 1) =
        ProjCollar.projR (f (bary γ)) θ '' ({z | Φ.gauge lam δ z = 1} ×ˢ Icc (-1 : ℝ) 1) →
      κ '' ((f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ×ˢ Icc (-1 : ℝ) 1) =
        ProjCollar.projR (f (bary γ)) θ ''
          ((f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ×ˢ Icc (-1 : ℝ) 1) →
      V ⊆ Q → RelRegNbhd.IsTwoSidedCollar V ({z | Φ.gauge lam δ z = 1} ∩ V) κ ρ' g := by
  classical
  have hθ1 : θ < 1 := by linarith
  set B : ℝ := (1 - θ)⁻¹ with hB
  have hB1 : 1 < B := (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hB0 : 0 < B := by linarith
  have hlamB : lam * B < 1 := by
    rw [hB, ← div_eq_mul_inv, div_lt_one (by linarith)]; exact hlamθ
  have hlam1 : lam < 1 := by linarith
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hinjτ : InjOn f (face τ) := hf.2.1 τ hτK
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hspan := face_subset_affineSpan (L₁.indep hγ) hγne hγρ hcard
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρτ⟩
  obtain ⟨δ₀, hδ₀, htube⟩ := exists_tube_nbhd hL₁.finite hfL (hL₁.isSubOf τ hτK) hτL
    (isCompact_face τ).isClosed hγ Φ (fun x hx y hy h => hinjτ hx (hγτ hy) h) hlam0 hlam1
  obtain ⟨δ₄, hδ₄, htube'⟩ := exists_tube_nbhd hL₁.finite hfL (hL₁.isSubOf τ hτK) hτL
    (isCompact_face τ).isClosed hγ Φ (fun x hx y hy h => hinjτ hx (hγτ hy) h)
    (mul_pos hlam0 hB0) hlamB
  refine ⟨min δ₀ (δ₄ / B), lt_min hδ₀ (div_pos hδ₄ hB0), fun δ hδ hδδ₀ => ?_⟩
  have hδ₀' : δ ≤ δ₀ := hδδ₀.trans (min_le_left _ _)
  have hδ₄' : δ ≤ δ₄ / B := hδδ₀.trans (min_le_right _ _)
  obtain ⟨hfar, hcone⟩ := htube δ hδ hδ₀'
  have hbiff := bary_ne_zero_iff hγne hγρ hspan
  have hcar : carrier τ (bary γ) = ρ := by
    ext i
    simp only [carrier, Finset.mem_filter]
    exact ⟨fun h => (hbiff i).1 h.2, fun h => ⟨hρτ h, (hbiff i).2 h⟩⟩
  have hsd : τ.filter (fun i => bary γ i = 0) = τ \ ρ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun h => ⟨h.1, fun hiρ => (hbiff i).2 hiρ h.2⟩, fun h => ⟨h.1, ?_⟩⟩
    by_contra h0
    exact h.2 ((hbiff i).1 h0)
  have hfpl : TauCeti.IsPiecewiseAffineOn f (face τ) :=
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space hτK)
  have hb : bary γ ∈ face τ := hγτ (bary_mem hγne)
  set G := Φ.gauge lam δ with hG_def
  have hG : IsGaugeAt (f (bary γ)) G := by
    rw [f_bary hfL hγ]; exact Φ.isGaugeAt hlam0 hδ
  have hrad : ∀ x ∈ face τ, G (f x) ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap (bary γ) x t) =
        AffineMap.lineMap (f (bary γ)) (f x) t := fun x hx hxG t ht => by
    obtain ⟨s, -, -, -, -, hrad, -⟩ := hcone x hx hxG
    exact hrad t ht
  obtain ⟨W, hWτ, hVball, hVint, hW1, hW2, hW3⟩ := exists_slice_image hfpl hinjτ hb hG
    (Φ.isPiecewiseAffineOn_gauge lam δ univ) hrad (Φ.isCompactPolyhedron_link hδ)
    (fun z hz => Φ.gauge_of_mem_link hδ hz)
    (fun z hz hzS => by
      rw [hsd]; exact sum_sdiff_pos_of_link hL₁ hfL hτK hρK hρτ hγ hspan Φ hδ hfar hz hzS)
    (by rw [hcar]; exact injOn_oppProj_link hL₁ hfL hτK hρK hρτ hinjτ hγ hγρ hspan Φ hδ hfar)
    (by
      rw [hsd, hcar]
      exact subset_image_oppProj_link hL₁ hfL hτK hρτ hinjτ hfpl.continuousOn hγ hγρ Φ hlam0
        hlam1.le hδ hfar)
    (by rw [hsd]; exact hn)
  set Λ := {x | x ∈ face τ ∧ f x ∈ Φ.link δ} with hΛ_def
  have hL1 : ∀ z ∈ Φ.link δ, G z = 1 := fun z hz => Φ.gauge_of_mem_link hδ hz
  -- the radial structure of the slice up to the top of the collar
  have hδB : δ * B ≤ δ₄ := (le_div_iff₀ hB0).1 hδ₄'
  obtain ⟨-, hcone'⟩ := htube' (δ * B) (mul_pos hδ hB0) hδB
  have hGG' : ∀ z, Φ.gauge (lam * B) (δ * B) z = G z / B := fun z => (Φ.gauge_div lam δ B z).symm
  have hR : SliceRadial Φ (face τ) (bary γ) f lam δ B := by
    refine ⟨f_bary hfL hγ, hB1.le, hδ, hlam0, fun x hx t ht =>
      (isConvexPolyhedron_face τ).convex.lineMap_mem hb hx ht, fun x hx hxB t ht => ?_,
      fun x hx hxB hxb => ?_⟩
    · obtain ⟨s, -, -, -, -, hrad, -⟩ := hcone' x hx (by rw [hGG', div_le_one hB0]; exact hxB)
      exact hrad t ht
    · obtain ⟨s, -, -, -, hsτ, -, hbd⟩ := hcone' x hx (by rw [hGG', div_le_one hB0]; exact hxB)
      obtain ⟨y, hys, hyG, t, ht, hxt⟩ := hbd hxb
      refine ⟨y, hsτ hys, ?_, t, ht, hxt⟩
      rw [hGG', div_eq_one_iff_eq hB0.ne'] at hyG
      exact hyG
  -- `V = f(W)`
  set V := f '' W with hV_def
  have hΛW : Λ ⊆ W := fun z hz => by
    have := hW1 z hz 1 ⟨zero_le_one, le_rfl⟩
    rwa [AffineMap.lineMap_apply_one] at this
  have hVL : V ∩ {z | G z = 1} = f '' Λ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨w, hw, rfl⟩, hw1⟩
      have hw1' : G (f w) = 1 := hw1
      obtain ⟨z, hz, s, hs, rfl⟩ := hW2 w hw hw1'.le
      have hfz := hrad z hz.1 (hL1 _ hz.2).le s hs
      have hGs : G (f (AffineMap.lineMap (bary γ) z s)) = s := by
        rw [hfz, hG.lineMap _ _ hs.1, hL1 _ hz.2, mul_one]
      rw [hGs] at hw1'
      subst hw1'
      rw [AffineMap.lineMap_apply_one]
      exact ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hΛW hz, rfl⟩, hL1 _ hz.2⟩
  have hVout : V ∩ {z | 1 ≤ G z} = f '' outerSlice (face τ) (bary γ) Λ (fun x => G (f x)) := by
    rw [← hW3]
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hw1⟩
      exact ⟨w, ⟨hw, hw1⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hw1⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hw1⟩
  have hσp : IsCompactPolyhedron (face τ) := by
    rw [← convexHull_vtx]; exact isCompactPolyhedron_convexHull_finset _
  have hΛp : IsCompactPolyhedron (f '' Λ) :=
    (hσp.inter_preimage hfpl.isPLOn (Φ.isCompactPolyhedron_link hδ)).image
      (hfpl.isPLOn.mono fun x hx => hx.1)
  have hΛV : f '' Λ ⊆ V := image_mono hΛW
  refine ⟨V, image_mono hWτ, hVball, hVint, hVL, hVout,
    fun {Q κ ρ' g} hc hκL hκτ hVQ => ?_⟩
  have hc0 : f (bary γ) = f (bary γ) := rfl
  refine hc.restrict hVQ (by rw [Set.inter_comm, hVL]; exact hΛp) (fun y hy t ht => ?_)
    (fun x hx h1 h2 => ?_)
  · -- the collar lines over `f(Λ_τ)` stay in `V`
    have hyΛ : y ∈ f '' Λ := by rw [← hVL]; exact ⟨hy.2, hy.1⟩
    obtain ⟨⟨y', t'⟩, ⟨hy', ht'⟩, he⟩ : κ (y, t) ∈ ProjCollar.projR (f (bary γ)) θ ''
        ((f '' Λ) ×ˢ Icc (-1 : ℝ) 1) := by
      rw [← hκτ]; exact ⟨(y, t), ⟨hyΛ, ht⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hy'
    rw [← he, ProjCollar.projR_eq_smul]
    have hpos : 0 < 1 - θ * t' := by nlinarith [ht'.2]
    set s := (1 - θ * t')⁻¹ with hs_def
    have hs0 : 0 < s := inv_pos.2 hpos
    have hlin : f (bary γ) + s • (f z - f (bary γ)) =
        AffineMap.lineMap (f (bary γ)) (f z) s := (IsGaugeAt.lineMap_eq _ _ _).symm
    rw [hlin]
    rcases le_total s 1 with hs1 | hs1
    · rw [← hrad z hz.1 (hL1 _ hz.2).le s ⟨hs0.le, hs1⟩]
      exact ⟨_, hW1 z hz s ⟨hs0.le, hs1⟩, rfl⟩
    · have hsB : s ≤ B := by
        rw [hs_def, hB]
        exact inv_anti₀ (by linarith) (by nlinarith [ht'.2])
      obtain ⟨w, hw, hfw⟩ := hR.mem_slice hz hs1 hsB
      refine ⟨w, ?_, hfw⟩
      rw [← hW3] at hw
      exact hw.1
  · -- the points of `V` in the slab lie on lines over `f(Λ_τ)`
    obtain ⟨hm, he⟩ := hc.κρ x (hVQ hx) h1 h2
    have hxL : x ∈ ProjCollar.projR (f (bary γ)) θ '' ({z | G z = 1} ×ˢ Icc (-1 : ℝ) 1) := by
      rw [← hκL, ← he]; exact ⟨_, hm, rfl⟩
    obtain ⟨⟨y0, t0⟩, ⟨hy0, ht0⟩, hx0⟩ := hxL
    have hpos0 : 0 < 1 - θ * t0 := by nlinarith [ht0.2]
    have hGx : G x = (1 - θ * t0)⁻¹ := by
      rw [← hx0]; exact ProjCollar.gauge_projR (fun y t ht => hG.hom y t ht) hy0 hpos0
    have hGlo : (1 + θ)⁻¹ ≤ G x := by
      rw [hGx]; exact inv_anti₀ hpos0 (by nlinarith [ht0.1])
    have hGhi : G x ≤ B := by
      rw [hGx, hB]; exact inv_anti₀ (by linarith) (by nlinarith [ht0.2])
    have hxΛ : x ∈ ProjCollar.projR (f (bary γ)) θ '' ((f '' Λ) ×ˢ Icc (-1 : ℝ) 1) := by
      obtain ⟨w, hwW, rfl⟩ := hx
      by_cases hG1 : G (f w) ≤ 1
      · obtain ⟨z, hz, s, hs, rfl⟩ := hW2 w hwW hG1
        have hfz := hrad z hz.1 (hL1 _ hz.2).le s hs
        have hGs : G (f (AffineMap.lineMap (bary γ) z s)) = s := by
          rw [hfz, hG.lineMap _ _ hs.1, hL1 _ hz.2, mul_one]
        rw [hGs] at hGlo
        have hθ' : 0 < 1 + θ := by linarith
        have hs0 : 0 < s := lt_of_lt_of_le (inv_pos.2 hθ') hGlo
        have hsinv : s⁻¹ ≤ 1 + θ := by
          rw [inv_le_comm₀ hs0 hθ']; exact hGlo
        have hsinv1 : 1 ≤ s⁻¹ := one_le_inv₀ hs0 |>.2 hs.2
        refine ⟨(f z, (1 - s⁻¹) / θ), ⟨⟨z, hz, rfl⟩, ?_, ?_⟩, ?_⟩
        · rw [le_div_iff₀ hθ0]; linarith
        · rw [div_le_one hθ0]; linarith
        · rw [ProjCollar.projR_eq_smul, hfz, IsGaugeAt.lineMap_eq,
            show 1 - θ * ((1 - s⁻¹) / θ) = s⁻¹ by field_simp; ring, inv_inv]
      · push Not at hG1
        have hwout : w ∈ outerSlice (face τ) (bary γ) Λ (fun x => G (f x)) := by
          rw [← hW3]; exact ⟨hwW, hG1.le⟩
        obtain ⟨p, hp, hpe⟩ := hR.mem_projR hθ0 hwout (by rw [← hB]; exact hGhi)
        exact ⟨p, ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩, hpe⟩
    rw [← hκτ] at hxΛ
    obtain ⟨⟨y1, t1⟩, ⟨hy1, ht1⟩, hx1⟩ := hxΛ
    have hy1L : y1 ∈ {z | G z = 1} := by
      obtain ⟨z, hz, rfl⟩ := hy1; exact hL1 _ hz.2
    have hρx : ρ' (κ (y1, t1)) = (y1, t1) := hc.ρκ (y1, t1) ⟨hy1L, ht1⟩
    rw [hx1] at hρx
    rw [hρx]
    exact hΛV hy1

/-- **`f(face σ)` as a collared manifold**: if `f(face σ) ⊆ Q` is a product in the collar
(`κ ((f(face σ) ∩ ∂N) × [-1,1]) = f(face σ) ∩ shell`) and the slab of `Q` lies in the shell,
the collar restricts to a collar of `∂N ∩ f(face σ)` in `f(face σ)`. -/
theorem faceV_collar {σ : Finset (Fin (N + 1))} {G : (Fin d → ℝ) → ℝ}
    (hLp : IsCompactPolyhedron (f '' face σ ∩ {z | G z = 1}))
    {θ : ℝ} {Q : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
    {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar Q {z | G z = 1} κ ρ' g)
    (hsh : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 → (1 + θ)⁻¹ ≤ G x ∧ G x ≤ (1 - θ)⁻¹)
    (hκσ : κ '' ((f '' face σ ∩ {z | G z = 1}) ×ˢ Icc (-1 : ℝ) 1) =
      f '' face σ ∩ {z | (1 + θ)⁻¹ ≤ G z ∧ G z ≤ (1 - θ)⁻¹})
    (hσQ : f '' face σ ⊆ Q) :
    RelRegNbhd.IsTwoSidedCollar (f '' face σ) ({z | G z = 1} ∩ f '' face σ) κ ρ' g := by
  refine hc.restrict hσQ (by rw [Set.inter_comm]; exact hLp) (fun y hy t ht => ?_)
    (fun x hx h1 h2 => ?_)
  · have : κ (y, t) ∈ κ '' ((f '' face σ ∩ {z | G z = 1}) ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨(y, t), ⟨⟨hy.2, hy.1⟩, ht⟩, rfl⟩
    rw [hκσ] at this
    exact this.1
  · have hx' : x ∈ κ '' ((f '' face σ ∩ {z | G z = 1}) ×ˢ Icc (-1 : ℝ) 1) := by
      rw [hκσ]; exact ⟨hx, hsh x (hσQ hx) h1 h2⟩
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx'
    rw [hc.ρκ _ ⟨hy.2, ht⟩]
    exact hy.1

end Weber

end TopComb.HW
