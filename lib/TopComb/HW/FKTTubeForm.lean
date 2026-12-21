module

public import TopComb.HW.FKTLemma6Main
public import TopComb.HW.FKTSliceWeber

@[expose] public section

/-!
# The structure of `f` near Weber's neighbourhood in the situation of Prop. 7

Weber's Lemma 6 (`weber_lemma6`, `HW/FKTLemma6Main.lean`) uses the structure `WeberTubeForm` of
`f` near Weber's neighbourhood `N = {Φ.gauge λ δ ≤ 1}` of the image of the common simplex `γ`:
cones from the centre `c = f(b)` (`b` the barycentre of `γ`), the join forms of `f(σ)`, `f(τ)` on
`∂N = ∂Δ_λ * S`, and the outer slice of `τ` on `∂N`. This file derives it from W1
(`exists_tube_far`, `exists_cone_of_gauge`) and W2 (`join_form_of_mem`) for a map affine on a
subdivision `L₁` of `K` with Weber's invariant and a simplex `γ ∈ L₁` in the common face `σ ∩ τ`.

* `FarCond.mono`: the far condition on a smaller set.
* `TubeFrame.base_subset_image`: `∂Δ_λ ⊆ f(conv γ)` for `λ ≤ 1`.
* `injOn_good`: a point of a face that meets `σ` cleanly or contains `σ ∩ τ`, with the same
  image as a point of `γ ⊆ σ ∩ τ`, is that point.
* `exists_weberTubeForm`: **`WeberTubeForm` for all small `δ`.**
* `weber_lemma6_of_subdiv`: Weber's Lemma 6 (`weber_lemma6`) with `WeberTubeForm` discharged.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-- The far condition on a smaller set. -/
theorem FarCond.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} {X Y : Set E} {b : E}
    {G : (Fin d → ℝ) → ℝ} (h : FarCond L f X b G) (hYX : Y ⊆ X) : FarCond L f Y b G :=
  fun s hs hbs y hys hyY => h s hs hbs y hys (hYX hyY)

/-- **`∂Δ_λ ⊆ f(conv γ)`** for `0 < λ ≤ 1`: the shrunken boundary of the image simplex lies in
the image of `γ`. -/
theorem TubeFrame.base_subset_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f) {γ : Finset E}
    (hγ : γ ∈ L.faces) {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Φ.base lam ⊆ f '' convexHull ℝ (γ : Set E) := by
  classical
  rintro y ⟨hω, hP⟩
  obtain ⟨A, hA⟩ := hf γ hγ
  have hAγ : ∀ e ∈ γ, A e = f e := fun e he => (hA (subset_convexHull ℝ _ he)).symm
  have hle := (Φ.gaugeP_le_iff hlam0 y 1).1 hP.le
  have hcard : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
  have hq : ∑ e ∈ γ, frameWeights Φ y e • e ∈ convexHull ℝ (γ : Set E) := by
    refine Finset.mem_convexHull'.2 ⟨_, fun e he => ?_, sum_frameWeights Φ y, rfl⟩
    simp only [frameWeights, he, dite_true]
    have h1 := hle ⟨e, he⟩
    have h2 : 0 ≤ (Fintype.card γ : ℝ) * Φ.μ ⟨e, he⟩ y := by nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) hcard
  refine ⟨_, hq, ?_⟩
  rw [hA hq, affine_frameWeights Φ A hAγ y, ← Φ.eq_proj_of_ω_eq_zero hω]

section Weber

variable {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
  {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ τ : Finset (Fin (N + 1))}
  {γ : Finset (Fin (N + 1) → ℝ)}

/-- A point of a face `T` that meets `σ` cleanly or contains `σ ∩ τ`, with the same image as a
point of `γ ⊆ σ ∩ τ`, is that point (`f` injective on the faces). -/
theorem injOn_good (hf : WInv K f) (hσK : σ ∈ K.faces)
    (hγστ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face (σ ∩ τ)) {T : Finset (Fin (N + 1))}
    (hT : T ∈ K.faces) (hgood : Clean f σ T ∨ σ ∩ τ ⊆ T) {x y : Fin (N + 1) → ℝ}
    (hx : x ∈ face T) (hy : y ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ))) (hxy : f x = f y) :
    x = y := by
  have hyστ := hγστ hy
  rcases hgood with hcl | hsub
  · have hyσ : y ∈ face σ := ⟨hyστ.1, hyστ.2.trans inter_subset_left⟩
    obtain ⟨z, hz, hzy⟩ := hcl ⟨⟨y, hyσ, rfl⟩, ⟨x, hx, hxy⟩⟩
    rw [face_inter] at hz
    have h1 : z = x := hf.2.1 T hT hz.2 hx (hzy.trans hxy.symm)
    have h2 : z = y := hf.2.1 σ hσK hz.1 hyσ hzy
    exact h1.symm.trans h2
  · exact hf.2.1 T hT hx ⟨hyστ.1, hyστ.2.trans hsub⟩ hxy

/-- The image of a domain join over `conv s`, `f` affine there. -/
theorem image_joinSet_subset {s : Finset (Fin (N + 1) → ℝ)} (hs : s ∈ L₁.faces)
    (hfL : AffOn L₁ f) {A B : Set (Fin (N + 1) → ℝ)}
    (hA : A ⊆ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)))
    (hB : B ⊆ convexHull ℝ (s : Set (Fin (N + 1) → ℝ))) :
    f '' joinSet A B ⊆ joinSet (f '' A) (f '' B) := by
  obtain ⟨F, hF⟩ := hfL s hs
  rintro _ ⟨x, (⟨hxA | hxB⟩ | hx), rfl⟩
  · exact Or.inl (Or.inl ⟨x, hxA, rfl⟩)
  · exact Or.inl (Or.inr ⟨x, hxB, rfl⟩)
  · obtain ⟨u, hu, z, hz, hxs⟩ := by simpa only [mem_iUnion, exists_prop] using hx
    have hseg : segment ℝ u z ⊆ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) :=
      (convex_convexHull ℝ _).segment_subset (hA hu) (hB hz)
    refine Or.inr (mem_iUnion₂.2 ⟨f u, ⟨u, hu, rfl⟩, mem_iUnion₂.2 ⟨f z, ⟨z, hz, rfl⟩, ?_⟩⟩)
    rw [hF (hseg hxs), hF (hA hu), hF (hB hz), ← image_segment]
    exact ⟨x, hxs, rfl⟩

/-- **`WeberTubeForm` in the situation of Prop. 7** (W1, W2). Let `f` be affine on a subdivision
`L₁` of `K` and satisfy Weber's invariant, `σ, τ` faces of `K`, and `γ` a simplex of `L₁` in the
common face `σ ∩ τ`, with a frame `Φ` of `f(γ)` and `0 < λ < 1`. Then for all small `δ` the
structure `WeberTubeForm K f σ τ Φ λ δ b` holds (`b` the barycentre of `γ`): `f(b)` is the
centre of `N`; for every face `T` that meets `σ` cleanly or contains `σ ∩ τ`, `f(T) ∩ N` is the
cone from `f(b)` over `f(T) ∩ ∂N` inside `f(T)`; `f(σ) ∩ ∂N = ∂Δ_λ * f(Λ_σ)`,
`f(τ) ∩ ∂N ⊆ ∂Δ_λ * f(Λ_τ)`; and the outer slice of `τ` meets `∂N` only in `f(Λ_τ)`. -/
theorem exists_weberTubeForm (hL₁ : IsSubdiv K L₁) (hfL : AffOn L₁ f) (hf : WInv K f)
    (hσK : σ ∈ K.faces) (hτK : τ ∈ K.faces) (hγ : γ ∈ L₁.faces)
    (hγστ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face (σ ∩ τ)) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → WeberTubeForm K f σ τ Φ lam δ (bary γ) := by
  classical
  set good : Set (Finset (Fin (N + 1))) := {T | T ∈ K.faces ∧ (Clean f σ T ∨ σ ∩ τ ⊆ T)}
    with hgood
  have hgfin : good.Finite := (Set.toFinite K.faces).subset fun T hT => hT.1
  have hXL : spaceOf good ⊆ L₁.space := by
    rw [hL₁.space_eq]
    intro x hx
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact face_subset_space hT.1 hxT
  have hXc : IsClosed (spaceOf good) :=
    hgfin.isClosed_biUnion fun T _ => (isCompact_face T).isClosed
  have hinj : ∀ x ∈ spaceOf good, ∀ y ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)),
      f x = f y → x = y := by
    intro x hx y hy hxy
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact injOn_good hf hσK hγστ hT.1 hT.2 hxT hy hxy
  obtain ⟨δ₀, hδ₀, hfar⟩ := exists_tube_far hL₁.finite hfL hXL hXc hγ Φ hinj hlam0 hlam1
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ => ?_⟩
  set G := Φ.gauge lam δ with hGdef
  set b := bary γ with hbdef
  set c := vcentre (fun e : γ => f e.1) with hcdef
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hbγ : b ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) := bary_mem hγne
  have hfb : f b = c := f_bary hfL hγ
  have hG : IsGaugeAt (f b) G := by rw [hfb]; exact Φ.isGaugeAt hlam0 hδ
  have hσg : σ ∈ good := ⟨hσK, Or.inr inter_subset_left⟩
  have hτg : τ ∈ good := ⟨hτK, Or.inr inter_subset_right⟩
  -- the cone structure on a good face
  have hconeT : ∀ T ∈ good, ∀ x ∈ face T, G (f x) ≤ 1 →
      ∃ s ∈ L₁.faces, b ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧
        x ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧
        convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ face T ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t) ∧
        (x ≠ b → ∃ y ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)), G (f y) = 1 ∧
          ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y t) := by
    intro T hT x hx hxG
    have hTL : face T ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hT.1
    refine exists_cone_of_gauge hfL (hL₁.isSubOf T hT.1) hTL hG
      (fun x hx h => injOn_good hf hσK hγστ hT.1 hT.2 hx hbγ h)
      ((hfar δ hδ hδδ₀).mono fun x hx => mem_iUnion₂.2 ⟨T, hT, hx⟩) x hx hxG
  have hfarT : ∀ T ∈ good, FarCond L₁ f (face T) b G := fun T hT =>
    (hfar δ hδ hδδ₀).mono fun x hx => mem_iUnion₂.2 ⟨T, hT, hx⟩
  have hinjT : ∀ T ∈ good, ∀ x ∈ face T, ∀ y ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)),
      f x = f y → x = y := fun T hT x hx y hy h => injOn_good hf hσK hγστ hT.1 hT.2 hx hy h
  have hbase : Φ.base lam ⊆ f '' convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) :=
    Φ.base_subset_image hfL hγ hlam0 hlam1.le
  -- `f(T) ∩ ∂N ⊆ ∂Δ_λ * f(Λ_T)` for a good face
  have hjoin : ∀ T ∈ good, f '' face T ∩ {y | G y = 1} ⊆
      joinSet (Φ.base lam) (f '' {x | x ∈ face T ∧ f x ∈ Φ.link δ}) := by
    rintro T hT _ ⟨⟨x, hx, rfl⟩, hxG⟩
    have hTL : face T ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hT.1
    obtain ⟨s, hs, hγs, hsT, hxj⟩ := join_form_of_mem hfL (hL₁.isSubOf T hT.1) hTL hγ Φ
      (hinjT T hT) hlam0 hlam1.le hδ (hfarT T hT) hx hxG
    have hγsc : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆
        convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) := convexHull_mono (Finset.coe_subset.2 hγs)
    have h1 := image_joinSet_subset hs hfL
      (A := {x | x ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ∧ Φ.gauge lam δ (f x) = 1})
      (B := {z | z ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧ f z ∈ Φ.link δ})
      (fun z hz => hγsc hz.1) (fun z hz => hz.1) ⟨x, hxj, rfl⟩
    refine joinSet_mono ?_ ?_ h1
    · rintro _ ⟨z, ⟨hzγ, hzG⟩, rfl⟩
      have hω := ω_f_of_mem hfL hγ Φ hzγ
      refine ⟨hω, ?_⟩
      have : G (f z) = Φ.gaugeP lam (f z) := by
        rw [hGdef, TubeFrame.gauge, hω, norm_zero, zero_div, add_zero]
      rw [← this]; exact hzG
    · rintro _ ⟨z, ⟨hzs, hzS⟩, rfl⟩
      exact ⟨z, ⟨hsT hzs, hzS⟩, rfl⟩
  refine ⟨⟨b, ⟨(hγστ hbγ).1, (hγστ hbγ).2.trans inter_subset_left⟩, hfb⟩,
    ?_, ?_, ?_, hjoin τ hτg, ?_⟩
  · -- the cones
    rintro T hT hgd _ ⟨x, hx, rfl⟩ hxG
    obtain ⟨s, hs, hbs, hxs, hsT, hrad, hbd⟩ := hconeT T ⟨hT, hgd⟩ x hx hxG
    by_cases hxb : x = b
    · left; rw [hxb, hfb]
    obtain ⟨y, hys, hyG, t, ht, rfl⟩ := hbd hxb
    right
    refine ⟨f y, ⟨⟨y, hsT hys, rfl⟩, hyG⟩, t, ⟨ht.1.le, ht.2⟩, ?_⟩
    rw [radial_of_affOn hfL hs hbs hys t ⟨ht.1.le, ht.2⟩, hfb, smul_add_eq_lineMap]
  · -- the cones lie in `f(T)`
    rintro T hT hgd _ ⟨_, ⟨⟨x, hx, rfl⟩, hxG⟩, t, ht, rfl⟩
    obtain ⟨s, hs, hbs, hxs, hsT, hrad, -⟩ := hconeT T ⟨hT, hgd⟩ x hx hxG.le
    refine ⟨AffineMap.lineMap b x t, hsT ((convex_convexHull ℝ _).lineMap_mem hbs hxs ht), ?_⟩
    rw [hrad t ht, hfb, smul_add_eq_lineMap]
  · -- the join form of `f(σ)`
    refine (hjoin σ hσg).antisymm fun y hy => ⟨?_, Φ.joinSet_base_subset hlam0 hδ
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) y hy⟩
    rcases hy with (hyb | ⟨x, hx, rfl⟩) | hy
    · obtain ⟨x, hx, rfl⟩ := hbase hyb
      exact ⟨x, ⟨(hγστ hx).1, (hγστ hx).2.trans inter_subset_left⟩, rfl⟩
    · exact ⟨x, hx.1, rfl⟩
    · obtain ⟨u, hu, w, ⟨z, hz, rfl⟩, hyseg⟩ := by
        simpa only [mem_iUnion, exists_prop] using hy
      obtain ⟨xu, hxu, rfl⟩ := hbase hu
      obtain ⟨s, hs, hγs, hzs, hsT⟩ := exists_star_simplex (hL₁.isSubOf σ hσK)
        (hL₁.space_eq ▸ face_subset_space hσK) hγ (hfarT σ hσg) hz.1
        (Φ.gauge_of_mem_link hδ hz.2).le
      have hxus : xu ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) :=
        convexHull_mono (Finset.coe_subset.2 hγs) hxu
      have hzs' := intrinsicInterior_subset hzs
      obtain ⟨F, hF⟩ := hfL s hs
      have hseg := (convex_convexHull ℝ _).segment_subset hxus hzs'
      rw [hF hxus, hF hzs', ← image_segment] at hyseg
      obtain ⟨x, hx, rfl⟩ := hyseg
      exact ⟨x, hsT (hseg hx), hF (hseg hx)⟩
  · -- the outer slice on `∂N`
    rintro _ ⟨⟨x, ⟨hxτ, -, t, ht, hxt⟩, rfl⟩, hxG⟩
    have hxG' : G (f x) = 1 := hxG
    obtain ⟨s, hs, hbs, hxs, -, hrad, -⟩ := hconeT τ hτg x hxτ hxG'.le
    have hGt : G (f (AffineMap.lineMap b x t)) = t := by
      rw [hrad t ⟨ht.1.le, ht.2⟩, hG.lineMap _ t ht.1.le, hxG', mul_one]
    have ht1 : t = 1 := by rw [← hGt]; exact Φ.gauge_of_mem_link hδ hxt.2
    subst ht1
    rw [AffineMap.lineMap_apply_one] at hxt
    exact ⟨x, hxt, rfl⟩

/-- **Weber's Lemma 6 in the situation of Prop. 7** (`weber_lemma6` with `WeberTubeForm` from
`exists_weberTubeForm`). Let `f` be affine on a subdivision `L₁` of `K` and satisfy Weber's
invariant, `σ, τ` faces of `K` as in `weber_lemma6`, and `γ ∈ L₁` a simplex in the common face
`σ ∩ τ` with `#γ = #(σ ∩ τ)`, with a frame `Φ` of `f(γ)` and `0 < λ < 1`. Then for all small `δ`
and all `J, J', B` with a)–f) of Lemma 5 (`WeberLemma5Props`) and `WeberLemma5Extra`, there is a
move `Ψ` with the conclusions of `weber_lemma6`. -/
theorem weber_lemma6_of_subdiv (hL₁ : IsSubdiv K L₁) (hfL : AffOn L₁ f) (hf : WInv K f)
    (hσK : σ ∈ K.faces) (hτK : τ ∈ K.faces) (hστ : ¬ σ ⊆ τ) (hτσ : ¬ τ ⊆ σ) (hγ : γ ∈ L₁.faces)
    (hγστ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face (σ ∩ τ)) (hcard : #γ = #(σ ∩ τ))
    {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {n : ℕ} (hσn : #σ ≤ n + 1) (hτn : #τ ≤ n + 1) (hdn : 3 * n + 3 ≤ 2 * d)
    (hp : 3 ≤ #σ) {r : ℕ} {T : Fin r → Finset (Fin (N + 1))} (hT : ∀ j, T j ∈ K.faces)
    (hTσ : ∀ j, ¬ σ ⊆ T j) (hfar : ∀ T' ∈ K.faces, Disjoint σ T' → ∃ j, T j = T') :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ J J' B : Set (Fin d → ℝ),
      WeberLemma5Props Φ lam δ f (bary γ) σ τ T J J' B →
      WeberLemma5Extra K f σ τ Φ lam δ (bary γ) J J' B →
      ∃ Ψ : (Fin d → ℝ) → Fin d → ℝ,
        IsStarMove K σ f Ψ (J ∪ coneSet (vcentre (fun e : γ => f e.1)) J') ∧
        WInv K (starMove K σ Ψ f) ∧
        (∀ j, Clean f σ (T j) → Clean (starMove K σ Ψ f) σ (T j)) ∧
        starMove K σ Ψ f '' (face σ ∩ {x | Φ.gauge lam δ (f x) ≤ 1}) ∩
            starMove K σ Ψ f '' (face τ ∩ {x | Φ.gauge lam δ (f x) ≤ 1}) ⊆
          {y | Φ.ω y = 0 ∧ Φ.gauge lam δ y ≤ 1} ∧
        Disjoint (starMove K σ Ψ f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}))
          (starMove K σ Ψ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
            (fun x => Φ.gauge lam δ (f x))) := by
  obtain ⟨δ₀, hδ₀, htube⟩ := exists_weberTubeForm hL₁ hfL hf hσK hτK hγ hγστ Φ hlam0 hlam1
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ J J' B h5 hX => ?_⟩
  exact weber_lemma6 hf hσK hτK hστ hτσ Φ hlam0 hδ (by rw [Fintype.card_coe, hcard]) hσn hτn
    hdn hp hT hTσ hfar h5 (htube δ hδ hδδ₀) hX

end Weber

end TopComb.HW
