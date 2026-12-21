module

public import TopComb.HW.FKTWeberDisj
public import TopComb.HW.FKTProp4

@[expose] public section

/-!
# Step B of Weber's theorem: the parts of Lemma 6 that do not use the ball `J` (W7)

Weber's Lemma 6 ([We67, §6]) changes `f₁` to `f₂'` so that
1) `f₂'(B₁ᵖ) ∩ f₂'(B₁^q) = f₂'(σ^r)` and 2) `f₂'(B₂ᵖ) ∩ f₂'(τ₂^{q-r}) = ∅`, keeping the good
properties of `f₁`. The new embedding of `σ^p` is the old one on `∂σ^p`, the cone from `f₁(η̂^r)`
over a new embedding of the link ball on `B₁ᵖ`, and a ball of the ball `J` of Lemma 5 (Prop. 4)
on `B₂ᵖ`; an ambient isotopy `Ψ` of `ℝ^m`, fixed outside `J ∪ (J^{m-1} * f₁(η̂^r))`, carries
the old embedding to the new one, and `f₂' = Ψ ∘ f₁` on the star of `σ^p`, `f₁` elsewhere.

This file contains the parts that do not depend on the construction of `J`:

* `WeberLemma5Concl`: **the conclusion of Lemma 5 as a statement** (the interface for W7; it is
  a definition, used only as a hypothesis, not an axiom; `WeberLemma5Props` for given
  `J, J', B`). Its d) is read as "`J` meets the image
  of a face `T` of `Q`, or of a face not adjacent to `σ^p`, only in `f(σ^p ∩ T)`" (see the
  docstring).
* `starSet`, `starMove`: the closed star of `σ` and the map `Ψ ∘ f` on it, `f` elsewhere.
* `starMove_eqOn`, `winv_starMove`, `clean_starMove`, `injOn_starMove`: **the move keeps
  Weber's invariant, the injectivity on `|L|` and the clean pairs** whenever `Ψ` is injective
  and PL on the image of the star, fixes the images of the faces of the star that do not
  contain `σ`, is the identity outside a set `W` that it maps into itself, and `W` meets the image
  of each face `T` concerned only in `f(σ ∩ T)` (Weber's support `J ∪ (J^{m-1} * f₁(η̂^r))`).
* `support_inter_subset`: Weber's support `J ∪ (J' * c)` meets the image of a face `T` only in
  the image of `σ ∩ T`, from Lemma 5 d) and the cone structure of the faces in `N` (W1).
* `inter_coneSet`, `inter_joinSet_base`: cones from `c` over subsets of a level set of a gauge
  about `c` meet in the cone over the intersection; joins `∂Δ_λ * A` over subsets `A` of the link
  sphere meet in the join over the intersection (uniqueness of the join coordinates of `∂N`).
* `weber_lemma6_one`: **1) of Lemma 6 from the cone and join structure**: if the new image of
  `B₁ᵖ` is the cone from `f(b)` over `∂Δ_λ * Λ'` and `f(B₁^q)` the cone over `∂Δ_λ * Λ_q`, with
  `Λ' ∩ Λ_q = ∅` in the link sphere, the two meet only in `Δ_λ = f(γ_λ)`.
* `weber_lemma6_two`: **2) of Lemma 6 from the disjoint ball of Prop. 4**: if the double set
  `f(B₂ᵖ) ∩ f(τ₂)` lies in `J` (Lemma 5 e)) and the new image of `B₂ᵖ` is the old one outside
  `J` together with a ball `Dₐ ⊆ J` disjoint from `J ∩ f(τ₂)`, then it misses `f(τ₂)`.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Piecewise affine maps on finite unions of faces -/

/-- A map piecewise affine on finitely many closed faces is piecewise affine on their union. -/
theorem isPiecewiseAffineOn_biUnion_face {F : Set (Finset (Fin (N + 1)))}
    {g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hg : ∀ T ∈ F, TauCeti.IsPiecewiseAffineOn g (face T)) :
    TauCeti.IsPiecewiseAffineOn g (⋃ T ∈ F, face T) := by
  classical
  choose n C A hC hcov heq using fun T : F => TauCeti.isPiecewiseAffineOn_iff.1 (hg T.1 T.2)
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Σ T : F, Fin (n T))
    (C := fun p => C p.1 p.2 ∩ face p.1.1) (A := fun p => A p.1 p.2)
    (fun p => (hC p.1 p.2).inter (isConvexPolyhedron_face _)) ?_ ?_
  · intro x hx
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨T, hT⟩ hxT)
    exact mem_iUnion.2 ⟨⟨⟨T, hT⟩, i⟩, hi, hxT⟩
  · rintro ⟨T, i⟩ x ⟨-, hxC, hxT⟩
    exact heq T i ⟨hxT, hxC⟩

/-! ### The move on the star of `σ` -/

/-- The closed star of `σ` in `K`: the union of the closed faces of `K` containing `σ`. -/
def starSet (K : Cx N) (σ : Finset (Fin (N + 1))) : Set (Fin (N + 1) → ℝ) :=
  ⋃ T ∈ {T | T ∈ K.faces ∧ σ ⊆ T}, face T

open Classical in
/-- **The move of Lemma 6**: `Ψ ∘ f` on the closed star of `σ`, `f` elsewhere. -/
def starMove (K : Cx N) (σ : Finset (Fin (N + 1))) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  if x ∈ starSet K σ then Ψ (f x) else f x

theorem starMove_of_mem {K : Cx N} {σ : Finset (Fin (N + 1))} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin (N + 1) → ℝ} (hx : x ∈ starSet K σ) :
    starMove K σ Ψ f x = Ψ (f x) := by
  classical
  simp [starMove, hx]

theorem starMove_of_notMem {K : Cx N} {σ : Finset (Fin (N + 1))} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin (N + 1) → ℝ} (hx : x ∉ starSet K σ) :
    starMove K σ Ψ f x = f x := by
  classical
  simp [starMove, hx]

theorem face_subset_starSet {K : Cx N} {σ T : Finset (Fin (N + 1))} (hT : T ∈ K.faces)
    (hσT : σ ⊆ T) : face T ⊆ starSet K σ := fun _ hx =>
  mem_iUnion₂.2 ⟨T, ⟨hT, hσT⟩, hx⟩

theorem face_empty_eq : face (∅ : Finset (Fin (N + 1))) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h1 := hx.1.2
  have h0 : ∑ v, x v = 0 := Finset.sum_eq_zero fun v _ => by
    by_contra hv
    have : v ∈ supp x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    exact Finset.notMem_empty v (hx.2 this)
  rw [h1] at h0
  exact one_ne_zero h0

/-- The hypotheses of the move of Lemma 6: `Ψ` is injective and piecewise affine on the image of
the star of `σ`, fixes the images of the faces of the star that do not contain `σ`, is the
identity outside `W` and maps `W` into itself (on the image of the star). -/
structure IsStarMove (K : Cx N) (σ : Finset (Fin (N + 1))) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (Ψ : (Fin d → ℝ) → Fin d → ℝ) (W : Set (Fin d → ℝ)) : Prop where
  inj : InjOn Ψ (f '' starSet K σ)
  pa : TauCeti.IsPiecewiseAffineOn Ψ (f '' starSet K σ)
  fix : ∀ T ∈ K.faces, ¬ σ ⊆ T → ∀ x ∈ face T ∩ starSet K σ, Ψ (f x) = f x
  out : ∀ y ∈ f '' starSet K σ, y ∉ W → Ψ y = y
  maps : ∀ y ∈ f '' starSet K σ, y ∈ W → Ψ y ∈ W

variable {K : Cx N} {σ : Finset (Fin (N + 1))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {Ψ : (Fin d → ℝ) → Fin d → ℝ} {W : Set (Fin d → ℝ)}

/-- **The move does not change `f` on the faces not containing `σ`.** -/
theorem starMove_eqOn (h : IsStarMove K σ f Ψ W) {T : Finset (Fin (N + 1))} (hT : T ∈ K.faces)
    (hσT : ¬ σ ⊆ T) : EqOn (starMove K σ Ψ f) f (face T) := by
  intro x hx
  by_cases hxs : x ∈ starSet K σ
  · rw [starMove_of_mem hxs, h.fix T hT hσT x ⟨hx, hxs⟩]
  · exact starMove_of_notMem hxs

/-- A point of the star whose image is not moved into `W`. -/
theorem starMove_eq_of_notMem (h : IsStarMove K σ f Ψ W) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ starSet K σ) (hxW : f x ∉ W) : starMove K σ Ψ f x = f x := by
  rw [starMove_of_mem hx, h.out _ ⟨x, hx, rfl⟩ hxW]

/-- **The move keeps the injectivity on `|L|`**, for `S` closed under faces and `σ ∉ S`. -/
theorem injOn_starMove (h : IsStarMove K σ f Ψ W) {S : Set (Finset (Fin (N + 1)))}
    (hSK : S ⊆ K.faces) (hσS : σ ∉ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    (hσ : σ.Nonempty) (hfS : InjOn f (spaceOf S)) : InjOn (starMove K σ Ψ f) (spaceOf S) := by
  have heq : EqOn (starMove K σ Ψ f) f (spaceOf S) := fun x hx => by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact starMove_eqOn h (hSK hT) (not_subset_of_notMem hσS hdown hσ hT) hxT
  exact hfS.congr heq.symm

/-- **The move keeps the clean pairs** `(σ, T)` for the faces `T ∌ σ` whose image meets `W`
only in `f(σ ∩ T)`. -/
theorem clean_starMove (h : IsStarMove K σ f Ψ W) (hf : WInv K f) (hσK : σ ∈ K.faces)
    {T : Finset (Fin (N + 1))} (hT : T ∈ K.faces) (hσT : ¬ σ ⊆ T)
    (hWT : W ∩ f '' face T ⊆ f '' face (σ ∩ T)) (hcl : Clean f σ T) :
    Clean (starMove K σ Ψ f) σ T := by
  have hσs : face σ ⊆ starSet K σ := face_subset_starSet hσK subset_rfl
  have hfix : ∀ z ∈ face (σ ∩ T), starMove K σ Ψ f z = f z := fun z hz =>
    starMove_eqOn h hT hσT ((face_inter σ T ▸ hz).2)
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', hx'y⟩⟩
  rw [starMove_eqOn h hT hσT hx'] at hx'y
  rw [starMove_of_mem (hσs hx)] at hx'y ⊢
  by_cases hxW : f x ∈ W
  · -- the moved point lies in `W ∩ f(T) ⊆ f(σ ∩ T)`, where `Ψ` is the identity
    obtain ⟨z, hz, hzy⟩ := hWT ⟨hx'y ▸ h.maps _ ⟨x, hσs hx, rfl⟩ hxW, ⟨x', hx', hx'y⟩⟩
    have hzσ : z ∈ face σ := ((face_inter σ T ▸ hz).1)
    have hΨz : Ψ (f z) = f z :=
      (starMove_of_mem (Ψ := Ψ) (f := f) (hσs hzσ)).symm.trans (hfix z hz)
    have hfz : f z = f x := h.inj ⟨z, hσs hzσ, rfl⟩ ⟨x, hσs hx, rfl⟩ (by rw [hΨz, hzy])
    have hzx : z = x := hf.2.1 σ hσK hzσ hx hfz
    subst hzx
    exact ⟨z, hz, (hfix z hz).trans hΨz.symm⟩
  · rw [h.out _ ⟨x, hσs hx, rfl⟩ hxW] at hx'y ⊢
    obtain ⟨z, hz, hzx⟩ := hcl ⟨⟨x, hx, rfl⟩, ⟨x', hx', hx'y⟩⟩
    exact ⟨z, hz, by rw [hfix z hz, hzx]⟩

/-- **The move keeps Weber's invariant** when `W` misses the images of the faces disjoint from
`σ`. -/
theorem winv_starMove (h : IsStarMove K σ f Ψ W) (hf : WInv K f) (hσK : σ ∈ K.faces)
    (hWfar : ∀ T ∈ K.faces, Disjoint σ T → Disjoint W (f '' face T)) :
    WInv K (starMove K σ Ψ f) := by
  classical
  have hσne := K.nonempty_of_mem σ hσK
  have hpa : TauCeti.IsPiecewiseAffineOn f K.space := isPLOn_iff_isPiecewiseAffineOn.1 hf.1
  -- piecewise affine on each face
  have hface : ∀ T ∈ K.faces, TauCeti.IsPiecewiseAffineOn (starMove K σ Ψ f) (face T) := by
    intro T hT
    have hfT := hpa.mono (face_subset_space hT)
    by_cases hσT : σ ⊆ T
    · have hsub := face_subset_starSet hT hσT
      refine (h.pa.comp hfT fun x hx => ⟨x, hsub hx, rfl⟩).congr fun x hx => ?_
      exact starMove_of_mem (hsub hx)
    · exact hfT.congr (starMove_eqOn h hT hσT)
  have hspace : K.space = ⋃ T ∈ K.faces, face T := by
    ext x
    refine ⟨fun hx => mem_iUnion₂.2 ⟨supp x, hx.2.2, ⟨hx.1, hx.2.1⟩, subset_rfl⟩, fun hx => ?_⟩
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact face_subset_space hT hxT
  -- a moved point of a face containing `σ` lies in `f(T) ∪ W`
  have hmoved : ∀ T ∈ K.faces, σ ⊆ T → ∀ x ∈ face T,
      starMove K σ Ψ f x = f x ∨ starMove K σ Ψ f x ∈ W := by
    intro T hT hσT x hx
    have hxs := face_subset_starSet hT hσT hx
    by_cases hxW : f x ∈ W
    · exact Or.inr (by rw [starMove_of_mem hxs]; exact h.maps _ ⟨x, hxs, rfl⟩ hxW)
    · exact Or.inl (starMove_eq_of_notMem h hxs hxW)
  refine ⟨isPLOn_iff_isPiecewiseAffineOn.2 (hspace ▸ isPiecewiseAffineOn_biUnion_face hface),
    fun T hT => ?_, fun T₁ hT₁ T₂ hT₂ hdis => ?_⟩
  · -- injective on each face
    by_cases hσT : σ ⊆ T
    · have hsub := face_subset_starSet hT hσT
      intro x hx x' hx' hxx
      rw [starMove_of_mem (hsub hx), starMove_of_mem (hsub hx')] at hxx
      exact hf.2.1 T hT hx hx' (h.inj ⟨x, hsub hx, rfl⟩ ⟨x', hsub hx', rfl⟩ hxx)
    · exact (hf.2.1 T hT).congr (starMove_eqOn h hT hσT).symm
  · -- disjoint faces
    have key : ∀ T₁ ∈ K.faces, ∀ T₂ ∈ K.faces, Disjoint T₁ T₂ → σ ⊆ T₁ →
        Disjoint (starMove K σ Ψ f '' face T₁) (starMove K σ Ψ f '' face T₂) := by
      intro T₁ hT₁ T₂ hT₂ hdis hσT₁
      have hσT₂ : ¬ σ ⊆ T₂ := fun h2 => by
        obtain ⟨i, hi⟩ := hσne
        exact Finset.disjoint_left.1 hdis (hσT₁ hi) (h2 hi)
      have hdσ : Disjoint σ T₂ := Finset.disjoint_of_subset_left hσT₁ hdis
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
      rw [starMove_eqOn h hT₂ hσT₂ hx'] at hxx'
      rcases hmoved T₁ hT₁ hσT₁ x hx with he | hW
      · rw [he] at hxx'
        exact Set.disjoint_left.1 (hf.2.2 T₁ hT₁ T₂ hT₂ hdis) ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
      · exact Set.disjoint_left.1 (hWfar T₂ hT₂ hdσ) hW ⟨x', hx', hxx'⟩
    by_cases h1 : σ ⊆ T₁
    · exact key T₁ hT₁ T₂ hT₂ hdis h1
    by_cases h2 : σ ⊆ T₂
    · exact (key T₂ hT₂ T₁ hT₁ hdis.symm h2).symm
    rw [(starMove_eqOn h hT₁ h1).image_eq, (starMove_eqOn h hT₂ h2).image_eq]
    exact hf.2.2 T₁ hT₁ T₂ hT₂ hdis

/-! ### Cones over a level set and joins in `∂N` -/

/-- **Cones from the centre of a gauge over subsets of the unit level set meet in the cone over
the intersection** (a ray from `c` meets `{G = 1}` once). -/
theorem inter_coneSet {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt c G)
    {A A' : Set (Fin d → ℝ)} (hA : ∀ y ∈ A, G y = 1) (hA' : ∀ y ∈ A', G y = 1) :
    coneSet c A ∩ coneSet c A' ⊆ insert c (coneSet c (A ∩ A')) := by
  rintro x ⟨⟨y, hy, t, ht, rfl⟩, ⟨y', hy', t', ht', hxx⟩⟩
  have hlm : ∀ (z : Fin d → ℝ) (s : ℝ), s • z + (1 - s) • c = AffineMap.lineMap c z s :=
    fun z s => by rw [AffineMap.lineMap_apply_module]; module
  have hGt : G (t • y + (1 - t) • c) = t := by
    rw [hlm, hG.lineMap y t ht.1, hA y hy, mul_one]
  have hGt' : G (t' • y' + (1 - t') • c) = t' := by
    rw [hlm, hG.lineMap y' t' ht'.1, hA' y' hy', mul_one]
  have htt : t = t' := by rw [← hGt, ← hGt', hxx]
  subst htt
  rcases eq_or_ne t 0 with h0 | h0
  · left; rw [h0]; simp
  · have hyy : y = y' := by
      have h1 : t • y = t • y' := by
        have := congrArg (· - (1 - t) • c) hxx
        simpa using this
      exact smul_right_injective _ h0 h1
    subst hyy
    exact Or.inr ⟨y, ⟨hy, hy'⟩, t, ht, rfl⟩

/-- The join is monotone in its second set. -/
theorem joinSet_mono_right {V : Type*} [AddCommGroup V] [Module ℝ V] {B A A' : Set V}
    (h : A ⊆ A') : joinSet B A ⊆ joinSet B A' := by
  rintro y ((hyB | hyA) | hy)
  · exact Or.inl (Or.inl hyB)
  · exact Or.inl (Or.inr (h hyA))
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 hy
    exact Or.inr (mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2 ⟨z, h hz, hy⟩⟩)

/-- **The support of Weber's isotopy meets the image of a face only where it may** ([We67, §6],
Lemma 6: the isotopy is fixed outside `W = J ∪ (J' * c)`, `c = f₁(η̂^r)` the centre of `N`). Let
`G` be a gauge about `c`, `J' ⊆ J ∩ {G = 1}`, and let `F` (the image of a face `T`) meet `J` only
in `F_σ` (the image of `σ ∩ T`, Lemma 5 d)). If `F ∩ {G ≤ 1}` is the cone from `c` over
`F ∩ {G = 1}` (W1), the cone from `c` over `F_σ ∩ {G = 1}` lies in `F_σ`, and `c ∈ F` only if
`c ∈ F_σ`, then `W` meets `F` only in `F_σ` (the hypothesis of `clean_starMove`). -/
theorem support_inter_subset {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt c G)
    {J J' F Fσ : Set (Fin d → ℝ)} (hJ' : J' ⊆ J) (hJ'G : ∀ y ∈ J', G y = 1)
    (hd : J ∩ F ⊆ Fσ) (hF : ∀ y ∈ F, G y ≤ 1 → y ∈ insert c (coneSet c (F ∩ {z | G z = 1})))
    (hFσ : coneSet c (Fσ ∩ {z | G z = 1}) ⊆ Fσ) (hc : c ∈ F → c ∈ Fσ) :
    (J ∪ coneSet c J') ∩ F ⊆ Fσ := by
  rintro y ⟨hyJ | hyC, hyF⟩
  · exact hd ⟨hyJ, hyF⟩
  obtain ⟨z, hz, t, ht, rfl⟩ := hyC
  have hlm : t • z + (1 - t) • c = AffineMap.lineMap c z t := by
    rw [AffineMap.lineMap_apply_module]; module
  have hGy : G (t • z + (1 - t) • c) ≤ 1 := by
    rw [hlm, hG.lineMap z t ht.1, hJ'G z hz, mul_one]; exact ht.2
  rcases hF _ hyF hGy with hyc | hyC'
  · rw [hyc] at hyF ⊢; exact hc hyF
  rcases inter_coneSet hG (A := {z}) (A' := F ∩ {z | G z = 1})
    (fun y hy => by rw [hy]; exact hJ'G z hz)
    (fun y hy => hy.2) ⟨⟨z, rfl, t, ht, rfl⟩, hyC'⟩ with hyc | ⟨z', ⟨hz'z, hz'F⟩, t', ht', hyz'⟩
  · rw [hyc] at hyF ⊢; exact hc hyF
  rw [mem_singleton_iff] at hz'z
  subst hz'z
  rw [hyz']
  exact hFσ ⟨z', ⟨hd ⟨hJ' hz, hz'F.1⟩, hz'F.2⟩, t', ht', rfl⟩

namespace TubeFrame

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)

/-- **The join coordinates of `∂N`.** A point `y` of `∂Δ_λ * A` (`A` in the link sphere) with
`ω y ≠ 0` lies in `∂Δ_λ * {z}` for a point `z ∈ A` with `ω z = (δ / ‖ω y‖) ω y`; a point with
`ω y = 0` lies in `∂Δ_λ`. -/
theorem mem_joinSet_base {lam δ : ℝ} (hδ : 0 < δ) {A : Set (Fin d → ℝ)} (hA : A ⊆ Φ.link δ)
    {y : Fin d → ℝ} (hy : y ∈ joinSet (Φ.base lam) A) :
    (Φ.ω y = 0 → y ∈ Φ.base lam) ∧
      (Φ.ω y ≠ 0 → ∃ z ∈ A, Φ.ω z = (δ / ‖Φ.ω y‖) • Φ.ω y ∧ y ∈ joinSet (Φ.base lam) {z}) := by
  rcases hy with (hyB | hyA) | hy
  · exact ⟨fun _ => hyB, fun h => absurd hyB.1 h⟩
  · have hn : ‖Φ.ω y‖ = δ := (hA hyA).2
    refine ⟨fun h => ?_, fun _ => ⟨y, hyA, ?_, Or.inl (Or.inr rfl)⟩⟩
    · rw [h, norm_zero] at hn; exact absurd hn hδ.ne
    · rw [hn, div_self hδ.ne', one_smul]
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨z, hz, s, t, hs, ht, hst, rfl⟩ := mem_iUnion₂.1 hy
    have hω : Φ.ω (s • x + t • z) = t • Φ.ω z := by
      rw [Convex.combo_affine_apply hst, hx.1, smul_zero, zero_add]
    have hn : ‖Φ.ω (s • x + t • z)‖ = t * δ := by
      rw [hω, norm_smul, Real.norm_of_nonneg ht, (hA hz).2]
    refine ⟨fun h0 => ?_, fun h0 => ⟨z, hz, ?_, ?_⟩⟩
    · rw [h0, norm_zero] at hn
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 hn.symm with h | h
        · exact h
        · exact absurd h hδ.ne'
      have hs1 : s = 1 := by linarith
      rw [ht0, hs1, one_smul, zero_smul, add_zero]
      exact hx
    · have ht0 : t ≠ 0 := fun h => h0 (by rw [hω, h, zero_smul])
      rw [hn, hω, smul_smul, show δ / (t * δ) * t = 1 by field_simp, one_smul]
    · exact Or.inr (mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2
        ⟨z, rfl, s, t, hs, ht, hst, rfl⟩⟩)

/-- **Joins `∂Δ_λ * A` over subsets of the link sphere meet in the join over the
intersection** (`∂N = ∂Δ_λ * S` has unique join coordinates). -/
theorem inter_joinSet_base {lam δ : ℝ} (hδ : 0 < δ) {A A' : Set (Fin d → ℝ)}
    (hA : A ⊆ Φ.link δ) (hA' : A' ⊆ Φ.link δ) :
    joinSet (Φ.base lam) A ∩ joinSet (Φ.base lam) A' ⊆ joinSet (Φ.base lam) (A ∩ A') := by
  rintro y ⟨hy, hy'⟩
  by_cases h0 : Φ.ω y = 0
  · exact Or.inl (Or.inl ((Φ.mem_joinSet_base hδ hA hy).1 h0))
  obtain ⟨z, hz, hωz, hyz⟩ := (Φ.mem_joinSet_base hδ hA hy).2 h0
  obtain ⟨z', hz', hωz', -⟩ := (Φ.mem_joinSet_base hδ hA' hy').2 h0
  have hzz : z = z' :=
    Φ.eq_of_coords _ _ (fun i => by rw [(hA hz).1 i, (hA' hz').1 i]) (by rw [hωz, hωz'])
  subst hzz
  exact joinSet_mono_right (by rintro _ rfl; exact ⟨hz, hz'⟩) hyz

/-- The join `∂Δ_λ * A` over a subset of the link sphere lies in `∂N`. -/
theorem joinSet_base_subset {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {A : Set (Fin d → ℝ)}
    (hA : A ⊆ Φ.link δ) : ∀ y ∈ joinSet (Φ.base lam) A, Φ.gauge lam δ y = 1 := fun y hy =>
  (Φ.gauge_eq_one_iff hlam hδ y).2 (joinSet_mono_right hA hy)

/-- **1) of Lemma 6 from the cone and join structure** ([We67, §6]). Let `c` be the centre of
`N` (Weber's `f₁(η̂^r)`), and let the new image of `B₁ᵖ` lie in the cone from `c` over the join
`∂Δ_λ * Λ'` and the image of `B₁^q` in the cone over `∂Δ_λ * Λ_q`, with `Λ', Λ_q` disjoint
subsets of the link sphere (`∂Δ_λ = f(∂γ_λ)` plays the role of `f₁(∂σ^r)`). Then the two meet
only in the shrunken simplex `Δ_λ = {ω = 0} ∩ N`, the image of `γ_λ ⊆ σ^r`. -/
theorem weber_lemma6_one {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    {Λ' Λq P Q : Set (Fin d → ℝ)} (hΛ' : Λ' ⊆ Φ.link δ) (hΛq : Λq ⊆ Φ.link δ)
    (hdis : Disjoint Λ' Λq) (hP : P ⊆ insert (vcentre a) (coneSet (vcentre a)
      (joinSet (Φ.base lam) Λ'))) (hQ : Q ⊆ insert (vcentre a) (coneSet (vcentre a)
      (joinSet (Φ.base lam) Λq))) :
    P ∩ Q ⊆ {y | Φ.ω y = 0 ∧ Φ.gauge lam δ y ≤ 1} := by
  have hG := Φ.isGaugeAt hlam hδ
  have hc : vcentre a ∈ {y | Φ.ω y = 0 ∧ Φ.gauge lam δ y ≤ 1} := by
    refine ⟨Φ.ω_centre, ?_⟩
    have := hG.lineMap (vcentre a) 0 le_rfl
    rw [AffineMap.lineMap_apply_zero, zero_mul] at this
    rw [this]; exact zero_le_one
  rintro y ⟨hyP, hyQ⟩
  rcases hP hyP with rfl | hyP'
  · exact hc
  rcases hQ hyQ with rfl | hyQ'
  · exact hc
  rcases inter_coneSet hG (Φ.joinSet_base_subset hlam hδ hΛ')
    (Φ.joinSet_base_subset hlam hδ hΛq) ⟨hyP', hyQ'⟩ with rfl | ⟨x, hx, t, ht, rfl⟩
  · exact hc
  have hxB : x ∈ Φ.base lam := by
    have hj := Φ.inter_joinSet_base hδ hΛ' hΛq hx
    rw [Set.disjoint_iff_inter_eq_empty.1 hdis] at hj
    rcases hj with (hxB | hxe) | hxe
    · exact hxB
    · exact absurd hxe (Set.notMem_empty x)
    · obtain ⟨_, _, hxe⟩ := mem_iUnion₂.1 hxe
      obtain ⟨_, hz, -⟩ := mem_iUnion₂.1 hxe
      exact absurd hz (Set.notMem_empty _)
  have hlm : t • x + (1 - t) • vcentre a = AffineMap.lineMap (vcentre a) x t := by
    rw [AffineMap.lineMap_apply_module]; module
  rw [hlm]
  refine ⟨by rw [Φ.ω_lineMap, hxB.1, smul_zero], ?_⟩
  rw [hG.lineMap x t ht.1, (Φ.gauge_eq_one_iff hlam hδ x).2 (Or.inl (Or.inl hxB)), mul_one]
  exact ht.2

end TubeFrame

/-! ### 2) of Lemma 6 and the interface of Lemma 5 -/

/-- **2) of Lemma 6 from the disjoint ball of Prop. 4** ([We67, §6]). If the double set
`P ∩ R` (`P = f(B₂ᵖ)`, `R = f(τ₂)`) lies in `J` (Lemma 5 e)), and `Dₐ ⊆ J` misses `J ∩ R`
(Prop. 4 (ii)), then the new image `(P ∖ J) ∪ Dₐ` of `B₂ᵖ` misses `R`. -/
theorem weber_lemma6_two {P R J Da : Set (Fin d → ℝ)} (he : P ∩ R ⊆ J) (hDa : Da ⊆ J)
    (hdis : Disjoint Da (J ∩ R)) : Disjoint ((P \ J) ∪ Da) R := by
  rw [Set.disjoint_left]
  rintro y (⟨hyP, hyJ⟩ | hyD) hyR
  · exact hyJ (he ⟨hyP, hyR⟩)
  · exact Set.disjoint_left.1 hdis hyD ⟨hDa hyD, hyR⟩

/-- **The conclusion of Weber's Lemma 5, as a statement** (the interface for Lemma 6; it is used
only as a hypothesis). In Weber's situation with `N = {G ≤ 1}`, `G = Φ.gauge λ δ`, the link
sphere `S = Φ.link δ`, `∂Δ_λ = Φ.base λ` (Weber's `f₁(∂σ^r)`), `B₂ᵖ = face σ ∩ {G ∘ f ≥ 1}`,
`τ₂` the outer slice of `face τ` from `b` through `Λ_τ = face τ ∩ f⁻¹ S`, and the faces `Tⱼ`
(those of `Q`, and those not adjacent to `σ`): there are `J`, `J' = J ∩ ∂N` and `B ⊆ J' ∩ S`
with
* a) `J ⊆ {G ≥ 1}` is a PL `d`-ball, `J'` a PL `(d-1)`-ball in its boundary;
* b) `J ∩ f(τ₂)` is a proper `(q-r)`-ball of `J`; c) `J ∩ f(B₂ᵖ)` a proper `p`-ball of `J`
  (`p = #σ - 1`, `q - r = #τ - #(σ ∩ τ)`);
* d) `J` meets `f(Tⱼ)` only in `f(σ ∩ Tⱼ)` (Weber: `J`, `J'` do not contain the images of the
  faces not adjacent to `σ^p`, nor `f₁(Q)`; read so that it agrees with f) 1), since
  `f₁(∂σ^r) ⊆ J'` meets `f₁(σ^r) ⊆ f₁(Q)`);
* e) the double set `f(B₂ᵖ) ∩ f(τ₂)` lies in `J`;
* f) `B` is a PL ball of the dimension `m₀ - 1` of the link sphere, with 1) `B * ∂Δ_λ ⊆ J'`,
  2) `f(Λ_σ) ∩ f(Λ_τ)` in the interior of `B` (`Λ_σ = face σ ∩ f⁻¹ S`), 3), 4) `B ∩ f(Λ_σ)`,
  `B ∩ f(Λ_τ)` proper balls of `B` of dimensions `p - r - 1`, `q - r - 1`.

`WeberLemma5Props … J J' B` states a)–f) for given `J`, `J'`, `B`; `WeberLemma5Concl` is its
existential form. -/
def WeberLemma5Props {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m₀ : ℕ}
    (Φ : TubeFrame a m₀) (lam δ : ℝ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (b : Fin (N + 1) → ℝ)
    (σ τ : Finset (Fin (N + 1))) {r : ℕ} (T : Fin r → Finset (Fin (N + 1)))
    (J J' B : Set (Fin d → ℝ)) : Prop :=
  let G := Φ.gauge lam δ
  let Bp := face σ ∩ {x | 1 ≤ G (f x)}
  let Λσ := {x | x ∈ face σ ∧ f x ∈ Φ.link δ}
  let Λτ := {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
  let τ₂ := outerSlice (face τ) b Λτ (fun x => G (f x))
  -- a)
  J ⊆ {y | 1 ≤ G y} ∧ IsPLBallE d J ∧ J' = J ∩ {y | G y = 1} ∧ IsPLBallE (d - 1) J' ∧
  J' ⊆ plBoundary d J ∧
  -- b), c)
  IsProperBallPair d (#τ - #(σ ∩ τ)) J (J ∩ f '' τ₂) ∧
  IsProperBallPair d (#σ - 1) J (J ∩ f '' Bp) ∧
  -- d)
  (∀ j, J ∩ f '' face (T j) ⊆ f '' face (σ ∩ T j)) ∧
  -- e)
  f '' Bp ∩ f '' τ₂ ⊆ J ∧
  -- f)
  B ⊆ J' ∩ Φ.link δ ∧ IsPLBallE (m₀ - 1) B ∧ joinSet (Φ.base lam) B ⊆ J' ∧
  f '' Λσ ∩ f '' Λτ ⊆ B \ plBoundary (m₀ - 1) B ∧
  IsProperBallPair (m₀ - 1) (#σ - #(σ ∩ τ) - 1) B (B ∩ f '' Λσ) ∧
  IsProperBallPair (m₀ - 1) (#τ - #(σ ∩ τ) - 1) B (B ∩ f '' Λτ)

/-- **The conclusion of Weber's Lemma 5** (see `WeberLemma5Props`): there are `J`, `J'`, `B`
with a)–f). -/
def WeberLemma5Concl {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m₀ : ℕ}
    (Φ : TubeFrame a m₀) (lam δ : ℝ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (b : Fin (N + 1) → ℝ)
    (σ τ : Finset (Fin (N + 1))) {r : ℕ} (T : Fin r → Finset (Fin (N + 1))) : Prop :=
  ∃ J J' B : Set (Fin d → ℝ), WeberLemma5Props Φ lam δ f b σ τ T J J' B

/-- **2) of Lemma 6 from the interface of Lemma 5** ([We67, §6]): with the ball `J` of Lemma 5
and a ball `Dₐ ⊆ J` missing `J ∩ f(τ₂)` (as Prop. 4 (ii) gives, `weberProp4`), the new image
`(f(B₂ᵖ) ∖ J) ∪ Dₐ` of `B₂ᵖ` misses `f(τ₂)`; and `J` meets the images of the faces `Tⱼ` only in
`f(σ ∩ Tⱼ)`, as `clean_starMove` needs for the support of the move. -/
theorem weber_lemma6_two_of_concl {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m₀ : ℕ}
    {Φ : TubeFrame a m₀} {lam δ : ℝ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {b : Fin (N + 1) → ℝ} {σ τ : Finset (Fin (N + 1))} {r : ℕ}
    {T : Fin r → Finset (Fin (N + 1))} (h5 : WeberLemma5Concl Φ lam δ f b σ τ T) :
    ∃ J : Set (Fin d → ℝ), IsPLBallE d J ∧
      (∀ j, J ∩ f '' face (T j) ⊆ f '' face (σ ∩ T j)) ∧
      ∀ Da : Set (Fin d → ℝ), Da ⊆ J →
        Disjoint Da (J ∩ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x))) →
        Disjoint ((f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) \ J) ∪ Da)
          (f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
            (fun x => Φ.gauge lam δ (f x))) := by
  obtain ⟨J, -, -, -, hJ, -, -, -, -, -, hd, he, -⟩ := h5
  exact ⟨J, hJ, hd, fun Da hDa hdis => weber_lemma6_two he hDa hdis⟩

end TopComb.HW
