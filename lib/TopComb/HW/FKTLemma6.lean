module

public import Mathlib.Analysis.Convex.KreinMilman
public import TauCeti.Analysis.Convex.Polyhedron.Face
public import TopComb.HW.FKTWeberDisj
public import TopComb.MW.LinearFrame.Cap.PLTools
public import TopComb.MW.Main.Unknotting
public import TopComb.Unknot.Lemma19
public import TopComb.Unknot.RelExtension

@[expose] public section

/-!
# Step B of Weber's theorem: moving the star of a face

Weber's Lemma 6 ([We67, §6]) changes the map by an ambient isotopy `Ψ` on the star of `σ` and
leaves it alone elsewhere. This file contains the general part, which the single-ball proof
(`HW/SBStep.lean`) uses.

* `starSet`, `starMove`: the closed star of `σ` and the map `Ψ ∘ f` on it, `f` elsewhere.
* `starMove_eqOn`, `winv_starMove`, `clean_starMove`, `injOn_starMove`: **the move keeps
  Weber's invariant, the injectivity on `|L|` and the clean pairs** whenever `Ψ` is injective
  and PL on the image of the star, fixes the images of the faces of the star that do not
  contain `σ`, is the identity outside a set `W` that it maps into itself, and `W` meets the image
  of each face `T` concerned only in `f(σ ∩ T)`.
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

/-! ### 2) of Lemma 6 -/

/-- **2) of Lemma 6 from the disjoint ball of Prop. 4** ([We67, §6]). If the double set
`P ∩ R` (`P = f(B₂ᵖ)`, `R = f(τ₂)`) lies in `J` (Lemma 5 e)), and `Dₐ ⊆ J` misses `J ∩ R`
(Prop. 4 (ii)), then the new image `(P ∖ J) ∪ Dₐ` of `B₂ᵖ` misses `R`. -/
theorem weber_lemma6_two {P R J Da : Set (Fin d → ℝ)} (he : P ∩ R ⊆ J) (hDa : Da ⊆ J)
    (hdis : Disjoint Da (J ∩ R)) : Disjoint ((P \ J) ∪ Da) R := by
  rw [Set.disjoint_left]
  rintro y (⟨hyP, hyJ⟩ | hyD) hyR
  · exact hyJ (he ⟨hyP, hyR⟩)
  · exact Set.disjoint_left.1 hdis hyD ⟨hDa hyD, hyR⟩

end TopComb.HW
