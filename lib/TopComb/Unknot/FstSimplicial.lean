module

public import TopComb.Unknot.Lemma23Base

@[expose] public section

/-!
# The vertical projection becomes simplicial through a PL embedding (step S2 of Lemma 23)

Zeeman, *Seminar on combinatorial topology*, Ch. IV, proof of Lemma 23: "subdivide so that the
vertical projection `π : M → I^{q-1}` is simplicial" (used for the Sublemma).

`TopComb.exists_isSubdivision_simplicial_of_affine` makes a globally affine map simplicial.
Here the map is `x ↦ (g x).1`, where `g` is only a PL embedding: affine on every simplex of a finite
complex `K`, injective on `|K|`. The statement is
`TopComb.Stage23.exists_isSubdivision_fst_simplicial`: some finite subdivision `K'` of `K` maps
every simplex, vertices onto vertices, onto a simplex of one complex `K₀` in `F`.

**Proof.**
1. **Image complex.** The images `g s` of the simplices of `K` form a geometric complex
   `imageCx` in `F × ℝ`, because `g` is affine and injective on each simplex and injective on
   `|K|`.
2. **Subdivide.** That lemma, applied to it with the affine map `Prod.fst`, gives a subdivision
   `G'` and a complex `K₀`.
3. **Pull back.** Pull `G'` back through `g⁻¹` (`Function.invFunOn g |K|`). The pulled-back
   simplices are affinely independent (`AffineIndependent.of_comp`) and meet properly (by
   injectivity of `g`). So they form a subdivision of `K`.
-/

noncomputable section

open Set Geometry

namespace TopComb

namespace Stage23

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- An affine map injective on a simplex keeps its vertices affinely independent. -/
theorem affineIndependent_image_of_injOn [DecidableEq G] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : ↥(s : Set E) → E)) (A : E →ᵃ[ℝ] G)
    (hA : InjOn A (convexHull ℝ (s : Set E))) :
    AffineIndependent ℝ ((↑) : ↥((s.image A : Finset G) : Set G) → G) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty ↥(((∅ : Finset E).image A : Finset G) : Set G) :=
      ⟨fun x => by simpa using x.2⟩
    exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
  set e : Fin (k + 1) ≃ ↥(s : Set E) := ((s.equivFin).trans (finCongr hk)).symm
  set v : Fin (k + 1) → E := fun i => (e i : E)
  have hv : AffineIndependent ℝ v := hs.comp_embedding e.toEmbedding
  have hrange : range v = (s : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [v]⟩
  have h := (affineIndependent_comp_of_injOn hv A (by rwa [hrange])).range
  have hr : (range fun i => A (v i)) = ((s.image A : Finset G) : Set G) := by
    rw [Finset.coe_image, ← hrange, ← range_comp]; rfl
  rw [hr] at h
  exact h

variable [DecidableEq E] [DecidableEq G]

/-! ### The image complex -/

section Image

variable {K : SimplicialComplex ℝ E} {g : E → G}

omit [DecidableEq E] in
/-- Through a simplexwise affine map, the image of a simplex is the hull of the images of its
vertices. -/
theorem image_convexHull_of_affine {s : Finset E} {A : E →ᵃ[ℝ] G}
    (hA : EqOn g A (convexHull ℝ (s : Set E))) :
    g '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image g : Finset G) : Set G) := by
  rw [hA.image_eq, A.image_convexHull, Finset.coe_image,
    (hA.mono (subset_convexHull ℝ _)).image_eq]

/-- The data of a simplexwise affine embedding of `|K|`. -/
structure IsAffEmb (K : SimplicialComplex ℝ E) (g : E → G) : Prop where
  affine : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] G, EqOn g A (convexHull ℝ (s : Set E))
  injOn : InjOn g K.space

variable (hg : IsAffEmb K g)
include hg

omit [DecidableEq E] [DecidableEq G] in
theorem IsAffEmb.injOn_simplex {s : Finset E} (hs : s ∈ K.faces) :
    InjOn g (convexHull ℝ (s : Set E)) :=
  hg.injOn.mono (SimplicialComplex.convexHull_subset_space hs)

/-- **The image complex.** -/
def imageCx : SimplicialComplex ℝ G where
  faces := {σ | ∃ s ∈ K.faces, σ = s.image g}
  isRelLowerSet_faces := by
    rintro σ ⟨s, hs, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hs).image g, fun t hts htne => ?_⟩
    refine ⟨s.filter (fun x => g x ∈ t), K.down_closed hs (Finset.filter_subset _ _) ?_, ?_⟩
    · obtain ⟨y, hy⟩ := htne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hts hy)
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hts hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
  indep := by
    rintro σ ⟨s, hs, rfl⟩
    obtain ⟨A, hA⟩ := hg.affine s hs
    have h := affineIndependent_image_of_injOn (K.indep hs) A
      ((hg.injOn_simplex hs).congr hA)
    have heq : s.image g = s.image A :=
      Finset.image_congr fun x hx => hA (subset_convexHull ℝ _ hx)
    rwa [heq]
  inter_subset_convexHull := by
    rintro σ τ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ y ⟨hy₁, hy₂⟩
    obtain ⟨A, hA⟩ := hg.affine s hs
    obtain ⟨B, hB⟩ := hg.affine t ht
    rw [← image_convexHull_of_affine hA] at hy₁
    rw [← image_convexHull_of_affine hB] at hy₂
    obtain ⟨x, hx, rfl⟩ := hy₁
    obtain ⟨x', hx', hxx'⟩ := hy₂
    have := hg.injOn (SimplicialComplex.convexHull_subset_space ht hx')
      (SimplicialComplex.convexHull_subset_space hs hx) hxx'
    rw [this] at hx'
    have hst := K.inter_subset_convexHull hs ht ⟨hx, hx'⟩
    have hsub : ((s ∩ t : Finset E) : Set E) = (s : Set E) ∩ (t : Set E) := Finset.coe_inter s t
    rw [← hsub] at hst
    have hA' : EqOn g A (convexHull ℝ ((s ∩ t : Finset E) : Set E)) :=
      hA.mono (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left))
    have hm : g x ∈ convexHull ℝ (((s ∩ t).image g : Finset G) : Set G) := by
      rw [← image_convexHull_of_affine hA']; exact mem_image_of_mem g hst
    refine convexHull_mono ?_ hm
    intro z hz
    simp only [Finset.coe_image, Finset.coe_inter, mem_image, mem_inter_iff,
      Finset.mem_coe] at hz ⊢
    obtain ⟨w, ⟨hws, hwt⟩, rfl⟩ := hz
    exact ⟨⟨w, hws, rfl⟩, ⟨w, hwt, rfl⟩⟩

theorem mem_imageCx_faces {σ : Finset G} :
    σ ∈ (imageCx hg).faces ↔ ∃ s ∈ K.faces, σ = s.image g := Iff.rfl

theorem finite_imageCx (hK : K.faces.Finite) : (imageCx hg).faces.Finite := by
  have : (imageCx hg).faces = (fun s => s.image g) '' K.faces := by
    ext σ; simp only [mem_imageCx_faces, mem_image]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩
  rw [this]; exact hK.image _

theorem space_imageCx : (imageCx hg).space = g '' K.space := by
  ext y
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨σ, ⟨s, hs, rfl⟩, hy⟩
    obtain ⟨A, hA⟩ := hg.affine s hs
    rw [← image_convexHull_of_affine hA] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨A, hA⟩ := hg.affine s hs
    exact ⟨s.image g, ⟨s, hs, rfl⟩, by
      rw [← image_convexHull_of_affine hA]; exact mem_image_of_mem g hxs⟩

end Image

/-! ### Pulling a subdivision of the image complex back -/

section Pullback

variable [Nonempty E] {K : SimplicialComplex ℝ E} {g : E → G} (hg : IsAffEmb K g)
  {G' : SimplicialComplex ℝ G} (hG' : G'.IsSubdivision (imageCx hg))
include hg hG'

/-- The inverse of `g` on `|K|`. -/
abbrev ginv (K : SimplicialComplex ℝ E) (g : E → G) : G → E := Function.invFunOn g K.space

/-- A simplex of `G'` lies in the image of a simplex of `K`, and `g⁻¹` maps it back into that
simplex, inverting the affine extension of `g` there. -/
theorem exists_pullback_data {σ : Finset G} (hσ : σ ∈ G'.faces) :
    ∃ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] G, EqOn g A (convexHull ℝ (s : Set E)) ∧
      convexHull ℝ (σ : Set G) ⊆ g '' convexHull ℝ (s : Set E) ∧
      ∀ y ∈ convexHull ℝ (σ : Set G), ginv K g y ∈ convexHull ℝ (s : Set E) ∧
        g (ginv K g y) = y := by
  obtain ⟨τ, ⟨s, hs, rfl⟩, hστ⟩ := hG'.exists_convexHull_subset hσ
  obtain ⟨A, hA⟩ := hg.affine s hs
  have hsub : convexHull ℝ (σ : Set G) ⊆ g '' convexHull ℝ (s : Set E) := by
    rw [image_convexHull_of_affine hA]; exact hστ
  refine ⟨s, hs, A, hA, hsub, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsub hy
  have hxK := SimplicialComplex.convexHull_subset_space hs hx
  have hex : ∃ a ∈ K.space, g a = g x := ⟨x, hxK, rfl⟩
  have h1 := Function.invFunOn_eq hex
  have h2 := Function.invFunOn_mem hex
  have : ginv K g (g x) = x := hg.injOn h2 hxK h1
  exact ⟨by rw [this]; exact hx, h1⟩

/-- **The pullback complex.** -/
def pullCx : SimplicialComplex ℝ E where
  faces := {τ | ∃ σ ∈ G'.faces, τ = σ.image (ginv K g)}
  isRelLowerSet_faces := by
    rintro τ ⟨σ, hσ, rfl⟩
    refine ⟨(G'.nonempty_of_mem_faces hσ).image _, fun t hts htne => ?_⟩
    refine ⟨σ.filter (fun y => ginv K g y ∈ t), G'.down_closed hσ (Finset.filter_subset _ _) ?_,
      ?_⟩
    · obtain ⟨x, hx⟩ := htne
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hts hx)
      exact ⟨y, Finset.mem_filter.2 ⟨hy, hx⟩⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hts hx)
        exact ⟨y, ⟨hy, hx⟩, rfl⟩
      · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
  indep := by
    rintro τ ⟨σ, hσ, rfl⟩
    obtain ⟨s, hs, A, hA, -, hinv⟩ := exists_pullback_data hg hG' hσ
    have hσi := G'.indep hσ
    -- `A ∘ (↑)` on the pulled-back vertices is the identity onto `σ`
    have hmem : ∀ x : ↥((σ.image (ginv K g) : Finset E) : Set E), A x ∈ σ := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have := hinv y (subset_convexHull ℝ _ hy)
      rw [← hA this.1, this.2]; exact hy
    let f : ↥((σ.image (ginv K g) : Finset E) : Set E) ↪ ↥(σ : Set G) :=
      ⟨fun x => ⟨A x, hmem x⟩, by
        rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
        simp only [Subtype.mk.injEq] at h
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx')
        have h1 := hinv y (subset_convexHull ℝ _ hy)
        have h2 := hinv y' (subset_convexHull ℝ _ hy')
        rw [← hA h1.1, ← hA h2.1, h1.2, h2.2] at h
        subst h; rfl⟩
    exact AffineIndependent.of_comp A (hσi.comp_embedding f)
  inter_subset_convexHull := by
    rintro τ₁ τ₂ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩ x ⟨hx₁, hx₂⟩
    obtain ⟨s₁, hs₁, A₁, hA₁, -, hinv₁⟩ := exists_pullback_data hg hG' hσ₁
    obtain ⟨s₂, hs₂, A₂, hA₂, -, hinv₂⟩ := exists_pullback_data hg hG' hσ₂
    -- the pulled-back simplex lies in `s` and maps onto `σ`
    have key : ∀ {σ : Finset G} {s : Finset E} {A : E →ᵃ[ℝ] G}, EqOn g A (convexHull ℝ s) →
        (∀ y ∈ convexHull ℝ (σ : Set G), ginv K g y ∈ convexHull ℝ (s : Set E) ∧
          g (ginv K g y) = y) →
        convexHull ℝ ((σ.image (ginv K g) : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) ∧
          A '' convexHull ℝ ((σ.image (ginv K g) : Finset E) : Set E) =
            convexHull ℝ (σ : Set G) := by
      intro σ s A hA hinv
      have hv : ((σ.image (ginv K g) : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact (hinv y (subset_convexHull ℝ _ hy)).1
      refine ⟨convexHull_min hv (convex_convexHull ℝ _), ?_⟩
      rw [A.image_convexHull]
      congr 1
      ext y
      simp only [Finset.coe_image, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        have := hinv y' (subset_convexHull ℝ _ hy')
        rw [← hA this.1, this.2]; exact hy'
      · intro hy
        have := hinv y (subset_convexHull ℝ _ hy)
        exact ⟨_, ⟨y, hy, rfl⟩, by rw [← hA this.1, this.2]⟩
    obtain ⟨hsub₁, him₁⟩ := key hA₁ hinv₁
    obtain ⟨hsub₂, him₂⟩ := key hA₂ hinv₂
    have hgx₁ : g x ∈ convexHull ℝ (σ₁ : Set G) := by
      rw [← him₁, hA₁ (hsub₁ hx₁)]; exact mem_image_of_mem _ hx₁
    have hgx₂ : g x ∈ convexHull ℝ (σ₂ : Set G) := by
      rw [← him₂, hA₂ (hsub₂ hx₂)]; exact mem_image_of_mem _ hx₂
    have hgx := G'.inter_subset_convexHull hσ₁ hσ₂ ⟨hgx₁, hgx₂⟩
    rw [← Finset.coe_inter] at hgx
    -- pull the point of `conv (σ₁ ∩ σ₂)` back
    have hinv₁₂ : ∀ y ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset G) : Set G),
        ginv K g y ∈ convexHull ℝ (s₁ : Set E) ∧ g (ginv K g y) = y := fun y hy =>
      hinv₁ y (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left) hy)
    obtain ⟨hsub, him⟩ := key hA₁ hinv₁₂
    rw [← him] at hgx
    obtain ⟨z, hz, hzx⟩ := hgx
    have hzs := hsub hz
    have hzx' : g z = g x := by rw [hA₁ hzs]; exact hzx
    have hzeq : z = x := hg.injOn (SimplicialComplex.convexHull_subset_space hs₁ hzs)
      (SimplicialComplex.convexHull_subset_space hs₁ (hsub₁ hx₁)) hzx'
    subst hzeq
    refine convexHull_mono ?_ hz
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    exact ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_inter.1 hy).1),
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_inter.1 hy).2)⟩

theorem mem_pullCx_faces {τ : Finset E} :
    τ ∈ (pullCx hg hG').faces ↔ ∃ σ ∈ G'.faces, τ = σ.image (ginv K g) := Iff.rfl

theorem finite_pullCx (hf : G'.faces.Finite) : (pullCx hg hG').faces.Finite := by
  have : (pullCx hg hG').faces = (fun σ => σ.image (ginv K g)) '' G'.faces := by
    ext τ; simp only [mem_pullCx_faces, mem_image]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩
  rw [this]; exact hf.image _

/-- The pullback complex subdivides `K`. -/
theorem isSubdivision_pullCx : (pullCx hg hG').IsSubdivision K := by
  have hpull : ∀ σ ∈ G'.faces, ∃ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] G,
      EqOn g A (convexHull ℝ (s : Set E)) ∧
      convexHull ℝ ((σ.image (ginv K g) : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) ∧
      g '' convexHull ℝ ((σ.image (ginv K g) : Finset E) : Set E) =
        convexHull ℝ (σ : Set G) := by
    intro σ hσ
    obtain ⟨s, hs, A, hA, -, hinv⟩ := exists_pullback_data hg hG' hσ
    have hv : ((σ.image (ginv K g) : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact (hinv y (subset_convexHull ℝ _ hy)).1
    have hsub := convexHull_min hv (convex_convexHull ℝ _)
    refine ⟨s, hs, A, hA, hsub, ?_⟩
    rw [(hA.mono hsub).image_eq, A.image_convexHull]
    congr 1
    ext y
    simp only [Finset.coe_image, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
      have := hinv y' (subset_convexHull ℝ _ hy')
      rw [← hA this.1, this.2]; exact hy'
    · intro hy
      have := hinv y (subset_convexHull ℝ _ hy)
      exact ⟨_, ⟨y, hy, rfl⟩, by rw [← hA this.1, this.2]⟩
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨τ, ⟨σ, hσ, rfl⟩, hxτ⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨s, hs, -, -, hsub, -⟩ := hpull σ hσ
      exact SimplicialComplex.convexHull_subset_space hs (hsub hxτ)
    · intro hx
      have hgx : g x ∈ G'.space := by
        rw [hG'.space_eq, space_imageCx]; exact mem_image_of_mem g hx
      obtain ⟨σ, hσ, hgσ⟩ := SimplicialComplex.mem_space_iff.1 hgx
      obtain ⟨s, hs, A, hA, hsub, him⟩ := hpull σ hσ
      rw [← him] at hgσ
      obtain ⟨z, hz, hzx⟩ := hgσ
      have : z = x := hg.injOn (SimplicialComplex.convexHull_subset_space hs (hsub hz)) hx hzx
      subst this
      exact SimplicialComplex.mem_space_iff.2 ⟨_, ⟨σ, hσ, rfl⟩, hz⟩
  · rintro τ ⟨σ, hσ, rfl⟩
    obtain ⟨s, hs, -, -, hsub, -⟩ := hpull σ hσ
    exact ⟨s, hs, hsub⟩

/-- Through `g`, the pulled-back simplex has the vertices of `σ`. -/
theorem image_pullCx {σ : Finset G} (hσ : σ ∈ G'.faces) :
    (σ.image (ginv K g)).image g = σ := by
  obtain ⟨s, hs, A, hA, -, hinv⟩ := exists_pullback_data hg hG' hσ
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := σ)]
  exact Finset.image_congr fun y hy => (hinv y (subset_convexHull ℝ _ hy)).2

end Pullback

/-! ### The main statement -/

/-- **`x ↦ (g x).1` becomes simplicial after subdivision**, for a PL embedding `g`: some finite
subdivision of `K` maps every simplex, vertices onto vertices, onto a simplex of a complex `K₀`. -/
theorem exists_isSubdivision_fst_simplicial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [DecidableEq F] [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {g : E → F × ℝ} (hg : IsPLEmbedding K g) :
    ∃ (K' : SimplicialComplex ℝ E) (K₀ : SimplicialComplex ℝ F), K'.IsSubdivision K ∧
      K'.faces.Finite ∧ ∀ s ∈ K'.faces, s.image (fun x => (g x).1) ∈ K₀.faces := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · refine ⟨K, ⊥, ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩, hK, fun s hs => ?_⟩
    exact absurd (K.nonempty_of_mem_faces hs) (by
      rw [Finset.not_nonempty_iff_eq_empty]; exact Finset.eq_empty_of_isEmpty s)
  have hg' : IsAffEmb K g := ⟨hg.affine, hg.injOn⟩
  obtain ⟨G', K₀, hG', hG'f, -, hsimp⟩ :=
    exists_isSubdivision_simplicial_of_affine (finite_imageCx hg' hK)
      (AffineMap.fst : F × ℝ →ᵃ[ℝ] F)
  refine ⟨pullCx hg' hG', K₀, isSubdivision_pullCx hg' hG', finite_pullCx hg' hG' hG'f, ?_⟩
  rintro τ ⟨σ, hσ, rfl⟩
  have : (σ.image (ginv K g)).image (fun x => (g x).1) = σ.image (AffineMap.fst : F × ℝ →ᵃ[ℝ] F) := by
    rw [show (fun x => (g x).1) = (AffineMap.fst : F × ℝ →ᵃ[ℝ] F) ∘ g from rfl,
      ← Finset.image_image, image_pullCx hg' hG' hσ]
  rw [this]; exact hsimp σ hσ

end Stage23

end TopComb
