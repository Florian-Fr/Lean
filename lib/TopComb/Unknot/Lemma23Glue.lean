module

public import TopComb.Unknot.Lemma23Raise

@[expose] public section

/-!
# Lemma 23 assembly: the glued raising map and the next configuration (step S6)

After steps S3–S5 (`TopComb.Unknot.Lemma23Stage`) the current polyhedron
is `g Yfin`, `Yfin = (|C₀| ∪ ⋃ Z) \ ⋃ (Z B \ top B)`. The glued raising map
`e = e_B on bot B, id elsewhere` (`TopComb.Stage23.eG`) is a PL embedding of `|C₀|` onto `Yfin`.
So `g ∘ e` makes `|C₀|`, the cone on the `(c-1)`-skeleton, the next stage configuration.

* `TopComb.Stage23.eG_image`: `e |C₀| = Yfin`.
* `TopComb.Stage23.eG_injOn`: `e` is injective on `|C₀|`.
* `TopComb.Stage23.exists_pl_eG`: some subdivision of any triangulation of `|C₀|` makes `g ∘ e`
  affine on every simplex.
* `TopComb.Stage23.mem_lowFace_of_double`: the new double points pulled back lie in the faces of
  `TL` with fewer than `c` vertices. The open top simplices were removed in step S5.

(Fr1) makes `e` well defined on overlaps of bottoms. (Fr2) makes `e` the identity on the frontier
of every bottom, so it is PL across it.
-/

noncomputable section

open Set Geometry Metric

namespace TopComb

namespace Stage23

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] {C TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
  {DB : Finset E → Finset E} {Z bot top : Finset E → Set E} {e : Finset E → E → E}

open Classical in
/-- **The glued raising map**: `e_B` on the bottom of `B`, the identity elsewhere. -/
def eG (TL : SimplicialComplex ℝ E) (c : ℕ) (bot : Finset E → Set E) (e : Finset E → E → E)
    (x : E) : E :=
  if h : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x ∈ bot B then e h.choose x else x

/-- On a bottom, the glued map is that blister's raising map. -/
theorem eG_eq (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B : Finset E} (hB : B ∈ TL.faces)
    (hc : B.card = c) {x : E} (hx : x ∈ bot B) : eG TL c bot e x = e B x := by
  unfold eG
  split_ifs with h
  swap
  · exact absurd ⟨B, ⟨hB, hc⟩, hx⟩ h
  obtain ⟨⟨hB₀, hc₀⟩, hx₀⟩ := h.choose_spec
  by_cases heq : h.choose = B
  · rw [heq]
  · have hxZ : x ∈ Z B ∩ Z h.choose :=
      ⟨hZ.bot_sub B hB hc hx, hZ.bot_sub _ hB₀ hc₀ hx₀⟩
    have h1 := blister_inter_subset_top hZ hB hc hB₀ hc₀ heq hxZ
    have h2 := blister_inter_subset_top hZ hB₀ hc₀ hB hc (Ne.symm heq) ⟨hxZ.2, hxZ.1⟩
    rw [hZ.raise_fix _ hB₀ hc₀ x ⟨hx₀, h2⟩, hZ.raise_fix B hB hc x ⟨hx, h1⟩]

omit [DecidableEq E] in
/-- Off the bottoms, the glued map is the identity. -/
theorem eG_eq_self {x : E} (hx : ∀ B ∈ TL.faces, B.card = c → x ∉ bot B) :
    eG TL c bot e x = x := by
  unfold eG
  split_ifs with h
  · obtain ⟨B, ⟨hB, hc⟩, hxB⟩ := h
    exact absurd hxB (hx B hB hc)
  · rfl

/-- A bottom lies in `|C₀|`. -/
theorem bot_subset_coneSkel (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B : Finset E}
    (hB : B ∈ TL.faces) (hc : B.card = c) : bot B ⊆ coneSkelSpace C v c := by
  rw [← hZ.bot_eq B hB hc]; exact inter_subset_right

/-- **The image of `|C₀|` is what step S5 leaves.** -/
theorem eG_image (hZ : IsBlisterFamily C v c TL DB Z bot top e) :
    eG TL c bot e '' coneSkelSpace C v c =
      Yr C TL v c Z top {B | B ∈ TL.faces ∧ B.card = c} := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x ∈ bot B
    · obtain ⟨B, ⟨hB, hc⟩, hxB⟩ := h
      rw [eG_eq hZ hB hc hxB]
      have hy : e B x ∈ top B := by rw [← hZ.raise_image B hB hc]; exact mem_image_of_mem _ hxB
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨B, ⟨hB, hc⟩, hZ.top_sub B hB hc hy⟩), fun h' => ?_⟩
      obtain ⟨B', ⟨hB', hc'⟩, hyB'⟩ := mem_iUnion₂.1 h'
      by_cases hBB' : B' = B
      · subst hBB'; exact hyB'.2 hy
      · exact hyB'.2 (blister_inter_subset_top hZ hB' hc' hB hc (Ne.symm hBB')
          ⟨hyB'.1, hZ.top_sub B hB hc hy⟩)
    · push Not at h
      rw [eG_eq_self fun B hB hc => h B ⟨hB, hc⟩]
      refine ⟨Or.inl hx, fun h' => ?_⟩
      obtain ⟨B', ⟨hB', hc'⟩, hxB'⟩ := mem_iUnion₂.1 h'
      refine h B' ⟨hB', hc'⟩ ?_
      rw [← hZ.bot_eq B' hB' hc']
      exact ⟨hxB'.1, hx⟩
  · rintro y ⟨hy1, hy2⟩
    by_cases h : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ y ∈ Z B
    · obtain ⟨B, ⟨hB, hc⟩, hyB⟩ := h
      have hyt : y ∈ top B := by
        by_contra h'
        exact hy2 (mem_iUnion₂.2 ⟨B, ⟨hB, hc⟩, hyB, h'⟩)
      rw [← hZ.raise_image B hB hc] at hyt
      obtain ⟨x, hx, rfl⟩ := hyt
      exact ⟨x, bot_subset_coneSkel hZ hB hc hx, eG_eq hZ hB hc hx⟩
    · push Not at h
      rcases hy1 with hy | hy
      · refine ⟨y, hy, eG_eq_self fun B hB hc hyB => ?_⟩
        exact h B ⟨hB, hc⟩ (hZ.bot_sub B hB hc hyB)
      · obtain ⟨B, ⟨hB, hc⟩, hyB⟩ := mem_iUnion₂.1 hy
        exact absurd hyB (h B ⟨hB, hc⟩)

/-- A raised point lying in its own bottom is fixed, and so was its preimage. -/
theorem eq_of_raise_mem_bot (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B : Finset E}
    (hB : B ∈ TL.faces) (hc : B.card = c) {x : E} (hx : x ∈ bot B) (hex : e B x ∈ bot B) :
    e B x = x := by
  have ht : e B x ∈ top B := by rw [← hZ.raise_image B hB hc]; exact mem_image_of_mem _ hx
  have hfix := hZ.raise_fix B hB hc _ ⟨hex, ht⟩
  exact hZ.raise_inj B hB hc hex hx hfix

/-- **The glued raising map is injective on `|C₀|`.** -/
theorem eG_injOn (hZ : IsBlisterFamily C v c TL DB Z bot top e) :
    InjOn (eG TL c bot e) (coneSkelSpace C v c) := by
  -- a raised point is either in its own top only, or fixed
  have hraise : ∀ B ∈ TL.faces, B.card = c → ∀ x ∈ bot B, ∀ B' ∈ TL.faces, B'.card = c →
      B' ≠ B → e B x ∈ Z B' → e B x = x := by
    intro B hB hc x hx B' hB' hc' hne hxB'
    have ht : e B x ∈ top B := by rw [← hZ.raise_image B hB hc]; exact mem_image_of_mem _ hx
    have hbot : e B x ∈ bot B := hZ.conv_sub_bot B hB hc
      (hZ.inter B hB hc B' hB' hc' hne ⟨hZ.top_sub B hB hc ht, hxB'⟩).1
    exact eq_of_raise_mem_bot hZ hB hc hx hbot
  have hnotbot : ∀ x ∈ coneSkelSpace C v c, (∀ B ∈ TL.faces, B.card = c → x ∉ bot B) →
      ∀ B ∈ TL.faces, B.card = c → x ∉ Z B := fun x hx h B hB hc hxZ =>
    h B hB hc (by rw [← hZ.bot_eq B hB hc]; exact ⟨hxZ, hx⟩)
  intro x₁ hx₁ x₂ hx₂ heq
  by_cases h₁ : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x₁ ∈ bot B
  · obtain ⟨B₁, ⟨hB₁, hc₁⟩, hxB₁⟩ := h₁
    rw [eG_eq hZ hB₁ hc₁ hxB₁] at heq
    have ht₁ : e B₁ x₁ ∈ Z B₁ := hZ.top_sub B₁ hB₁ hc₁
      (by rw [← hZ.raise_image B₁ hB₁ hc₁]; exact mem_image_of_mem _ hxB₁)
    by_cases h₂ : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x₂ ∈ bot B
    · obtain ⟨B₂, ⟨hB₂, hc₂⟩, hxB₂⟩ := h₂
      rw [eG_eq hZ hB₂ hc₂ hxB₂] at heq
      by_cases hBB : B₁ = B₂
      · subst hBB; exact hZ.raise_inj B₁ hB₁ hc₁ hxB₁ hxB₂ heq
      · have ht₂ : e B₂ x₂ ∈ Z B₂ := hZ.top_sub B₂ hB₂ hc₂
          (by rw [← hZ.raise_image B₂ hB₂ hc₂]; exact mem_image_of_mem _ hxB₂)
        have e1 := hraise B₁ hB₁ hc₁ x₁ hxB₁ B₂ hB₂ hc₂ (Ne.symm hBB) (heq ▸ ht₂)
        have e2 := hraise B₂ hB₂ hc₂ x₂ hxB₂ B₁ hB₁ hc₁ hBB (heq ▸ ht₁)
        rw [← e1, heq, e2]
    · push Not at h₂
      rw [eG_eq_self fun B hB hc => h₂ B ⟨hB, hc⟩] at heq
      exact absurd (heq ▸ ht₁) (hnotbot x₂ hx₂ (fun B hB hc => h₂ B ⟨hB, hc⟩) B₁ hB₁ hc₁)
  · push Not at h₁
    rw [eG_eq_self fun B hB hc => h₁ B ⟨hB, hc⟩] at heq
    by_cases h₂ : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x₂ ∈ bot B
    · obtain ⟨B₂, ⟨hB₂, hc₂⟩, hxB₂⟩ := h₂
      rw [eG_eq hZ hB₂ hc₂ hxB₂] at heq
      have ht₂ : e B₂ x₂ ∈ Z B₂ := hZ.top_sub B₂ hB₂ hc₂
        (by rw [← hZ.raise_image B₂ hB₂ hc₂]; exact mem_image_of_mem _ hxB₂)
      exact absurd (heq ▸ ht₂) (hnotbot x₁ hx₁ (fun B hB hc => h₁ B ⟨hB, hc⟩) B₂ hB₂ hc₂)
    · push Not at h₂
      rwa [eG_eq_self fun B hB hc => h₂ B ⟨hB, hc⟩] at heq

/-! ### The PL structure of `g ∘ e` -/

section PL

variable [FiniteDimensional ℝ E]

/-- **`g ∘ e` is a PL embedding of `|C₀|`**: every finite triangulation `C''` of `|C₀|` has a
finite subdivision on whose simplices `g ∘ e` is affine. -/
theorem exists_pl_eG (hZ : IsBlisterFamily C v c TL DB Z bot top e) (hTL : TL.faces.Finite)
    {g : E → F × ℝ} {N : SimplicialComplex ℝ E} (hN : N.faces.Finite) (hgN : IsPLEmbedding N g)
    (hNC : N.space = C.space) {C'' : SimplicialComplex ℝ E} (hC'' : C''.faces.Finite)
    (hC''sp : C''.space = coneSkelSpace C v c) :
    ∃ J : SimplicialComplex ℝ E, J.IsSubdivision C'' ∧ J.faces.Finite ∧
      IsPLEmbedding J (g ∘ eG TL c bot e) := by
  classical
  choose Tb hTbf hTbsp hTbaff using hZ.raise_pl
  choose A hA using hTbaff
  set tops := {B : Finset E // B ∈ TL.faces ∧ B.card = c}
  have : Finite tops := (hTL.subset (t := {B | B ∈ TL.faces ∧ B.card = c}) fun _ h => h.1).to_subtype
  have : ∀ b : tops, Finite (Tb b.1 b.2.1 b.2.2).faces := fun b => (hTbf b.1 b.2.1 b.2.2).to_subtype
  have : Finite N.faces := hN.to_subtype
  -- the cells
  let ι := (Σ b : tops, (Tb b.1 b.2.1 b.2.2).faces × N.faces) ⊕ N.faces
  let cell : ι → Set E := fun i => match i with
    | Sum.inl ⟨b, s, ρ⟩ => convexHull ℝ ((s : Finset E) : Set E) ∩
        A b.1 b.2.1 b.2.2 s s.2 ⁻¹' convexHull ℝ ((ρ : Finset E) : Set E)
    | Sum.inr ρ => convexHull ℝ ((ρ : Finset E) : Set E)
  have hcell : ∀ i, TauCeti.IsConvexPolyhedron (cell i) := by
    rintro (⟨b, s, ρ⟩ | ρ)
    · exact ((Tb b.1 b.2.1 b.2.2).indep s.2).isConvexPolyhedron_convexHull.inter
        ((N.indep ρ.2).isConvexPolyhedron_convexHull.preimage
          ⟨A b.1 b.2.1 b.2.2 s s.2, (A b.1 b.2.1 b.2.2 s s.2).continuous_of_finiteDimensional⟩)
    · exact (N.indep ρ.2).isConvexPolyhedron_convexHull
  obtain ⟨J, hJ, hJf, had, -⟩ := exists_isSubdivision_adapted (F := E) hC'' hcell
    (X := ∅) (f := fun (m : Empty) => (id : E → E)) (fun m => m.elim)
  have hJsp : J.space = coneSkelSpace C v c := hJ.space_eq.trans hC''sp
  have hskelN : coneSkelSpace C v c ⊆ N.space := hNC ▸ coneSkelSpace_subset
  have htopN : ∀ B (hB : B ∈ TL.faces) (hc : B.card = c), top B ⊆ N.space := fun B hB hc =>
    hNC ▸ (hZ.top_sub B hB hc).trans (blister_subset_space hZ hB hc)
  -- a point of a bottom lies in a cell of the first kind
  have hbotcell : ∀ B (hB : B ∈ TL.faces) (hc : B.card = c) (w : E), w ∈ bot B →
      ∃ s : (Tb B hB hc).faces, ∃ ρ : N.faces, w ∈ cell (Sum.inl ⟨⟨B, hB, hc⟩, s, ρ⟩) := by
    intro B hB hc w hw
    rw [← hTbsp B hB hc] at hw
    obtain ⟨s, hs, hws⟩ := SimplicialComplex.mem_space_iff.1 hw
    have hew : A B hB hc s hs w ∈ N.space := by
      rw [← hA B hB hc s hs hws]
      refine htopN B hB hc ?_
      rw [← hZ.raise_image B hB hc]
      exact mem_image_of_mem _ (hTbsp B hB hc ▸ SimplicialComplex.convexHull_subset_space hs hws)
    obtain ⟨ρ, hρ, hwρ⟩ := SimplicialComplex.mem_space_iff.1 hew
    exact ⟨⟨s, hs⟩, ⟨ρ, hρ⟩, hws, hwρ⟩
  refine ⟨J, hJ, hJf, fun σ hσ => ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := nonempty_intrinsicInterior_of_mem_faces hσ
    have hx₀C : x₀ ∈ coneSkelSpace C v c :=
      hJsp ▸ SimplicialComplex.convexHull_subset_space hσ (intrinsicInterior_subset hx₀)
    by_cases hbot : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x₀ ∈ bot B
    · obtain ⟨B, ⟨hB, hc⟩, hxB⟩ := hbot
      obtain ⟨s, ρ, hxcell⟩ := hbotcell B hB hc x₀ hxB
      have hσc := had σ hσ (Sum.inl ⟨⟨B, hB, hc⟩, s, ρ⟩) ⟨x₀, hx₀, hxcell⟩
      obtain ⟨Aρ, hAρ⟩ := hgN.affine ρ.1 ρ.2
      refine ⟨Aρ.comp (A B hB hc s s.2), fun z hz => ?_⟩
      have hz' := hσc hz
      have hzbot : z ∈ bot B := hTbsp B hB hc ▸ SimplicialComplex.convexHull_subset_space s.2 hz'.1
      simp only [Function.comp_apply, AffineMap.coe_comp]
      rw [eG_eq hZ hB hc hzbot, hA B hB hc s s.2 hz'.1, hAρ hz'.2]
    · push Not at hbot
      obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 (hskelN hx₀C)
      have hσc := had σ hσ (Sum.inr ⟨ρ, hρ⟩) ⟨x₀, hx₀, hxρ⟩
      obtain ⟨Aρ, hAρ⟩ := hgN.affine ρ hρ
      refine ⟨Aρ, fun z hz => ?_⟩
      simp only [Function.comp_apply]
      have hzC : z ∈ coneSkelSpace C v c := hJsp ▸ SimplicialComplex.convexHull_subset_space hσ hz
      have hez : eG TL c bot e z = z := by
        by_cases hzb : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ z ∈ bot B
        · obtain ⟨B, ⟨hB, hc⟩, hzB⟩ := hzb
          by_cases hzt : z ∈ top B
          · rw [eG_eq hZ hB hc hzB, hZ.raise_fix B hB hc z ⟨hzB, hzt⟩]
          · exfalso
            obtain ⟨ε, hε, hball⟩ := hZ.fr B hB hc z ⟨hzB, hzt⟩
            obtain ⟨w, hwri, hwz⟩ := Metric.mem_closure_iff.1
              (Stage.convexHull_subset_closure_intrinsicInterior hσ hz) ε hε
            have hwC : w ∈ coneSkelSpace C v c :=
              hJsp ▸ SimplicialComplex.convexHull_subset_space hσ (intrinsicInterior_subset hwri)
            have hwB : w ∈ bot B := hball ⟨by rw [mem_ball, dist_comm]; exact hwz, hwC⟩
            obtain ⟨s, ρ', hwcell⟩ := hbotcell B hB hc w hwB
            have hσc' := had σ hσ (Sum.inl ⟨⟨B, hB, hc⟩, s, ρ'⟩) ⟨w, hwri, hwcell⟩
            exact hbot B ⟨hB, hc⟩ (hTbsp B hB hc ▸ SimplicialComplex.convexHull_subset_space s.2
              (hσc' (intrinsicInterior_subset hx₀)).1)
        · push Not at hzb
          exact eG_eq_self fun B hB hc => hzb B ⟨hB, hc⟩
      rw [hez, hAρ (hσc hz)]
  · rw [hJsp]
    refine InjOn.comp (hgN.injOn) (eG_injOn hZ) fun x hx => ?_
    rw [hNC]
    exact Y₁_subset hZ ((eG_image hZ) ▸ mem_image_of_mem _ hx).1

end PL

/-! ### The new double points -/

omit [NormedSpace ℝ F] in
/-- **The new double points lie in the low faces of `TL`.** A point of `|C₀|` whose raised image
is a limit of double points of `g Yfin` lies in a face of `TL` with fewer than `c` vertices. -/
theorem mem_lowFace_of_double (hZ : IsBlisterFamily C v c TL DB Z bot top e) {g : E → F × ℝ}
    (hLTL : ∀ x ∈ C.space, g x ∈ closure (doublePts (g '' C.space)) → x ∈ TL.space)
    (hcard : ∀ s ∈ TL.faces, s.card ≤ c) {x : E} (hx : x ∈ coneSkelSpace C v c)
    (hdp : g (eG TL c bot e x) ∈
      closure (doublePts (g '' Yr C TL v c Z top {B | B ∈ TL.faces ∧ B.card = c}))) :
    ∃ σ ∈ TL.faces, σ.card + 1 ≤ c ∧ x ∈ convexHull ℝ (σ : Set E) := by
  have hYC : Yr C TL v c Z top {B | B ∈ TL.faces ∧ B.card = c} ⊆ C.space :=
    fun y hy => Y₁_subset hZ hy.1
  have hey : eG TL c bot e x ∈ Yr C TL v c Z top {B | B ∈ TL.faces ∧ B.card = c} :=
    eG_image hZ ▸ mem_image_of_mem _ hx
  have hTLx : eG TL c bot e x ∈ TL.space :=
    hLTL _ (hYC hey) (closure_mono (doublePts_mono (image_mono hYC)) hdp)
  -- the glued map fixes `x`
  have hfix : eG TL c bot e x = x := by
    by_cases hb : ∃ B, (B ∈ TL.faces ∧ B.card = c) ∧ x ∈ bot B
    · obtain ⟨B, ⟨hB, hc⟩, hxB⟩ := hb
      rw [eG_eq hZ hB hc hxB] at hTLx ⊢
      have ht : e B x ∈ top B := by rw [← hZ.raise_image B hB hc]; exact mem_image_of_mem _ hxB
      have hconv : e B x ∈ convexHull ℝ (B : Set E) := by
        rw [← hZ.inter_TL B hB hc]; exact ⟨hZ.top_sub B hB hc ht, hTLx⟩
      exact eq_of_raise_mem_bot hZ hB hc hxB (hZ.conv_sub_bot B hB hc hconv)
    · push Not at hb
      exact eG_eq_self fun B hB hc => hb B ⟨hB, hc⟩
  rw [hfix] at hTLx hey
  obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hTLx
  refine ⟨σ, hσ, ?_, intrinsicInterior_subset hxσ⟩
  by_contra hlt
  have hσc : σ.card = c := le_antisymm (hcard σ hσ) (by omega)
  exact hey.2 (mem_iUnion₂.2 ⟨σ, ⟨hσ, hσc⟩, intrinsicInterior_subset_removed hZ hσ hσc hxσ⟩)

end Stage23

end TopComb
