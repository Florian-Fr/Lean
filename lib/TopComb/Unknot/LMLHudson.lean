module

public import TopComb.Unknot.LMLBallPair

@[expose] public section

/-!
# Fixed-boundary Hudson unknotting at the upper surgery box

The complementary part of the moving-ball boundary has shape `D^(k+1) × S^(p−1)`. This file
reduces two prescribed pointwise extensions on the surgery box to the specialized Hudson theorem
for that one source. Only the source-side complementary product needs a parametrization. The
prescribed map of moving balls transports it to the target side.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

/-- The complementary part of the boundary of `D^(k+1) × D^p`. -/
abbrev complementaryProduct (k p : ℕ) : Set ((Fin (k + 1) → ℝ) × (Fin p → ℝ)) :=
  closedBall 0 1 ×ˢ sphere 0 1

/-- **Specialization of fixed-boundary PL unknotting.** Given an identification `v` of two
ambient balls and proper embeddings of the complementary product, adjust `v` by an ambient
boundary-fixing homeomorphism to realize the second embedding on every point of the first.
The two embeddings agree via `v` on the boundary of the product. Hudson's source connectivity
inequality is `2 * (k+p) + 1 ≤ n + (p-2)`, since the source retracts to `S^(p−1)`.

The indices specify the source and the ambient dimension of this single extension problem. -/
def FixedBoundaryProductAt (k p n : ℕ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B X : Set E) (C Y : Set F), IsPLBallE n B → IsPLBallE n C →
  ∀ (hX : X ⊆ B) (_hY : Y ⊆ C) (i : PLEquiv (complementaryProduct k p) X)
    (j : PLEquiv (complementaryProduct k p) Y) (v : PLEquiv B C),
    (∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1) →
    (∀ z, (j.toHomeomorph z : F) ∈ plBoundary n C ↔ z.val.1 ∈ sphere 0 1) →
    (∀ z, z.val.1 ∈ sphere 0 1 →
      (v.toHomeomorph ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩ : F) = j.toHomeomorph z) →
    ∃ V : PLEquiv B C,
      (∀ x : B, (x : E) ∈ plBoundary n B → V.toHomeomorph x = v.toHomeomorph x) ∧
      ∀ z, (V.toHomeomorph ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩ : F) =
        j.toHomeomorph z

/-- Fixed-boundary unknotting for each complementary product in Hudson's range. -/
def FixedBoundaryProductStmt : Prop :=
  ∀ (k p n : ℕ), 2 ≤ p → k + p + 3 ≤ n → 2 * (k + p) + 1 ≤ n + (p - 2) →
    FixedBoundaryProductAt k p n

namespace BallWithFace

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {a l : ℕ} (D : BallWithFace a l E) (D' : BallWithFace a l F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem maps_faceRim (f : PLEquiv D.face D'.face) (g : PLEquiv D.sheet D'.sheet)
    (trace : g.MapsPair D.face D'.face)
    (agree : ∀ x (hf : x ∈ D.face) (hs : x ∈ D.sheet),
      (f.toHomeomorph ⟨x, hf⟩ : F) = g.toHomeomorph ⟨x, hs⟩) :
    g.MapsPair (plBoundary (a + 1) D.face) (plBoundary (a + 1) D'.face) := by
  intro x
  by_cases hxf : (x : E) ∈ D.face
  · rw [← agree _ hxf x.2]
    exact f.image_plBoundary D.face_ball ⟨x, hxf⟩
  · constructor
    · intro h
      exact False.elim (hxf ((trace x).1 (plBoundary_subset _ _ h)))
    · intro h
      exact False.elim (hxf (plBoundary_subset _ _ h))

/-- For pointwise compatible face and sheet maps the sheet map carries its trace on the
complementary face onto the corresponding target trace, including the common rim. -/
theorem maps_sheet_outside (f : PLEquiv D.face D'.face) (g : PLEquiv D.sheet D'.sheet)
    (trace : g.MapsPair D.face D'.face)
    (agree : ∀ x (hf : x ∈ D.face) (hs : x ∈ D.sheet),
      (f.toHomeomorph ⟨x, hf⟩ : F) = g.toHomeomorph ⟨x, hs⟩) :
    g.MapsPair (D.sheet ∩ D.outside) (D'.sheet ∩ D'.outside) := by
  have rim := D.maps_faceRim D' f g trace agree
  intro x
  let y := g.toHomeomorph x
  have hb : (y : F) ∈ plBoundary (a + 2) D'.ambient ↔
      (x : E) ∈ plBoundary (a + 2) D.ambient := by
    have h := g.image_plBoundary D.proper.1.2.1 x
    rw [← D.proper.2, ← D'.proper.2] at h
    simpa only [mem_inter_iff, x.2, (g.toHomeomorph x).2, true_and] using h
  constructor
  · rintro ⟨_, hy⟩
    have hyb := D'.outside_sub hy
    refine ⟨x.2, (D.mem_outside_of_mem_boundary (hb.1 hyb)).2 fun hx => (rim x).1 ?_⟩
    exact (D'.mem_outside_of_mem_boundary hyb).1 hy ((trace x).2 hx)
  · rintro ⟨_, hx⟩
    have hxb := D.outside_sub hx
    refine ⟨y.2, (D'.mem_outside_of_mem_boundary (hb.2 hxb)).2 fun hy => (rim x).2 ?_⟩
    exact (D.mem_outside_of_mem_boundary hxb).1 hx ((trace x).1 hy)

/-- The upper box homeomorphism extending both given maps. The only Hudson input is fixed-boundary
unknotting for the complementary product. The given chart of that product is proper in the
complementary ambient face. -/
theorem extend_of_fixedBoundaryProductAt {k p : ℕ} (hl : 0 < l)
    (hcodim : l + 3 ≤ a + 2)
    (unknot : UnknotBallStmt l) (hudson : FixedBoundaryProductAt k p (a + 1))
    (f : PLEquiv D.face D'.face) (g : PLEquiv D.sheet D'.sheet) (trace : g.MapsPair D.face D'.face)
    (agree : ∀ x (hf : x ∈ D.face) (hs : x ∈ D.sheet),
      (f.toHomeomorph ⟨x, hf⟩ : F) = g.toHomeomorph ⟨x, hs⟩)
    (i : PLEquiv (complementaryProduct k p) (D.sheet ∩ D.outside))
    (proper : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a + 1) D.outside ↔
      z.val.1 ∈ sphere 0 1) :
    ∃ Φ : PLEquiv D.ambient D'.ambient,
      (∀ x (hx : x ∈ D.face),
        (Φ.toHomeomorph ⟨x, plBoundary_subset _ _ (D.face_sub hx)⟩ : F) =
          f.toHomeomorph ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ D.sheet),
        (Φ.toHomeomorph ⟨x, D.proper.1.2.2 hx⟩ : F) = g.toHomeomorph ⟨x, hx⟩ := by
  obtain ⟨v, hv⟩ := D.exists_outsideMap D' f
  have htr := D.maps_sheet_outside D' f g trace agree
  let gK := g.restrictPair inter_subset_left inter_subset_left htr
  let j := i.trans gK
  have hj : ∀ z, (j.toHomeomorph z : F) = g.toHomeomorph
      ⟨(i.toHomeomorph z : E), (i.toHomeomorph z).2.1⟩ :=
    fun z => PLEquiv.restrictPair_apply g inter_subset_left inter_subset_left htr (i.toHomeomorph z)
  have rim := D.maps_faceRim D' f g trace agree
  have hjp : ∀ z, (j.toHomeomorph z : F) ∈ plBoundary (a + 1) D'.outside ↔
      z.val.1 ∈ sphere 0 1 := by
    intro z
    rw [hj, D'.outside_facts.2.1, ← proper, D.outside_facts.2.1]
    exact rim ⟨_, (i.toHomeomorph z).2.1⟩
  obtain ⟨V, hVb, hVK⟩ := hudson E F
    D.outside (D.sheet ∩ D.outside) D'.outside (D'.sheet ∩ D'.outside)
    D.outside_facts.1 D'.outside_facts.1 inter_subset_right inter_subset_right i j v proper hjp
    (by
      intro z hz
      have hfb := D.outside_facts.2.1.le ((proper z).2 hz)
      have hface := plBoundary_subset _ _ hfb
      rw [hv _ (i.toHomeomorph z).2.2 hface, hj, agree _ hface (i.toHomeomorph z).2.1])
  obtain ⟨Φ, hΦf, hΦs, _⟩ := D.extend_of_outsideMap D' hl hcodim unknot f g agree V (by
    intro x hx hf
    have hxb := D.outside_facts.2.1.ge (D.outside_facts.2.2.le ⟨hx, hf⟩)
    rw [hVb ⟨x, hx⟩ hxb, hv x hx hf]) (by
    intro x hx hs
    let z := i.toHomeomorph.symm ⟨x, hs, hx⟩
    have h := (hVK z).trans (hj z)
    simpa only [z, Homeomorph.apply_symm_apply] using h)
  exact ⟨Φ, hΦf, hΦs⟩

/-- Apply complementary-product unknotting in its stable range to extend both marked maps. -/
theorem extend_of_fixedBoundaryProduct {k p : ℕ} (hp : 2 ≤ p) (hl : l = k + 1 + p)
    (hcodim : l + 3 ≤ a + 2) (hconn : 2 * (k + p) + 1 ≤ (a + 1) + (p - 2))
    (unknot : UnknotBallStmt l) (hudson : FixedBoundaryProductStmt)
    (f : PLEquiv D.face D'.face) (g : PLEquiv D.sheet D'.sheet) (trace : g.MapsPair D.face D'.face)
    (agree : ∀ x (hf : x ∈ D.face) (hs : x ∈ D.sheet),
      (f.toHomeomorph ⟨x, hf⟩ : F) = g.toHomeomorph ⟨x, hs⟩)
    (i : PLEquiv (complementaryProduct k p) (D.sheet ∩ D.outside))
    (proper : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a + 1) D.outside ↔
      z.val.1 ∈ sphere 0 1) :
    ∃ Φ : PLEquiv D.ambient D'.ambient,
      (∀ x (hx : x ∈ D.face),
        (Φ.toHomeomorph ⟨x, plBoundary_subset _ _ (D.face_sub hx)⟩ : F) =
          f.toHomeomorph ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ D.sheet),
        (Φ.toHomeomorph ⟨x, D.proper.1.2.2 hx⟩ : F) = g.toHomeomorph ⟨x, hx⟩ :=
  D.extend_of_fixedBoundaryProductAt D' (by omega) hcodim unknot
    (hudson k p (a + 1) hp (by omega) hconn) f g trace agree i proper

end BallWithFace

end TopComb.MW.LML
