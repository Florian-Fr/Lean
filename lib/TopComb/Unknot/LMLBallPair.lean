module

public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.RelExtension

@[expose] public section

/-!
# Extending the face and sheet maps of the upper surgery box

For a pair of standard balls the maps on the whole ambient boundary and on the inner ball extend
simultaneously if they agree on the boundary of the inner ball. This version allows separate source
and target ambient vector spaces and gives both restrictions pointwise.

The face version first extends the prescribed face map across its complementary ball. The remaining
unknotting problem there has source a product of a disk with a sphere. Newman, coning, and the
extension from the whole boundary to the ball are carried out here.
-/

noncomputable section

open Set Topology TauCeti

namespace TopComb.MW.LML

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An ambient equivalence realizing an equivalence of sheets on every point has the exact inverse
image required by the local model. -/
theorem mapsPair_of_extends {N₀ P₀ : Set E} {N₁ P₁ : Set F}
    (Φ : PLEquiv N₀ N₁) (g : PLEquiv P₀ P₁) (hsub : P₀ ⊆ N₀)
    (hg : ∀ x (hx : x ∈ P₀), (Φ.toHomeomorph ⟨x, hsub hx⟩ : F) = g.toHomeomorph ⟨x, hx⟩) :
    Φ.MapsPair P₀ P₁ := by
  intro x
  constructor
  · intro hy
    let y : P₁ := ⟨Φ.toHomeomorph x, hy⟩
    let z := g.toHomeomorph.symm y
    have he : (Φ.toHomeomorph ⟨z, hsub z.2⟩ : F) = Φ.toHomeomorph x := by
      rw [hg _ z.2]
      exact congrArg Subtype.val (g.toHomeomorph.apply_symm_apply y)
    have hzx := Φ.toHomeomorph.injective (Subtype.ext he)
    exact (congrArg Subtype.val hzx : (z : E) = x) ▸ z.2
  · intro hx
    change (Φ.toHomeomorph ⟨(x : E), hsub hx⟩ : F) ∈ P₁
    rw [hg _ hx]
    exact (g.toHomeomorph ⟨(x : E), hx⟩).2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Extend the boundary map and the moving-ball map. In this statement both pairs are already
standard, and the boundary comparison is a pointwise equality on the inner boundary. -/
theorem extendBoundaryAndBall {a l : ℕ} (hl : 0 < l) (hla : l < a + 1)
    {N₀ P₀ : Set E} {N₁ P₁ : Set F}
    (s₀ : IsStdBallPair (a + 1) l N₀ P₀) (s₁ : IsStdBallPair (a + 1) l N₁ P₁)
    (b : PLEquiv (plBoundary (a + 1) N₀) (plBoundary (a + 1) N₁)) (g : PLEquiv P₀ P₁)
    (agree : ∀ x (hx : x ∈ P₀) (hbd : x ∈ plBoundary (a + 1) N₀),
      (g.toHomeomorph ⟨x, hx⟩ : F) = b.toHomeomorph ⟨x, hbd⟩) :
    ∃ Φ : PLEquiv N₀ N₁,
      (∀ x (hx : x ∈ plBoundary (a + 1) N₀),
        (Φ.toHomeomorph ⟨x, plBoundary_subset _ _ hx⟩ : F) = b.toHomeomorph ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ P₀),
        (Φ.toHomeomorph ⟨x, s₀.2.1 hx⟩ : F) = g.toHomeomorph ⟨x, hx⟩ := by
  obtain ⟨e, he⟩ := PLEquiv.exists_extend_plBoundary s₀.isProperBallPair.1.1
    s₁.isProperBallPair.1.1 b
  let P' : Set F := {y | ∃ x : N₀, (x : E) ∈ P₀ ∧ y = (e.toHomeomorph x : F)}
  have him : e.MapsPair P₀ P' := e.mapsPair_image P₀
  have hsub : P' ⊆ N₁ := e.image_subset P₀
  have s' : IsStdBallPair (a + 1) l N₁ P' := s₀.of_pairPLHomeomorphic hsub ⟨e, him⟩
  let eP := e.restrictPair s₀.2.1 hsub him
  let corr := eP.symm.trans g
  obtain ⟨u, ui, hu, hui, hum, huim, huil, huir, hue, _⟩ := UKCollar.exists_maps' corr
  have fix : ∀ y ∈ plBoundary l P', u y = y := by
    intro y hy
    rw [eP.plBoundary_target s₀.isProperBallPair.1.2.1] at hy
    obtain ⟨x, hxb, rfl⟩ := hy
    have hxN : (x : E) ∈ plBoundary (a + 1) N₀ :=
      ((s₀.isProperBallPair.2.ge hxb).2)
    rw [hue _ (eP.toHomeomorph x).2]
    change (g.toHomeomorph (eP.toHomeomorph.symm (eP.toHomeomorph x)) : F) = _
    rw [Homeomorph.symm_apply_apply, PLEquiv.restrictPair_apply, agree _ x.2 hxN, he _ hxN]
  obtain ⟨H, H', hH, hH', hHm, hH'm, hHl, hHr, hHbd, hHP⟩ :=
    exists_relHomeo_of_isStdBallPair hl hla s' s₁ hu hui hum huim huil huir fix
  let t := PLEquiv.ofInverse H H' hH hH' hHm hH'm hHl hHr
  refine ⟨e.trans t, fun x hx => ?_, fun x hx => ?_⟩
  · change H (e.toHomeomorph ⟨x, plBoundary_subset _ _ hx⟩) = _
    rw [he _ hx, hHbd _ (b.toHomeomorph ⟨x, hx⟩).2]
  · let z : P₀ := ⟨x, hx⟩
    have hz := PLEquiv.restrictPair_apply e s₀.2.1 hsub him z
    change H (e.toHomeomorph ⟨x, s₀.2.1 hx⟩) = _
    rw [← hz, hHP _ (eP.toHomeomorph z).2, hue _ (eP.toHomeomorph z).2]
    change (g.toHomeomorph (eP.toHomeomorph.symm (eP.toHomeomorph z)) : F) = _
    rw [Homeomorph.symm_apply_apply]

/-- The ambient ball, its properly embedded sheet, and the marked boundary face in the ball-pair
extension lemma. The dimensions are `a+2` for the ambient ball and `l` for the sheet. -/
structure BallWithFace (a l : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ambient : Set E
  sheet : Set E
  face : Set E
  proper : IsProperBallPair (a + 2) l ambient sheet
  face_ball : IsPLBallE (a + 1) face
  face_sub : face ⊆ plBoundary (a + 2) ambient

namespace BallWithFace

variable {a l : ℕ} (D : BallWithFace a l E)

/-- The other face in the boundary sphere. -/
def outside : Set E := closure (plBoundary (a + 2) D.ambient \ D.face)

theorem outside_facts :
    IsPLBallE (a + 1) D.outside ∧ plBoundary (a + 1) D.outside = plBoundary (a + 1) D.face ∧
    D.outside ∩ D.face = plBoundary (a + 1) D.face :=
  UKCollar.ballComplementStmt (a + 1) E _ _ D.proper.1.1.isPLSphere_plBoundary
    D.face_ball D.face_sub

theorem outside_sub : D.outside ⊆ plBoundary (a + 2) D.ambient :=
  closure_minimal sdiff_subset D.proper.1.1.isPLSphere_plBoundary.isCompact.isClosed

theorem face_union_outside : D.face ∪ D.outside = plBoundary (a + 2) D.ambient := by
  refine Subset.antisymm (union_subset D.face_sub D.outside_sub) fun x hx => ?_
  by_cases hf : x ∈ D.face
  · exact Or.inl hf
  · exact Or.inr (subset_closure ⟨hx, hf⟩)

theorem mem_outside_of_mem_boundary {x : E} (hx : x ∈ plBoundary (a + 2) D.ambient) :
    x ∈ D.outside ↔ (x ∈ D.face → x ∈ plBoundary (a + 1) D.face) := by
  refine ⟨fun hg hf => D.outside_facts.2.2.le ⟨hg, hf⟩, fun h => ?_⟩
  by_cases hf : x ∈ D.face
  · exact (D.outside_facts.2.2.ge (h hf)).1
  · exact subset_closure ⟨hx, hf⟩

/-- Extend the restriction of a face map to its rim across the complementary face. -/
theorem exists_outsideMap (D' : BallWithFace a l F) (f : PLEquiv D.face D'.face) :
    ∃ v : PLEquiv D.outside D'.outside, ∀ x (hx : x ∈ D.outside) (hf : x ∈ D.face),
      (v.toHomeomorph ⟨x, hx⟩ : F) = f.toHomeomorph ⟨x, hf⟩ := by
  have hb : f.MapsPair (plBoundary (a + 1) D.face) (plBoundary (a + 1) D'.face) :=
    f.image_plBoundary D.face_ball
  let fb := f.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) hb
  let b := fb.cast D.outside_facts.2.1.symm D'.outside_facts.2.1.symm
  obtain ⟨v, hv⟩ := PLEquiv.exists_extend_plBoundary D.outside_facts.1 D'.outside_facts.1 b
  refine ⟨v, fun x hx hf => ?_⟩
  have hxb : x ∈ plBoundary (a + 1) D.outside :=
    D.outside_facts.2.1.ge (D.outside_facts.2.2.le ⟨hx, hf⟩)
  rw [hv x hxb, PLEquiv.cast_apply, PLEquiv.restrictPair_apply]

/-- Once the map across the complementary face agrees on the sheet trace, the maps glue on the
ambient boundary and extend over both balls. -/
theorem extend_of_outsideMap (D' : BallWithFace a l F) (hl : 0 < l) (hla : l + 3 ≤ a + 2)
    (unknot : UnknotBallStmt l) (f : PLEquiv D.face D'.face) (g : PLEquiv D.sheet D'.sheet)
    (agree : ∀ x (hf : x ∈ D.face) (hs : x ∈ D.sheet),
      (f.toHomeomorph ⟨x, hf⟩ : F) = g.toHomeomorph ⟨x, hs⟩)
    (v : PLEquiv D.outside D'.outside)
    (vface : ∀ x (hx : x ∈ D.outside) (hf : x ∈ D.face),
      (v.toHomeomorph ⟨x, hx⟩ : F) = f.toHomeomorph ⟨x, hf⟩)
    (vsheet : ∀ x (hx : x ∈ D.outside) (hs : x ∈ D.sheet),
      (v.toHomeomorph ⟨x, hx⟩ : F) = g.toHomeomorph ⟨x, hs⟩) :
    ∃ Φ : PLEquiv D.ambient D'.ambient,
      (∀ x (hx : x ∈ D.face),
        (Φ.toHomeomorph ⟨x, plBoundary_subset _ _ (D.face_sub hx)⟩ : F) =
          f.toHomeomorph ⟨x, hx⟩) ∧
      (∀ x (hx : x ∈ D.sheet),
        (Φ.toHomeomorph ⟨x, D.proper.1.2.2 hx⟩ : F) = g.toHomeomorph ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ D.outside),
        (Φ.toHomeomorph ⟨x, plBoundary_subset _ _ (D.outside_sub hx)⟩ : F) =
          v.toHomeomorph ⟨x, hx⟩ := by
  have him : ∀ y ∈ D'.face ∩ D'.outside,
      ∃ x, ∃ h : x ∈ D.face, x ∈ D.outside ∧ y = f.toHomeomorph ⟨x, h⟩ := by
    rintro y ⟨hyf, hyo⟩
    let x := f.toHomeomorph.symm ⟨y, hyf⟩
    have hb := (f.symm_mem_plBoundary D.face_ball ⟨y, hyf⟩).2
      (D'.outside_facts.2.2.le ⟨hyo, hyf⟩)
    exact ⟨x, x.2, (D.outside_facts.2.2.ge hb).1, by simp [x]⟩
  obtain ⟨b, bf, bv⟩ := PLEquiv.exists_union D.face_ball.isCompactPolyhedron'
    D.outside_facts.1.isCompactPolyhedron' f v (fun x hf ho => (vface x ho hf).symm) him
  let b' := b.cast D.face_union_outside D'.face_union_outside
  have b'f : ∀ x (hx : x ∈ D.face),
      (b'.toHomeomorph ⟨x, D.face_sub hx⟩ : F) = f.toHomeomorph ⟨x, hx⟩ := fun x hx => by
    rw [PLEquiv.cast_apply, bf x hx]
  have b'v : ∀ x (hx : x ∈ D.outside),
      (b'.toHomeomorph ⟨x, D.outside_sub hx⟩ : F) = v.toHomeomorph ⟨x, hx⟩ := fun x hx => by
    rw [PLEquiv.cast_apply, bv x hx]
  have s₀ := unknot (a + 2) hla E _ _ D.proper
  have s₁ := unknot (a + 2) hla F _ _ D'.proper
  obtain ⟨Φ, hΦb, hΦs⟩ := extendBoundaryAndBall hl (by omega) s₀ s₁ b' g (by
    intro x hx hb
    rcases D.face_union_outside.ge hb with hf | ho
    · rw [b'f x hf, agree x hf hx]
    · rw [b'v x ho, vsheet x ho hx])
  exact ⟨Φ, fun x hx => (hΦb x (D.face_sub hx)).trans (b'f x hx), hΦs,
    fun x hx => (hΦb x (D.outside_sub hx)).trans (b'v x hx)⟩

end BallWithFace

end TopComb.MW.LML
