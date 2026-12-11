module

public import TopComb.MW.LML.BlockHornGeometry
public import TopComb.MW.LML.BlockHornFace

@[expose] public section

/-! # A chart flattening a prism horn and identifying its complementary top -/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.BlockHorn

open LinearFrame.LML

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Projection of a horizontal level onto its base. -/
def projectLevel (A : Set E) (t : ℝ) : PLEquiv (level A t) A :=
  PLEquiv.ofInverse Prod.fst (fun x => (x,t))
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
    ((isPLOn_id _).prodMk (UKCollar.isPLOn_const' _ _))
    (fun _ h => h.1) (fun _ h => ⟨h,rfl⟩)
    (fun x h => Prod.ext rfl (show t=x.2 from (mem_singleton_iff.1 h.2).symm)) (fun _ _ => rfl)

/-- The upper boundary of the source is the union of its ends' upper face and the
vertical sides, including their intersection. -/
structure Chart (d : ℕ) (B : Set E) where
  map : PLEquiv (horn d B ×ˢ times) (B ×ˢ times)
  bottom : ∀ u : horn d B, (map.toHomeomorph ⟨(u.val,0),u.2,le_rfl,zero_le_one⟩).val = u.val
  top : ∀ z : horn d B ×ˢ times, (map.toHomeomorph z).val ∈ level B 1 ↔
    z.val.2=1 ∨ z.val.1∈rim d B

variable [FiniteDimensional ℝ E] {d : ℕ} {B : Set E}

/-- A prism is PL homeomorphic to the product of its horn with an interval. The map
is the identity on the bottom copy of the horn. -/
theorem exists_chart (hB : IsPLBallE d B) : Nonempty (Chart d B) := by
  let H := horn d B
  obtain ⟨hH,hR⟩ := horn_ball_boundary hB
  have sb : level H 0 ⊆ plBoundary (d+1) (H ×ˢ times) := fun _ h =>
    (prism_boundary hH).ge (Or.inl (Or.inl h))
  have sh : H ⊆ plBoundary (d+1) (B ×ˢ times) := fun _ h => (prism_boundary hB).ge (Or.inl h)
  obtain ⟨G,hG⟩ := exists_extend_boundaryFace (prism_ball hH) (prism_ball hB) (level_ball hH 0)
    hH sb sh (projectLevel H 0)
  have bottom (z : H ×ˢ times) (hz : z.val.2=0) : (G.toHomeomorph z).val = z.val.1 :=
    hG z.val ⟨z.2.1,hz⟩
  have isBottom (z : H ×ˢ times) : (G.toHomeomorph z).val ∈ H ↔ z.val.2=0 := by
    constructor
    · intro h
      let w : H ×ˢ times := ⟨((G.toHomeomorph z).val,0),h,le_rfl,zero_le_one⟩
      have eq := G.toHomeomorph.injective (Subtype.ext (bottom w rfl) : G.toHomeomorph w = G.toHomeomorph z)
      exact (congrArg (fun x : H ×ˢ times => x.val.2) eq).symm
    · intro hz; rw [bottom _ hz]; exact z.2.1
  have bd (z : H ×ˢ times) : (G.toHomeomorph z).val ∈ plBoundary (d+1) (B ×ˢ times) ↔
      z.val.1∈rim d B ∨ z.val.2=0 ∨ z.val.2=1 := by
    rw [G.image_plBoundary (prism_ball hH),(blockProduct_ball_boundary hH interval_ball).2 z,hR,interval_boundary]
    rfl
  refine ⟨⟨G,fun u => bottom ⟨(u.val,0),u.2,le_rfl,zero_le_one⟩ rfl,fun z => ⟨?_,?_⟩⟩⟩
  · intro ht
    rcases (bd z).1 ((prism_boundary hB).ge (Or.inr ht)) with hr|h₀|h₁
    · exact Or.inr hr
    · right
      have hr := (horn_inter_top (d := d) (B := B)).le ⟨(isBottom z).2 h₀,ht⟩
      rwa [bottom z h₀] at hr
    · exact Or.inl h₁
  · intro h
    have hb := (bd z).2 (h.elim (fun t => Or.inr (Or.inr t)) Or.inl)
    rcases (prism_boundary hB).le hb with hg|hg
    · have h₀ := (isBottom z).1 hg
      have hr := h.resolve_left (fun h₁ => zero_ne_one (h₀.symm.trans h₁))
      rw [bottom z h₀]
      exact ((horn_inter_top (d := d) (B := B)).ge hr).2
    · exact hg

end TopComb.MW.LML.BlockHorn
