module

public import TopComb.MW.LML.FixedSplitFace

@[expose] public section

/-!
# Simultaneous sublevels of two legs meeting at a dividing hyperplane

The ambient function restricts to a neighborhood function on either closed
side and on the common face. The three ball conclusions hold at the same
level. If the apex avoids a closed sheet, the whole common face avoids it.
-/

noncomputable section
open Set Metric Topology Filter

namespace TopComb.MW.LinearFrame.LML

variable {n : ℕ}
local notation "Coord" => Fin n → ℝ

/-- The two halves of the ambient ball and their common face. -/
structure SplitBallAt (N : Set Coord) (ℓ : Coord →L[ℝ] ℝ) (a : Coord) (Y : Set Coord) : Prop where
  left_ball : IsPLBallE n (N ∩ {z | ℓ z ≤ ℓ a})
  right_ball : IsPLBallE n (N ∩ {z | ℓ a ≤ ℓ z})
  face_ball : IsPLBallE (n-1) (N ∩ {z | ℓ z = ℓ a})
  face_off : Disjoint (N ∩ {z | ℓ z = ℓ a}) Y

/-- Simultaneous recognition of the two half-balls and the common face. -/
theorem eventually_splitBallAt {L R Y : Set Coord} {a : Coord} (ha : a ∈ ball 0 1)
    (ℓ : Coord →L[ℝ] ℝ) (hdir : ∃ v, 0 < ℓ v)
    (hL : Collapses L {a}) (hR : Collapses R {a}) (hLi : L ⊆ ball 0 1) (hRi : R ⊆ ball 0 1)
    (hLs : ∀ z ∈ L, z = a ∨ ℓ z < ℓ a) (hRs : ∀ z ∈ R, z = a ∨ ℓ a < ℓ z)
    (hY : IsClosed Y) (haY : a ∉ Y) {f : Coord → ℝ} (hf : IsNbhdFn (Cube n) (L ∪ R) f) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), SplitBallAt {z ∈ Cube n | f z ≤ ε} ℓ a Y := by
  have haL := hL.subset (mem_singleton a)
  have haR := hR.subset (mem_singleton a)
  have left {z : Coord} (hz : z ∈ L) : ℓ z ≤ ℓ a := (hLs z hz).elim (fun e => (congrArg ℓ e).le) le_of_lt
  have right {z : Coord} (hz : z ∈ R) : ℓ a ≤ ℓ z := (hRs z hz).elim (fun e => (congrArg ℓ e).symm.le) le_of_lt
  have onlyL {z : Coord} (hz : z ∈ L) (he : ℓ a ≤ ℓ z) : z = a :=
    (hLs z hz).resolve_right (not_lt_of_ge he)
  have onlyR {z : Coord} (hz : z ∈ R) (he : ℓ z ≤ ℓ a) : z = a :=
    (hRs z hz).resolve_right (not_lt_of_ge he)
  have res {K X : Set Coord} (hK : K ⊆ Cube n) (hX : ∀ z ∈ K, z ∈ L ∪ R ↔ z ∈ X) :
      IsNbhdFn K X f := ⟨hf.1.mono hK,fun z hz => hf.2.1 z (hK hz),
      fun z hz => (hf.2.2 z (hK hz)).trans (hX z hz)⟩
  have hleft (z : Coord) : (-ℓ) a ≤ (-ℓ) z ↔ ℓ z ≤ ℓ a := neg_le_neg_iff
  have hfl : IsNbhdFn (splitHalf (-ℓ) a) L f := by
    apply res inter_subset_left
    intro z hz
    exact ⟨fun e => e.elim id (fun h => (onlyR h ((hleft z).1 hz.2)).symm ▸ haL),Or.inl⟩
  have hfr : IsNbhdFn (splitHalf ℓ a) R f := by
    apply res inter_subset_left
    intro z hz
    exact ⟨fun e => e.elim (fun h => (onlyL h hz.2).symm ▸ haR) id,Or.inr⟩
  have hfp : IsNbhdFn (splitPlane ℓ a) {a} f := by
    apply res inter_subset_left
    intro z hz
    have e : ℓ z = ℓ a := hz.2
    exact ⟨fun h => h.elim (fun h => onlyL h e.ge) (fun h => onlyR h e.le),fun h =>
      Or.inl ((mem_singleton_iff.1 h).symm ▸ haL)⟩
  obtain ⟨w,hw⟩ := hdir
  have hl := eventually_splitHalf_ball (-ℓ) ha ⟨-w,by simpa using hw⟩ hLi
    (fun z hz => ⟨ball_subset_closedBall (hLi hz),(hleft z).2 (left hz)⟩) hL
    (fun z hz h => onlyL hz (by change -ℓ z = -ℓ a at h; linarith)) hfl
  have hr := eventually_splitHalf_ball ℓ ha ⟨w,hw⟩ hRi
    (fun _ hz => ⟨ball_subset_closedBall (hRi hz),right hz⟩) hR (fun _ hz h => onlyR hz h.le) hfr
  have hplane := eventually_splitPlane_ball ℓ ha ⟨w,hw⟩ hfp
  let bad : Set Coord := Y ∩ {z | ℓ z = ℓ a}
  have hbad : IsClosed bad := hY.inter (isClosed_eq ℓ.continuous continuous_const)
  have hoff := eventually_sublevel_subset (isCompact_closedBall (0:Coord) 1) hf.1.continuousOn
    hf.2.1 hbad.isOpen_compl (fun z hz h0 hbad' => by
      have he : ℓ z = ℓ a := hbad'.2
      have hs := (hf.2.2 z hz).1 h0
      exact haY ((hs.elim (fun h => onlyL h he.ge) (fun h => onlyR h he.le)) ▸ hbad'.1))
  filter_upwards [hl,hr,hplane,hoff] with ε h₁ h₂ h₃ h₄
  let N := {z ∈ Cube n | f z ≤ ε}
  have el : {z ∈ splitHalf (-ℓ) a | f z ≤ ε} = N ∩ {z | ℓ z ≤ ℓ a} := by
    ext z
    exact ⟨fun ⟨⟨hz,hs⟩,hf⟩ => ⟨⟨hz,hf⟩,(hleft _).1 hs⟩,
      fun ⟨⟨hz,hf⟩,hs⟩ => ⟨⟨hz,(hleft _).2 hs⟩,hf⟩⟩
  have er : {z ∈ splitHalf ℓ a | f z ≤ ε} = N ∩ {z | ℓ a ≤ ℓ z} := by
    ext z
    exact ⟨fun ⟨⟨hz,hs⟩,hf⟩ => ⟨⟨hz,hf⟩,hs⟩,fun ⟨⟨hz,hf⟩,hs⟩ => ⟨⟨hz,hs⟩,hf⟩⟩
  have ep : {z ∈ splitPlane ℓ a | f z ≤ ε} = N ∩ {z | ℓ z = ℓ a} := by
    ext z
    exact ⟨fun ⟨⟨hz,hs⟩,hf⟩ => ⟨⟨hz,hf⟩,hs⟩,fun ⟨⟨hz,hf⟩,hs⟩ => ⟨⟨hz,hs⟩,hf⟩⟩
  exact ⟨el ▸ h₁,er ▸ h₂,ep ▸ h₃,disjoint_left.2 (fun _ hz hy => h₄ hz.1 ⟨hy,hz.2⟩)⟩

end TopComb.MW.LinearFrame.LML
