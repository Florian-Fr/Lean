module

public import TopComb.MW.LML.FixedFaceModel
public import TopComb.MW.LML.FixedSplitGlue

@[expose] public section

/-!
# From setwise marked faces to a prescribed chart of both meridians

The left chart chooses the common face map. In the right model half any
difference of face parametrizations extends while fixing the marked disk,
so the half charts glue with the prescribed disk values.
-/

noncomputable section
open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {n q β : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Set E} {f : (Fin 1 → ℝ) × (Fin q → ℝ) → E}

abbrev DividedRibbon.face {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Set F} {g : (Fin 1 → ℝ) × (Fin q → ℝ) → F} (D : DividedRibbon n q r P g) :=
  D.half false ∩ D.half true

omit [FiniteDimensional ℝ E] in
theorem DividedRibbon.face_sub (R : DividedRibbon n q r B f) (b : Bool) : R.face ⊆ R.half b := by
  cases b
  · exact inter_subset_left
  · exact inter_subset_right

/-- The disk and the face mark to be preserved by a half-ball comparison. -/
def DividedRibbon.MatchesHalf
    (L : DividedRibbon n q r (ribbonBox 0 q β r) (ribbonInclusion 0 q β))
    (R : DividedRibbon n q r B f) (b : Bool) : Prop :=
  ∃ G : PLEquiv (L.half b) (R.half b), G.MapsPair L.face R.face ∧
    ∀ y : Cube q, (G.toHomeomorph ⟨(L.param b).toHomeomorph y,(L.proper b).1.2.2 ((L.param b).toHomeomorph y).2⟩ : E) =
      (R.param b).toHomeomorph y

omit [FiniteDimensional ℝ E] in
theorem DividedRibbon.match_commonFace (hβ : 0 < β) (hr : 0 < r)
    (L : DividedRibbon n q r (ribbonBox 0 q β r) (ribbonInclusion 0 q β))
    (hl : L.half = modelSplitHalf q β r) (R : DividedRibbon n q r B f) (h : ∀ b, L.MatchesHalf R b) :
    ∃ ρ : PLEquiv L.face R.face, ∀ b, ∃ G : PLEquiv (L.half b) (R.half b),
      (∀ x (h₀ : x ∈ L.face) (hx : x ∈ L.half b),
        (G.toHomeomorph ⟨x,hx⟩ : E) = ρ.toHomeomorph ⟨x,h₀⟩) ∧
      ∀ y : Cube q, (G.toHomeomorph ⟨(L.param b).toHomeomorph y,(L.proper b).1.2.2 ((L.param b).toHomeomorph y).2⟩ :
        E) = (R.param b).toHomeomorph y := by
  choose H hp hm using h
  let ρ (b : Bool) := (H b).restrictPair (L.face_sub b) (R.face_sub b) (hp b)
  have hρ (b : Bool) (x : L.face) : ((ρ b).toHomeomorph x : E) =
      (H b).toHomeomorph ⟨x,L.face_sub b x.2⟩ := PLEquiv.restrictPair_apply _ _ _ _ _
  let a := (ρ false).trans (ρ true).symm
  have hface : L.face = centralFace q β r := by change L.half false ∩ L.half true = _; rw [hl,modelSplitHalf_inter]
  have hh := congrFun hl true
  let aF := a.cast hface hface
  obtain ⟨P,hP,hPd⟩ := exists_modelHalf_faceMap hβ hr aF
  let V := P.cast hh.symm hh.symm
  have hv (x : L.face) : V.toHomeomorph ⟨x.val,L.face_sub true x.2⟩ =
      ⟨(a.toHomeomorph x).val,L.face_sub true (a.toHomeomorph x).2⟩ := by
    apply Subtype.ext
    rw [PLEquiv.cast_apply]
    let z : centralFace q β r := ⟨x.val,hface.le x.2⟩
    exact (hP z _).trans (PLEquiv.cast_apply a hface hface z)
  have hvd (y : Cube q) :
      V.toHomeomorph ⟨(L.param true).toHomeomorph y,(L.proper true).1.2.2 ((L.param true).toHomeomorph y).2⟩ =
        ⟨(L.param true).toHomeomorph y,(L.proper true).1.2.2 ((L.param true).toHomeomorph y).2⟩ := by
    apply Subtype.ext
    rw [PLEquiv.cast_apply]
    have e : ((L.param true).toHomeomorph y : QPoint 0 q β) = (ZeroSphere.pole true,r • y.val,0) := L.param_eq true y
    have hin := hh.le ((L.proper true).1.2.2 ((L.param true).toHomeomorph y).2)
    let z := (L.param true).toHomeomorph y
    have ep : (⟨z.val,hin⟩ : modelSplitHalf q β r true) = ⟨(ZeroSphere.pole true,r • y.val,0),e ▸ hin⟩ := Subtype.ext e
    exact (congrArg (fun t => (P.toHomeomorph t : QPoint 0 q β)) ep).trans ((hPd y _).trans e.symm)
  refine ⟨ρ false,fun b => ?_⟩
  cases b
  · exact ⟨H false,fun x hx _ => (hρ false ⟨x,hx⟩).symm,hm false⟩
  · refine ⟨V.trans (H true),?_,?_⟩
    · intro z hF hhalf
      let x : L.face := ⟨z,hF⟩
      change ((H true).toHomeomorph (V.toHomeomorph ⟨x.val,_⟩) : E) = _
      rw [hv x,← hρ true (a.toHomeomorph x)]
      exact congrArg Subtype.val ((ρ true).toHomeomorph.apply_symm_apply ((ρ false).toHomeomorph x))
    · intro y
      change ((H true).toHomeomorph (V.toHomeomorph _) : E) = _
      rw [hvd,hm]

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0} {A : (Fin 1 → ℝ) × ℝ → Fin nr → ℝ}

/-- The geometric input for the first zero-core chart is a setwise face match
in each proper ball pair. Both full disk parametrizations then extend at once. -/
theorem CollaredTube.fixedChart_of_halfMatches {T : ParametrizedTube D A} (C : CollaredTube T)
    (R : DividedRibbon nr D.q' C.radius C.ballSet C.wide)
    (hmatch : ∀ L : DividedRibbon nr D.q' C.radius (ribbonBox 0 D.q' D.β C.radius) (ribbonInclusion 0 D.q' D.β),
      L.half = modelSplitHalf D.q' D.β C.radius → ∀ b, L.MatchesHalf R b) : Nonempty (FixedChart T) := by
  have ht : 0 < C.radius := by linarith [C.two_lt]
  have hn : 1+(D.q'+D.β) = nr := fixedBox_dim D
  have model : ∃ L : DividedRibbon nr D.q' C.radius (ribbonBox 0 D.q' D.β C.radius) (ribbonInclusion 0 D.q' D.β),
      L.half = modelSplitHalf D.q' D.β C.radius := by
    let P (j : ℕ) := ∃ L : DividedRibbon j D.q' C.radius (ribbonBox 0 D.q' D.β C.radius) (ribbonInclusion 0 D.q' D.β),
      L.half = modelSplitHalf D.q' D.β C.radius
    exact Eq.mp (congrArg P hn) (exists_modelDividedRibbon_with_halves D.q' D.β ht)
  obtain ⟨L,hL⟩ := model
  have hβ : 0 < D.β := by dsimp [SurgeryData.β]; have h := D.whitney_i; omega
  obtain ⟨ρ,hρ⟩ := L.match_commonFace hβ ht hL R (hmatch L hL)
  exact C.fixedChart_of_division L R ρ hρ

end TopComb.MW.LinearFrame.LML
