module

public import TopComb.HW.SBBall
public import TopComb.HW.SBFillChart
public import TopComb.HW.SBInjFillMain
public import TopComb.Unknot.SignedCutFamily
public import TopComb.Unknot.CollapseImage

@[expose] public section

/-!
# Step B by the single ball: Lemma 4 for the balls of Lemma 3

Lemma 4 for the balls of Lemma 3, for the single-ball proof of Step B.

* `triangFullFamilyStmt`: the statement `TriangFullFamilyStmt` of `HW/SBBall.lean` (the
  hypothesis of `exists_oneBall`) holds, by `TopComb.triangFullFamily` (the same statement).
* `exists_cubeChart`: a PL `p`-ball `B` has a PL chart from the cube `[-1,1]^p`, with PL inverse,
  carrying the boundary sphere onto `∂B`.
* `exists_ballFill`: **Lemma 4 in ball-pair form.** Let `(D, D_P)` and `(D, D_Q)` be proper ball
  pairs of dimensions `(d, p)` and `(d, q)` in the range of Lemma 4, whose boundary spheres meet in
  a collapsible set `A`. Then there is a proper PL embedding `e` of `D_P` in `D`, the identity on
  `∂D_P`, with `e(D_P) ∩ D_Q = A`. It is `FillEmbStmt` (Lemma 4 in the cube model) moved through
  the cube chart of `(D, D_Q)` (`exists_wDiskChart`) and a cube chart of `D_P`.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

/-- **The full triangulations of a finite family**, in the form taken as a hypothesis by
`exists_oneBall` (the statement `TopComb.TriangFullFamilyStmt`, proved by
`TopComb.triangFullFamily`). -/
theorem triangFullFamilyStmt : TriangFullFamilyStmt :=
  TopComb.triangFullFamily

/-- **A cube chart of a PL ball**: a PL homeomorphism `ι : [-1,1]^p → B` with PL inverse `κ`,
carrying the boundary sphere onto `∂B`. -/
theorem exists_cubeChart {p d : ℕ} {B : Set (Fin d → ℝ)} (hB : IsPLBallE p B) :
    ∃ (ι : (Fin p → ℝ) → Fin d → ℝ) (κ : (Fin d → ℝ) → Fin p → ℝ), TauCeti.IsPLOn ι (Cube p) ∧
      TauCeti.IsPLOn κ B ∧ MapsTo ι (Cube p) B ∧ MapsTo κ B (Cube p) ∧
      LeftInvOn κ ι (Cube p) ∧ LeftInvOn ι κ B ∧
      ∀ u ∈ Cube p, ι u ∈ plBoundary p B ↔ u ∈ CubeBd p := by
  obtain ⟨e₁⟩ := isPLBall_closedBall p
  obtain ⟨e₂⟩ := hB
  let e : PLEquiv (closedBall (0 : Fin p → ℝ) 1) B := e₁.symm.trans e₂
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hfB : ∀ u ∈ Cube p, f u ∈ B := fun u hu => by
    rw [hfe ⟨u, hu⟩]; exact (e.toHomeomorph ⟨u, hu⟩).2
  have hgC : ∀ x ∈ B, g x ∈ Cube p := fun x hx => by
    rw [hge ⟨x, hx⟩]; exact (e.toHomeomorph.symm ⟨x, hx⟩).2
  have hgf : ∀ u ∈ Cube p, g (f u) = u := fun u hu => by
    rw [hfe ⟨u, hu⟩, hge ⟨_, (e.toHomeomorph ⟨u, hu⟩).2⟩]
    simp
  have hfg : ∀ x ∈ B, f (g x) = x := fun x hx => by
    rw [hge ⟨x, hx⟩, hfe ⟨_, (e.toHomeomorph.symm ⟨x, hx⟩).2⟩]
    simp
  refine ⟨f, g, hf, hg, hfB, hgC, hgf, hfg, fun u hu => ?_⟩
  have h1 := e.image_plBoundary (isPLBall_closedBall p) ⟨u, hu⟩
  rw [plBoundary_closedBall] at h1
  rw [hfe ⟨u, hu⟩]
  exact h1

/-- For proper ball pairs `(D, D_P)`, `(D, D_Q)`, the boundary sphere of `D_P` meets `D_Q` only
in `∂D_P ∩ ∂D_Q`. -/
theorem plBoundary_inter_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q d : ℕ}
    {D DP DQ : Set E} (hP : IsProperBallPair d p D DP) (hQ : IsProperBallPair d q D DQ) :
    plBoundary p DP ∩ DQ = plBoundary p DP ∩ plBoundary q DQ := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨hx.1, ?_⟩
  · have hxD : x ∈ plBoundary d D := (hP.2 ▸ hx.1 : x ∈ DP ∩ plBoundary d D).2
    exact hQ.2 ▸ (⟨hx.2, hxD⟩ : x ∈ DQ ∩ plBoundary d D)
  · exact (hQ.2 ▸ hx.2 : x ∈ DQ ∩ plBoundary d D).1

/-- **Lemma 4 in ball-pair form**. Let `(D, D_P)` and `(D, D_Q)` be proper ball
pairs of dimensions `(d, p)` and `(d, q)`, with `p + 3 ≤ d`, `q + 3 ≤ d`, `3p + 3 ≤ 2d` and
`2p + q + 3 ≤ 2d`, whose boundary spheres meet in a collapsible set `A`. Then there is a proper
PL embedding `e : D_P → D`, the identity on `∂D_P`, meeting `D_Q` exactly in `A`. -/
theorem exists_ballFill (hFE : FillEmbStmt) {p q d : ℕ} {D DP DQ A : Set (Fin d → ℝ)}
    (hp : 1 ≤ p) (hpd : p + 3 ≤ d) (hqd : q + 3 ≤ d) (h3 : 3 * p + 3 ≤ 2 * d)
    (hpq : 2 * p + q + 3 ≤ 2 * d) (hP : IsProperBallPair d p D DP)
    (hQ : IsProperBallPair d q D DQ) (hA : plBoundary p DP ∩ plBoundary q DQ = A)
    (hcol : ∃ a ∈ A, Collapses A {a}) :
    ∃ e : (Fin d → ℝ) → Fin d → ℝ, TauCeti.IsPLOn e DP ∧ InjOn e DP ∧ MapsTo e DP D ∧
      (∀ x ∈ plBoundary p DP, e x = x) ∧
      (∀ x ∈ DP, e x ∈ plBoundary d D ↔ x ∈ plBoundary p DP) ∧ e '' DP ∩ DQ = A := by
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hΨm, hΨ'm, hΨl, hΨr, hΨW, hΨB⟩ := exists_wDiskChart hqd hQ
  obtain ⟨ι, κ, hι, hκ, hιm, hκm, hκι, hικ, hιB⟩ := exists_cubeChart hP.1.2.1
  have hDPD : DP ⊆ D := hP.1.2.2
  have hbdP : plBoundary p DP ⊆ DP := fun x hx => (hP.2 ▸ hx : x ∈ DP ∩ plBoundary d D).1
  have hbdPD : plBoundary p DP ⊆ plBoundary d D :=
    fun x hx => (hP.2 ▸ hx : x ∈ DP ∩ plBoundary d D).2
  have hA' : ∀ x, x ∈ plBoundary p DP ∧ x ∈ DQ ↔ x ∈ A := fun x => by
    rw [← hA, ← plBoundary_inter_eq hP hQ]; rfl
  have hADP : A ⊆ DP := fun x hx => hbdP ((hA' x).2 hx).1
  -- the boundary map in the cube model
  set b : (Fin p → ℝ) → Fin d → ℝ := Ψ ∘ ι with hbdef
  have hbPL : TauCeti.IsPLOn b (Cube p) := hΨ.comp hι fun u hu => hDPD (hιm hu)
  have hbPA : TauCeti.IsPiecewiseAffineOn b (Cube p) :=
    hbPL.isPiecewiseAffineOn_of_isCompact (isCompact_closedBall _ _)
  have hbinj : InjOn b (Cube p) :=
    hΨl.injOn.comp hκι.injOn fun u hu => hDPD (hιm hu)
  have hbm : MapsTo b (CubeBd p) (CubeBd d) := fun u hu => by
    have hu' : u ∈ Cube p := sphere_subset_closedBall hu
    exact (hΨB _ (hDPD (hιm hu'))).2 (hbdPD ((hιB u hu').2 hu))
  -- the contact set is the copy `κ(A)` of `A`
  have hcont : {u ∈ CubeBd p | b u ∈ wDisk d q} = κ '' A := by
    ext u
    constructor
    · rintro ⟨hu, hbu⟩
      have hu' : u ∈ Cube p := sphere_subset_closedBall hu
      have hιu : ι u ∈ A := (hA' _).1 ⟨(hιB u hu').2 hu, (hΨW _ (hDPD (hιm hu'))).1 hbu⟩
      exact ⟨ι u, hιu, hκι hu'⟩
    · rintro ⟨x, hx, rfl⟩
      have hxP := hADP hx
      have hικx : ι (κ x) = x := hικ hxP
      have hx' := (hA' x).2 hx
      refine ⟨(hιB _ (hκm hxP)).1 (by rw [hικx]; exact hx'.1), ?_⟩
      show Ψ (ι (κ x)) ∈ wDisk d q
      rw [hικx]
      exact (hΨW x (hDPD hxP)).2 hx'.2
  have hcol' : ∃ a ∈ {u ∈ CubeBd p | b u ∈ wDisk d q},
      Collapses {u ∈ CubeBd p | b u ∈ wDisk d q} {a} := by
    obtain ⟨a, ha, hc⟩ := hcol
    refine ⟨κ a, by rw [hcont]; exact mem_image_of_mem κ ha, ?_⟩
    have := hc.image_of_isPLOn isCompact_singleton (hκ.mono hADP) (hικ.injOn.mono hADP)
    rwa [image_singleton, ← hcont] at this
  -- Lemma 4 in the cube model
  obtain ⟨F, hFpa, hFinj, hFb, hFp, hFW⟩ := hFE p q d b hp hpd hqd h3 hpq
    (hbPA.mono sphere_subset_closedBall) (hbinj.mono sphere_subset_closedBall) hbm hcol'
  set e : (Fin d → ℝ) → Fin d → ℝ := Ψ' ∘ F ∘ κ with hedef
  have hFκ : ∀ x ∈ DP, F (κ x) ∈ Cube d := fun x hx => hFp.2.1 (hκm hx)
  have hfix : ∀ x ∈ plBoundary p DP, e x = x := by
    intro x hx
    have hxP := hbdP hx
    have hκx : κ x ∈ CubeBd p := (hιB _ (hκm hxP)).1 ((hικ hxP).symm ▸ hx)
    show Ψ' (F (κ x)) = x
    rw [hFb hκx]
    show Ψ' (Ψ (ι (κ x))) = x
    rw [hικ hxP, hΨl (hDPD hxP)]
  have hΨe : ∀ x ∈ DP, Ψ (e x) = F (κ x) := fun x hx => hΨr (hFκ x hx)
  have heD : MapsTo e DP D := fun x hx => hΨ'm (hFκ x hx)
  refine ⟨e, hΨ'.comp (hFpa.isPLOn.comp hκ fun x hx => hκm hx) fun x hx => hFκ x hx,
    hΨr.injOn.comp (hFinj.comp hικ.injOn hκm) fun x hx => hFκ x hx, heD, hfix,
    fun x hx => ?_, ?_⟩
  · rw [← hΨB _ (heD hx), hΨe x hx, hFp.2.2 _ (hκm hx), ← hιB _ (hκm hx), hικ hx]
  · refine Subset.antisymm ?_ fun x hx => ⟨⟨x, hADP hx, hfix x ((hA' x).2 hx).1⟩, ?_⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hxQ⟩
      have hW : F (κ x) ∈ wDisk d q := hΨe x hx ▸ (hΨW _ (heD hx)).2 hxQ
      obtain ⟨hκx, hbκ⟩ := (hFW _ (hκm hx)).1 hW
      have hxb : x ∈ plBoundary p DP := hικ hx ▸ (hιB _ (hκm hx)).2 hκx
      have hxQ' : x ∈ DQ := by
        have : Ψ (ι (κ x)) ∈ wDisk d q := hbκ
        rw [hικ hx] at this
        exact (hΨW x (hDPD hx)).1 this
      rw [hfix x hxb]
      exact (hA' x).1 ⟨hxb, hxQ'⟩
    · exact ((hA' x).2 hx).2

end TopComb.HW
