module

public import TopComb.MW.Global.Ball.Stmt

@[expose] public section

/-!
# The Ball Lemma with PL charts

`TopComb.MW.nonempty_ballData` builds the Ball data of a cell with a PL chart `h : β ≅ [-1,1]^d`
whose inverse `h'` is PL too, but `TopComb.MW.BallData` only records continuity. The nondegenerate
cell step needs the new map `h' ∘ Φ ∘ h ∘ f` to be PL, so this file repeats the construction and
records both facts:

* `TopComb.HW.exists_plHomeo_gauge_pl`: `TopComb.MW.exists_plHomeo_gauge` with `h'` PL;
* `TopComb.HW.exists_ballData_pl`: `TopComb.MW.nonempty_ballData` with `D.h`, `D.h'` PL, and the
  ball as the sublevel set `γ (y - q) ≤ 1` of a PL gauge `γ` (so that `β` and the closure of its
  complement are finite unions of convex polyhedra).

The proofs are copies of those in `TopComb.MW.Global.Ball.Stmt`; only the PL-ness of `h'` and the
recorded gauge are new.
-/

noncomputable section

open Set Finset Filter Topology TopComb TopComb.RegNbhd TopComb.MW

namespace TopComb.HW

/-- **A PL homeomorphism of a star body onto the cube, with PL inverse.** Copy of
`TopComb.MW.exists_plHomeo_gauge` that also records that the inverse `h'` is PL. -/
theorem exists_plHomeo_gauge_pl {d : ℕ} {γ : (Fin d → ℝ) → ℝ}
    (hγ : TauCeti.IsPiecewiseAffineOn γ univ) (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x)
    (hpos : ∀ x, x ≠ 0 → 0 < γ x) (q : Fin d → ℝ) :
    ∃ h h' : (Fin d → ℝ) → Fin d → ℝ,
      TauCeti.IsPiecewiseAffineOn h {y | γ (y - q) ≤ 1} ∧
      TauCeti.IsPiecewiseAffineOn h' (Cube d) ∧
      MapsTo h {y | γ (y - q) ≤ 1} (Cube d) ∧ MapsTo h' (Cube d) {y | γ (y - q) ≤ 1} ∧
      (∀ y, γ (y - q) ≤ 1 → h' (h y) = y) ∧ (∀ u ∈ Cube d, h (h' u) = u) ∧
      ∀ y, γ (y - q) ≤ 1 → (‖h y‖ < 1 ↔ γ (y - q) < 1) := by
  obtain ⟨⟨φ, hφ, hinj, him, hint⟩, hint'⟩ := isPLBall_gauge hγ hhom hpos
  set B : Set (Fin d → ℝ) := {x | γ x ≤ 1}
  set S := scaleShift (1 / 2 : ℝ) (by norm_num) (fun _ : Fin d => (1 / 2 : ℝ))
  have hS : S '' Metric.closedBall 0 1 = unitCube d := image_closedBall_scaleShift d
  have hSint : S '' Metric.ball 0 1 = interior (unitCube d) := by
    rw [← hS, ← interior_closedBall (0 : Fin d → ℝ) one_ne_zero]
    exact S.toHomeomorph.image_interior _
  set φi := Function.invFunOn φ (unitCube d)
  have hφiB : ∀ x ∈ B, φi x ∈ unitCube d ∧ φ (φi x) = x := fun x hx => by
    rw [← him] at hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hφiφ : ∀ u ∈ unitCube d, φi (φ u) = u := fun u hu =>
    hinj (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  have hBc : IsCompact B := him ▸ (isCompact_unitCube d).image_of_continuousOn hφ.continuousOn
  have hφic : ContinuousOn φi B :=
    him ▸ continuousOn_of_leftInvOn_isCompact (isCompact_unitCube d) hφ.continuousOn hφiφ
  have hpoly : TauCeti.IsConvexPolyhedron (unitCube d) := by
    rw [unitCube, ← pi_univ_Icc]; exact TauCeti.isConvexPolyhedron_pi_Icc 0 1
  have hφiPL : TauCeti.IsPiecewiseAffineOn φi B := by
    refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact
      (TauCeti.isPLOn_iff_forall_isPLWithinAt.2 fun a ha => ?_) hBc
    exact TauCeti.IsPLWithinAt.of_local_left_inverse hpoly
      (hφ.isPLOn.isPLWithinAt (hφiB a ha).1) (hφic a ha) ha
      (eventually_nhdsWithin_of_forall fun y hy => hφiB y hy)
      (eventually_nhdsWithin_of_forall fun z hz => hφiφ z hz)
  have hSsymm : ∀ v ∈ unitCube d, S.symm v ∈ Metric.closedBall 0 1 := fun v hv => by
    rw [← hS] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rwa [S.symm_apply_apply]
  have hβB : ∀ y, γ (y - q) ≤ 1 → y - q ∈ B := fun y hy => hy
  refine ⟨fun y => S.symm (φi (y - q)), fun u => q + φ (S u), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- PL
    have ht : TauCeti.IsPiecewiseAffineOn (fun y : Fin d → ℝ => y - q) {y | γ (y - q) ≤ 1} :=
      (isPiecewiseAffineOn_affineMap (AffineMap.id ℝ (Fin d → ℝ) -
        AffineMap.const ℝ (Fin d → ℝ) q) _).congr fun y _ => by simp
    exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap S.symm.toContinuousAffineMap
      univ).comp (hφiPL.comp ht hβB) (mapsTo_univ _ _)
  · -- PL (the one change from `TopComb.MW.exists_plHomeo_gauge`)
    have hq : TauCeti.IsPiecewiseAffineOn (fun v : Fin d → ℝ => q + v) univ :=
      (isPiecewiseAffineOn_affineMap (AffineMap.const ℝ (Fin d → ℝ) q +
        AffineMap.id ℝ (Fin d → ℝ)) _).congr fun v _ => by simp
    have hφS := hφ.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap S.toContinuousAffineMap
      (Cube d)) fun u hu => hS ▸ mem_image_of_mem S hu
    exact (hq.comp hφS (mapsTo_univ _ _)).congr fun u _ => rfl
  · exact fun y hy => hSsymm _ (hφiB _ (hβB y hy)).1
  · intro u hu
    have : φ (S u) ∈ B := him ▸ mem_image_of_mem φ (hS ▸ mem_image_of_mem S hu)
    show γ (q + φ (S u) - q) ≤ 1
    rw [add_sub_cancel_left]
    exact this
  · intro y hy
    simp only [S.apply_symm_apply, (hφiB _ (hβB y hy)).2, add_sub_cancel]
  · intro u hu
    simp only [add_sub_cancel_left, hφiφ _ (hS ▸ mem_image_of_mem S hu), S.symm_apply_apply]
  · intro y hy
    have h1 : ‖S.symm (φi (y - q))‖ < 1 ↔ φi (y - q) ∈ interior (unitCube d) := by
      rw [← hSint, ← mem_ball_zero_iff, ← S.injective.mem_set_image, S.apply_symm_apply]
    rw [h1]
    constructor
    · intro hm
      have : φ (φi (y - q)) ∈ interior B := hint ▸ mem_image_of_mem φ hm
      rw [(hφiB _ (hβB y hy)).2, hint'] at this
      exact this
    · intro hlt
      have : y - q ∈ φ '' interior (unitCube d) := by rw [hint, hint']; exact hlt
      obtain ⟨v, hv, hφv⟩ := this
      rw [← hφv, hφiφ v (interior_subset hv)]
      exact hv

/-- **The Ball Lemma, use-site form, with PL charts**: `TopComb.MW.nonempty_ballData` (same
hypotheses, same construction), recording that the chart `h : β ≅ [-1,1]^d` and its inverse `h'`
are PL, and that `β` and its interior are the sets `γ (y - q) ≤ 1` and `γ (y - q) < 1` of a PL
function `γ`. -/
theorem exists_ballData_pl {N r d k : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hk : ∀ τ ∈ K.faces, τ.card ≤ k + 1) (hr : 2 ≤ r) (hrange : (r + 1) * k + 3 ≤ r * d)
    (hkd : k + 2 ≤ d) (hf : IsPLOn K f) (hgp : IsStrongGP K f)
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i, σ i ∈ K.faces)
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hbdry : ∀ x ∈ cellSet σ, (∃ i, x i ∉ openFace (σ i)) → ∃ i j, f (x i) ≠ f (x j))
    (hli : ∀ x ∈ cellSet σ, (∀ i j, f (x i) = f (x j)) →
      ∀ i, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))) :
    ∃ D : BallData K f σ, TauCeti.IsPiecewiseAffineOn D.h D.β ∧
      TauCeti.IsPiecewiseAffineOn D.h' (Cube d) ∧
      ∃ γ : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn γ univ ∧
        (∀ y, y ∈ D.β ↔ γ (y - D.q) ≤ 1) ∧ ∀ y, y ∈ interior D.β ↔ γ (y - D.q) < 1 := by
  have hdisj' : Pairwise fun i j => Disjoint (σ i) (σ j) := fun i j hij => hdisj i j hij
  have hbd : ∀ x ∈ coinSet f σ, ∀ i, x i ∈ openFace (σ i) := by
    intro x hx i
    by_contra hxi
    obtain ⟨a, b, hab⟩ := hbdry x hx.1 ⟨i, hxi⟩
    exact hab (hx.2.2 a b)
  obtain ⟨q, γ, hγPL, hγhom, hγpos, hb2, hb3, hb4, hb7, hb6, -⟩ :=
    exists_ballLemma_core hr hf hgp hk hrange hkd σ hσ hdisj' hbd
  obtain ⟨h, h', hhPL, hh'PL, hhm, hh'm, hh'h, hhh', hhlt⟩ :=
    exists_plHomeo_gauge_pl hγPL hγhom hγpos q
  have hγc : Continuous γ := continuousOn_univ.1 hγPL.continuousOn
  set β : Set (Fin d → ℝ) := {y | γ (y - q) ≤ 1} with hβ
  have hint : interior β = {y | γ (y - q) < 1} := by
    have h1 := (isPLBall_gauge hγPL hγhom hγpos).2
    have e : β = (Homeomorph.subRight q) ⁻¹' {x | γ x ≤ 1} := rfl
    rw [e, ← Homeomorph.preimage_interior, h1]
    rfl
  have hmemint : ∀ y, y ∈ interior β ↔ γ (y - q) < 1 := fun y => by rw [hint]; rfl
  obtain ⟨ρ, hρ, hρβ⟩ : ∃ ρ > 0, Metric.closedBall q ρ ⊆ β := by
    have hγ0 : γ 0 = 0 := by simpa using hγhom 0 0 le_rfl
    have hev : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), γ y < 1 :=
      hγc.continuousAt.eventually (gt_mem_nhds (hγ0 ▸ one_pos))
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
    have : dist (y - q) 0 < ε := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith)
    exact (hεs this).le
  have hfaceK : ∀ i, face (σ i) ⊆ K.space := fun i => PLApprox.face_subset_space' K (hσ i)
  choose Λ Λ' hΛc hΛ'c hΛm hΛ'm hΛ'Λ hΛΛ' hΛiff using hb7
  have hb4' := fun i => (hb4 i).2
  choose g hgPL hginj hgim hgint using hb4'
  have hgg : ∀ i, ∀ u ∈ Metric.closedBall (0 : Fin (#(σ i) - 1) → ℝ) 1,
      Function.invFunOn (g i) (Metric.closedBall 0 1) (g i u) = u := fun i u hu =>
    hginj i (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  have hgmaps : ∀ i, MapsTo (g i) (Metric.closedBall 0 1) {x | x ∈ face (σ i) ∧ f x ∈ β} :=
    fun i u hu => hgim i ▸ mem_image_of_mem _ hu
  refine ⟨{
    β := β
    q := q
    ρ := ρ
    ρ_pos := hρ
    ball_subset := hρβ
    star := ?_
    h := h
    h' := h'
    h_cont := hhPL.continuousOn
    h'_cont := hh'PL.continuousOn
    h_mapsTo := hhm
    h'_mapsTo := hh'm
    h'_h := hh'h
    h_h' := hhh'
    h_lt := fun y hy => (hhlt y hy).trans (hmemint y).symm
    core := ?_
    away := ?_
    Λ := Λ
    Λ' := Λ'
    Λ_cont := hΛc
    Λ'_cont := hΛ'c
    Λ_mapsTo := hΛm
    Λ'_mapsTo := hΛ'm
    Λ'_Λ := hΛ'Λ
    Λ_Λ' := hΛΛ'
    Λ_le := fun i x hx => (hΛiff i x hx).1
    Λ_lt := fun i x hx => (hΛiff i x hx).2.1.trans (hmemint _).symm
    Λ_one := fun i x hx => (hΛiff i x hx).2.2
    g := g
    g' := fun i => Function.invFunOn (g i) (Metric.closedBall 0 1)
    g_cont := fun i => (hgPL i).continuousOn
    g'_cont := fun i => by
      have := continuousOn_of_leftInvOn_isCompact (isCompact_closedBall 0 1)
        (hgPL i).continuousOn (hgg i)
      rwa [hgim i] at this
    g_mapsTo := hgmaps
    g'_mapsTo := fun i x hx => by
      have hx' : x ∈ g i '' Metric.closedBall 0 1 := by rw [hgim i]; exact hx
      exact Function.invFunOn_mem hx'
    g'_g := hgg
    g_g' := fun i x hx hfx => by
      have hx' : x ∈ g i '' Metric.closedBall 0 1 := by rw [hgim i]; exact ⟨hx, hfx⟩
      exact Function.invFunOn_eq hx'
    g_lt := ?_
    pl := ?_
    inj := fun i => hb6 i fun x hx => hli x hx.1 hx.2.2 i }, hhPL, hh'PL, γ, hγPL,
      fun y => Iff.rfl, hmemint⟩
  · intro y hy s hs
    show γ (AffineMap.lineMap q y s - q) ≤ 1
    have e : AffineMap.lineMap q y s - q = s • (y - q) := by
      rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub]
    rw [e, hγhom _ _ hs.1]
    have hy' : γ (y - q) ≤ 1 := hy
    nlinarith [hs.2, hs.1]
  · intro x hx hall i
    have hinj : Function.Injective x := fun a b hab => by
      by_contra hne
      exact not_mem_face_of_disjoint (hdisj a b hne) (hx a) (hab ▸ hx b)
    exact (hmemint _).2 (hb2 x ⟨hx, hinj, hall⟩ i)
  · intro τ hτ hτσ x hx hfx
    obtain ⟨i, hi⟩ := hb3 x (PLApprox.face_subset_space' K hτ hx) hfx
    exact hτσ i (hi.2.trans hx.2)
  · intro i u hu
    rw [hmemint]
    constructor
    · intro hlt
      have : g i u ∈ g i '' Metric.ball 0 1 := mem_image_of_mem _ (mem_ball_zero_iff.2 hlt)
      rw [hgint i] at this
      exact this.2
    · intro hlt
      have hm : g i u ∈ {x | x ∈ face (σ i) ∧ γ (f x - q) < 1} := ⟨(hgmaps i hu).1, hlt⟩
      rw [← hgint i] at hm
      obtain ⟨u', hu', hgu'⟩ := hm
      rw [← hginj i (Metric.ball_subset_closedBall hu') hu hgu']
      exact mem_ball_zero_iff.1 hu'
  · intro i
    have hfg : TauCeti.IsPiecewiseAffineOn (fun u => f (g i u)) (Metric.closedBall 0 1) :=
      (hf.isPiecewiseAffineOn.mono (hfaceK i)).comp (hgPL i) fun u hu => (hgmaps i hu).1
    exact hhPL.comp hfg fun u hu => (hgmaps i hu).2

end TopComb.HW
