module

public import TopComb.HW.PWZ
public import TopComb.Unknot.RelExtension
public import TopComb.Unknot.CubeChart
public import TopComb.MW.Main.Unknotting

@[expose] public section

/-!
# The PWZ embedding step in a proper ball pair of codimension `≥ 3` (input of Weber's Lemma 6)

Weber's Lemma 6 ([We67, §6]) chooses "as new embedding the join of an embedding of `B^{p-r-1}` in
`B^{m-r-1}`" realizing a given homotopy class rel `∂` in the complement of the `σ^q`-link ball,
and then a ball in `J` spanning the new sphere off the slice `τ₂`. Both are cases of the PWZ step
in a ball minus an unknotted proper ball.

* `IsStdBallPair.exists_cubeChart`: a standard `(u + c, u)` ball pair `(B, D)` is the image of
  `[-1,1]^u × [-1,1]^c` (sup norm) by a PL chart carrying `[-1,1]^u × 0` onto `D` and the unit
  sphere onto `∂B`.
* `exists_relEmb_of_isProperBallPair`: **the PWZ step in a proper ball pair**. Let `(B, D)` be a
  proper `(u + c, u)` ball pair with `c ≥ 3`, and `g : [-1,1]^j → B ∖ D` continuous and proper
  (`g⁻¹ ∂B = ∂[-1,1]^j`), a PL embedding on `∂[-1,1]^j`. If `j + 3 ≤ u + c`,
  `u + 2j + 3 ≤ 2(u + c)` and `3j + 3 ≤ 2(u + c)`, then `g` is homotopic rel `∂` in `B ∖ D` to a
  proper PL embedding. Proof: Zeeman's unknotting (`MW.unknotBallStmt_all'`) makes `(B, D)`
  standard, and `pwzStdWR` applies in the chart.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

/-! ### The cube chart of a standard ball pair -/

theorem mem_coordSub_iff_split_snd {u c : ℕ} (z : Fin (u + c) → ℝ) :
    z ∈ coordSub (u + c) u ↔ (MW.R2.split z).2 = 0 := by
  constructor
  · intro h
    funext k
    exact h _ (by simp)
  · intro h i hi
    have hk := congrFun h ⟨(i : ℕ) - u, by omega⟩
    have hi' : (Fin.natAdd u (⟨(i : ℕ) - u, by omega⟩ : Fin c)) = i := Fin.ext (by simp; omega)
    simpa [MW.R2.split, hi'] using hk

theorem norm_splitL {u c : ℕ} (z : Fin (u + c) → ℝ) : ‖splitL u c z‖ = ‖z‖ :=
  MW.R2.norm_split z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The cube chart of a standard ball pair**, in split form: `[-1,1]^u × [-1,1]^c` (sup norm)
onto `B`, carrying `[-1,1]^u × 0` onto `D` and the unit sphere onto `∂B`. -/
theorem IsStdBallPair.exists_cubeChart {u c : ℕ} {B D : Set E}
    (h : IsStdBallPair (u + c) u B D) :
    ∃ (χ : (Fin u → ℝ) × (Fin c → ℝ) → E) (χi : E → (Fin u → ℝ) × (Fin c → ℝ)),
      TauCeti.IsPLOn χ (closedBall 0 1) ∧ TauCeti.IsPLOn χi B ∧
      MapsTo χ (closedBall 0 1) B ∧ MapsTo χi B (closedBall 0 1) ∧
      LeftInvOn χi χ (closedBall 0 1) ∧ LeftInvOn χ χi B ∧
      (∀ y ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1, χ y ∈ D ↔ y.2 = 0) ∧
      (∀ y ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1,
        χ y ∈ plBoundary (u + c) B ↔ ‖y‖ = 1) := by
  obtain ⟨f, fi, hf, hfi, hfm, hfim, hfil, hfir, hfD, hfB⟩ := h.exists_maps'
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', hTS, hTL⟩ := exists_plCubeChart (u + c)
  set e := splitL u c
  let Ls : (Fin u → ℝ) × (Fin c → ℝ) →ᴬ[ℝ] (Fin (u + c) → ℝ) :=
    (e.symm : _ →L[ℝ] _).toContinuousAffineMap
  let Lt : (Fin (u + c) → ℝ) →ᴬ[ℝ] (Fin u → ℝ) × (Fin c → ℝ) :=
    (e : _ →L[ℝ] _).toContinuousAffineMap
  have hLs : ∀ y, Ls y = e.symm y := fun _ => rfl
  have hLt : ∀ z, Lt z = e z := fun _ => rfl
  have hnorm : ∀ y, ‖e.symm y‖ = ‖y‖ := fun y => by
    rw [← norm_splitL (e.symm y)]
    simp [e]
  have hsm : MapsTo (fun y => e.symm y) (closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1)
      (closedBall 0 1) := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy ⊢; rwa [hnorm]
  have htm : MapsTo (fun z => e z) (closedBall (0 : Fin (u + c) → ℝ) 1) (closedBall 0 1) :=
    fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rwa [show ‖e z‖ = ‖z‖ from norm_splitL z]
  refine ⟨fun y => f (T' (e.symm y)), fun x => e (T (fi x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : TauCeti.IsPLOn (fun y => T' (e.symm y)) (closedBall 0 1) :=
      (hT'.comp ((TauCeti.isPLOn_continuousAffineMap Ls _).congr fun y _ => (hLs y).symm)
        hsm)
    exact hf.comp h1 fun y hy => hT'm (hsm hy)
  · have h1 : TauCeti.IsPLOn (fun x => T (fi x)) B := hT.comp hfi fun x hx => hfim hx
    exact ((TauCeti.isPLOn_continuousAffineMap Lt univ).congr fun z _ => (hLt z).symm).comp h1
      fun x _ => mem_univ _
  · exact fun y hy => hfm (hT'm (hsm hy))
  · exact fun x hx => htm (hTm (hfim hx))
  · intro y hy
    simp only
    rw [hfil (hT'm (hsm hy)), hTT' (hsm hy)]
    simp
  · intro x hx
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [hT'T (hfim hx), hfir hx]
  · intro y hy
    rw [hfD _ (hT'm (hsm hy)), ← hTL u _ (hT'm (hsm hy)), hTT' (hsm hy),
      mem_coordSub_iff_split_snd]
    show (e (e.symm y)).2 = 0 ↔ _
    simp
  · intro y hy
    rw [hfB _ (hT'm (hsm hy)), ← hTS _ (hT'm (hsm hy)), hTT' (hsm hy), mem_sphere_zero_iff_norm,
      hnorm]

/-! ### The PWZ step in a proper ball pair -/

/-- **The PWZ embedding step in a proper ball pair of codimension `≥ 3`** (Zeeman's form of the
Penrose–Whitehead–Zeeman step, in the range `3j + 3 ≤ 2 dim B`). Let `(B, D)` be a proper
`(u + c, u)` ball pair, `c ≥ 3`, and `g : [-1,1]^j → B ∖ D` continuous, proper and a PL embedding
on `∂[-1,1]^j`. Then `g` is homotopic rel `∂` in `B ∖ D` to a proper PL embedding. -/
theorem exists_relEmb_of_isProperBallPair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u c j : ℕ} {B D : Set E} (hBD : IsProperBallPair (u + c) u B D)
    (hc : 3 ≤ c) (hj : j + 3 ≤ u + c) (h2 : u + 2 * j + 3 ≤ 2 * (u + c))
    (h3 : 3 * j + 3 ≤ 2 * (u + c)) {g : (Fin j → ℝ) → E}
    (hgc : ContinuousOn g (MW.R2.Cube j)) (hgm : MapsTo g (MW.R2.Cube j) (B \ D))
    (hgp : ∀ s ∈ MW.R2.Cube j, g s ∈ plBoundary (u + c) B ↔ s ∈ MW.R2.CubeBd j)
    (hgpl : TauCeti.IsPLOn g (MW.R2.CubeBd j)) (hgi : InjOn g (MW.R2.CubeBd j)) :
    ∃ g' : (Fin j → ℝ) → E, TauCeti.IsPLOn g' (MW.R2.Cube j) ∧ InjOn g' (MW.R2.Cube j) ∧
      EqOn g' g (MW.R2.CubeBd j) ∧
      (∀ s ∈ MW.R2.Cube j, g' s ∈ plBoundary (u + c) B ↔ s ∈ MW.R2.CubeBd j) ∧
      MapsTo g' (MW.R2.Cube j) (B \ D) ∧ MW.R2.AgreeAlong (B \ D) g g' (fun _ => g) := by
  have hstd := MW.unknotBallStmt_all' u (u + c) (by omega) E B D hBD
  obtain ⟨χ, χi, hχ, hχi, hχm, hχim, hχl, hχr, hχD, hχB⟩ := IsStdBallPair.exists_cubeChart hstd
  set F : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ) := fun s => χi (g s) with hFdef
  have hgB : ∀ s ∈ MW.R2.Cube j, g s ∈ B := fun s hs => (hgm hs).1
  have hFball : ∀ s ∈ MW.R2.Cube j, F s ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1 :=
    fun s hs => hχim (hgB s hs)
  have hχF : ∀ s ∈ MW.R2.Cube j, χ (F s) = g s := fun s hs => hχr (hgB s hs)
  have hFc : ContinuousOn F (MW.R2.Cube j) :=
    hχi.continuousOn.comp hgc fun s hs => hgB s hs
  have hFZ : MapsTo F (MW.R2.Cube j) {y | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} := fun s hs => by
    refine ⟨mem_closedBall_zero_iff.1 (hFball s hs), fun h0 => (hgm hs).2 ?_⟩
    rw [← hχF s hs]
    exact (hχD _ (hFball s hs)).2 h0
  have hFp : ∀ s ∈ MW.R2.Cube j, ‖F s‖ = 1 ↔ s ∈ MW.R2.CubeBd j := fun s hs => by
    rw [← hgp s hs, ← hχF s hs]
    exact (hχB _ (hFball s hs)).symm
  have hbd : MW.R2.CubeBd j ⊆ MW.R2.Cube j := sphere_subset_closedBall
  have hFpl : TauCeti.IsPiecewiseAffineOn F (MW.R2.CubeBd j) :=
    (hχi.comp hgpl fun s hs => hgB s (hbd hs)).isPiecewiseAffineOn_of_isCompact
      (isCompact_sphere 0 1)
  have hFi : InjOn F (MW.R2.CubeBd j) := fun s hs s' hs' hss => by
    apply hgi hs hs'
    rw [← hχF s (hbd hs), ← hχF s' (hbd hs')]
    exact congrArg χ hss
  obtain ⟨F', hF'pl, hF'i, hF'e, hF'p, hF'Z, G, hGc, hGm, hG0, hG1, hGb⟩ :=
    pwzStdWR u j c hj h2 h3 F hFc hFZ hFp hFpl hFi
  have hF'ball : ∀ s ∈ MW.R2.Cube j, F' s ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1 :=
    fun s hs => mem_closedBall_zero_iff.2 (hF'Z hs).1
  have hZsub : {y : (Fin u → ℝ) × (Fin c → ℝ) | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} ⊆ closedBall 0 1 :=
    fun y hy => mem_closedBall_zero_iff.2 hy.1
  refine ⟨fun s => χ (F' s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hχ.comp hF'pl.isPLOn fun s hs => hF'ball s hs
  · intro s hs s' hs' hss
    exact hF'i hs hs' (hχl.injOn (hF'ball s hs) (hF'ball s' hs') hss)
  · intro s hs
    simp only
    rw [hF'e hs, hχF s (hbd hs)]
  · intro s hs
    rw [hχB _ (hF'ball s hs)]
    exact hF'p s hs
  · intro s hs
    refine ⟨hχm (hF'ball s hs), fun hD => (hF'Z hs).2 ((hχD _ (hF'ball s hs)).1 hD)⟩
  · refine ⟨fun t s => χ (G t s), ?_, ?_, ?_, ?_, ?_⟩
    · exact hχ.continuousOn.comp hGc fun p hp => hZsub (hGm p.1 hp.1 hp.2)
    · intro t ht s hs
      have hy := hGm t ht hs
      exact ⟨hχm (hZsub hy), fun hD => hy.2 ((hχD _ (hZsub hy)).1 hD)⟩
    · intro s hs
      simp only
      rw [hG0 hs, hχF s hs]
    · intro s hs
      simp only
      rw [hG1 hs]
    · intro t ht s hs
      simp only
      rw [hGb t ht hs, hχF s (hbd hs)]

end TopComb.HW
