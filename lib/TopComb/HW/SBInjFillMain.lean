module

public import TopComb.HW.SBInjFillGP

@[expose] public section

/-!
# The injective filling (single-ball proof of Step B; Lemma 4)

For the single-ball proof of Step B of the PL Haefliger–Weber theorem.

**Statement** (`TopComb.HW.InjFillStmt`, `HW/SBInjFill.lean`): in the cube model with the straight
disk `W = wDisk d q`, a proper PL map `F : [-1,1]^p → [-1,1]^d`, injective on the boundary sphere
`S₀` and meeting `W` only on `S₀`, is replaced rel `S₀` by a proper PL embedding meeting `W` in
the same points, provided `p + 3 ≤ d`, `q + 3 ≤ d`, `3p + 3 ≤ 2d` and `2p + q + 3 ≤ 2d`.
`TopComb.HW.injFillStmt_of` proves it from Lemma 1 for balls (`SignedCutBallStmt`)
and the two facts `SignedPullbackStmt`, `SimplicialTriStmt`, taken as explicit hypotheses.

**Proof** (the two-cone proof with boundary contact):
1. `exists_injFill_gp` (`HW/SBInjFillGP.lean`): relative general position fixing `S₀`, keeping
   `F⁻¹(W) = A₀` (normal-component argument); the singular set lies in a compact polyhedron `T`
   of dimension `≤ s = 2p - d`.
2. `exists_injFill_cones`: a cone `C₁` on `T` from a generic interior apex (`traceGP`), and a cone
   `C₂` on `F(C₁)` from a generic interior apex missing `F([-1,1]^p) ∪ W` off its base. With
   `E = T ∩ S₀`: `F⁻¹(C₂) = C₁`, `F⁻¹(F(E)) = E`, `C₂ ∩ W ⊆ F(E)`, `C₂ ∩ ∂[-1,1]^d ⊆ F(E)`.
3. Lemma 1 for `(C₂, F(E))` in `[-1,1]^d` gives the ball `N = {h ≥ 0}`; its pullback along `F`
   (simplicial and injective on simplices) is the signed function of `(C₁, E)`, and Lemma 1 in
   `[-1,1]^p` gives the ball `M = F⁻¹(N)`, with all double points in its interior.
4. `exists_emb_of_signedCut`: replace `F` on `M` by the cone over `F|∂M` in `N`.

`TopComb.HW.fillEmbStmt_of` combines it with the filling map (`JoinFillStmt`, `HW/SBFill.lean`):
Lemma 4 in the cube model (`FillEmbStmt`).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHÉS 1963–66, Ch. 8.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

variable {p q d : ℕ}

/-! ### The two cones -/

/-- **The two cones**. `C₁` is a cone on `T ⊇ singSet g` from a generic interior apex, `C₂`
a cone on `g(C₁)` from a generic interior apex; with `E = T ∩ ∂[-1,1]^p`, the preimages of `C₂`
and of `g(E)` are `C₁` and `E`, and `C₂` meets `W` and `∂[-1,1]^d` only in `g(E)`. -/
theorem exists_injFill_cones (hpd : p + 3 ≤ d) (hqd : q ≤ d) (h3 : 3 * p + 3 ≤ 2 * d)
    (hpq : 2 * p + q + 3 ≤ 2 * d) {g : (Fin p → ℝ) → Fin d → ℝ}
    (hg : TauCeti.IsPiecewiseAffineOn g (Cube p)) (hgp : MW.R2.IsProperMap g)
    (hgi : InjOn g (CubeBd p)) (hgW : ∀ u ∈ Cube p, g u ∈ wDisk d q → u ∈ CubeBd p)
    {T : Set (Fin p → ℝ)} (hT : IsCompactPolyhedron T) (hTc : T ⊆ Cube p)
    (hTdim : DimLE T (2 * p - d)) (hST : singSet g ⊆ T) (hTne : T.Nonempty) :
    ∃ (C₁ : Set (Fin p → ℝ)) (C₂ : Set (Fin d → ℝ)),
      IsPLCone C₁ T ∧ C₁ ⊆ Cube p ∧ DimLE C₁ ((p : ℤ) - 1) ∧ T ⊆ C₁ ∧
      C₁ ∩ CubeBd p ⊆ T ∩ CubeBd p ∧
      IsCompactPolyhedron C₂ ∧ IsPLCone C₂ (g '' C₁) ∧ C₂ ⊆ Cube d ∧ DimLE C₂ ((d : ℤ) - 1) ∧
      (∀ u ∈ Cube p, g u ∈ C₂ ↔ u ∈ C₁) ∧
      (∀ u ∈ Cube p, g u ∈ g '' (T ∩ CubeBd p) ↔ u ∈ T ∩ CubeBd p) ∧
      C₂ ∩ wDisk d q ⊆ g '' (T ∩ CubeBd p) ∧ C₂ ∩ CubeBd d ⊆ g '' (T ∩ CubeBd p) := by
  have hint : ∀ {m : ℕ}, interior (Cube m) = ball 0 1 := fun {m} =>
    interior_closedBall (0 : Fin m → ℝ) one_ne_zero
  have hsph : ∀ {m : ℕ} {x : Fin m → ℝ}, x ∈ CubeBd m → x ∉ interior (Cube m) :=
    fun {m x} hx h => (mem_ball_zero_iff.1 (hint ▸ h)).ne (mem_sphere_zero_iff_norm.1 hx)
  -- the first cone
  obtain ⟨v, hv, hvi, -, hC₁poly, hC₁dim, -⟩ := traceGP p (2 * p - d) T hT hTne hTdim
    (by omega) 0 Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (ball 0 1)
    isOpen_ball ⟨0, mem_ball_self one_pos⟩
  set C₁ := coneSet v T with hC₁def
  have hC₁c : C₁ ⊆ Cube p :=
    coneSet_subset_of_convex (convex_closedBall _ _) (ball_subset_closedBall hv) hTc
  have hTC₁ : T ⊆ C₁ := subset_coneSet v T
  have hC₁S : C₁ ∩ CubeBd p ⊆ T ∩ CubeBd p := fun x hx =>
    ⟨mem_of_mem_coneSet_of_not_mem_interior (convex_closedBall 0 1) hTc (hint ▸ hv) hx.1
      (hsph hx.2), hx.2⟩
  -- the second cone
  set Lb := g '' C₁ with hLbdef
  have hLpoly : IsCompactPolyhedron Lb := hC₁poly.image (hg.mono hC₁c).isPLOn
  have hLne : Lb.Nonempty := (hTne.mono hTC₁).image g
  have hLdim : DimLE Lb (2 * p - d + 1) := DimLE.image_of_isPiecewiseAffineOn hg hC₁dim hC₁c
  have hY0 : DimLE (g '' Cube p) p :=
    DimLE.image_of_isPiecewiseAffineOn hg ((dimLE_univ p).mono (subset_univ _) le_rfl) subset_rfl
  obtain ⟨e, he, hei, -, hC₂poly, hC₂dim, hDY⟩ := traceGP d (2 * p - d + 1) Lb hLpoly hLne hLdim
    (by omega) 2 ![g '' Cube p, wDisk d q] ![(p : ℤ), (q : ℤ)]
    (fun j => by fin_cases j; exacts [hY0, dimLE_wDisk hqd])
    (fun j => by fin_cases j <;> simp <;> omega) (ball 0 1) isOpen_ball ⟨0, mem_ball_self one_pos⟩
  have hDY0 : coneSet e Lb ∩ g '' Cube p ⊆ Lb := by simpa using hDY 0
  have hDY1 : coneSet e Lb ∩ wDisk d q ⊆ Lb := by simpa using hDY 1
  set C₂ := coneSet e Lb with hC₂def
  have hLc : Lb ⊆ Cube d := image_subset_iff.2 fun x hx => hgp.2.1 (hC₁c hx)
  have hC₂c : C₂ ⊆ Cube d :=
    coneSet_subset_of_convex (convex_closedBall _ _) (ball_subset_closedBall he) hLc
  -- the preimages
  have hpre : ∀ u ∈ Cube p, g u ∈ C₂ ↔ u ∈ C₁ := fun u hu => by
    refine ⟨fun h => ?_, fun h => subset_coneSet e Lb ⟨u, h, rfl⟩⟩
    obtain ⟨c, hc, hgc⟩ := hDY0 ⟨h, u, hu, rfl⟩
    by_cases huc : c = u
    · rw [← huc]; exact hc
    · exact hTC₁ (hST ⟨hu, c, hC₁c hc, huc, hgc⟩)
  have hpreE : ∀ u ∈ Cube p, g u ∈ g '' (T ∩ CubeBd p) ↔ u ∈ T ∩ CubeBd p := fun u hu => by
    refine ⟨fun ⟨c, hc, hgc⟩ => ?_, fun h => ⟨u, h, rfl⟩⟩
    have hu' : u ∈ CubeBd p :=
      (hgp.2.2 u hu).1 (hgc ▸ (hgp.2.2 c (sphere_subset_closedBall hc.2)).2 hc.2)
    rw [hgi hu' hc.2 hgc.symm]
    exact hc
  have hC₂W : C₂ ∩ wDisk d q ⊆ g '' (T ∩ CubeBd p) := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := hDY1 hy
    exact ⟨c, hC₁S ⟨hc, hgW c (hC₁c hc) hy.2⟩, rfl⟩
  have hC₂S : C₂ ∩ CubeBd d ⊆ g '' (T ∩ CubeBd p) := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := mem_of_mem_coneSet_of_not_mem_interior (convex_closedBall 0 1) hLc
      (hint ▸ he) hy.1 (hsph hy.2)
    exact ⟨c, hC₁S ⟨hc, (hgp.2.2 c (hC₁c hc)).1 hy.2⟩, rfl⟩
  refine ⟨C₁, C₂, isPLCone_coneSet_of_isConeInjective hT hTne hvi, hC₁c,
    hC₁dim.mono subset_rfl (by omega), hTC₁, hC₁S, hC₂poly,
    isPLCone_coneSet_of_isConeInjective hLpoly hLne hei, hC₂c, hC₂dim.mono subset_rfl (by omega),
    hpre, hpreE, hC₂W, hC₂S⟩

/-! ### The replacement -/

/-- **Replacement on a signed-cut ball.** Let `N = {ψ ≤ 0}` and `M = {ψ ∘ g ≤ 0}` be balls with
boundaries the zero sets, the double points of `g` in `{ψ ∘ g < 0}`, and the points of `∂[-1,1]^d`
and of `W` in `N` images of points of `∂[-1,1]^p`. Replacing `g` on `M` by the cone over `g|∂M`
in `N` gives a proper PL embedding, equal to `g` on `∂[-1,1]^p` and meeting `W` in the same
points. -/
theorem exists_emb_of_signedCut (hp : 1 ≤ p) {g : (Fin p → ℝ) → Fin d → ℝ}
    (hg : TauCeti.IsPiecewiseAffineOn g (Cube p)) (hgp : MW.R2.IsProperMap g)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : TauCeti.IsPiecewiseAffineOn ψ (Cube d))
    (hN : IsSublevelBall d (Cube d) ψ 0) (hM : IsSublevelBall p (Cube p) (fun x => ψ (g x)) 0)
    (hdouble : ∀ s ∈ Cube p, ∀ s' ∈ Cube p, s ≠ s' → g s = g s' → ψ (g s) < 0)
    (hbd : ∀ s ∈ CubeBd p, ψ (g s) ≤ 0 → ψ (g s) = 0)
    (hbdN : ∀ y ∈ CubeBd d, ψ y ≤ 0 → ∃ e ∈ CubeBd p, g e = y)
    {W : Set (Fin d → ℝ)} (hNW : ∀ y ∈ W, ψ y ≤ 0 → ∃ e ∈ CubeBd p, g e = y)
    (hgW : ∀ u ∈ Cube p, g u ∈ W → u ∈ CubeBd p) :
    ∃ F' : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F' (Cube p) ∧
      InjOn F' (Cube p) ∧ EqOn F' g (CubeBd p) ∧ MW.R2.IsProperMap F' ∧
      ∀ u ∈ Cube p, F' u ∈ W ↔ g u ∈ W := by
  obtain ⟨aN, haN, haNi, haNim, haNlev⟩ := hN
  obtain ⟨aB, haB, haBi, haBim, haBlev⟩ := hM
  obtain ⟨bN, hbN, hbNm, hbNl, hbNr⟩ := exists_plInv haN haNi
  obtain ⟨bB, hbB, hbBm, hbBl, hbBr⟩ := exists_plInv haB haBi
  rw [haNim] at hbN hbNm hbNr
  rw [haBim] at hbB hbBm hbBr
  beta_reduce at hbB hbBm hbBr haBim haBlev
  have hgc : MapsTo g (Cube p) (Cube d) := hgp.2.1
  have haNmem : ∀ u ∈ Cube d, aN u ∈ Cube d ∧ ψ (aN u) ≤ 0 := fun u hu => by
    have : aN u ∈ aN '' Cube d := mem_image_of_mem aN hu
    rw [haNim] at this; exact this
  have haBmem : ∀ u ∈ Cube p, aB u ∈ Cube p ∧ ψ (g (aB u)) ≤ 0 := fun u hu => by
    have : aB u ∈ aB '' Cube p := mem_image_of_mem aB hu
    rw [haBim] at this; exact this
  have hgN : ∀ s ∈ Cube p, ψ (g s) ≤ 0 → g s ∈ {x ∈ Cube d | ψ x ≤ 0} := fun s hs h =>
    ⟨hgc hs, h⟩
  -- off the interior of `M`, `g` has no double points
  have hginj : ∀ s ∈ Cube p, ∀ s' ∈ Cube p, 0 ≤ ψ (g s) → g s = g s' → s = s' :=
    fun s hs s' hs' h0 h => by_contra fun hne => (hdouble s hs s' hs' hne h).not_ge h0
  -- the boundary map `φ : ∂[-1,1]^p → ∂[-1,1]^d`
  set φ : (Fin p → ℝ) → Fin d → ℝ := fun u => bN (g (aB u)) with hφdef
  have hφsph : MapsTo φ (sphere 0 1) (sphere 0 1) := fun u hu => by
    have huc : u ∈ Cube p := sphere_subset_closedBall hu
    have hlev : ψ (g (aB u)) = 0 := (haBlev u huc).2 hu
    have hyN := hgN _ (haBmem u huc).1 (haBmem u huc).2
    refine (haNlev _ (hbNm hyN)).1 ?_
    rw [hbNr _ hyN, hlev]
  have hgaB : TauCeti.IsPiecewiseAffineOn (fun u => g (aB u)) (Cube p) :=
    hg.comp haB fun u hu => (haBmem u hu).1
  have hφpl : TauCeti.IsPiecewiseAffineOn φ (sphere 0 1) :=
    (hbN.comp hgaB fun u hu => hgN _ (haBmem u hu).1 (haBmem u hu).2).mono
      sphere_subset_closedBall
  have hφi : InjOn φ (sphere 0 1) := by
    intro u hu u' hu' h
    have huc : u ∈ Cube p := sphere_subset_closedBall hu
    have huc' : u' ∈ Cube p := sphere_subset_closedBall hu'
    have h1 : g (aB u) = g (aB u') := by
      rw [← hbNr _ (hgN _ (haBmem u huc).1 (haBmem u huc).2),
        ← hbNr _ (hgN _ (haBmem u' huc').1 (haBmem u' huc').2)]
      exact congrArg aN h
    have hlev : ψ (g (aB u)) = 0 := (haBlev u huc).2 hu
    exact haBi huc huc' (hginj _ (haBmem u huc).1 _ (haBmem u' huc').1 hlev.ge h1)
  -- the cone over `φ`
  set Ĝ := MW.LinearFrame.coneMap 0 φ with hĜ
  have hĜpl : TauCeti.IsPiecewiseAffineOn Ĝ (Cube p) :=
    MW.LinearFrame.isPiecewiseAffineOn_coneMap hp 0 hφpl
  have hĜm : MapsTo Ĝ (Cube p) (Cube d) := fun s hs => by
    rw [mem_closedBall_zero_iff, norm_coneMap_zero hφsph]; exact mem_closedBall_zero_iff.1 hs
  have hĜi : Function.Injective Ĝ := injective_coneMap_zero hφsph hφi
  -- on the level set the cone agrees with `g`
  have hlevel : ∀ s ∈ Cube p, ψ (g s) = 0 → Ĝ (bB s) = bN (g s) := fun s hs hlev => by
    have hsB : s ∈ {x ∈ Cube p | ψ (g x) ≤ 0} := ⟨hs, hlev.le⟩
    have hb := hbBm hsB
    have hsph : bB s ∈ sphere (0 : Fin p → ℝ) 1 := by
      refine (haBlev _ hb).1 ?_
      rw [hbBr s hsB, hlev]
    rw [hĜ, coneMap_zero_of_mem_sphere hsph, hφdef]
    simp only
    rw [hbBr s hsB]
  -- the new map
  set F' : (Fin p → ℝ) → Fin d → ℝ :=
    fun s => if ψ (g s) ≤ 0 then aN (Ĝ (bB s)) else g s with hF'
  have hF'in : ∀ s, ψ (g s) ≤ 0 → F' s = aN (Ĝ (bB s)) := fun s h => by
    simp only [hF', h, ↓reduceIte]
  have hF'out : ∀ s, 0 < ψ (g s) → F' s = g s := fun s h => by
    simp only [hF', not_le.2 h, ↓reduceIte]
  have hF'N : ∀ s ∈ Cube p, ψ (g s) ≤ 0 → F' s ∈ {x ∈ Cube d | ψ x ≤ 0} := fun s hs h => by
    rw [hF'in s h]; exact haNmem _ (hĜm (hbBm ⟨hs, h⟩))
  have hcube_poly : IsPolyhedron (Cube p) :=
    isPolyhedron_of_isConvexPolyhedron (isCell_closedBall p).1
  have hψ' : TauCeti.IsPiecewiseAffineOn (fun s => ψ (g s)) (Cube p) := hψ.comp hg hgc
  have hF'pl : TauCeti.IsPiecewiseAffineOn F' (Cube p) := by
    have hf : TauCeti.IsPiecewiseAffineOn (fun s => aN (Ĝ (bB s)))
        (Cube p ∩ {x | ψ (g x) ≤ 0}) :=
      (haN.comp hĜpl hĜm).comp hbB hbBm
    exact TauCeti.IsPiecewiseAffineOn.glue_le hcube_poly hψ' hf (hg.mono inter_subset_left)
      fun s hs h0 => by rw [hlevel s hs h0, hbNr _ (hgN s hs h0.le)]
  have hF'eq : EqOn F' g (CubeBd p) := fun s hs => by
    rcases le_or_gt (ψ (g s)) 0 with h1 | h1
    · have h0 := hbd s hs h1
      have hsc : s ∈ Cube p := sphere_subset_closedBall hs
      rw [hF'in s h1, hlevel s hsc h0, hbNr _ (hgN s hsc h1)]
    · exact hF'out s h1
  have hF'i : InjOn F' (Cube p) := by
    intro s hs s' hs' h
    rcases le_or_gt (ψ (g s)) 0 with h1 | h1 <;> rcases le_or_gt (ψ (g s')) 0 with h2 | h2
    · rw [hF'in s h1, hF'in s' h2] at h
      have h3 := hĜi (haNi (hĜm (hbBm ⟨hs, h1⟩)) (hĜm (hbBm ⟨hs', h2⟩)) h)
      rw [← hbBr s ⟨hs, h1⟩, ← hbBr s' ⟨hs', h2⟩, h3]
    · exfalso
      have := (hF'N s hs h1).2
      rw [h, hF'out s' h2] at this
      linarith
    · exfalso
      have := (hF'N s' hs' h2).2
      rw [← h, hF'out s h1] at this
      linarith
    · rw [hF'out s h1, hF'out s' h2] at h
      exact hginj s hs s' hs' h1.le h
  -- a value of `F'` in `N` which is a value of `g` on the boundary sphere
  have hback : ∀ s ∈ Cube p, ψ (g s) ≤ 0 → ∀ e ∈ CubeBd p, g e = F' s → s = e :=
    fun s hs _ e he hge => hF'i hs (sphere_subset_closedBall he) (by rw [hF'eq he, hge])
  refine ⟨F', hF'pl, hF'i, hF'eq, ⟨hF'pl.continuousOn, fun s hs => ?_, fun s hs => ?_⟩,
    fun u hu => ?_⟩
  · rcases le_or_gt (ψ (g s)) 0 with h1 | h1
    · exact (hF'N s hs h1).1
    · rw [hF'out s h1]; exact hgc hs
  · rcases le_or_gt (ψ (g s)) 0 with h1 | h1
    · refine ⟨fun h => ?_, fun h => by rw [hF'eq h]; exact (hgp.2.2 s hs).2 h⟩
      obtain ⟨e, he, hge⟩ := hbdN _ h (hF'N s hs h1).2
      rw [hback s hs h1 e he hge]
      exact he
    · rw [hF'out s h1]; exact hgp.2.2 s hs
  · rcases le_or_gt (ψ (g u)) 0 with h1 | h1
    · refine ⟨fun h => ?_, fun h => by rwa [hF'eq (hgW u hu h)]⟩
      obtain ⟨e, he, hge⟩ := hNW _ h (hF'N u hu h1).2
      rw [hback u hu h1 e he hge, hge]
      exact h
    · rw [hF'out u h1]

/-! ### The injective filling -/

/-- **The injective filling** (`InjFillStmt`), from Lemma 1 for balls
(`SignedCutBallStmt`) and the two facts `SignedPullbackStmt` and
`SimplicialTriStmt`. -/
theorem injFillStmt_of (hL1 : SignedCutBallStmt) (hPB : SignedPullbackStmt)
    (hTri : SimplicialTriStmt) : InjFillStmt := by
  intro p q d hp hpd hqd h3 hpq F hF hFp hFi hFW
  obtain ⟨g, L, hL, hLbd, hgL, hgPL, hgF, hgp, hgW, T, hT, hTc, hTdim, hST⟩ :=
    exists_injFill_gp (by omega : p < d) hF hFp hFi hFW
  have hgi : InjOn g (CubeBd p) := hFi.congr fun x hx => (hgF hx).symm
  have hgW' : ∀ u ∈ Cube p, g u ∈ wDisk d q → u ∈ CubeBd p := fun u hu h =>
    hFW u hu ((hgW u hu).1 h)
  suffices H : ∃ F' : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F' (Cube p) ∧
      InjOn F' (Cube p) ∧ EqOn F' g (CubeBd p) ∧ MW.R2.IsProperMap F' ∧
      ∀ u ∈ Cube p, F' u ∈ wDisk d q ↔ g u ∈ wDisk d q by
    obtain ⟨F', h1, h2, h4, h5, h6⟩ := H
    exact ⟨F', h1, h2, fun x hx => (h4 hx).trans (hgF hx), h5,
      fun u hu => (h6 u hu).trans (hgW u hu)⟩
  -- no singular points: `g` is already an embedding
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨g, hgPL, fun x hx y hy hxy => by_contra fun hne => ?_, fun _ _ => rfl, hgp,
      fun _ _ => Iff.rfl⟩
    have := hST ⟨hy, x, hx, hne, hxy⟩
    rw [hTe] at this
    exact this
  obtain ⟨C₁, C₂, hC₁cone, hC₁c, hC₁dim, hTC₁, hC₁S, hC₂poly, hC₂cone, hC₂c, hC₂dim, hpre, hpreE,
    hC₂W, hC₂S⟩ :=
    exists_injFill_cones hpd (by omega) h3 hpq hgPL hgp hgi hgW' hT hTc hTdim hST hTne
  set E := T ∩ CubeBd p with hEdef
  have hEc : E ⊆ Cube p := inter_subset_left.trans hTc
  have hEpoly : IsCompactPolyhedron E := hT.inter (MW.L4.isCompactPolyhedron_sphere p)
  have hgE : IsCompactPolyhedron (g '' E) := hEpoly.image (hgPL.mono hEc).isPLOn
  have hgEc : g '' E ⊆ Cube d := image_subset_iff.2 fun x hx => hgp.2.1 (hEc hx)
  have hgEC₂ : g '' E ⊆ C₂ := image_subset_iff.2 fun x hx =>
    (hpre x (hEc hx)).2 (hTC₁ hx.1)
  -- the triangulations
  obtain ⟨T₁, T₂, hT₁, hT₂, hsimp, hfull, hsubc, hsubc₁⟩ := hTri p d L g (Cube d) 2 2 1
    ![C₂, g '' E] ![wDisk d q, CubeBd d] ![CubeBd p] hL.1 hgL
    (isCell_closedBall d).isCompactPolyhedron
    (by rw [hL.2]; rintro _ ⟨x, hx, rfl⟩; exact hgp.2.1 hx)
    (fun i => by fin_cases i; exacts [⟨hC₂poly, hC₂c⟩, ⟨hgE, hgEc⟩])
    (fun j => by
      fin_cases j
      exacts [⟨isCompactPolyhedron_wDisk d q, inter_subset_left⟩,
        ⟨MW.L4.isCompactPolyhedron_sphere d, sphere_subset_closedBall⟩])
    (fun k => by fin_cases k; exact hLbd)
  rw [hL.2] at hT₁
  have hC₂full : IsFullSub C₂ T₂ := hfull 0
  have hEfull : IsFullSub (g '' E) T₂ := hfull 1
  have hWsub : ∃ J ≤ T₂, Triangulates J (wDisk d q) := hsubc 0
  -- Lemma 1 in the target
  obtain ⟨h, hh⟩ := exists_isSignedFn hT₂.1 C₂ (g '' E)
  obtain ⟨hNball, -, hNbd⟩ := hL1 d d (Cube d) C₂ (g '' C₁) (g '' E) T₂ h
    (isPLBall_closedBall d) hT₂ (by rw [plBoundary_closedBall]; exact hsubc 1) hC₂cone hC₂c
    hC₂dim (Set.image_mono (inter_subset_left.trans hTC₁)) hC₂full hEfull
    (by rw [plBoundary_closedBall]; exact hC₂S) hh
  rw [plBoundary_closedBall] at hNbd
  -- the pullback to the source
  obtain ⟨hh₁, hC₁full, hEfull₁⟩ := hPB p d T₁ T₂ g C₂ (g '' E) h hT₁.1 hsimp hh hC₂full
    hEfull
  have hpreC : g ⁻¹' C₂ ∩ T₁.space = C₁ := by
    rw [hT₁.2]
    ext u
    exact ⟨fun hu => (hpre u hu.2).1 hu.1, fun hu => ⟨(hpre u (hC₁c hu)).2 hu, hC₁c hu⟩⟩
  have hpreE' : g ⁻¹' (g '' E) ∩ T₁.space = E := by
    rw [hT₁.2]
    ext u
    exact ⟨fun hu => (hpreE u hu.2).1 hu.1, fun hu => ⟨(hpreE u (hEc hu)).2 hu, hEc hu⟩⟩
  rw [hpreC, hpreE'] at hh₁
  rw [hpreC] at hC₁full
  rw [hpreE'] at hEfull₁
  -- Lemma 1 in the source
  obtain ⟨hMball, hMpos, hMbd⟩ := hL1 p p (Cube p) C₁ T E T₁ (h ∘ g) (isPLBall_closedBall p)
    hT₁ (by rw [plBoundary_closedBall]; exact hsubc₁ 0) hC₁cone hC₁c hC₁dim inter_subset_left
    hC₁full hEfull₁ (by rw [plBoundary_closedBall]; exact hC₁S) hh₁
  rw [plBoundary_closedBall] at hMbd
  -- the replacement
  have hψ : TauCeti.IsPiecewiseAffineOn (fun y => -h y) (Cube d) := by
    have := isPiecewiseAffineOn_of_faces hT₂.1 hh.1
    rw [hT₂.2] at this
    exact this.neg
  refine exists_emb_of_signedCut hp hgPL hgp hψ hNball hMball ?_ ?_ ?_ ?_ hgW'
  · -- double points are in the interior of `M`
    intro s hs s' hs' hne hss'
    have hsT : s ∈ T := hST ⟨hs, s', hs', Ne.symm hne, hss'.symm⟩
    have hsE : s ∉ E := fun hsE => hne (hgi hsE.2 ((hgp.2.2 s' hs').1
      (hss' ▸ (hgp.2.2 s hs).2 hsE.2)) hss')
    have := hMpos ⟨hTC₁ hsT, hsE⟩
    simp only [mem_ofPred_eq, Function.comp_apply] at this
    linarith
  · -- on the boundary sphere, `M` is cut out at level `0`
    intro s hs hle
    have hs' : s ∈ {x ∈ Cube p | 0 ≤ (h ∘ g) x} ∩ CubeBd p :=
      ⟨⟨sphere_subset_closedBall hs, by simp only [Function.comp_apply]; linarith⟩, hs⟩
    rw [hMbd] at hs'
    have := hh₁.eq_zero_of_mem hEfull₁ (hC₁S hs')
    simp only [Function.comp_apply] at this
    rw [this, neg_zero]
  · -- the boundary of the cube meets `N` in `g(E)`
    intro y hy hle
    have hy' : y ∈ {x ∈ Cube d | 0 ≤ h x} ∩ CubeBd d :=
      ⟨⟨sphere_subset_closedBall hy, by linarith⟩, hy⟩
    rw [hNbd] at hy'
    obtain ⟨e, he, rfl⟩ := hC₂S hy'
    exact ⟨e, he.2, rfl⟩
  · -- `W` meets `N` in `g(E)`
    intro y hy hle
    have hinter := hh.inter_nonneg hC₂full hEfull hgEC₂ hWsub fun z hz => hC₂W ⟨hz.2, hz.1⟩
    have hyN : y ∈ {x ∈ T₂.space | 0 ≤ h x} ∩ wDisk d q :=
      ⟨⟨hT₂.2 ▸ hy.1, by linarith⟩, hy⟩
    rw [hinter] at hyN
    obtain ⟨e, he, rfl⟩ := hC₂W ⟨hyN.2, hyN.1⟩
    exact ⟨e, he.2, rfl⟩

/-! ### Lemma 4 in the cube model -/

/-- **Lemma 4 of the single-ball proof in the cube model**: a PL embedding of the
boundary sphere into the boundary of `[-1,1]^d`, whose contact set with the straight disk
`W = wDisk d q` collapses to a point, extends to a proper PL embedding of `[-1,1]^p` meeting `W`
exactly in the contact set. -/
def FillEmbStmt : Prop :=
  ∀ (p q d : ℕ) (b : (Fin p → ℝ) → Fin d → ℝ), 1 ≤ p → p + 3 ≤ d → q + 3 ≤ d →
    3 * p + 3 ≤ 2 * d → 2 * p + q + 3 ≤ 2 * d →
    TauCeti.IsPiecewiseAffineOn b (CubeBd p) → InjOn b (CubeBd p) →
    MapsTo b (CubeBd p) (CubeBd d) →
    (∃ a ∈ {u ∈ CubeBd p | b u ∈ wDisk d q}, Collapses {u ∈ CubeBd p | b u ∈ wDisk d q} {a}) →
    ∃ F : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F (Cube p) ∧
      InjOn F (Cube p) ∧ EqOn F b (CubeBd p) ∧ MW.R2.IsProperMap F ∧
      ∀ u ∈ Cube p, F u ∈ wDisk d q ↔ (u ∈ CubeBd p ∧ b u ∈ wDisk d q)

/-- **Lemma 4 in the cube model** from the filling map and the injective filling. -/
theorem fillEmbStmt_of (hJ : JoinFillStmt) (hI : InjFillStmt) : FillEmbStmt := by
  intro p q d b hp hpd hqd h3 hpq hb hbi hbm hcol
  obtain ⟨F, hF, hFb, hFp, hFW⟩ := hJ p q d b hp (by omega) hb hbi hbm hcol
  obtain ⟨F', hF', hF'i, hF'F, hF'p, hF'W⟩ := hI p q d hp hpd hqd h3 hpq F hF hFp
    (hbi.congr fun x hx => (hFb hx).symm) fun u hu h => ((hFW u hu).1 h).1
  exact ⟨F', hF', hF'i, fun x hx => (hF'F hx).trans (hFb hx), hF'p,
    fun u hu => (hF'W u hu).trans (hFW u hu)⟩

/-- **Lemma 4 in the cube model**, from Lemma 1 for balls and the two facts. -/
theorem fillEmbStmt_of_signedCut (hL1 : SignedCutBallStmt) (hPB : SignedPullbackStmt)
    (hTri : SimplicialTriStmt) : FillEmbStmt :=
  fillEmbStmt_of joinFillStmt (injFillStmt_of hL1 hPB hTri)

end TopComb.HW
