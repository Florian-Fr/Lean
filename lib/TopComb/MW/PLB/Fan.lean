module

public import TopComb.MW.PLB.Level

@[expose] public section

/-!
# The fan induction and local disjunction for `r ≥ 3`

* `fanStep`: local disjunction for `q` sheets (in every ambient dimension) gives local
  disjunction for `q + 1` sheets, in the continuous pairing: re-index the ambient cube as
  `[-1,1]^{s+c}` (`s` the dimension of the last, largest sheet), straighten the last sheet by
  `ZeemanU1PLStmt`, and apply the generic level (`ldSol_of_level`) and the core (`ldSol_core`).
* `ldSharp`: by induction from the `r = 2` theorem.
* `localDisjunction_of_parts`: the PL output, by relative PL approximation rel the boundary
  sphere (`RelPLApproxStmt`).
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

open TopComb.MW.R2 (append split split_append append_split norm_split norm_append continuous_split continuous_append)

/-! ### Cube homeomorphisms -/

/-- Re-indexing the coordinates of a cube along `a = b`. -/
def CubeIso.cast {a b : ℕ} (h : a = b) : CubeIso a b where
  H := reidx h
  H' := reidx h.symm
  cont := (continuous_reidx h).continuousOn
  cont' := (continuous_reidx h.symm).continuousOn
  maps := fun x hx => by rw [Cube, mem_closedBall_zero_iff, norm_reidx]; exact mem_closedBall_zero_iff.1 hx
  maps' := fun x hx => by rw [Cube, mem_closedBall_zero_iff, norm_reidx]; exact mem_closedBall_zero_iff.1 hx
  left := fun x _ => reidx_reidx h x
  right := fun x _ => reidx_reidx' h x
  bd := fun x _ => by rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_reidx]

theorem isPL_reidx {a b : ℕ} (h : a = b) (V : Set (Fin a → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (reidx h) V :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.proj (Fin.cast h.symm k)).toContinuousAffineMap V |>.congr fun _ _ => rfl

/-! ### Sums -/

theorem sum_sub_add {q k : ℕ} (f : Fin q → ℕ) (h : ∀ j, k ≤ f j) :
    ∑ j, (f j - k) + q * k = ∑ j, f j := by
  have : ∀ j, f j - k + k = f j := fun j => Nat.sub_add_cancel (h j)
  rw [← Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### The fan step -/

/-- **The fan step for a family in general position.** -/
theorem fanStep_gp (hU : ZeemanU1PLStmt) (hSl : SlicingStmt) (hCB : ∀ w, ConeBuildStmt w)
    (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt) (hPD : PDrInjStmt) {q : ℕ} (hq : 2 ≤ q)
    (ih : ∀ d, LocalDisjunctionStmt q d (FamilyClass.all q d)) (d : ℕ) (n : Fin (q + 1) → ℕ)
    (hmono : Monotone n) (hW : WhitneyRange (q + 1) d n) (hsum : (q + 1 - 1) * d ≤ ∑ i, n i)
    (F : CubeFamily (q + 1) d n) (hprop : IsProperFamily F)
    (hPL : ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i)))
    (hinj : ∀ i, InjOn (F i) (Cube (n i))) (hG : ExtOff F) (hgp : SheetsGP n d F) :
    LDSol (FamilyClass.all (q + 1) d) F := by
  have hsum' : q * d ≤ ∑ i, n i := by have := hsum; rwa [Nat.add_sub_cancel] at this
  set W := ∑ i, n i with hWdef
  have hWs : W = ∑ j : Fin q, n j.castSucc + n (Fin.last q) := Fin.sum_univ_castSucc n
  have hqd : (q + 1) * d = q * d + d := by ring
  have hpair : ∀ j : Fin q, d + 2 * (W - q * d) + 3 ≤ n j.castSucc + n (Fin.last q) := fun j => by
    have := pair_ge (by omega) hW hsum (j := j.castSucc) (k := Fin.last q)
      (Fin.castSucc_lt_last j).ne
    simpa using this
  have hWl := hW (Fin.last q)
  have hWj : ∀ j : Fin q, W + n j.castSucc + 3 ≤ q * d + d := fun j => by
    have := hW j.castSucc; rw [hqd] at this; exact this
  rw [hqd] at hWl
  have hns : ∀ j : Fin q, n j.castSucc ≤ n (Fin.last q) := fun j => hmono (Fin.le_last _)
  set s := n (Fin.last q) with hsdef
  have hsd : s + 3 ≤ d := by omega
  set c := d - s with hcdef
  have hdc : s + c = d := by omega
  set w := W - q * d with hwdef
  -- the next level
  set m : Fin q → ℕ := fun j => n j.castSucc + s - d with hmdef
  have hn : ∀ j, n j.castSucc = m j + c := fun j => by
    have := hpair j; simp only [hmdef]; omega
  have hm_ge : ∀ j : Fin q, d ≤ n j.castSucc + s := fun j => by have := hpair j; omega
  have hSm : ∑ j, m j + q * d = ∑ j : Fin q, n j.castSucc + q * s := by
    have := sum_sub_add (fun j : Fin q => n j.castSucc + s) hm_ge
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    simpa [hmdef] using this
  have hs3 : w + 3 ≤ s := by
    have := hpair ⟨0, by omega⟩; have := hns ⟨0, by omega⟩; omega
  have hq1s : s ≤ (q - 1) * s := Nat.le_mul_of_pos_left s (by omega)
  have hqs : (q - 1) * s + s = q * s := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  -- the chart: re-index, then straighten the last sheet
  set eD : CubeIso d (s + c) := CubeIso.cast hdc.symm
  have hF1 : IsProperFamily (eD.map F) := eD.isProperFamily_map hprop
  have hE1 : ExtOff (eD.map F) := eD.extOff_map hG
  have hpl1 : ∀ i, TauCeti.IsPiecewiseAffineOn (eD.map F i) (Cube (n i)) := fun i => by
    have := (isPL_reidx hdc.symm univ).comp (hPL i) (mapsTo_univ _ _)
    exact this
  have hinj1 : ∀ i, InjOn (eD.map F i) (Cube (n i)) := fun i =>
    eD.injOn.comp (hinj i) fun x hx => (hprop i).2.1 hx
  obtain ⟨H, H', hHpl, hH'pl, hHm, hH'm, hHl, hHr, hHbd, hHφ⟩ :=
    hU s c (by omega) (eD.map F (Fin.last q)) ⟨(hF1 _).1, (hF1 _).2.1, (hF1 _).2.2⟩
      (hpl1 _) (hinj1 _)
  set eH : CubeIso (s + c) (s + c) :=
    ⟨H, H', hHpl.continuousOn, hH'pl.continuousOn, hHm, hH'm, hHl, hHr, hHbd⟩
  -- general position survives the two charts
  have hgp1 : SheetsGP n (s + c) (eD.map F) :=
    (hgp.image (fun i x hx => (hprop i).2.1 hx) (f := eD.H) (isPL_reidx hdc.symm _)
      eD.injOn fun z hz hzs => (eD.bd z hz).2 hzs).congr_dim hdc.symm
  have hgp2 : SheetsGP n (s + c) (eH.map (eD.map F)) :=
    hgp1.image (fun i x hx => (hF1 i).2.1 hx) (f := eH.H) hHpl eH.injOn
      fun z hz hzs => (eH.bd z hz).2 hzs
  refine eD.ldSol_of_map hprop (eH.ldSol_of_map hF1 ?_)
  refine ldSol_of_level hSl (eH.map (eD.map F)) (eH.isProperFamily_map hF1)
    (fun i => hHpl.comp (hpl1 i) (hF1 i).2.1) (fun i => eH.injOn.comp (hinj1 i) (hF1 i).2.1)
    (by omega) (fun x hx => hHφ x hx) (eH.extOff_map hE1) hgp2 ?_
  intro S hZ hE hgpS
  have hqsc : q * (s + c) = q * d := by rw [hdc]
  have hWge : q * d ≤ W := hsum'
  have a1 : ∀ j : Fin q, n j.castSucc + w + 3 ≤ s + c := fun j => by have := hWj j; omega
  have a2 : w + 3 ≤ c := by omega
  have a3 : ∑ j : Fin q, n j.castSucc + s = q * (s + c) + w := by omega
  have a4 : 3 ≤ (q - 1) * s := by omega
  have a5 : ∑ j, m j + 3 ≤ 2 * ((q - 1) * s) := by omega
  have a6 : WhitneyRange q s m := fun j => by
    have h1 := hWj j; have h2 := hm_ge j
    have h3 : m j = n j.castSucc + s - d := rfl
    show ∑ k, m k + m j + 3 ≤ q * s
    omega
  have a7 : (q - 1) * s ≤ ∑ j, m j := by omega
  have a8 : Monotone m := fun j j' hjj' => by
    simp only [hmdef]
    exact Nat.sub_le_sub_right (Nat.add_le_add_right (hmono (Fin.castSucc_le_castSucc_iff.2 hjj')) _) _
  exact ldSol_core S (hCB w) (hCut w) hAn hPD (ih s) hq a1 a2 hns a3 m hn a4 a5 a8 a6 a7 hZ hE
    (genPos_of_sheets S (by omega) hgpS a3)

/-- **The fan step**: first put the family in general position rel `∂` (`GenPosFamStmt`; solutions
and the extension hypothesis transport along same-boundary changes). -/
theorem fanStep (hU : ZeemanU1PLStmt) (hSl : SlicingStmt) (hCB : ∀ w, ConeBuildStmt w)
    (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt) (hPD : PDrInjStmt) (hGP : GenPosFamStmt)
    {q : ℕ} (hq : 2 ≤ q) (ih : ∀ d, LocalDisjunctionStmt q d (FamilyClass.all q d)) (d : ℕ) :
    LocalDisjunctionStmt (q + 1) d (FamilyClass.all (q + 1) d) := by
  intro n _ hmono hW hsum F hprop hPL hinj hG
  obtain ⟨F', hF'p, hF'pl, hF'inj, hF'eq, hF'gp⟩ := hGP.exists hprop hPL hinj
  exact LDSol.of_eqOn (fun i x hx => (hF'eq i hx).symm)
    (fanStep_gp hU hSl hCB hCut hAn hPD hq ih d n hmono hW hsum F' hF'p hF'pl hF'inj
      (ExtOff.of_eqOn hprop hF'p hF'eq hG) hF'gp)

/-! ### The induction -/

/-- **Local disjunction for every `r ≥ 2`, continuous pairing.** -/
theorem ldSharp (hU : ZeemanU1PLStmt) (hSl : SlicingStmt) (hCB : ∀ w, ConeBuildStmt w)
    (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt) (hPD : PDrInjStmt) (hGP : GenPosFamStmt)
    (h2 : ∀ d, LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d)) :
    ∀ r, 2 ≤ r → ∀ d, LocalDisjunctionStmt r d (FamilyClass.all r d) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro d n h1 h2' h3 h4 F h5 h6 h7 h8
    obtain ⟨F', hF', -, hb, hfree⟩ := h2 d n h1 h2' h3 h4 F h5 h6 h7 h8
    exact ⟨F', hF', trivial, hb, hfree⟩
  | succ q hq ih => exact fanStep hU hSl hCB hCut hAn hPD hGP hq ih

/-! ### The PL output -/

/-- An `r`-fold-free proper family has a positive spread on the product cube. -/
theorem exists_spread_margin' {r d : ℕ} {n : Fin r → ℕ} {F : CubeFamily r d n}
    (hF : IsProperFamily F) (h : RFoldFree F) :
    ∃ μ > 0, ∀ x ∈ CubeProd n, μ ≤ spread (tup F x) := by
  have hc : ContinuousOn (fun x => spread (tup F x)) (CubeProd n) :=
    continuous_spread.comp_continuousOn (continuousOn_pi.2 fun i => (hF i).1.comp
      ((continuous_apply i).continuousOn) fun x hx => mem_cube_of_mem_cubeProd hx i)
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : CubeSp n) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hc
  exact ⟨_, spread_pos_iff.2 (h x₀ hx₀), fun x hx => hmin hx⟩

/-- **Local disjunction for `r ≥ 3` from its parts.** -/
theorem localDisjunction_of_parts : LocalDisjunctionOfParts := by
  intro hU hSl hCB hCut hAn hPD hApx hGP h2 r d hr n h1 hmono hW hsum F hprop hPL hinj hG
  obtain ⟨F', hF', -, hb, hfree⟩ :=
    ldSharp hU hSl hCB hCut hAn hPD hGP h2 r (by omega) d n h1 hmono hW hsum F hprop hPL hinj hG
  obtain ⟨μ, hμ, hμm⟩ := exists_spread_margin' hF' hfree
  -- approximate each component rel the boundary sphere
  have hex : ∀ i, ∃ g : (Fin (n i) → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn g (Cube (n i)) ∧
      EqOn g (F' i) (sphere 0 1) ∧ MapsTo g (Cube (n i) \ sphere 0 1) (ball 0 1) ∧
      ∀ x ∈ Cube (n i), ‖g x - F' i x‖ < μ / 4 := fun i =>
    hApx (n i) d (sphere 0 1) (isCompactPolyhedron_sphere _) sphere_subset_closedBall (F' i)
      (hF' i).1 (((hPL i).mono sphere_subset_closedBall).congr fun x hx => hb i hx)
      (fun x hx => mem_ball_of_proper (hF' i) hx.1 hx.2) (μ / 4) (by linarith)
  choose g hgpl hgb hgm hgε using hex
  refine ⟨g, fun i => ⟨(hgpl i).continuousOn, fun x hx => ?_, fun x hx => ?_⟩, hgpl,
    fun i x hx => by rw [hgb i hx, hb i hx], fun x hx => spread_pos_iff.1 ?_⟩
  · by_cases hs : x ∈ sphere (0 : Fin (n i) → ℝ) 1
    · rw [hgb i hs]; exact (hF' i).2.1 hx
    · exact ball_subset_closedBall (hgm i ⟨hx, hs⟩)
  · by_cases hs : x ∈ sphere (0 : Fin (n i) → ℝ) 1
    · simp only [hs, iff_true]; rw [hgb i hs]; exact ((hF' i).2.2 x hx).2 hs
    · simp only [hs, iff_false]
      intro h'
      have := mem_ball_zero_iff.1 (hgm i ⟨hx, hs⟩)
      rw [mem_sphere_zero_iff_norm] at h'
      linarith
  · show 0 < spread (tup g x)
    have h1' := hμm x hx
    have h2' := spread_sub_le (tup F' x) (tup g x)
    have h3 : ‖tup F' x - tup g x‖ ≤ μ / 4 := by
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
      rw [Pi.sub_apply, norm_sub_rev]
      exact (hgε i _ (mem_cube_of_mem_cubeProd hx i)).le
    linarith

end TopComb.MW.L4
