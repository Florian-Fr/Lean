module

public import TopComb.MW.PLB.Support

@[expose] public section

/-!
# The core of the fan step

For a sliced configuration `S` (moving sheets exact products over `closedBall b δ`, fixed sheet
`I^s × {b}`, `famOf S` as a family in `[-1,1]^{s+c}`), with `ExtOff (famOf S)`:

* cone-building (`ConeBuildStmt`) and the cut-down (`CutDownStmt`) give `V`, `φ`, `aᵢ` and the
  family `g = φ ∘ aᵢ` of the next level;
* the ambient cut-down ball is `N = κ'(I^{s+c})`, `κ' (v, u) = (φ' v, b + δ u)`; the annulus
  theorem (`AnnulusStmt`) puts `N` and the domains `Nᵢ = ψᵢ(I)` into the half cubes, so the
  family is in standard cut form with respect to `prodFam g` (`hcut`, `hout`, `hfree`);
* the cut link gives `ExtOff (prodFam g)`, hence (`PDrInjStmt`) `ExtOff g`; the recursion
  solves `g`; the damped extension solves `prodFam g`; glue back solves the family
  (`ldSol_core`).
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

open TopComb.MW.R2 (append split split_append append_split norm_split norm_append continuous_split continuous_append)

/-! ### Linear maps of the splitting -/

/-- `append` as a continuous linear map. -/
def appendCL (p c : ℕ) : ((Fin p → ℝ) × (Fin c → ℝ)) →L[ℝ] (Fin (p + c) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => append w.1 w.2
      map_add' := fun w w' => by
        simp only [Prod.fst_add, Prod.snd_add]
        rw [← append_split (append w.1 w.2 + append w'.1 w'.2), TopComb.MW.R2.split_add]
        simp
      map_smul' := fun a w => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        rw [← append_split (a • append w.1 w.2), TopComb.MW.R2.split_smul]
        simp }

/-- `split` as a continuous linear map. -/
def splitCL (p c : ℕ) : (Fin (p + c) → ℝ) →L[ℝ] ((Fin p → ℝ) × (Fin c → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := split
      map_add' := TopComb.MW.R2.split_add
      map_smul' := TopComb.MW.R2.split_smul }

theorem appendCL_apply {p c : ℕ} (w : (Fin p → ℝ) × (Fin c → ℝ)) :
    appendCL p c w = append w.1 w.2 := rfl

theorem splitCL_apply {p c : ℕ} (y : Fin (p + c) → ℝ) : splitCL p c y = split y := rfl

theorem isPL_append {p c : ℕ} (V : Set ((Fin p → ℝ) × (Fin c → ℝ))) :
    TauCeti.IsPiecewiseAffineOn (fun w : (Fin p → ℝ) × (Fin c → ℝ) => append w.1 w.2) V :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap (appendCL p c).toContinuousAffineMap V

theorem isPL_split {p c : ℕ} (V : Set (Fin (p + c) → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (split : (Fin (p + c) → ℝ) → _) V :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap (splitCL p c).toContinuousAffineMap V

theorem norm_append_pair {p c : ℕ} (w : (Fin p → ℝ) × (Fin c → ℝ)) :
    ‖append w.1 w.2‖ = ‖w‖ := by
  rw [norm_append, Prod.norm_def]

theorem append_inj {p c : ℕ} {x x' : Fin p → ℝ} {u u' : Fin c → ℝ}
    (h : append x u = append x' u') : x = x' ∧ u = u' := by
  have := congrArg split h
  simp only [split_append, Prod.mk.injEq] at this
  exact this

/-! ### The family of a sliced configuration -/

variable {q c : ℕ} {n : Fin (q + 1) → ℕ}

/-- The family of a sliced configuration: the moving sheets and the fixed sheet `x ↦ (x, b)`. -/
def famOf (S : SlicedConfig q (n (Fin.last q)) c (fun j => n j.castSucc)) :
    CubeFamily (q + 1) (n (Fin.last q) + c) n :=
  fun i => Fin.lastCases (motive := fun i => (Fin (n i) → ℝ) → Fin (n (Fin.last q) + c) → ℝ)
    (fun x => append x S.b) (fun j x => append (S.F j x).1 (S.F j x).2) i

variable (S : SlicedConfig q (n (Fin.last q)) c (fun j => n j.castSucc))

@[simp] theorem famOf_last (x : Fin (n (Fin.last q)) → ℝ) :
    famOf S (Fin.last q) x = append x S.b := by simp [famOf]

@[simp] theorem famOf_castSucc (j : Fin q) (x : Fin (n j.castSucc) → ℝ) :
    famOf S j.castSucc x = append (S.F j x).1 (S.F j x).2 := by simp [famOf]

theorem famOf_last' : famOf S (Fin.last q) = fun x => append x S.b :=
  funext fun x => famOf_last S x

theorem famOf_castSucc' (j : Fin q) :
    famOf S j.castSucc = fun x => append (S.F j x).1 (S.F j x).2 :=
  funext fun x => famOf_castSucc S j x

theorem SlicedConfig.norm_b_lt : ‖S.b‖ < 1 := by
  have := S.ball_sub (mem_closedBall_self S.δ_pos.le)
  exact mem_ball_zero_iff.1 this

theorem isProperFamily_famOf : IsProperFamily (famOf S) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [famOf_last']
      exact (continuous_append.comp (continuous_id.prodMk continuous_const)).continuousOn
    · rw [famOf_last]
      exact append_mem_cube (mem_closedBall_zero_iff.1 hx) S.norm_b_lt.le
    · rw [famOf_last, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_append]
      constructor
      · intro h
        rcases le_total ‖x‖ ‖S.b‖ with h' | h'
        · rw [max_eq_right h'] at h; linarith [S.norm_b_lt]
        · rwa [max_eq_left h'] at h
      · intro h; rw [h]; exact max_eq_left S.norm_b_lt.le
  | cast j =>
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [famOf_castSucc']
      exact continuous_append.comp_continuousOn (S.pl j).continuousOn
    · rw [famOf_castSucc, Cube, mem_closedBall_zero_iff, norm_append_pair]
      exact mem_closedBall_zero_iff.1 ((S.proper j).1 hx)
    · rw [famOf_castSucc, mem_sphere_zero_iff_norm, norm_append_pair, ← mem_sphere_zero_iff_norm]
      exact (S.proper j).2 x hx

theorem famOf_pl (i : Fin (q + 1)) : TauCeti.IsPiecewiseAffineOn (famOf S i) (Cube (n i)) := by
  induction i using Fin.lastCases with
  | last =>
    rw [famOf_last']
    exact TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((appendCL _ c).toContinuousAffineMap.comp
        ((ContinuousLinearMap.inl ℝ _ _).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ _ (0, S.b))) _ |>.congr fun x _ => by
      simp [appendCL_apply]
  | cast j =>
    rw [famOf_castSucc']
    exact (isPL_append univ).comp (S.pl j) (mapsTo_univ _ _)

theorem famOf_injOn (i : Fin (q + 1)) : InjOn (famOf S i) (Cube (n i)) := by
  induction i using Fin.lastCases with
  | last =>
    intro x _ y _ h
    rw [famOf_last, famOf_last] at h
    exact (append_inj h).1
  | cast j =>
    intro x hx y hy h
    rw [famOf_castSucc, famOf_castSucc] at h
    obtain ⟨h1, h2⟩ := append_inj h
    exact S.inj j hx hy (Prod.ext h1 h2)

/-- A configuration with the same `b` and the same boundary values has the same boundary
values as a family. -/
theorem famOf_eqOn {S S' : SlicedConfig q (n (Fin.last q)) c (fun j => n j.castSucc)}
    (hb : S'.b = S.b) (h : ∀ j, EqOn (S'.F j) (S.F j) (sphere 0 1)) :
    ∀ i, EqOn (famOf S' i) (famOf S i) (sphere 0 1) := by
  intro i
  induction i using Fin.lastCases with
  | last => intro x _; rw [famOf_last, famOf_last, hb]
  | cast j => intro x hx; rw [famOf_castSucc, famOf_castSucc, h j hx]

/-- A point of `Z` lies on all the sheets of `famOf S`. -/
theorem mem_Z_iff {x : Fin (n (Fin.last q)) → ℝ} :
    x ∈ S.Z ↔ ∀ j : Fin q, (x, S.b) ∈ S.F j '' Cube (n j.castSucc) := by
  simp [SlicedConfig.Z, SlicedConfig.M]

/-- If `Z = ∅`, the level family is already `r`-fold free: its fixed sheet is `x ↦ (x, b)`. -/
theorem rFoldFree_famOf_of_Z (hZ : ¬ S.Z.Nonempty) : RFoldFree (famOf S) := by
  intro x hx
  by_contra h
  push Not at h
  refine hZ ⟨x (Fin.last q), (mem_Z_iff S).2 fun j => ⟨x j.castSucc,
    mem_cube_of_mem_cubeProd hx _, ?_⟩⟩
  have := h j.castSucc (Fin.last q)
  rw [famOf_castSucc, famOf_last] at this
  obtain ⟨h1, h2⟩ := append_inj this
  exact Prod.ext h1 h2

/-! ### The core -/

/-- A cube homeomorphism from the output of `AnnulusStmt`. -/
def CubeIso.ofAnnulus {k : ℕ} (A A' : (Fin k → ℝ) → Fin k → ℝ) (hc : ContinuousOn A (Cube k))
    (hc' : ContinuousOn A' (Cube k)) (hm : MapsTo A (Cube k) (Cube k))
    (hm' : MapsTo A' (Cube k) (Cube k)) (hl : LeftInvOn A' A (Cube k))
    (hr : LeftInvOn A A' (Cube k)) (hb : ∀ x ∈ Cube k, A x ∈ CubeBd k ↔ x ∈ CubeBd k) :
    CubeIso k k :=
  ⟨A, A', hc, hc', hm, hm', hl, hr, hb⟩

theorem half_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ∈ closedBall (0 : E) 1) : (1 / 2 : ℝ) • x ∈ closedBall (0 : E) (1 / 2) := by
  rw [mem_closedBall_zero_iff, norm_smul] at *; norm_num; linarith

theorem two_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (2 : ℝ) • ((1 / 2 : ℝ) • x) = x := by
  rw [smul_smul]; norm_num

/-- **The core of the fan step.** -/
theorem ldSol_core {w : ℕ} (hCB : ConeBuildStmt w) (hCut : CutDownStmt w) (hAn : AnnulusStmt)
    (hPD : PDrInjStmt)
    (ld : LocalDisjunctionStmt q (n (Fin.last q)) (FamilyClass.all q (n (Fin.last q))))
    (hq : 2 ≤ q) (hW' : ∀ j : Fin q, n j.castSucc + w + 3 ≤ n (Fin.last q) + c) (hc : w + 3 ≤ c)
    (hns : ∀ j : Fin q, n j.castSucc ≤ n (Fin.last q))
    (hsum : ∑ j : Fin q, n j.castSucc + n (Fin.last q) = q * (n (Fin.last q) + c) + w)
    (m : Fin q → ℕ) (hn : ∀ j : Fin q, n j.castSucc = m j + c)
    (hP1 : 3 ≤ (q - 1) * n (Fin.last q)) (hP2 : ∑ j, m j + 3 ≤ 2 * ((q - 1) * n (Fin.last q)))
    (hmono : Monotone m) (hWm : WhitneyRange q (n (Fin.last q)) m)
    (hwm : (q - 1) * n (Fin.last q) ≤ ∑ j, m j)
    (hZ : ∀ x ∈ S.Z, x ∈ ball 0 1) (hE : ExtOff (famOf S)) (hgen : S.GenPos w) :
    LDSol (FamilyClass.all (q + 1) (n (Fin.last q) + c)) (famOf S) := by
  -- `Z = ∅`: nothing to do
  by_cases hZne : ¬ S.Z.Nonempty
  · exact ⟨famOf S, isProperFamily_famOf S, trivial, fun _ => eqOn_refl _ _,
      rFoldFree_famOf_of_Z S hZne⟩
  push Not at hZne
  -- cone-building
  obtain ⟨S', C, hb', -, hsph, hZ', -, hC⟩ := hCB q (n (Fin.last q)) c (fun j => n j.castSucc) hq hW' hc hns
    hsum S hZ hZne hgen
  have hE' : ExtOff (famOf S') := ExtOff.of_eqOn (isProperFamily_famOf S)
    (isProperFamily_famOf S') (famOf_eqOn hb' hsph) hE
  refine LDSol.of_eqOn (fun i x hx => (famOf_eqOn hb' hsph i hx).symm) ?_
  clear hE
  -- the cut-down
  obtain ⟨V, φ, φ', a, hV, hZV, hφZ, hφpl, hφ'pl, hφm, hφ'm, hl, hr, ha, hgp, hgbd⟩ :=
    hCut q (n (Fin.last q)) c (fun j => n j.castSucc) m (by omega) (fun i => (hn i).symm) S' C (fun i => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC i
      exact ⟨h1, hZ' ▸ h2, h3, h4, h5, fun j hj => hZ' ▸ h6 j hj⟩) hW'
  set g : CubeFamily q (n (Fin.last q)) m := fun j => φ ∘ a j with hg
  set b := S'.b
  set δ := S'.δ
  have hδ := S'.δ_pos
  have hbδ := S'.ball_sub
  have haV : ∀ j, ∀ t ∈ Cube (m j), a j t ∈ V ∧ a j t ∈ S'.M j := fun j t ht => by
    have : a j t ∈ a j '' Cube (m j) := mem_image_of_mem _ ht
    rw [(ha j).2.2] at this; exact this
  have hVb : ∀ v ∈ V, v ∈ closedBall (0 : Fin (n (Fin.last q)) → ℝ) 1 := fun v hv =>
    ball_subset_closedBall (hV hv)
  have hEb : ∀ {u : Fin c → ℝ}, ‖u‖ ≤ 1 → b + δ • u ∈ closedBall b δ := fun hu => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith
  have hEball : ∀ {u : Fin c → ℝ}, ‖u‖ ≤ 1 → ‖b + δ • u‖ < 1 := fun hu =>
    mem_ball_zero_iff.1 (hbδ (hEb hu))
  -- the ambient cut-down ball `N = κ'(I^{(n (Fin.last q))+c})`
  set κ' : (Fin ((n (Fin.last q)) + c) → ℝ) → Fin ((n (Fin.last q)) + c) → ℝ :=
    fun y => append (φ' (split y).1) (b + δ • (split y).2) with hκ'
  have hsplit_mem : ∀ {y : Fin ((n (Fin.last q)) + c) → ℝ}, y ∈ Cube ((n (Fin.last q)) + c) →
      (split y).1 ∈ Cube (n (Fin.last q)) ∧ ‖(split y).2‖ ≤ 1 := fun hy => by
    have h := mem_closedBall_zero_iff.1 hy
    rw [← norm_split, Prod.norm_def] at h
    exact ⟨mem_closedBall_zero_iff.2 (le_of_max_le_left h), le_of_max_le_right h⟩
  have hκball : MapsTo κ' (Cube ((n (Fin.last q)) + c)) (ball 0 1) := fun y hy => by
    obtain ⟨h1, h2⟩ := hsplit_mem hy
    rw [mem_ball_zero_iff, hκ', norm_append]
    exact max_lt (mem_ball_zero_iff.1 (hV (hφ'm h1))) (hEball h2)
  have hκinj : InjOn κ' (Cube ((n (Fin.last q)) + c)) := fun y hy y' hy' e => by
    obtain ⟨e1, e2⟩ := append_inj e
    have h1 := hsplit_mem hy
    have h1' := hsplit_mem hy'
    have e1' : (split y).1 = (split y').1 := by
      rw [← hr h1.1, ← hr h1'.1, e1]
    have e2' : (split y).2 = (split y').2 := smul_right_injective _ hδ.ne' (add_left_cancel e2)
    rw [← append_split y, ← append_split y', e1', e2']
  have hκpl : TauCeti.IsPiecewiseAffineOn κ' (Cube ((n (Fin.last q)) + c)) := by
    have h1 : TauCeti.IsPiecewiseAffineOn (fun y : Fin ((n (Fin.last q)) + c) → ℝ => φ' (split y).1)
        (Cube ((n (Fin.last q)) + c)) :=
      hφ'pl.comp ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.fst ℝ _ _).comp (splitCL (n (Fin.last q)) c)).toContinuousAffineMap _))
        fun y hy => (hsplit_mem hy).1
    have h2 : TauCeti.IsPiecewiseAffineOn (fun y : Fin ((n (Fin.last q)) + c) → ℝ => b + δ • (split y).2)
        (Cube ((n (Fin.last q)) + c)) :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((δ • (ContinuousLinearMap.snd ℝ _ _).comp (splitCL (n (Fin.last q)) c)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ _ b) _ |>.congr fun y _ => by
        simp [splitCL_apply, add_comm]
    exact (isPL_append univ).comp (h1.prodMk h2) (mapsTo_univ _ _)
  obtain ⟨A, A', hAc, hAc', hAm, hAm', hAl, hAr, hAb, hAκ⟩ := hAn ((n (Fin.last q)) + c) κ' hκpl hκinj hκball
  set eN := CubeIso.ofAnnulus A A' hAc hAc' hAm hAm' hAl hAr hAb
  -- the PL inverses of the moving sheets
  have hFpl : ∀ j : Fin q, TauCeti.IsPiecewiseAffineOn (famOf S' j.castSucc) (Cube (n j.castSucc)) :=
    fun j => famOf_pl S' j.castSucc
  choose ginv hginv hginvl using fun j => exists_plInverse (hFpl j) (famOf_injOn S' j.castSucc)
  -- points of `V × E` on a moving sheet
  have hon : ∀ j, ∀ t ∈ Cube (m j), ∀ u : Fin c → ℝ, ‖u‖ ≤ 1 →
      append (a j t) (b + δ • u) ∈ famOf S' j.castSucc '' Cube (n j.castSucc) := by
    intro j t ht u hu
    obtain ⟨hV', hM⟩ := haV j t ht
    have hmem := (S'.vert j (a j t) (hVb _ hV') (b + δ • u) (hEb hu)).2 hM
    obtain ⟨z, hz, hz'⟩ := hmem
    exact ⟨z, hz, by rw [famOf_castSucc, hz']⟩
  have hgright : ∀ j : Fin q, ∀ y ∈ famOf S' j.castSucc '' Cube (n j.castSucc),
      famOf S' j.castSucc (ginv j y) = y := by
    rintro j _ ⟨z, hz, rfl⟩; rw [hginvl j z hz]
  have hginvm : ∀ j : Fin q, ∀ y ∈ famOf S' j.castSucc '' Cube (n j.castSucc),
      ginv j y ∈ Cube (n j.castSucc) := by
    rintro j _ ⟨z, hz, rfl⟩; rw [hginvl j z hz]; exact hz
  -- the domain charts `ψᵢ`
  set ψ : ∀ i, (Fin (n i) → ℝ) → Fin (n i) → ℝ := fun i =>
    Fin.lastCases (motive := fun i => (Fin (n i) → ℝ) → Fin (n i) → ℝ) φ'
      (fun j x => ginv j (append (a j (spl hn j x).1) (b + δ • (spl hn j x).2))) i with hψ
  have hψl : ψ (Fin.last q) = φ' := by simp [hψ]
  have hψc : ∀ j x, ψ j.castSucc x = ginv j (append (a j (spl hn j x).1) (b + δ • (spl hn j x).2)) :=
    fun j x => by simp [hψ]
  -- `famOf S' i (ψ i x) = κ' (prodFam g i x)`
  have hcut0 : ∀ i, ∀ x ∈ Cube (n i), famOf S' i (ψ i x) = κ' (prodFam hn g i x) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro x _
      rw [hψl, famOf_last, prodFam_last, hκ']
      simp [split_append, b]
    | cast j =>
      intro x hx
      obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
      rw [hψc, hgright j _ (hon j _ h1 _ h2), prodFam_castSucc, hκ']
      simp only [split_append]
      rw [hg]; simp only [Function.comp]
      rw [hl (haV j _ h1).1]
  -- `ψ` maps the cube injectively and PL into the open cube
  have hψprops : ∀ i, TauCeti.IsPiecewiseAffineOn (ψ i) (Cube (n i)) ∧ InjOn (ψ i) (Cube (n i)) ∧
      MapsTo (ψ i) (Cube (n i)) (ball 0 1) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [hψl]
      exact ⟨hφ'pl, hr.injOn, fun x hx => hV (hφ'm hx)⟩
    | cast j =>
      have hmap : MapsTo (fun x => append (a j (spl hn j x).1) (b + δ • (spl hn j x).2))
          (Cube (n j.castSucc)) (famOf S' j.castSucc '' Cube (n j.castSucc)) := fun x hx => by
        obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
        exact hon j _ h1 _ h2
      have heq : ψ j.castSucc = ginv j ∘ fun x => append (a j (spl hn j x).1)
          (b + δ • (spl hn j x).2) := funext fun x => hψc j x
      refine ⟨?_, ?_, ?_⟩
      · rw [heq]
        refine (hginv j).comp ?_ hmap
        have hsp : TauCeti.IsPiecewiseAffineOn (spl hn j) univ :=
          TauCeti.isPiecewiseAffineOn_continuousAffineMap
            ((splitCL (m j) c).comp (ContinuousLinearMap.pi fun k =>
              ContinuousLinearMap.proj (Fin.cast (hn j).symm k))).toContinuousAffineMap univ
              |>.congr fun x _ => rfl
        have hfst : TauCeti.IsPiecewiseAffineOn (fun x => (spl hn j x).1) (Cube (n j.castSucc)) :=
          ((TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ
            (Fin (m j) → ℝ) (Fin c → ℝ)).toContinuousAffineMap univ).comp hsp
            (mapsTo_univ _ _)).mono (subset_univ _)
        have hsnd : TauCeti.IsPiecewiseAffineOn (fun x => (spl hn j x).2) (Cube (n j.castSucc)) :=
          ((TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ
            (Fin (m j) → ℝ) (Fin c → ℝ)).toContinuousAffineMap univ).comp hsp
            (mapsTo_univ _ _)).mono (subset_univ _)
        have haff : TauCeti.IsPiecewiseAffineOn (fun u : Fin c → ℝ => b + δ • u) univ :=
          TauCeti.isPiecewiseAffineOn_continuousAffineMap
            ((δ • ContinuousLinearMap.id ℝ (Fin c → ℝ)).toContinuousAffineMap +
              ContinuousAffineMap.const ℝ _ b) univ |>.congr fun u _ => by simp [add_comm]
        have h1 : TauCeti.IsPiecewiseAffineOn (fun x => a j (spl hn j x).1) (Cube (n j.castSucc)) :=
          (ha j).1.comp hfst fun x hx => (spl_mem hx).1
        have h2 : TauCeti.IsPiecewiseAffineOn (fun x => b + δ • (spl hn j x).2)
            (Cube (n j.castSucc)) := haff.comp hsnd (mapsTo_univ _ _)
        exact (isPL_append univ).comp (h1.prodMk h2) (mapsTo_univ _ _)
      · intro x hx y hy e
        rw [hψc, hψc] at e
        obtain ⟨hx1, hx2⟩ := spl_mem (hn := hn) hx
        obtain ⟨hy1, hy2⟩ := spl_mem (hn := hn) hy
        have e' := congrArg (famOf S' j.castSucc) e
        rw [hgright j _ (hon j _ hx1 _ hx2), hgright j _ (hon j _ hy1 _ hy2)] at e'
        obtain ⟨e1, e2⟩ := append_inj e'
        have t_eq := (ha j).2.1 hx1 hy1 e1
        have u_eq := smul_right_injective _ hδ.ne' (add_left_cancel e2)
        rw [← unspl_spl hn j x, ← unspl_spl hn j y]
        exact congrArg (unspl hn j) (Prod.ext t_eq u_eq)
      · intro x hx
        obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
        have hz := hginvm j _ (hon j _ h1 _ h2)
        rw [hψc]
        refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun hn1 => ?_)
        have hfs := ((isProperFamily_famOf S' j.castSucc).2.2 _ hz).2
          (mem_sphere_zero_iff_norm.2 hn1)
        rw [hgright j _ (hon j _ h1 _ h2), mem_sphere_zero_iff_norm, norm_append] at hfs
        have := max_lt (mem_ball_zero_iff.1 (hV (haV j _ h1).1)) (hEball h2)
        linarith
  -- the domain annuli
  have hexA : ∀ i, ∃ e : CubeIso (n i) (n i), ∀ x ∈ closedBall (0 : Fin (n i) → ℝ) (1 / 2),
      e.H x = ψ i ((2 : ℝ) • x) := fun i => by
    obtain ⟨A, A', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hAn (n i) (ψ i) (hψprops i).1
      (hψprops i).2.1 (hψprops i).2.2
    exact ⟨CubeIso.ofAnnulus A A' h1 h2 h3 h4 h5 h6 h7, h8⟩
  choose eA heA using hexA
  set F6 := famPre (famOf S') eA
  have hF6 : IsProperFamily F6 := isProperFamily_pre (isProperFamily_famOf S') eA
  -- the standard cut form
  have hcut : ∀ i, ∀ x ∈ Cube (n i), F6 i ((1 / 2 : ℝ) • x) = κ' (prodFam hn g i x) := by
    intro i x hx
    show famOf S' i ((eA i).H ((1 / 2 : ℝ) • x)) = _
    rw [heA i _ (half_mem hx), two_half]
    exact hcut0 i x hx
  -- preimages of `N` lie in the half cubes
  have hpre : ∀ i, ∀ z ∈ Cube (n i), ∀ y ∈ Cube ((n (Fin.last q)) + c), famOf S' i z = κ' y →
      ∃ y' ∈ Cube (n i), z = ψ i y' := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro z _ y hy e
      rw [famOf_last, hκ'] at e
      obtain ⟨e1, -⟩ := append_inj e
      exact ⟨(split y).1, (hsplit_mem hy).1, by rw [hψl, e1]⟩
    | cast j =>
      intro z hz y hy e
      obtain ⟨hy1, hy2⟩ := hsplit_mem hy
      have hvV : φ' (split y).1 ∈ V := hφ'm hy1
      rw [famOf_castSucc, hκ'] at e
      have hSF : S'.F j z = (φ' (split y).1, b + δ • (split y).2) := by
        obtain ⟨e1, e2⟩ := append_inj e; exact Prod.ext e1 e2
      have hM : φ' (split y).1 ∈ S'.M j :=
        (S'.vert j _ (hVb _ hvV) _ (hEb hy2)).1 ⟨z, hz, hSF⟩
      have : φ' (split y).1 ∈ a j '' Cube (m j) := by rw [(ha j).2.2]; exact ⟨hvV, hM⟩
      obtain ⟨t, ht, hat⟩ := this
      refine ⟨unspl hn j (t, (split y).2), ?_, ?_⟩
      · rw [Cube, mem_closedBall_zero_iff, norm_unspl, Prod.norm_def]
        exact max_le (mem_closedBall_zero_iff.1 ht) hy2
      · rw [hψc, spl_unspl]
        simp only
        rw [hat, ← hginvl j z hz, famOf_castSucc, hSF]
  have hhalf : ∀ i, ∀ x ∈ Cube (n i), ∀ y' ∈ Cube (n i), (eA i).H x = ψ i y' →
      x = (1 / 2 : ℝ) • y' := fun i x hx y' hy' e => by
    have h1 := heA i _ (half_mem hy')
    rw [two_half] at h1
    exact (eA i).injOn hx (closedBall_subset_closedBall (by norm_num) (half_mem hy'))
      (e.trans h1.symm)
  have hout : ∀ i, ∀ x ∈ Cube (n i), F6 i x ∈ κ' '' Cube ((n (Fin.last q)) + c) → ‖x‖ ≤ 1 / 2 := by
    rintro i x hx ⟨y, hy, e⟩
    obtain ⟨y', hy', hz⟩ := hpre i _ ((eA i).maps hx) y hy e.symm
    rw [hhalf i x hx y' hy' hz, norm_smul]
    have := mem_closedBall_zero_iff.1 hy'; norm_num; linarith
  have hgpl : ∀ j, TauCeti.IsPiecewiseAffineOn (g j) (Cube (m j)) := fun j =>
    hφpl.comp (ha j).1 fun t ht => (haV j t ht).1
  have hginj : ∀ j, InjOn (g j) (Cube (m j)) := fun j =>
    hl.injOn.comp (ha j).2.1 fun t ht => (haV j t ht).1
  have hPF : IsProperFamily (prodFam hn g) := isProperFamily_prodFam hgp
  -- the `r`-fold points lie in the open half cubes
  have hfree : ∀ x ∈ CubeProd n, (∃ i, 1 / 2 ≤ ‖x i‖) → ∃ i j, F6 i (x i) ≠ F6 j (x j) := by
    rintro x hx ⟨i₀, hi₀⟩
    by_contra hall
    push Not at hall
    have hxc : ∀ i, x i ∈ Cube (n i) := mem_cube_of_mem_cubeProd hx
    -- the common point is `(v, b)` with `v ∈ Z`
    set v := (eA (Fin.last q)).H (x (Fin.last q))
    have hlast : F6 (Fin.last q) (x (Fin.last q)) = append v b := famOf_last S' v
    have hvZ : v ∈ S'.Z := by
      rw [mem_Z_iff]
      intro j
      have e := hall j.castSucc (Fin.last q)
      rw [hlast] at e
      have e' : famOf S' j.castSucc ((eA j.castSucc).H (x j.castSucc)) = append v b := e
      rw [famOf_castSucc] at e'
      obtain ⟨e1, e2⟩ := append_inj e'
      exact ⟨_, (eA j.castSucc).maps (hxc _), Prod.ext e1 e2⟩
    have hvV : v ∈ V := interior_subset (hZV hvZ)
    have hφv : φ v ∈ ball (0 : Fin (n (Fin.last q)) → ℝ) 1 := hφZ hvZ
    set y₀ : Fin ((n (Fin.last q)) + c) → ℝ := append (φ v) 0
    have hy₀ : y₀ ∈ Cube ((n (Fin.last q)) + c) := append_mem_cube (mem_closedBall_zero_iff.1 (hφm hvV)) (by simp)
    have hκy₀ : κ' y₀ = append v b := by
      simp only [hκ', y₀, split_append, smul_zero, add_zero]; rw [hl hvV]
    have hsmall : ∀ i, ‖x i‖ < 1 / 2 := by
      intro i
      have e : famOf S' i ((eA i).H (x i)) = κ' y₀ := by
        rw [hκy₀, ← hlast]; exact hall i (Fin.last q)
      obtain ⟨y', hy', hz⟩ := hpre i _ ((eA i).maps (hxc i)) y₀ hy₀ e
      have hxi := hhalf i _ (hxc i) y' hy' hz
      have e2 : prodFam hn g i y' = y₀ := by
        refine hκinj ((hPF i).2.1 hy') hy₀ ?_
        rw [← hcut0 i y' hy', ← hz, e]
      have hlt : ‖y'‖ < 1 := by
        induction i using Fin.lastCases with
        | last =>
          rw [prodFam_last] at e2
          rw [(append_inj e2).1]; exact mem_ball_zero_iff.1 hφv
        | cast j =>
          rw [prodFam_castSucc] at e2
          obtain ⟨e1, e2'⟩ := append_inj e2
          obtain ⟨h1, -⟩ := spl_mem (hn := hn) hy'
          have ht : ‖(spl hn j y').1‖ < 1 := by
            have hnot : (spl hn j y').1 ∉ sphere (0 : Fin (m j) → ℝ) 1 := fun hs' => by
              have := ((hgp j).2.2 _ h1).2 hs'
              rw [e1] at this
              exact absurd (mem_sphere_zero_iff_norm.1 this) (ne_of_lt (mem_ball_zero_iff.1 hφv))
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 h1)
              fun h => hnot (mem_sphere_zero_iff_norm.2 h)
          rw [norm_spl_eq hn, e2', norm_zero, max_eq_left (norm_nonneg _)]
          exact ht
      rw [hxi, norm_smul]; norm_num; linarith
    linarith [hsmall i₀]
  -- the cut link, desuspension, recursion, damped extension and glue back
  have hE6 : ExtOff F6 := extOff_pre eA hE'
  have hEc : ExtOff (prodFam hn g) := extOff_cut hF6 hPF eN κ' hAκ hcut hfree hE6
  have hEg : ExtOff g := hPD q (n (Fin.last q)) c m g hq (by omega) hP1 hP2 hgp hgbd (extOff_prodPt hEc)
  have hSg : LDSol (FamilyClass.all q (n (Fin.last q))) g := ld m hq hmono hWm hwm g hgp hgpl hginj hEg
  have hSc := ldSol_prodFam (hn := hn) hgp hSg
  have hS6 := ldSol_glue hF6 κ' hκpl.continuousOn (fun y hy => hκball hy) hκinj hcut hout
    (fun x hx h => hfree x hx ⟨⟨0, by omega⟩, (h _).le⟩) hSc
  exact ldSol_of_pre eA hS6

end TopComb.MW.L4
