module

public import TopComb.MW.PLB.Collar

@[expose] public section

/-!
# Cut link and glue back (two steps of the fan, with the annulus theorem `AnnulusStmt`)

A family `F` is in **standard cut form** with respect to a family `Fc` and an embedding
`κ' : [-1,1]^d → int [-1,1]^d` (the ambient cut-down ball `N = κ'([-1,1]^d)`) when on the half
cubes `F i (x/2) = κ' (Fc i x)`, and `F` maps nothing else into `N`. The annulus theorem
(`AnnulusStmt`) puts the configuration of the fan step into this form (domains `Nᵢ` to the half
cubes, via `DomIso`).

* `DomIso`, `famPre`: reparametrizing the domains by homeomorphisms of cubes; proper
  families, `ExtOff` and solutions move along (`isProperFamily_pre`, `extOff_pre`,
  `ldSol_of_pre`).
* `extOff_cut` (**cut link**): if `F` has no `r`-fold point with a coordinate outside the open half
  cubes and `F^r|∂` extends off the diagonal, so does `Fc^r|∂`. Two homotopy extensions: shrink
  the domain to the half cube, then undo the ambient chart (`A' ∘ κ' = ½ •`) and rescale.
* `ldSol_glue` (**glue back**): a solution for `Fc` inserted into the half cubes is a solution
  for `F`.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

variable {r d : ℕ} {n n' : Fin r → ℕ}

theorem mem_cubeProd_of_forall {x : CubeSp n} (h : ∀ i, x i ∈ Cube (n i)) : x ∈ CubeProd n :=
  mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    mem_closedBall_zero_iff.1 (h i))

theorem mem_cubeProdBd_of {x : CubeSp n} (h : ∀ i, x i ∈ Cube (n i)) {j : Fin r}
    (hj : x j ∈ sphere (0 : Fin (n j) → ℝ) 1) : x ∈ CubeProdBd n := by
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (mem_closedBall_zero_iff.1 (mem_cubeProd_of_forall h)) ?_
  rw [← mem_sphere_zero_iff_norm.1 hj]; exact norm_le_pi_norm x j

/-! ### Domain reparametrization -/

/-- A reparametrization of the domains: a homeomorphism of cubes for each component. -/
abbrev DomIso (n n' : Fin r → ℕ) := ∀ i, CubeIso (n i) (n' i)

/-- The reparametrized family `x ↦ F i (e i x)`. -/
def famPre (F : CubeFamily r d n') (e : DomIso n n') : CubeFamily r d n :=
  fun i x => F i ((e i).H x)

/-- The product of the reparametrizations. -/
def DomIso.prod (e : DomIso n n') (x : CubeSp n) : CubeSp n' := fun i => (e i).H (x i)

theorem DomIso.prod_mem (e : DomIso n n') {x : CubeSp n} (hx : x ∈ CubeProd n) :
    e.prod x ∈ CubeProd n' :=
  mem_cubeProd_of_forall fun i => (e i).maps (mem_cube_of_mem_cubeProd hx i)

theorem DomIso.prod_mem_bd (e : DomIso n n') {x : CubeSp n} (hx : x ∈ CubeProdBd n) :
    e.prod x ∈ CubeProdBd n' := by
  obtain ⟨j, hj⟩ := exists_mem_sphere_of_mem_cubeProdBd hx
  have hxc := mem_cube_of_mem_cubeProd (sphere_subset_closedBall hx)
  exact mem_cubeProdBd_of (fun i => (e i).maps (hxc i))
    (((e j).bd _ (hxc j)).2 hj)

theorem DomIso.continuousOn_prod (e : DomIso n n') : ContinuousOn e.prod (CubeProd n) :=
  continuousOn_pi.2 fun i => (e i).cont.comp ((continuous_apply i).continuousOn)
    fun _ hx => mem_cube_of_mem_cubeProd hx i

/-- The inverse reparametrization. -/
def DomIso.symm (e : DomIso n n') : DomIso n' n := fun i => (e i).symm

theorem isProperFamily_pre {F : CubeFamily r d n'} (hF : IsProperFamily F) (e : DomIso n n') :
    IsProperFamily (famPre F e) := fun i =>
  ⟨(hF i).1.comp (e i).cont (e i).maps, fun x hx => (hF i).2.1 ((e i).maps hx), fun x hx => by
    simp only [famPre]; rw [(hF i).2.2 _ ((e i).maps hx)]; exact (e i).bd x hx⟩

theorem extOff_pre {F : CubeFamily r d n'} (e : DomIso n n') (h : ExtOff F) :
    ExtOff (famPre F e) := by
  obtain ⟨G, hGc, hGm, hGb⟩ := h
  exact ⟨fun x => G (e.prod x), hGc.comp e.continuousOn_prod fun x hx => e.prod_mem hx,
    fun x hx => hGm (e.prod_mem hx), fun x hx => by
      show G (e.prod x) = _; rw [hGb (e.prod_mem_bd hx)]; rfl⟩

/-- A solution for the reparametrized family gives one for the family. -/
theorem ldSol_of_pre {F : CubeFamily r d n'} (e : DomIso n n')
    (h : LDSol (FamilyClass.all r d) (famPre F e)) : LDSol (FamilyClass.all r d) F := by
  obtain ⟨S, hS, -, hSb, hfree⟩ := h
  refine ⟨famPre S e.symm, isProperFamily_pre hS e.symm, trivial, fun i y hy => ?_, fun y hy => ?_⟩
  · have hy' : (e i).H' y ∈ sphere (0 : Fin (n i) → ℝ) 1 :=
      ((e i).bd' _ (sphere_subset_closedBall hy)).2 hy
    simp only [famPre, DomIso.symm, CubeIso.symm]
    rw [hSb i hy']
    simp only [famPre]
    rw [(e i).right (sphere_subset_closedBall hy)]
  · obtain ⟨i, j, hij⟩ := hfree _ (e.symm.prod_mem hy)
    exact ⟨i, j, hij⟩

/-! ### The cut link -/

theorem norm_smul_ge_half {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ sphere (0 : Fin m → ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 1 / 2 ≤ ‖(1 - t / 2) • x‖ := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 hx, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
  linarith [ht.2]

/-- Scaling a tuple of the cube off the diagonal by `λ ∈ (0, 1]` keeps it there. -/
theorem smul_mem_offDiag {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d (Cube d)) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) : (fun i => l • y i) ∈ OffDiag r d (Cube d) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Cube, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hl0.le]
    have := mem_closedBall_zero_iff.1 (hy.1 i)
    nlinarith [norm_nonneg (y i)]
  · obtain ⟨i, j, hij⟩ := hy.2
    exact ⟨i, j, fun h => hij (smul_right_injective _ hl0.ne' h)⟩

/-- **Cut link** (C8). -/
theorem extOff_cut {F Fc : CubeFamily r d n} (hF : IsProperFamily F) (hFc : IsProperFamily Fc)
    (A : CubeIso d d) (κ' : (Fin d → ℝ) → Fin d → ℝ)
    (hAκ : ∀ y ∈ closedBall (0 : Fin d → ℝ) (1 / 2), A.H y = κ' ((2 : ℝ) • y))
    (hcut : ∀ i, ∀ x ∈ Cube (n i), F i ((1 / 2 : ℝ) • x) = κ' (Fc i x))
    (hfree : ∀ x ∈ CubeProd n, (∃ i, 1 / 2 ≤ ‖x i‖) → ∃ i j, F i (x i) ≠ F j (x j))
    (h : ExtOff F) : ExtOff Fc := by
  obtain ⟨G, hGc, hGm, hGb⟩ := h
  have hxc : ∀ {x : CubeSp n}, x ∈ CubeProd n → ∀ i, x i ∈ Cube (n i) :=
    fun hx i => mem_cube_of_mem_cubeProd hx i
  have hhalf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E},
      x ∈ closedBall (0 : E) 1 → (1 / 2 : ℝ) • x ∈ closedBall (0 : E) 1 := fun hx => by
    rw [mem_closedBall_zero_iff, norm_smul] at *; norm_num; linarith
  -- step 1: shrink the domain to the half cube
  have hK1 : IsHtpy (fun t x => tup F ((1 - t / 2) • x)) (CubeProdBd n)
      (OffDiag r d (Cube d)) := by
    have hsm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ CubeProd n, (1 - t / 2) • x ∈ CubeProd n :=
      fun t ht x hx => by
        rw [CubeProd, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        have := mem_closedBall_zero_iff.1 hx
        nlinarith [norm_nonneg x, ht.1]
    refine ⟨continuousOn_pi.2 fun i => ?_, fun t ht x hx => ?_⟩
    · have hc : ContinuousOn (fun p : ℝ × CubeSp n => ((1 - p.1 / 2) • p.2) i)
          (Icc 0 1 ×ˢ CubeProdBd n) :=
        ((continuous_apply i).comp ((continuous_const.sub (continuous_fst.div_const _)).smul
          continuous_snd)).continuousOn
      exact (hF i).1.comp hc fun p hp => hxc (hsm _ hp.1 _ (sphere_subset_closedBall hp.2)) i
    · have hx' := hsm t ht x (sphere_subset_closedBall hx)
      refine ⟨fun i => (hF i).2.1 (hxc hx' i), ?_⟩
      obtain ⟨j, hj⟩ := exists_mem_sphere_of_mem_cubeProdBd hx
      exact hfree _ hx' ⟨j, norm_smul_ge_half hj ht⟩
  obtain ⟨G1, hG1, -, hG1b⟩ := exists_hep_closedBall (E := CubeSp n) one_pos hGc hGm hK1
    (fun x hx => by simp only [zero_div, sub_zero, one_smul]; exact (hGb hx).symm)
  -- the values of `Fc^r` on the boundary are off the diagonal
  have hFcbd : ∀ x ∈ CubeProdBd n, tup Fc x ∈ OffDiag r d (Cube d) := fun x hx => by
    have hxc' := hxc (sphere_subset_closedBall hx)
    refine ⟨fun i => (hFc i).2.1 (hxc' i), ?_⟩
    obtain ⟨j, hj⟩ := exists_mem_sphere_of_mem_cubeProdBd hx
    have hx2 : (1 / 2 : ℝ) • x ∈ CubeProd n := hhalf (sphere_subset_closedBall hx)
    obtain ⟨i, k, hik⟩ := hfree _ hx2 ⟨j, by
      have := norm_smul_ge_half hj (t := 1) ⟨zero_le_one, le_rfl⟩; norm_num at this ⊢
      simpa using this⟩
    refine ⟨i, k, fun e => hik ?_⟩
    simp only [Pi.smul_apply]
    rw [hcut i _ (hxc' i), hcut k _ (hxc' k)]
    exact congrArg κ' e
  -- step 2: undo the ambient chart: `A' (κ' v) = ½ v`
  have hAκ' : ∀ v ∈ Cube d, A.H' (κ' v) = (1 / 2 : ℝ) • v := fun v hv => by
    have h1 := hAκ ((1 / 2 : ℝ) • v) (by
      rw [mem_closedBall_zero_iff, norm_smul]; norm_num
      exact mem_closedBall_zero_iff.1 hv)
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h1
    rw [← h1]; exact A.left (hhalf hv)
  set G2 : CubeSp n → Fin r → Fin d → ℝ := fun x i => A.H' (G1 1 x i)
  have hG2c : ContinuousOn G2 (CubeProd n) :=
    continuousOn_pi.2 fun i => A.cont'.comp ((continuous_apply i).comp_continuousOn
      (hG1.continuousOn_slice ⟨zero_le_one, le_rfl⟩))
      fun x hx => ((hG1.mapsTo 1 ⟨zero_le_one, le_rfl⟩ hx).1 i)
  have hG2m : MapsTo G2 (CubeProd n) (OffDiag r d (Cube d)) := fun x hx =>
    A.symm.mapsTo_offDiag (hG1.mapsTo 1 ⟨zero_le_one, le_rfl⟩ hx)
  -- step 3: rescale `½ • Fc^r` to `Fc^r`
  have hK3 : IsHtpy (fun t x i => (1 / 2 + t / 2) • tup Fc x i) (CubeProdBd n)
      (OffDiag r d (Cube d)) := by
    refine ⟨continuousOn_pi.2 fun i => ?_, fun t ht x hx =>
      smul_mem_offDiag (hFcbd x hx) (by linarith [ht.1]) (by linarith [ht.2])⟩
    have hc : ContinuousOn (fun p : ℝ × CubeSp n => p.2 i) (Icc 0 1 ×ˢ CubeProdBd n) :=
      ((continuous_apply i).comp continuous_snd).continuousOn
    exact ((continuous_const.add (continuous_fst.div_const _)).continuousOn).smul
      ((hFc i).1.comp hc fun p hp => hxc (sphere_subset_closedBall hp.2) i)
  obtain ⟨G3, hG3, -, hG3b⟩ := exists_hep_closedBall (E := CubeSp n) one_pos hG2c hG2m hK3
    (fun x hx => by
      funext i
      have hx' := hxc (sphere_subset_closedBall hx) i
      simp only [G2, add_zero, zero_div]
      rw [hG1b 1 ⟨zero_le_one, le_rfl⟩ x hx]
      simp only [tup, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Pi.smul_apply]
      rw [hcut i _ hx', hAκ' _ ((hFc i).2.1 hx')])
  refine ⟨G3 1, hG3.continuousOn_slice ⟨zero_le_one, le_rfl⟩, hG3.mapsTo 1 ⟨zero_le_one, le_rfl⟩,
    fun x hx => ?_⟩
  rw [hG3b 1 ⟨zero_le_one, le_rfl⟩ x hx]
  funext i
  norm_num

/-! ### Glue back -/

/-- The glued family: `κ' ∘ S` (rescaled) on the half cubes, `F` outside. -/
def glueFam (F S : CubeFamily r d n) (κ' : (Fin d → ℝ) → Fin d → ℝ) : CubeFamily r d n :=
  fun i x => if ‖x‖ ≤ 1 / 2 then κ' (S i ((2 : ℝ) • x)) else F i x

/-- **Glue back** (C8). -/
theorem ldSol_glue {F Fc : CubeFamily r d n} (hF : IsProperFamily F)
    (κ' : (Fin d → ℝ) → Fin d → ℝ) (hκc : ContinuousOn κ' (Cube d))
    (hκm : MapsTo κ' (Cube d) (ball 0 1)) (hκi : InjOn κ' (Cube d))
    (hcut : ∀ i, ∀ x ∈ Cube (n i), F i ((1 / 2 : ℝ) • x) = κ' (Fc i x))
    (hout : ∀ i, ∀ x ∈ Cube (n i), F i x ∈ κ' '' Cube d → ‖x‖ ≤ 1 / 2)
    (hfree : ∀ x ∈ CubeProd n, (∀ i, 1 / 2 < ‖x i‖) → ∃ i j, F i (x i) ≠ F j (x j))
    (h : LDSol (FamilyClass.all r d) Fc) : LDSol (FamilyClass.all r d) F := by
  obtain ⟨S, hS, -, hSb, hSfree⟩ := h
  have h2 : ∀ {m : ℕ} {x : Fin m → ℝ}, ‖x‖ ≤ 1 / 2 → (2 : ℝ) • x ∈ Cube m := fun hx =>
    two_smul_mem_closedBall hx
  have hin : ∀ i (x : Fin (n i) → ℝ), ‖x‖ ≤ 1 / 2 → glueFam F S κ' i x = κ' (S i ((2 : ℝ) • x)) :=
    fun i x hx => by simp only [glueFam, hx, ↓reduceIte]
  have hout' : ∀ i (x : Fin (n i) → ℝ), 1 / 2 < ‖x‖ → glueFam F S κ' i x = F i x :=
    fun i x hx => by simp only [glueFam, not_le.2 hx, ↓reduceIte]
  -- on the collar (including radius `½`) the glued family is `F`
  have hcol : ∀ i (x : Fin (n i) → ℝ), x ∈ collar (Fin (n i) → ℝ) → glueFam F S κ' i x = F i x :=
    fun i x hx => by
      rcases eq_or_lt_of_le hx.1 with e | e
      · have hs : (2 : ℝ) • x ∈ sphere (0 : Fin (n i) → ℝ) 1 := two_smul_mem_sphere_iff.2 e.symm
        rw [hin i x e.ge, hSb i hs, ← hcut i _ (sphere_subset_closedBall hs), smul_smul]
        norm_num
      · exact hout' i x e
  have hval_in : ∀ i (x : Fin (n i) → ℝ), ‖x‖ ≤ 1 / 2 → glueFam F S κ' i x ∈ ball 0 1 :=
    fun i x hx => by rw [hin i x hx]; exact hκm ((hS i).2.1 (h2 hx))
  refine ⟨glueFam F S κ', fun i => ⟨?_, fun x hx => ?_, fun x hx => ?_⟩, trivial,
    fun i x hx => ?_, fun x hx => ?_⟩
  · rw [Cube, closedBall_eq_union_collar]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall isClosed_collar
    · exact (hκc.comp ((hS i).1.comp (continuous_const_smul (2 : ℝ)).continuousOn
        fun x hx => h2 (mem_closedBall_zero_iff.1 hx)) fun x hx =>
          (hS i).2.1 (h2 (mem_closedBall_zero_iff.1 hx))).congr
        fun x hx => hin i x (mem_closedBall_zero_iff.1 hx)
    · exact ((hF i).1.mono collar_subset_closedBall).congr fun x hx => hcol i x hx
  · rcases le_or_gt ‖x‖ (1 / 2) with e | e
    · exact ball_subset_closedBall (hval_in i x e)
    · rw [hout' i x e]; exact (hF i).2.1 hx
  · rcases le_or_gt ‖x‖ (1 / 2) with e | e
    · have hb := hval_in i x e
      rw [mem_ball_zero_iff] at hb
      constructor
      · intro hs; rw [mem_sphere_zero_iff_norm] at hs; linarith
      · intro hs; rw [mem_sphere_zero_iff_norm] at hs; linarith
    · rw [hout' i x e]; exact (hF i).2.2 x hx
  · have e : (1 : ℝ) / 2 < ‖x‖ := by rw [mem_sphere_zero_iff_norm.1 hx]; norm_num
    exact hout' i x e
  · have hxc : ∀ i, x i ∈ Cube (n i) := mem_cube_of_mem_cubeProd hx
    by_cases hall : ∀ i, ‖x i‖ ≤ 1 / 2
    · have h2x : (2 : ℝ) • x ∈ CubeProd n := mem_cubeProd_of_forall fun i => h2 (hall i)
      obtain ⟨i, j, hij⟩ := hSfree _ h2x
      refine ⟨i, j, fun e => hij ?_⟩
      rw [hin i _ (hall i), hin j _ (hall j)] at e
      exact hκi ((hS i).2.1 (h2 (hall i))) ((hS j).2.1 (h2 (hall j))) e
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      by_cases hall' : ∀ i, 1 / 2 < ‖x i‖
      · obtain ⟨i, k, hik⟩ := hfree x hx hall'
        exact ⟨i, k, by rw [hout' i _ (hall' i), hout' k _ (hall' k)]; exact hik⟩
      · push Not at hall'
        obtain ⟨i, hi⟩ := hall'
        refine ⟨i, j, fun e => ?_⟩
        rw [hin i _ hi, hout' j _ hj] at e
        have := hout j _ (hxc j) ⟨_, (hS i).2.1 (h2 hi), e⟩
        linarith

end TopComb.MW.L4
