module

public import TopComb.MW.PLB.Cut
public import TopComb.MW.R2.Split

@[expose] public section

/-!
# The product configuration and the damped extension

At one fan level the fixed sheet is the last one, of dimension `s = n (Fin.last q)`; the moving
domains split as `[-1,1]^{n j} = [-1,1]^{m j} × [-1,1]^c` (`spl`). The **product configuration**
`prodFam g` of a family `g` of `q` maps into `[-1,1]^s` is `(t, u) ↦ (g j t, u)` and
`v ↦ (v, 0)`, as a family on the domains `n` in `[-1,1]^{s+c}`.

* `extOff_prodPt`: `ExtOff (prodFam g)` is the hypothesis of `PDrInjStmt` (the product domain is
  identified with `CubeSp n` by the sup-norm isometry `prodDom`).
* `ldSol_prodFam` (**damped extension**): a solution `g'` for `g` gives the solution
  `(t, u) ↦ ((1 - φ u) • g j t + φ u • g' j t, u)`, `φ u = 1 - ‖u‖`, for `prodFam g`. A common
  point with the last sheet forces `u = 0`, so `φ = 1`, and a `q`-fold point of `g'`.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

open TopComb.MW.R2 (append split split_append append_split norm_split norm_append continuous_split continuous_append)

/-! ### Reindexing coordinates -/

/-- Reindex the coordinates along `a = b`. -/
def reidx {a b : ℕ} (h : a = b) (x : Fin a → ℝ) : Fin b → ℝ := fun k => x (Fin.cast h.symm k)

theorem reidx_reidx {a b : ℕ} (h : a = b) (x : Fin a → ℝ) : reidx h.symm (reidx h x) = x := by
  subst h; rfl

theorem reidx_reidx' {a b : ℕ} (h : a = b) (x : Fin b → ℝ) : reidx h (reidx h.symm x) = x := by
  subst h; rfl

theorem norm_reidx {a b : ℕ} (h : a = b) (x : Fin a → ℝ) : ‖reidx h x‖ = ‖x‖ := by
  subst h; rfl

theorem continuous_reidx {a b : ℕ} (h : a = b) : Continuous (reidx h) := by
  subst h; exact continuous_id

variable {q c : ℕ} {n : Fin (q + 1) → ℕ} {m : Fin q → ℕ}

/-- The splitting of a moving domain. -/
def spl (hn : ∀ j, n j.castSucc = m j + c) (j : Fin q) (x : Fin (n j.castSucc) → ℝ) :
    (Fin (m j) → ℝ) × (Fin c → ℝ) :=
  split (reidx (hn j) x)

/-- Its inverse. -/
def unspl (hn : ∀ j, n j.castSucc = m j + c) (j : Fin q) (y : (Fin (m j) → ℝ) × (Fin c → ℝ)) :
    Fin (n j.castSucc) → ℝ :=
  reidx (hn j).symm (append y.1 y.2)

variable (hn : ∀ j, n j.castSucc = m j + c)

theorem spl_unspl (j : Fin q) (y : (Fin (m j) → ℝ) × (Fin c → ℝ)) : spl hn j (unspl hn j y) = y := by
  simp [spl, unspl, reidx_reidx']

theorem unspl_spl (j : Fin q) (x : Fin (n j.castSucc) → ℝ) : unspl hn j (spl hn j x) = x := by
  simp [spl, unspl, reidx_reidx]

theorem norm_spl (j : Fin q) (x : Fin (n j.castSucc) → ℝ) : ‖spl hn j x‖ = ‖x‖ := by
  simp [spl, norm_split, norm_reidx]

theorem norm_unspl (j : Fin q) (y : (Fin (m j) → ℝ) × (Fin c → ℝ)) : ‖unspl hn j y‖ = ‖y‖ := by
  rw [← norm_spl hn, spl_unspl]

theorem continuous_spl (j : Fin q) : Continuous (spl hn j) :=
  continuous_split.comp (continuous_reidx _)

theorem continuous_unspl (j : Fin q) : Continuous (unspl hn j) :=
  (continuous_reidx _).comp continuous_append

theorem norm_spl_eq (j : Fin q) (x : Fin (n j.castSucc) → ℝ) :
    ‖x‖ = max ‖(spl hn j x).1‖ ‖(spl hn j x).2‖ := by
  rw [← norm_spl hn, Prod.norm_def]

/-! ### The product configuration -/

/-- The product configuration of `g` on the domains `n`. -/
def prodFam (g : CubeFamily q (n (Fin.last q)) m) : CubeFamily (q + 1) (n (Fin.last q) + c) n :=
  fun i => Fin.lastCases (motive := fun i => (Fin (n i) → ℝ) → Fin (n (Fin.last q) + c) → ℝ)
    (fun x => append x 0) (fun j x => append (g j (spl hn j x).1) (spl hn j x).2) i

/-- The damped family. -/
def dampFam (g g' : CubeFamily q (n (Fin.last q)) m) :
    CubeFamily (q + 1) (n (Fin.last q) + c) n :=
  fun i => Fin.lastCases (motive := fun i => (Fin (n i) → ℝ) → Fin (n (Fin.last q) + c) → ℝ)
    (fun x => append x 0) (fun j x => append ((1 - (1 - ‖(spl hn j x).2‖)) • g j (spl hn j x).1 +
      (1 - ‖(spl hn j x).2‖) • g' j (spl hn j x).1) (spl hn j x).2) i

variable {hn}

@[simp] theorem prodFam_last (g : CubeFamily q (n (Fin.last q)) m) (x : Fin (n (Fin.last q)) → ℝ) :
    prodFam hn g (Fin.last q) x = append x 0 := by
  simp [prodFam]

@[simp] theorem prodFam_castSucc (g : CubeFamily q (n (Fin.last q)) m) (j : Fin q)
    (x : Fin (n j.castSucc) → ℝ) :
    prodFam hn g j.castSucc x = append (g j (spl hn j x).1) (spl hn j x).2 := by
  simp [prodFam]

@[simp] theorem dampFam_last (g g' : CubeFamily q (n (Fin.last q)) m)
    (x : Fin (n (Fin.last q)) → ℝ) : dampFam hn g g' (Fin.last q) x = append x 0 := by
  simp [dampFam]

@[simp] theorem dampFam_castSucc (g g' : CubeFamily q (n (Fin.last q)) m) (j : Fin q)
    (x : Fin (n j.castSucc) → ℝ) :
    dampFam hn g g' j.castSucc x = append ((1 - (1 - ‖(spl hn j x).2‖)) • g j (spl hn j x).1 +
      (1 - ‖(spl hn j x).2‖) • g' j (spl hn j x).1) (spl hn j x).2 := by
  simp [dampFam]

theorem prodFam_last' (g : CubeFamily q (n (Fin.last q)) m) :
    prodFam hn g (Fin.last q) = fun x => append x 0 := funext fun x => prodFam_last g x

theorem prodFam_castSucc' (g : CubeFamily q (n (Fin.last q)) m) (j : Fin q) :
    prodFam hn g j.castSucc = fun x => append (g j (spl hn j x).1) (spl hn j x).2 :=
  funext fun x => prodFam_castSucc g j x

theorem dampFam_last' (g g' : CubeFamily q (n (Fin.last q)) m) :
    dampFam hn g g' (Fin.last q) = fun x => append x 0 := funext fun x => dampFam_last g g' x

theorem dampFam_castSucc' (g g' : CubeFamily q (n (Fin.last q)) m) (j : Fin q) :
    dampFam hn g g' j.castSucc = fun x => append ((1 - (1 - ‖(spl hn j x).2‖)) •
      g j (spl hn j x).1 + (1 - ‖(spl hn j x).2‖) • g' j (spl hn j x).1) (spl hn j x).2 :=
  funext fun x => dampFam_castSucc g g' j x

theorem spl_mem {j : Fin q} {x : Fin (n j.castSucc) → ℝ} (hx : x ∈ Cube (n j.castSucc)) :
    (spl hn j x).1 ∈ Cube (m j) ∧ ‖(spl hn j x).2‖ ≤ 1 := by
  have h := mem_closedBall_zero_iff.1 hx
  rw [norm_spl_eq hn] at h
  exact ⟨mem_closedBall_zero_iff.2 (le_of_max_le_left h), le_of_max_le_right h⟩

theorem append_mem_cube {p : ℕ} {a : Fin p → ℝ} {u : Fin c → ℝ} (ha : ‖a‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    append a u ∈ Cube (p + c) := by
  rw [Cube, mem_closedBall_zero_iff, norm_append]; exact max_le ha hu

theorem append_mem_sphere_iff {p : ℕ} {a : Fin p → ℝ} {u : Fin c → ℝ} (ha : ‖a‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) : append a u ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ ‖a‖ = 1 ∨ ‖u‖ = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_append]
  constructor
  · intro h
    rcases le_total ‖a‖ ‖u‖ with h' | h'
    · right; rwa [max_eq_right h'] at h
    · left; rwa [max_eq_left h'] at h
  · rintro (h | h)
    · rw [h]; exact max_eq_left hu
    · rw [h]; exact max_eq_right ha

theorem mem_sphere_iff_spl {j : Fin q} {x : Fin (n j.castSucc) → ℝ} (hx : x ∈ Cube (n j.castSucc)) :
    x ∈ sphere (0 : Fin (n j.castSucc) → ℝ) 1 ↔
      ‖(spl hn j x).1‖ = 1 ∨ ‖(spl hn j x).2‖ = 1 := by
  obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
  rw [mem_sphere_zero_iff_norm, norm_spl_eq hn]
  have h1' := mem_closedBall_zero_iff.1 h1
  constructor
  · intro h
    rcases le_total ‖(spl hn j x).1‖ ‖(spl hn j x).2‖ with h' | h'
    · right; rwa [max_eq_right h'] at h
    · left; rwa [max_eq_left h'] at h
  · rintro (h | h)
    · rw [h]; exact max_eq_left h2
    · rw [h]; exact max_eq_right h1'

theorem isProperFamily_prodFam {g : CubeFamily q (n (Fin.last q)) m} (hg : IsProperFamily g) :
    IsProperFamily (prodFam hn g) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [prodFam_last']
      exact (continuous_append.comp (continuous_id.prodMk continuous_const)).continuousOn
    · simp only [prodFam_last]
      exact append_mem_cube (mem_closedBall_zero_iff.1 hx) (by simp)
    · simp only [prodFam_last, mem_sphere_zero_iff_norm, norm_append, norm_zero]
      rw [max_eq_left (norm_nonneg _)]
  | cast j =>
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [prodFam_castSucc']
      have hc1 : ContinuousOn (fun x => (spl hn j x).1) (Cube (n j.castSucc)) :=
        (continuous_fst.comp (continuous_spl hn j)).continuousOn
      have hc2 : ContinuousOn (fun x => (spl hn j x).2) (Cube (n j.castSucc)) :=
        (continuous_snd.comp (continuous_spl hn j)).continuousOn
      exact continuous_append.comp_continuousOn
        (((hg j).1.comp hc1 fun x hx => (spl_mem hx).1).prodMk hc2)
    · simp only [prodFam_castSucc]
      obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
      exact append_mem_cube (mem_closedBall_zero_iff.1 ((hg j).2.1 h1)) h2
    · simp only [prodFam_castSucc]
      obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
      rw [append_mem_sphere_iff (mem_closedBall_zero_iff.1 ((hg j).2.1 h1)) h2,
        mem_sphere_iff_spl (hn := hn) hx, ← mem_sphere_zero_iff_norm, ← mem_sphere_zero_iff_norm,
        (hg j).2.2 _ h1, mem_sphere_zero_iff_norm]

/-! ### The damped extension -/

/-- **Damped extension.** -/
theorem ldSol_prodFam {g : CubeFamily q (n (Fin.last q)) m} (hg : IsProperFamily g)
    (h : LDSol (FamilyClass.all q (n (Fin.last q))) g) :
    LDSol (FamilyClass.all (q + 1) (n (Fin.last q) + c)) (prodFam hn g) := by
  obtain ⟨g', hg', -, hg'b, hfree⟩ := h
  have hφ' : ∀ {u : Fin c → ℝ}, ‖u‖ ≤ 1 → (1 - ‖u‖) ∈ Icc (0 : ℝ) 1 := fun {u} hu =>
    ⟨by linarith, by linarith [norm_nonneg u]⟩
  -- the moving value
  have hval : ∀ j (t : Fin (m j) → ℝ), t ∈ Cube (m j) → ∀ l ∈ Icc (0 : ℝ) 1,
      (1 - l) • g j t + l • g' j t ∈ Cube (n (Fin.last q)) := fun j t ht l hl =>
    convex_comb_mem_closedBall hl ((hg j).2.1 ht) ((hg' j).2.1 ht)
  have hvalb : ∀ j (t : Fin (m j) → ℝ), t ∈ Cube (m j) → ∀ l ∈ Icc (0 : ℝ) 1,
      (‖(1 - l) • g j t + l • g' j t‖ = 1 ↔ ‖t‖ = 1) := fun j t ht l hl => by
    by_cases hts : t ∈ sphere (0 : Fin (m j) → ℝ) 1
    · have e1 : ‖g j t‖ = 1 := mem_sphere_zero_iff_norm.1 (((hg j).2.2 _ ht).2 hts)
      rw [hg'b j hts, ← add_smul, sub_add_cancel, one_smul, e1, mem_sphere_zero_iff_norm.1 hts]
    · have hb := convex_comb_mem_ball hl (mem_ball_of_proper (hg j) ht hts)
        (mem_ball_of_proper (hg' j) ht hts)
      rw [mem_ball_zero_iff] at hb
      rw [mem_sphere_zero_iff_norm] at hts
      exact ⟨fun e => absurd e (ne_of_lt hb), fun e => absurd e hts⟩
  refine ⟨dampFam hn g g', fun i => ?_, trivial, fun i => ?_, fun x hx => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [dampFam_last']
        exact (continuous_append.comp (continuous_id.prodMk continuous_const)).continuousOn
      · simp only [dampFam_last]
        exact append_mem_cube (mem_closedBall_zero_iff.1 hx) (by simp)
      · simp only [dampFam_last, mem_sphere_zero_iff_norm, norm_append, norm_zero]
        rw [max_eq_left (norm_nonneg _)]
    | cast j =>
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [dampFam_castSucc']
        have hc1 : ContinuousOn (fun x => (spl hn j x).1) (Cube (n j.castSucc)) :=
          (continuous_fst.comp (continuous_spl hn j)).continuousOn
        have hc2 : ContinuousOn (fun x => (spl hn j x).2) (Cube (n j.castSucc)) :=
          (continuous_snd.comp (continuous_spl hn j)).continuousOn
        have hl : ContinuousOn (fun x => 1 - ‖(spl hn j x).2‖) (Cube (n j.castSucc)) :=
          continuousOn_const.sub (continuous_norm.comp_continuousOn hc2)
        refine continuous_append.comp_continuousOn (ContinuousOn.prodMk ?_ hc2)
        exact ((continuousOn_const.sub hl).smul ((hg j).1.comp hc1 fun x hx => (spl_mem hx).1)).add
          (hl.smul ((hg' j).1.comp hc1 fun x hx => (spl_mem hx).1))
      · simp only [dampFam_castSucc]
        obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
        exact append_mem_cube (mem_closedBall_zero_iff.1 (hval j _ h1 _ (hφ' h2))) h2
      · simp only [dampFam_castSucc]
        obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hx
        rw [append_mem_sphere_iff (mem_closedBall_zero_iff.1 (hval j _ h1 _ (hφ' h2))) h2,
          mem_sphere_iff_spl (hn := hn) hx, hvalb j _ h1 _ (hφ' h2)]
  · induction i using Fin.lastCases with
    | last => intro x _; simp
    | cast j =>
      intro x hx
      have hxc := sphere_subset_closedBall hx
      obtain ⟨h1, h2⟩ := spl_mem (hn := hn) hxc
      simp only [dampFam_castSucc, prodFam_castSucc]
      congr 1
      rcases (mem_sphere_iff_spl (hn := hn) hxc).1 hx with e | e
      · rw [hg'b j (mem_sphere_zero_iff_norm.2 e), ← add_smul, sub_add_cancel, one_smul]
      · rw [e]; simp
  · -- `r`-fold freeness
    by_contra hall
    push Not at hall
    have hxc : ∀ i, x i ∈ Cube (n i) := mem_cube_of_mem_cubeProd hx
    have hu : ∀ j, (spl hn j (x j.castSucc)).2 = 0 := fun j => by
      have e := hall j.castSucc (Fin.last q)
      simp only [dampFam_castSucc, dampFam_last] at e
      have := congrArg (fun y => (split y).2) e
      simpa using this
    have hv : ∀ j, g' j (spl hn j (x j.castSucc)).1 = x (Fin.last q) := fun j => by
      have e := hall j.castSucc (Fin.last q)
      simp only [dampFam_castSucc, dampFam_last, hu j, norm_zero, sub_zero, sub_self,
        zero_smul, one_smul, zero_add] at e
      have := congrArg (fun y => (split y).1) e
      simpa using this
    have ht : (fun j => (spl hn j (x j.castSucc)).1) ∈ CubeProd m :=
      mem_cubeProd_of_forall fun j => (spl_mem (hxc j.castSucc)).1
    obtain ⟨i, j, hij⟩ := hfree _ ht
    exact hij (by rw [hv i, hv j])

/-! ### `ExtOff` of the product configuration is the hypothesis of `PDrInjStmt` -/

/-- The product domain of `prodPt` as `CubeSp n`. -/
def prodDom (hn : ∀ j, n j.castSucc = m j + c)
    (z : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin (n (Fin.last q)) → ℝ)) : CubeSp n :=
  fun i => Fin.lastCases (motive := fun i => Fin (n i) → ℝ) z.2
    (fun j => unspl hn j (z.1.1 j, z.1.2 j)) i

theorem norm_prodDom (z : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin (n (Fin.last q)) → ℝ)) :
    ‖prodDom hn z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simp only [prodDom, Fin.lastCases_last]; exact norm_snd_le z
    | cast j =>
      simp only [prodDom, Fin.lastCases_castSucc, norm_unspl, Prod.norm_def]
      refine max_le ((norm_le_pi_norm _ j).trans ?_) ((norm_le_pi_norm _ j).trans ?_)
      · exact (norm_fst_le z.1).trans (norm_fst_le z)
      · exact (norm_snd_le z.1).trans (norm_fst_le z)
  · have hj : ∀ j, ‖(z.1.1 j, z.1.2 j)‖ ≤ ‖prodDom hn z‖ := fun j => by
      rw [← norm_unspl hn]
      have := norm_le_pi_norm (prodDom hn z) j.castSucc
      simpa [prodDom] using this
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ?_ ?_) ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      have := hj j; rw [Prod.norm_def] at this; exact (le_max_left _ _).trans this
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      have := hj j; rw [Prod.norm_def] at this; exact (le_max_right _ _).trans this
    · have := norm_le_pi_norm (prodDom hn z) (Fin.last q)
      simpa [prodDom] using this

theorem continuous_prodDom : Continuous (prodDom (c := c) hn) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [prodDom, Fin.lastCases_last]; exact continuous_snd
  | cast j =>
    simp only [prodDom, Fin.lastCases_castSucc]
    exact (continuous_unspl hn j).comp ((((continuous_apply j).comp
      (continuous_fst.comp continuous_fst))).prodMk ((continuous_apply j).comp
        (continuous_snd.comp continuous_fst)))

theorem tup_prodFam_prodDom (g : CubeFamily q (n (Fin.last q)) m)
    (z : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin (n (Fin.last q)) → ℝ)) :
    tup (prodFam hn g) (prodDom hn z) = prodPt g z := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [tup, prodDom, prodPt]
  | cast j => simp [tup, prodDom, prodPt, spl_unspl]

/-- `ExtOff` of the product configuration gives the hypothesis of `PDrInjStmt`. -/
theorem extOff_prodPt {g : CubeFamily q (n (Fin.last q)) m} (h : ExtOff (prodFam hn g)) :
    ∃ G : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin (n (Fin.last q)) → ℝ) →
        Fin (q + 1) → Fin (n (Fin.last q) + c) → ℝ,
      ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) (OffDiag (q + 1) (n (Fin.last q) + c) (Cube (n (Fin.last q) + c))) ∧
      EqOn G (prodPt g) (sphere 0 1) := by
  obtain ⟨G, hGc, hGm, hGb⟩ := h
  have hb : ∀ z, z ∈ closedBall (0 : (CubeSp m × (Fin q → Fin c → ℝ)) × (Fin (n (Fin.last q)) → ℝ)) 1 →
      prodDom hn z ∈ CubeProd n := fun z hz => by
    rw [CubeProd, mem_closedBall_zero_iff, norm_prodDom]; exact mem_closedBall_zero_iff.1 hz
  refine ⟨fun z => G (prodDom hn z), hGc.comp continuous_prodDom.continuousOn hb,
    fun z hz => hGm (hb z hz), fun z hz => ?_⟩
  have hz' : prodDom hn z ∈ CubeProdBd n := by
    rw [CubeProdBd, mem_sphere_zero_iff_norm, norm_prodDom]; exact mem_sphere_zero_iff_norm.1 hz
  show G (prodDom hn z) = _
  rw [hGb hz', tup_prodFam_prodDom]

end TopComb.MW.L4
