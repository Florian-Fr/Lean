module

public import TopComb.MW.R2.Realization
public import TopComb.MW.Global.Interfaces

@[expose] public section

/-!
# The `r = 2` local theorems in the interface form of L5

`TopComb.MW.R2.localDisjunction2` and `TopComb.MW.R2.localRealization2` are stated for a pair of maps
`F₀ : [-1,1]^p → [-1,1]^d` (fixed) and `F₁ : [-1,1]^q → [-1,1]^d` (moving) on the product cube
`[-1,1]^p × [-1,1]^q`. The interface statements of L5 (`TopComb.MW.LocalDisjunctionStmt`,
`TopComb.MW.LocalRealizationStmt`) are stated for `Fin r`-indexed families on the sup-normed product
`∏ᵢ [-1,1]^{nᵢ}`. This file translates between the two for `r = 2`, in the P-fix pairing
(`TopComb.MW.FamilyClass.pfix`: component `0` is a PL embedding and stays fixed).

* `TopComb.MW.R2.mk2`: the dependent pair `(a, b) ↦ ![a, b]` on `Fin 2`, with its norm and continuity;
* `TopComb.MW.localDisjunctionStmt_pfix`, `TopComb.MW.localRealizationStmt_pfix`: the endpoints.

The translation is an isometry `(Fin p → ℝ) × (Fin q → ℝ) ≃ ∏ᵢ (Fin (n i) → ℝ)`, so balls and
spheres correspond, and for `Fin 2` "some two coordinates differ" is "the two coordinates differ".
-/

namespace TopComb.MW

open Set Metric

namespace R2

/-! ### Dependent pairs on `Fin 2` -/

section Mk2

variable {β : Fin 2 → Type*}

/-- The dependent pair `![a, b]` on `Fin 2`. -/
def mk2 (a : β 0) (b : β 1) : (i : Fin 2) → β i :=
  Fin.cons a (Fin.cons (α := fun j : Fin 1 => β j.succ) b finZeroElim)

@[simp] theorem mk2_zero (a : β 0) (b : β 1) : mk2 a b 0 = a := rfl

@[simp] theorem mk2_one (a : β 0) (b : β 1) : mk2 a b 1 = b := rfl

theorem mk2_eta (x : (i : Fin 2) → β i) : mk2 (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

theorem continuous_mk2 [∀ i, TopologicalSpace (β i)] :
    Continuous fun z : β 0 × β 1 => mk2 z.1 z.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem norm_fin_two [∀ i, SeminormedAddCommGroup (β i)] (x : (i : Fin 2) → β i) :
    ‖x‖ = max ‖x 0‖ ‖x 1‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
    fun i => ?_) (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem norm_mk2 [∀ i, SeminormedAddCommGroup (β i)] (a : β 0) (b : β 1) :
    ‖mk2 a b‖ = ‖(a, b)‖ := by
  rw [norm_fin_two, Prod.norm_def]
  rfl

end Mk2

/-! ### Translation of the vocabulary -/

variable {d : ℕ} {n : Fin 2 → ℕ}

theorem mk2_mem_cubeProd {a : Fin (n 0) → ℝ} {b : Fin (n 1) → ℝ} :
    (mk2 (β := fun i => Fin (n i) → ℝ) a b ∈ CubeProd n) ↔
      (a, b) ∈ closedBall (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 := by
  rw [CubeProd, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_mk2]

theorem mk2_mem_cubeProdBd {a : Fin (n 0) → ℝ} {b : Fin (n 1) → ℝ} :
    (mk2 (β := fun i => Fin (n i) → ℝ) a b ∈ CubeProdBd n) ↔
      (a, b) ∈ sphere (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 := by
  rw [CubeProdBd, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_mk2]

theorem mem_cubeProd_iff {x : CubeSp n} :
    x ∈ CubeProd n ↔ (x 0, x 1) ∈ closedBall (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 := by
  conv_lhs => rw [← mk2_eta x]
  exact mk2_mem_cubeProd

theorem mem_cubeProdBd_iff {x : CubeSp n} :
    x ∈ CubeProdBd n ↔ (x 0, x 1) ∈ sphere (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 := by
  conv_lhs => rw [← mk2_eta x]
  exact mk2_mem_cubeProdBd

theorem mem_offDiag_two_iff {y : Fin 2 → Fin d → ℝ} :
    y ∈ OffDiag 2 d (TopComb.Cube d) ↔ (y 0, y 1) ∈ OffDiag2 (R2.Cube d) := by
  constructor
  · rintro ⟨hy, i, j, hij⟩
    refine ⟨hy 0, hy 1, fun h => hij ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact h
    · exact h.symm
    · rfl
  · rintro ⟨h0, h1, h⟩
    refine ⟨fun i => ?_, 0, 1, h⟩
    fin_cases i
    · exact h0
    · exact h1

theorem isProperFamily_iff {F : CubeFamily 2 d n} :
    IsProperFamily F ↔ IsProperMap (F 0) ∧ IsProperMap (F 1) := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

theorem rFoldFree_iff {F : CubeFamily 2 d n} : RFoldFree F ↔ Disjoint2 (F 0) (F 1) := by
  constructor
  · intro h x hx s hs
    have hm : mk2 (β := fun i => Fin (n i) → ℝ) x s ∈ CubeProd n := by
      rw [mk2_mem_cubeProd, mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hs)
    obtain ⟨i, j, hij⟩ := h _ hm
    intro he
    apply hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact he
    · exact he.symm
    · rfl
  · intro h x hx
    rw [mem_cubeProd_iff, mem_closedBall_zero_iff, Prod.norm_def] at hx
    exact ⟨0, 1, h _ (mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hx)) _
      (mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hx))⟩

theorem whitneyRange2_of {p q : ℕ} {n : Fin 2 → ℕ} (h0 : n 0 = p) (h1 : n 1 = q)
    (hW : WhitneyRange 2 d n) : WhitneyRange2 d p q := by
  have a := hW 0
  have b := hW 1
  rw [Fin.sum_univ_two, h0, h1] at a b
  exact ⟨by omega, by omega⟩

/-- The family `![F₀, F₁]`. -/
abbrev fam2 (F₀ : (Fin (n 0) → ℝ) → Fin d → ℝ) (F₁ : (Fin (n 1) → ℝ) → Fin d → ℝ) :
    CubeFamily 2 d n :=
  mk2 (β := fun i => (Fin (n i) → ℝ) → Fin d → ℝ) F₀ F₁

/-- `(y, z) ↦ ![y, z]` for the 2-point maps. -/
abbrev vec2 (y : (Fin d → ℝ) × (Fin d → ℝ)) : Fin 2 → Fin d → ℝ :=
  mk2 (β := fun _ => Fin d → ℝ) y.1 y.2

theorem tup_fam2 (F₀ : (Fin (n 0) → ℝ) → Fin d → ℝ) (F₁ : (Fin (n 1) → ℝ) → Fin d → ℝ)
    (x : CubeSp n) : tup (fam2 F₀ F₁) x = vec2 (pair F₀ F₁ (x 0, x 1)) := by
  funext i
  fin_cases i <;> rfl

theorem vec2_eta (y : Fin 2 → Fin d → ℝ) : vec2 (y 0, y 1) = y := mk2_eta y

end R2

/-! ### The endpoints -/

open R2 in
/-- **Local disjunction for `r = 2`, interface form** (P-fix pairing). -/
theorem localDisjunctionStmt_pfix (hU : ZeemanU1Stmt) (hFr : FrInjProdStmt) (d : ℕ) :
    LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d) := by
  intro n _ _ hW hsum F hprop hPL hinj hG
  obtain ⟨G, hGc, hGm, hGb⟩ := hG
  rw [Fin.sum_univ_two, show 2 - 1 = 1 from rfl, one_mul] at hsum
  have hW2 := whitneyRange2_of rfl rfl hW
  have hpd : n 0 + 3 ≤ d := by unfold WhitneyRange2 at hW2; omega
  -- the 2-point map on the product of two cubes
  set m : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ) → CubeSp n :=
    fun z => mk2 (β := fun i => Fin (n i) → ℝ) z.1 z.2 with hm
  have hmc : Continuous m := continuous_mk2 (β := fun i => Fin (n i) → ℝ)
  have hmm : MapsTo m (closedBall 0 1) (CubeProd n) := fun z hz => mk2_mem_cubeProd.2 hz
  have hG' : ∃ G' : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ) → (Fin d → ℝ) × (Fin d → ℝ),
      ContinuousOn G' (closedBall 0 1) ∧ MapsTo G' (closedBall 0 1) (OffDiag2 (R2.Cube d)) ∧
      EqOn G' (pair (F 0) (F 1)) (sphere 0 1) := by
    refine ⟨fun z => (G (m z) 0, G (m z) 1), ?_, fun z hz => ?_, fun z hz => ?_⟩
    · have := hGc.comp hmc.continuousOn hmm
      exact ((continuous_apply 0).comp_continuousOn this).prodMk
        ((continuous_apply 1).comp_continuousOn this)
    · exact mem_offDiag_two_iff.1 (hGm (hmm hz))
    · have hb : m z ∈ CubeProdBd n := mk2_mem_cubeProdBd.2 hz
      have := hGb hb
      simp only [pair]
      rw [this]
      rfl
  obtain ⟨F₁', hF₁'p, hF₁'b, hF₁'d⟩ := localDisjunction2 hU hFr d (n 0) (n 1) hW2 hsum hpd
    (F 0) (F 1) (hprop 0) (hprop 1) (hPL 0) (hinj 0) hG'
  refine ⟨fam2 (F 0) F₁', isProperFamily_iff.2 ⟨hprop 0, hF₁'p⟩, fun i hi => ?_, fun i => ?_,
    rFoldFree_iff.2 hF₁'d⟩
  · fin_cases i
    · exact ⟨hPL 0, hinj 0⟩
    · exact absurd hi (by decide)
  · fin_cases i
    · exact fun _ _ => rfl
    · exact hF₁'b

open R2 in
/-- **Local realization for `r = 2`, interface form** (P-fix pairing). -/
theorem localRealizationStmt_pfix (hU : ZeemanU1Stmt) (hFr : FrOntoProdStmt) (d : ℕ) :
    LocalRealizationStmt 2 d (FamilyClass.pfix 2 d) := by
  intro n _ _ hW hsum hcod F₀ hprop hReg hRF Ψ hΨc hΨm hΨb
  rw [Fin.sum_univ_two, show 2 - 1 = 1 from rfl, one_mul] at hsum
  have hW2 := whitneyRange2_of rfl rfl hW
  obtain ⟨hPL, hinj⟩ := hReg 0 rfl
  set m : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ) → CubeSp n :=
    fun z => mk2 (β := fun i => Fin (n i) → ℝ) z.1 z.2 with hm
  have hmc : Continuous m := continuous_mk2 (β := fun i => Fin (n i) → ℝ)
  have hmm : MapsTo m (closedBall 0 1) (CubeProd n) := fun z hz => mk2_mem_cubeProd.2 hz
  have hΨ'c : ContinuousOn (fun z => (Ψ (m z) 0, Ψ (m z) 1)) (closedBall 0 1) := by
    have := hΨc.comp hmc.continuousOn hmm
    exact ((continuous_apply 0).comp_continuousOn this).prodMk
      ((continuous_apply 1).comp_continuousOn this)
  have hΨ'm : MapsTo (fun z => (Ψ (m z) 0, Ψ (m z) 1)) (closedBall 0 1)
      (OffDiag2 (R2.Cube d)) := fun z hz => mem_offDiag_two_iff.1 (hΨm (hmm hz))
  have hΨ'b : EqOn (fun z => (Ψ (m z) 0, Ψ (m z) 1)) (pair (F₀ 0) (F₀ 1)) (sphere 0 1) := by
    intro z hz
    have := hΨb (mk2_mem_cubeProdBd.2 hz : m z ∈ CubeProdBd n)
    simp only [pair]
    rw [this]
    rfl
  obtain ⟨F, hFc, hFt, hF0, hF1, hAg⟩ := localRealization2 hU hFr d (n 0) (n 1) hW2 hsum
    (hcod 0) (hcod 1) (F₀ 0) (F₀ 1) (hprop 0) (hprop 1) hPL hinj (rFoldFree_iff.1 hRF) _
    hΨ'c hΨ'm hΨ'b
  obtain ⟨G', hG'c, hG'm, hG'0, hG'1, hG'b⟩ := hAg
  have hx2 : ∀ x ∈ CubeProd n, (x 0, x 1) ∈ closedBall
      (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 := fun x hx => mem_cubeProd_iff.1 hx
  refine ⟨fun t => fam2 (F₀ 0) (F t), fun t x => vec2 (G' t (x 0, x 1)), fun i => ?_,
    fun t ht => ⟨isProperFamily_iff.2 ⟨hprop 0, (hFt t ht).1⟩, fun i => ?_⟩, fun i => ?_,
    rFoldFree_iff.2 hF1, ?_, fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_,
    fun x hx => ?_⟩
  · fin_cases i
    · exact (hprop 0).1.comp continuous_snd.continuousOn fun p hp => hp.2
    · exact hFc
  · fin_cases i
    · exact fun _ _ => rfl
    · exact (hFt t ht).2
  · fin_cases i
    · exact fun _ _ => rfl
    · exact hF0
  · have h1 : ContinuousOn (fun p : ℝ × CubeSp n => G' p.1 (p.2 0, p.2 1))
        (Icc 0 1 ×ˢ CubeProd n) :=
      hG'c.comp (f := fun p : ℝ × CubeSp n => (p.1, (p.2 0, p.2 1)))
        (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hp.1, hx2 _ hp.2⟩
    exact continuous_mk2.comp_continuousOn h1
  · rw [mem_offDiag_two_iff]
    exact hG'm t ht (hx2 x hx)
  · rw [tup_fam2]
    have hb : (x 0, x 1) ∈ sphere (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 :=
      mem_cubeProdBd_iff.1 hx
    show vec2 (G' t (x 0, x 1)) = _
    rw [hG'b t ht hb]
  · show vec2 (G' 0 (x 0, x 1)) = Ψ x
    rw [hG'0 (hx2 x hx)]
    have : m (x 0, x 1) = x := mk2_eta x
    simp only [this]
    exact vec2_eta (Ψ x)
  · show vec2 (G' 1 (x 0, x 1)) = _
    rw [hG'1 (hx2 x hx), tup_fam2]

end TopComb.MW
