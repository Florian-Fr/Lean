module

public import TopComb.HW.PWZ
public import TopComb.MW.Main.R2
public import TopComb.MW.Main.Unknotting
public import TopComb.MW.R2.Unknot
public import TopComb.MW.PLB.Core

@[expose] public section

/-!
# The embedded `r = 2` local theorems

The `r = 2` local theorems of the library (`TopComb.MW.localDisjunctionStmt_pfix`,
`TopComb.MW.localRealizationStmt_pfix`) keep the fixed disk `F₀` a PL embedding but return a
moving map `F₁` that is only continuous. Weber's theorem needs both disks embedded
([Sk06, §8]). This file proves the two local theorems in the *embedded pairing*
`TopComb.MW.FamilyClass.emb` (every component a PL embedding), from the PWZ embedding step in the
range `3q + 3 ≤ 2d` (`TopComb.HW.PWZStdWRStmt`, an explicit
hypothesis; `HW/PWZ.lean` proves it). The range is a cap `k` on the dimensions of the disks, with
`3k + 3 ≤ 2d` (`LocalDisjunctionEmbStmt r d k`, `LocalRealizationEmbStmt r d k`).

* `TopComb.HW.exists_embed_rel`: the model step. For a proper pair `(F₀, F₁)` with `F₀` a PL
  embedding, `F₁` disjoint from `F₀` and a PL embedding on the boundary sphere, there is a
  homotopy of `F₁` rel the boundary, proper and disjoint from `F₀` at every time, ending at a PL
  embedding. Proof: straighten `F₀` by the PL unknotting `TopComb.MW.L4.ZeemanU1PLStmt`, apply
  the PWZ step in the chart, damp the homotopy radially (`TopComb.HW.damp`) so that it is proper
  at every time, and go back by the inverse chart.
* `TopComb.HW.localDisjunctionEmb`, `TopComb.HW.localRealizationEmb`: the P-fix
  theorems followed by the model step; for realization, the two homotopies are concatenated and
  "agree along" is composed (`TopComb.MW.R2.AgreeAlong.trans`).

## References

* [Sk06] A. Skopenkov, *Embedding and knotting of manifolds in Euclidean spaces*,
  arXiv:math/0604045, §8.
* [Sk17] A. Skopenkov, arXiv:1704.00143v5, Thms 1.2, 3.1.
-/

noncomputable section

open Set Metric

namespace TopComb.MW

/-- The **embedded pairing**: every component of the family is a PL embedding of its cube. -/
def FamilyClass.emb (r d : ℕ) : FamilyClass r d := fun n F =>
  ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i)) ∧ InjOn (F i) (Cube (n i))

theorem FamilyClass.hasPL_emb (r d : ℕ) : (FamilyClass.emb r d).HasPL :=
  fun _ _ hpl hinj i => ⟨hpl i, hinj i⟩

theorem FamilyClass.pfix_of_emb {r d : ℕ} {n : Fin r → ℕ} {F : CubeFamily r d n}
    (h : FamilyClass.emb r d n F) : FamilyClass.pfix r d n F := fun i _ => h i

end TopComb.MW

namespace TopComb.HW

open TopComb.MW

/-! ### Damping -/

section Damp

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The damping factor `1 − t(1 − t)(1 − ‖s‖)`. It is `1` for `t ∈ {0, 1}` and on the unit sphere,
and lies in `[3/4, 1)` at the other points of `[0,1] × closedBall 0 1`. -/
def damp (t : ℝ) (s : E) : ℝ := 1 - t * (1 - t) * (1 - ‖s‖)

theorem damp_zero (s : E) : damp 0 s = 1 := by simp [damp]

theorem damp_one (s : E) : damp 1 s = 1 := by simp [damp]

theorem damp_of_norm_eq_one {s : E} (hs : ‖s‖ = 1) (t : ℝ) : damp t s = 1 := by
  simp [damp, hs]

theorem continuous_damp : Continuous fun z : ℝ × E => damp z.1 z.2 := by
  unfold damp
  fun_prop

theorem damp_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : E} (hs : ‖s‖ ≤ 1) :
    0 < damp t s ∧ damp t s ≤ 1 := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h2 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h3 : 0 ≤ 1 - ‖s‖ := by linarith
  have h4 : 1 - ‖s‖ ≤ 1 := by linarith [norm_nonneg s]
  have h5 : t * (1 - t) * (1 - ‖s‖) ≤ 1 / 4 * 1 := mul_le_mul h2 h4 h3 (by norm_num)
  have h6 : 0 ≤ t * (1 - t) * (1 - ‖s‖) := mul_nonneg h1 h3
  unfold damp
  constructor <;> linarith

theorem damp_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {s : E} (hs : ‖s‖ < 1) : damp t s < 1 := by
  have : 0 < t * (1 - t) * (1 - ‖s‖) :=
    mul_pos (mul_pos ht.1 (by linarith [ht.2])) (by linarith)
  unfold damp
  linarith

end Damp

/-! ### Concatenation of homotopies -/

/-- Joint continuity of a concatenation of two homotopies on a closed set. -/
theorem continuousOn_pconcat_uncurry {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    {a b : ℝ → X → V} {S : Set X} (hS : IsClosed S)
    (ha : ContinuousOn (fun z : ℝ × X => a z.1 z.2) (Icc 0 1 ×ˢ S))
    (hb : ContinuousOn (fun z : ℝ × X => b z.1 z.2) (Icc 0 1 ×ˢ S))
    (hab : EqOn (a 1) (b 0) S) :
    ContinuousOn (fun z : ℝ × X => R2.pconcat a b z.1 z.2) (Icc 0 1 ×ˢ S) := by
  have hI : Icc (0 : ℝ) 1 ×ˢ S = Icc 0 (1 / 2) ×ˢ S ∪ Icc (1 / 2) 1 ×ˢ S := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hI]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hS) (isClosed_Icc.prod hS)
  · have : ContinuousOn (fun z : ℝ × X => a (2 * z.1) z.2) (Icc 0 (1 / 2) ×ˢ S) :=
      ha.comp (by fun_prop : Continuous fun z : ℝ × X => (2 * z.1, z.2)).continuousOn
        fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    refine this.congr fun z hz => ?_
    simp only [R2.pconcat, hz.1.2, ite_true]
  · have : ContinuousOn (fun z : ℝ × X => b (2 * z.1 - 1) z.2) (Icc (1 / 2) 1 ×ˢ S) :=
      hb.comp (by fun_prop : Continuous fun z : ℝ × X => (2 * z.1 - 1, z.2)).continuousOn
        fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    refine this.congr fun z hz => ?_
    rcases hz.1.1.lt_or_eq with h | h
    · simp only [R2.pconcat, not_le.2 h, ite_false]
    · simp only [R2.pconcat, ← h, le_refl, ite_true]
      norm_num
      exact hab hz.2

/-! ### The model step -/

/-- **The model step.** Let `F₀ : [-1,1]^p → [-1,1]^{p+c}` (`c ≥ 3`) be a proper PL embedding and
`F₁ : [-1,1]^q → [-1,1]^{p+c}` a proper map disjoint from `F₀` that is a PL embedding on the
boundary sphere, with `q + 3 ≤ p + c`, `p + 2q + 3 ≤ 2(p + c)` and `3q + 3 ≤ 2(p + c)`. Then
there is a homotopy `K` of
`F₁`, rel the boundary sphere and proper and disjoint from `F₀` at every time, ending at a PL
embedding. -/
theorem exists_embed_rel (hPWZ : PWZStdWRStmt) {p q c : ℕ} (hc : 3 ≤ c) (hq : q + 3 ≤ p + c)
    (hr : p + 2 * q + 3 ≤ 2 * (p + c)) (h3 : 3 * q + 3 ≤ 2 * (p + c))
    {F₀ : (Fin p → ℝ) → Fin (p + c) → ℝ} {F₁ : (Fin q → ℝ) → Fin (p + c) → ℝ}
    (hF₀ : R2.IsProperMap F₀) (hpl₀ : TauCeti.IsPiecewiseAffineOn F₀ (R2.Cube p))
    (hinj₀ : InjOn F₀ (R2.Cube p)) (hF₁ : R2.IsProperMap F₁)
    (hpl₁ : TauCeti.IsPiecewiseAffineOn F₁ (R2.CubeBd q)) (hinj₁ : InjOn F₁ (R2.CubeBd q))
    (hdisj : R2.Disjoint2 F₀ F₁) :
    ∃ K : ℝ → (Fin q → ℝ) → Fin (p + c) → ℝ,
      ContinuousOn (fun z : ℝ × (Fin q → ℝ) => K z.1 z.2) (Icc 0 1 ×ˢ R2.Cube q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, R2.IsProperMap (K t) ∧ EqOn (K t) F₁ (R2.CubeBd q) ∧
        R2.Disjoint2 F₀ (K t)) ∧
      EqOn (K 0) F₁ (R2.Cube q) ∧ TauCeti.IsPiecewiseAffineOn (K 1) (R2.Cube q) ∧
      InjOn (K 1) (R2.Cube q) := by
  obtain ⟨H, H', hHpl, hH'pl, hHm, hH'm, hHl, hHr, hHbd, hHφ⟩ :=
    L4.zeemanU1PLStmt_of_unknotBall unknotBallStmt_all' p c hc F₀ hF₀ hpl₀ hinj₀
  obtain ⟨ch, hchH, hchH'⟩ : ∃ ch : R2.Chart p c F₀, ch.H = H ∧ ch.H' = H' :=
    ⟨⟨H, H', hHpl.continuousOn, hH'pl.continuousOn, hHm, hH'm, hHl, hHr, hHbd, hHφ, hF₀.2.1⟩,
      rfl, rfl⟩
  -- the moving map in the chart
  set k := ch.model F₁ with hk
  have hkc : ContinuousOn k (R2.Cube q) := R2.Chart.continuousOn_model hF₁
  have hkZ : MapsTo k (R2.Cube q) {y | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} := fun s hs =>
    ⟨R2.Chart.norm_model_le hF₁ hs, R2.Chart.snd_model_ne_zero hF₁ hs fun x hx => hdisj x hx s hs⟩
  have hkb : ∀ s ∈ R2.Cube q, ‖k s‖ = 1 ↔ s ∈ R2.CubeBd q := fun s hs =>
    R2.Chart.norm_model_eq_one_iff hF₁ hs
  have hkpl : TauCeti.IsPiecewiseAffineOn k (R2.CubeBd q) := by
    have h1 := hHpl.comp hpl₁ fun s hs => hF₁.2.1 (sphere_subset_closedBall hs)
    refine ((L4.isPL_split univ).comp h1 (mapsTo_univ _ _)).congr fun s _ => ?_
    simp only [hk, R2.Chart.model, hchH, Function.comp]
  have hkinj : InjOn k (R2.CubeBd q) := by
    intro s hs s' hs' h
    have h' : ch.H (F₁ s) = ch.H (F₁ s') := by
      have := congrArg (fun w => R2.append w.1 w.2) h
      simpa only [hk, R2.Chart.model, R2.append_split] using this
    exact hinj₁ hs hs' (ch.injOn_H (hF₁.2.1 (sphere_subset_closedBall hs))
      (hF₁.2.1 (sphere_subset_closedBall hs')) h')
  -- the PWZ step in the chart
  obtain ⟨F', hF'pl, hF'inj, -, hF'n, hF'Z, hAg⟩ :=
    hPWZ p q c hq hr h3 k hkc hkZ hkb hkpl hkinj
  obtain ⟨G, hGc, hGZ, hG0, hG1, hGb⟩ := hAg
  -- the damped homotopy
  set Gd : ℝ → (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) := fun t s => damp t s • G t s with hGd
  have hGdc : ContinuousOn (fun z : ℝ × (Fin q → ℝ) => Gd z.1 z.2) (Icc 0 1 ×ˢ R2.Cube q) :=
    continuous_damp.continuousOn.smul hGc
  have hGd0 : ∀ s ∈ R2.Cube q, Gd 0 s = k s := fun s hs => by
    simp only [hGd, damp_zero, one_smul]; exact hG0 hs
  have hGd1 : ∀ s ∈ R2.Cube q, Gd 1 s = F' s := fun s hs => by
    simp only [hGd, damp_one, one_smul]; exact hG1 hs
  have hGdb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ R2.CubeBd q, Gd t s = k s := fun t ht s hs => by
    simp only [hGd, damp_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hs), one_smul]
    exact hGb t ht hs
  have hGdZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ R2.Cube q,
      ‖Gd t s‖ ≤ 1 ∧ (Gd t s).2 ≠ 0 ∧ (‖Gd t s‖ = 1 ↔ s ∈ R2.CubeBd q) := by
    intro t ht s hs
    have hs1 : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.1 hs
    obtain ⟨hGn, hG2⟩ := hGZ t ht hs
    obtain ⟨hd0, hd1⟩ := damp_bounds ht hs1
    have hn : ‖Gd t s‖ = damp t s * ‖G t s‖ := by
      simp only [hGd, norm_smul, Real.norm_of_nonneg hd0.le]
    refine ⟨?_, ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [hn]; nlinarith [norm_nonneg (G t s)]
    · simp only [hGd, Prod.smul_snd]
      exact smul_ne_zero hd0.ne' hG2
    · by_contra hsb
      have hlt : ‖s‖ < 1 := lt_of_le_of_ne hs1 fun e => hsb (mem_sphere_zero_iff_norm.2 e)
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0; rw [hGd0 s hs] at h; exact hsb ((hkb s hs).1 h)
      rcases ht.2.eq_or_lt with h1 | h1
      · subst h1; rw [hGd1 s hs] at h; exact hsb ((hF'n s hs).1 h)
      have := damp_lt_one ⟨h0, h1⟩ hlt
      rw [hn] at h
      nlinarith [norm_nonneg (G t s)]
    · rw [hGdb t ht s h]; exact (hkb s hs).2 h
  have hGdm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ R2.Cube q, Gd t s ∈ closedBall 0 1 := fun t ht s hs =>
    mem_closedBall_zero_iff.2 (hGdZ t ht s hs).1
  -- back to the cube
  refine ⟨fun t s => ch.back (Gd t s), ?_, fun t ht => ⟨⟨?_, fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => ?_, fun x hx s hs => ?_⟩, fun s hs => ?_, ?_, ?_⟩
  · exact R2.Chart.continuousOn_back.comp hGdc fun z hz => hGdm z.1 hz.1 z.2 hz.2
  · exact (R2.Chart.continuousOn_back.comp hGdc fun z hz => hGdm z.1 hz.1 z.2 hz.2).comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨ht, hs⟩
  · exact R2.Chart.back_mem_cube (hGdm t ht s hs)
  · rw [R2.Chart.back_mem_cubeBd_iff (hGdm t ht s hs)]
    exact (hGdZ t ht s hs).2.2
  · show ch.back (Gd t s) = F₁ s
    rw [hGdb t ht s hs]
    exact R2.Chart.back_model hF₁ (sphere_subset_closedBall hs)
  · exact R2.Chart.F₀_ne_back hx (hGdm t ht s hs) (hGdZ t ht s hs).2.1
  · show ch.back (Gd 0 s) = F₁ s
    rw [hGd0 s hs]
    exact R2.Chart.back_model hF₁ hs
  · have h1 := (L4.isPL_append univ).comp hF'pl (mapsTo_univ _ _)
    refine (hH'pl.comp h1 fun s hs => R2.append_mem_cube_iff.2
      (mem_closedBall_zero_iff.2 (hF'Z hs).1)).congr fun s hs => ?_
    show ch.back (Gd 1 s) = _
    rw [hGd1 s hs, R2.Chart.back, hchH']
    rfl
  · refine (ch.injOn_back.comp hF'inj fun s hs =>
      mem_closedBall_zero_iff.2 (hF'Z hs).1).congr fun s hs => ?_
    show ch.back (F' s) = ch.back (Gd 1 s)
    rw [hGd1 s hs]

/-! ### The `r = 2` local theorems in the embedded pairing, pair form -/

/-- **Local disjunction, `r = 2`, embedded** (pair form of `TopComb.HW.localDisjunctionEmb`): the
hypotheses of `TopComb.MW.R2.LocalDisjunction2Stmt`, with `F₁` a PL embedding on the boundary
sphere; the new map is a PL embedding. -/
theorem localDisjunction2Emb (hPWZ : PWZStdWRStmt) (d p q : ℕ) (hW : R2.WhitneyRange2 d p q)
    (hdn : d ≤ p + q) (hpd : p + 3 ≤ d) (hq3 : 3 * q + 3 ≤ 2 * d)
    (F₀ : (Fin p → ℝ) → Fin d → ℝ) (F₁ : (Fin q → ℝ) → Fin d → ℝ)
    (hF₀ : R2.IsProperMap F₀) (hF₁ : R2.IsProperMap F₁)
    (hpl₀ : TauCeti.IsPiecewiseAffineOn F₀ (R2.Cube p)) (hinj₀ : InjOn F₀ (R2.Cube p))
    (hpl₁ : TauCeti.IsPiecewiseAffineOn F₁ (R2.CubeBd q)) (hinj₁ : InjOn F₁ (R2.CubeBd q))
    (hG : ∃ G : (Fin p → ℝ) × (Fin q → ℝ) → (Fin d → ℝ) × (Fin d → ℝ),
      ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) (R2.OffDiag2 (R2.Cube d)) ∧
      EqOn G (R2.pair F₀ F₁) (sphere 0 1)) :
    ∃ F₁' : (Fin q → ℝ) → Fin d → ℝ, R2.IsProperMap F₁' ∧ EqOn F₁' F₁ (R2.CubeBd q) ∧
      R2.Disjoint2 F₀ F₁' ∧ TauCeti.IsPiecewiseAffineOn F₁' (R2.Cube q) ∧
      InjOn F₁' (R2.Cube q) := by
  obtain ⟨F₂, hF₂p, hF₂b, hF₂d⟩ := R2.localDisjunction2
    (R2.zeemanU1Stmt_of_unknotBall unknotBallStmt_all') R2.frInjProdStmt d p q hW hdn hpd
    F₀ F₁ hF₀ hF₁ hpl₀ hinj₀ hG
  obtain ⟨c, rfl⟩ : ∃ c, d = p + c := ⟨d - p, by omega⟩
  unfold R2.WhitneyRange2 at hW
  obtain ⟨K, -, hKt, -, hK1pl, hK1inj⟩ := exists_embed_rel hPWZ (by omega) (by omega)
    (by omega) (by omega) hF₀ hpl₀ hinj₀ hF₂p (hpl₁.congr hF₂b) (hinj₁.congr hF₂b.symm) hF₂d
  obtain ⟨hK1p, hK1b, hK1d⟩ := hKt 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨K 1, hK1p, hK1b.trans hF₂b, hK1d, hK1pl, hK1inj⟩

/-- **Local realization, `r = 2`, embedded** (pair form of `TopComb.HW.localRealizationEmb`): the
conclusion of `TopComb.MW.R2.LocalRealization2Stmt`, with the final map a PL embedding, when `F₁`
is a PL embedding on the boundary sphere. -/
theorem localRealization2Emb (hPWZ : PWZStdWRStmt) (d p q : ℕ) (hW : R2.WhitneyRange2 d p q)
    (hdn : d ≤ p + q + 1) (hpd : p + 3 ≤ d) (hqd : q + 3 ≤ d) (hq3 : 3 * q + 3 ≤ 2 * d)
    (F₀ : (Fin p → ℝ) → Fin d → ℝ) (F₁ : (Fin q → ℝ) → Fin d → ℝ)
    (hF₀ : R2.IsProperMap F₀) (hF₁ : R2.IsProperMap F₁)
    (hpl₀ : TauCeti.IsPiecewiseAffineOn F₀ (R2.Cube p)) (hinj₀ : InjOn F₀ (R2.Cube p))
    (hpl₁ : TauCeti.IsPiecewiseAffineOn F₁ (R2.CubeBd q)) (hinj₁ : InjOn F₁ (R2.CubeBd q))
    (hdisj : R2.Disjoint2 F₀ F₁)
    (Ψ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (hΨc : ContinuousOn Ψ (closedBall 0 1))
    (hΨm : MapsTo Ψ (closedBall 0 1) (R2.OffDiag2 (R2.Cube d)))
    (hΨb : EqOn Ψ (R2.pair F₀ F₁) (sphere 0 1)) :
    ∃ F : ℝ → (Fin q → ℝ) → Fin d → ℝ,
      ContinuousOn (fun z : ℝ × (Fin q → ℝ) => F z.1 z.2) (Icc 0 1 ×ˢ R2.Cube q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, R2.IsProperMap (F t) ∧ EqOn (F t) F₁ (R2.CubeBd q)) ∧
      EqOn (F 0) F₁ (R2.Cube q) ∧ R2.Disjoint2 F₀ (F 1) ∧
      R2.AgreeAlong (R2.OffDiag2 (R2.Cube d)) Ψ (R2.pair F₀ (F 1))
        (fun t => R2.pair F₀ (F t)) ∧
      TauCeti.IsPiecewiseAffineOn (F 1) (R2.Cube q) ∧ InjOn (F 1) (R2.Cube q) := by
  obtain ⟨F, hFc, hFt, hF0, hF1, hAg⟩ := R2.localRealization2
    (R2.zeemanU1Stmt_of_unknotBall unknotBallStmt_all') R2.frOntoProdStmt d p q hW hdn hpd hqd
    F₀ F₁ hF₀ hF₁ hpl₀ hinj₀ hdisj Ψ hΨc hΨm hΨb
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hF1p, hF1b⟩ := hFt 1 hI1
  obtain ⟨c, rfl⟩ : ∃ c, d = p + c := ⟨d - p, by omega⟩
  have hW' := hW
  unfold R2.WhitneyRange2 at hW'
  obtain ⟨K, hKc, hKt, hK0, hK1pl, hK1inj⟩ := exists_embed_rel hPWZ (by omega) (by omega)
    (by omega) (by omega) hF₀ hpl₀ hinj₀ hF1p (hpl₁.congr hF1b) (hinj₁.congr hF1b.symm) hF1
  refine ⟨R2.pconcat F K, continuousOn_pconcat_uncurry isClosed_closedBall hFc hKc
    (fun s hs => (hK0 hs).symm), fun t ht => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold R2.pconcat
    split_ifs with h
    · exact hFt (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · obtain ⟨hp, hb, -⟩ := hKt (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      exact ⟨hp, hb.trans hF1b⟩
  · rw [R2.pconcat_zero]; exact hF0
  · rw [R2.pconcat_one]; exact (hKt 1 hI1).2.2
  · have hz1 : ∀ z : (Fin p → ℝ) × (Fin q → ℝ), z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1 →
        z.1 ∈ R2.Cube p := fun z hz =>
      mem_closedBall_zero_iff.2 ((norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz))
    have hz2 : ∀ z : (Fin p → ℝ) × (Fin q → ℝ), z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1 →
        z.2 ∈ R2.Cube q := fun z hz =>
      mem_closedBall_zero_iff.2 ((norm_snd_le z).trans (mem_closedBall_zero_iff.1 hz))
    have h₂ : R2.AgreeAlong (R2.OffDiag2 (R2.Cube (p + c))) (R2.pair F₀ (F 1))
        (R2.pair F₀ (K 1)) (fun t => R2.pair F₀ (K t)) := by
      refine (R2.AgreeAlong.of_homotopy (Z := R2.OffDiag2 (R2.Cube (p + c)))
        (G := fun t => R2.pair F₀ (K t)) ?_ fun t ht z hz => ?_).congr
        (fun z hz => ?_) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      · refine ContinuousOn.prodMk ?_ ?_
        · exact hF₀.1.comp (continuous_snd.fst).continuousOn fun w hw => hz1 w.2 hw.2
        · exact hKc.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
            fun w hw => ⟨hw.1, hz2 w.2 hw.2⟩
      · exact ⟨hF₀.2.1 (hz1 z hz), (hKt t ht).1.2.1 (hz2 z hz),
          (hKt t ht).2.2 _ (hz1 z hz) _ (hz2 z hz)⟩
      · simp only [R2.pair]
        rw [hK0 (hz2 z hz)]
    have := hAg.trans h₂
    rw [← R2.comp_pconcat (R2.pair F₀) F K] at this
    rw [R2.pconcat_one]
    exact this
  · rw [R2.pconcat_one]; exact hK1pl
  · rw [R2.pconcat_one]; exact hK1inj

/-! ### Interface I2 -/

/-- **Local disjunction in the embedded pairing, for disks of dimension at most `k`**:
`TopComb.MW.LocalDisjunctionStmt r d (FamilyClass.emb r d)` for `n i ≤ k`. -/
def LocalDisjunctionEmbStmt (r d k : ℕ) : Prop :=
  ∀ n : Fin r → ℕ, (∀ i, n i ≤ k) → 2 ≤ r → Monotone n → WhitneyRange r d n →
    (r - 1) * d ≤ ∑ i, n i →
  ∀ F : CubeFamily r d n, IsProperFamily F →
    (∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) →
    (∀ i, InjOn (F i) (Cube (n i))) →
    (∃ G : CubeSp n → Fin r → Fin d → ℝ, ContinuousOn G (CubeProd n) ∧
      MapsTo G (CubeProd n) (OffDiag r d (Cube d)) ∧ EqOn G (tup F) (CubeProdBd n)) →
    ∃ F' : CubeFamily r d n, IsProperFamily F' ∧ FamilyClass.emb r d n F' ∧
      (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧ RFoldFree F'

/-- **Local realization in the embedded pairing, for disks of dimension at most `k`**:
`TopComb.MW.LocalRealizationStmt r d` for `Reg = FamilyClass.emb r d` and `n i ≤ k`, whose final
family is embedded too. -/
def LocalRealizationEmbStmt (r d k : ℕ) : Prop :=
  ∀ n : Fin r → ℕ, (∀ i, n i ≤ k) → 2 ≤ r → Monotone n → WhitneyRange r d n →
    (r - 1) * d ≤ ∑ i, n i + 1 →
    (∀ i, n i + 3 ≤ d) →
  ∀ F₀ : CubeFamily r d n, IsProperFamily F₀ → FamilyClass.emb r d n F₀ → RFoldFree F₀ →
  ∀ Ψ : CubeSp n → Fin r → Fin d → ℝ, ContinuousOn Ψ (CubeProd n) →
    MapsTo Ψ (CubeProd n) (OffDiag r d (Cube d)) → EqOn Ψ (tup F₀) (CubeProdBd n) →
    ∃ (F : ℝ → CubeFamily r d n) (G : ℝ → CubeSp n → Fin r → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (n i) → ℝ) => F p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (n i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (F t) ∧ ∀ i, EqOn (F t i) (F₀ i) (sphere 0 1)) ∧
      (∀ i, EqOn (F 0 i) (F₀ i) (Cube (n i))) ∧ RFoldFree (F 1) ∧
      ContinuousOn (fun p : ℝ × CubeSp n => G p.1 p.2) (Icc 0 1 ×ˢ CubeProd n) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (CubeProd n) (OffDiag r d (Cube d)) ∧
        EqOn (G t) (tup (F t)) (CubeProdBd n)) ∧
      EqOn (G 0) Ψ (CubeProd n) ∧ EqOn (G 1) (tup (F 1)) (CubeProd n) ∧
      FamilyClass.emb r d n (F 1)

open R2 in
/-- **Local disjunction for `r = 2` in the embedded pairing**, from the PWZ
embedding step, for disks of dimension at most `k` with `3k + 3 ≤ 2d`. -/
theorem localDisjunctionEmb (hPWZ : PWZStdWRStmt) {d k : ℕ} (hk : 3 * k + 3 ≤ 2 * d) :
    LocalDisjunctionEmbStmt 2 d k := by
  intro n hnk _ _ hW hsum F hprop hPL hinj hG
  obtain ⟨G, hGc, hGm, hGb⟩ := hG
  rw [Fin.sum_univ_two, show 2 - 1 = 1 from rfl, one_mul] at hsum
  have hW2 := whitneyRange2_of rfl rfl hW
  have hpd : n 0 + 3 ≤ d := by unfold WhitneyRange2 at hW2; omega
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
  obtain ⟨F₁', hF₁'p, hF₁'b, hF₁'d, hF₁'pl, hF₁'inj⟩ := localDisjunction2Emb hPWZ d (n 0) (n 1)
    hW2 hsum hpd (by have := hnk 1; omega) (F 0) (F 1) (hprop 0) (hprop 1) (hPL 0) (hinj 0)
    ((hPL 1).mono sphere_subset_closedBall) ((hinj 1).mono sphere_subset_closedBall) hG'
  refine ⟨fam2 (F 0) F₁', isProperFamily_iff.2 ⟨hprop 0, hF₁'p⟩, fun i => ?_, fun i => ?_,
    rFoldFree_iff.2 hF₁'d⟩
  · fin_cases i
    · exact ⟨hPL 0, hinj 0⟩
    · exact ⟨hF₁'pl, hF₁'inj⟩
  · fin_cases i
    · exact fun _ _ => rfl
    · exact hF₁'b

open R2 in
/-- **Local realization for `r = 2` in the embedded pairing**, from the PWZ
embedding step, for disks of dimension at most `k` with `3k + 3 ≤ 2d`: the final family is
embedded. -/
theorem localRealizationEmb (hPWZ : PWZStdWRStmt) {d k : ℕ} (hk : 3 * k + 3 ≤ 2 * d) :
    LocalRealizationEmbStmt 2 d k := by
  intro n hnk _ _ hW hsum hcod F₀ hprop hReg hRF Ψ hΨc hΨm hΨb
  rw [Fin.sum_univ_two, show 2 - 1 = 1 from rfl, one_mul] at hsum
  have hW2 := whitneyRange2_of rfl rfl hW
  obtain ⟨hPL, hinj⟩ := hReg 0
  obtain ⟨hPL1, hinj1⟩ := hReg 1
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
  obtain ⟨F, hFc, hFt, hF0, hF1, hAg, hFpl, hFinj⟩ := localRealization2Emb hPWZ d (n 0) (n 1)
    hW2 hsum (hcod 0) (hcod 1) (by have := hnk 1; omega) (F₀ 0) (F₀ 1) (hprop 0) (hprop 1) hPL hinj
    (hPL1.mono sphere_subset_closedBall) (hinj1.mono sphere_subset_closedBall)
    (rFoldFree_iff.1 hRF) _ hΨ'c hΨ'm hΨ'b
  obtain ⟨G', hG'c, hG'm, hG'0, hG'1, hG'b⟩ := hAg
  have hx2 : ∀ x ∈ CubeProd n, (x 0, x 1) ∈ closedBall
      (0 : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ)) 1 := fun x hx => mem_cubeProd_iff.1 hx
  refine ⟨fun t => fam2 (F₀ 0) (F t), fun t x => vec2 (G' t (x 0, x 1)), fun i => ?_,
    fun t ht => ⟨isProperFamily_iff.2 ⟨hprop 0, (hFt t ht).1⟩, fun i => ?_⟩, fun i => ?_,
    rFoldFree_iff.2 hF1, ?_, fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_,
    fun x hx => ?_, fun i => ?_⟩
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
  · fin_cases i
    · exact ⟨hPL, hinj⟩
    · exact ⟨hFpl, hFinj⟩

end TopComb.HW
