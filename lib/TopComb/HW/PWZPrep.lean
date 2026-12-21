module

public import TopComb.HW.Trace
public import TopComb.Homotopy.Cube
public import TopComb.MW.R2.AgreeAlong
public import TopComb.MW.LinearFrame.ConeBall
public import TopComb.MW.LinearFrame.RelApproxBridge
public import TopComb.PLGen.C5
public import TopComb.PLTop.PolyBasic
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# The PWZ embedding step: preparation of the map

Let `W ⊆ ℝ^d` be a linear subspace and `F : [-1,1]^q → [-1,1]^d − W` a proper map that is a PL
embedding on `∂[-1,1]^q`. `TopComb.HW.exists_prep` changes `F` rel `∂`, by a homotopy in
`[-1,1]^d − W`, to a proper PL map `g` in general position whose singular set `singSet g` lies in
`closedBall 0 (3/4)` and in finitely many affine subspaces of dimension `≤ 2q - d`:

1. the collar: `collar F s = max ‖s‖ ½ · F(s / max ‖s‖ ½)` equals the cone extension of `F|∂` on
   the shell `½ ≤ ‖s‖ ≤ 1` (`TopComb.MW.LinearFrame.coneMap`), so it is PL and injective there;
2. PL approximation rel the shell (`TopComb.MW.L4.relPLApproxStmt`);
3. general position rel the shell (`TopComb.PLGen.exists_gpOn_approx_rel`).
-/

noncomputable section

open Set Metric Module Filter Topology

namespace TopComb.HW

open TopComb.MW.R2 (AgreeAlong)

variable {q d : ℕ}

/-- The target `[-1,1]^d − W`. -/
def Zs (W : Submodule ℝ (Fin d → ℝ)) : Set (Fin d → ℝ) := {y | ‖y‖ ≤ 1 ∧ y ∉ W}

/-! ### Homotopies rel `∂` -/

/-- **The straight-line homotopy** rel `∂`, if it stays in `Z`. -/
theorem agreeAlong_segment {Z : Set (Fin d → ℝ)} {A B : (Fin q → ℝ) → Fin d → ℝ}
    (hA : ContinuousOn A (Cube q)) (hB : ContinuousOn B (Cube q))
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Cube q, (1 - t) • A s + t • B s ∈ Z)
    (hbd : EqOn A B (CubeBd q)) : AgreeAlong Z A B (fun _ => A) := by
  have hG : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => (1 - p.1) • A p.2 + p.1 • B p.2)
      (Icc 0 1 ×ˢ closedBall 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact (continuous_const.sub continuous_fst).continuousOn.smul
        (hA.comp continuousOn_snd fun p hp => hp.2)
    · exact continuous_fst.continuousOn.smul (hB.comp continuousOn_snd fun p hp => hp.2)
  have h := MW.R2.AgreeAlong.of_homotopy (Z := Z)
    (G := fun t s => (1 - t) • A s + t • B s) hG fun t ht s hs => hZ t ht s hs
  refine h.congr (fun s _ => by simp) (fun s _ => by simp) fun t _ s hs => ?_
  simp only
  rw [← hbd hs]
  module

/-- Concatenation of homotopies rel `∂`. -/
theorem agreeAlong_trans {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T] {Z : Set T} {A B C : E → T}
    (h₁ : AgreeAlong Z A B (fun _ => A)) (h₂ : AgreeAlong Z B C (fun _ => B))
    (hAB : EqOn A B (sphere 0 1)) : AgreeAlong Z A C (fun _ => A) :=
  (h₁.trans h₂).congr (fun _ _ => rfl) (fun _ _ => rfl) fun t _ s hs => by
    unfold MW.R2.concat
    split_ifs
    · rfl
    · exact (hAB hs).symm

/-! ### The shell `½ ≤ ‖s‖ ≤ 1` -/

/-- The shell `½ ≤ ‖s‖ ≤ 1` of the cube. -/
def shell (q : ℕ) : Set (Fin q → ℝ) := {s | 1 / 2 ≤ ‖s‖ ∧ ‖s‖ ≤ 1}

/-- One cell of the shell: `‖s‖ ≤ 1` and `± s_j ≥ ½`. -/
def shellCell (j : Fin q) (b : Bool) : Set (Fin q → ℝ) :=
  Cube q ∩ {s | 1 / 2 ≤ MW.LinearFrame.sgn b * s j}

theorem shell_subset_cube : shell q ⊆ Cube q := fun _ hs => mem_closedBall_zero_iff.2 hs.2

theorem cubeBd_subset_shell : CubeBd q ⊆ shell q := fun s hs => by
  have := mem_sphere_zero_iff_norm.1 hs
  exact ⟨by rw [this]; norm_num, this.le⟩

theorem isConvexCell_shellCell (j : Fin q) (b : Bool) : IsConvexCell (shellCell j b) := by
  have h1 : TauCeti.IsConvexPolyhedron {s : Fin q → ℝ | 1 / 2 ≤ MW.LinearFrame.sgn b * s j} := by
    have := (isConvexPolyhedron_Ici (1 / 2 : ℝ)).preimage
      (MW.LinearFrame.sgn b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j :
        (Fin q → ℝ) →L[ℝ] ℝ).toContinuousAffineMap
    convert this using 1
    ext s
    simp
  exact ⟨(isCell_closedBall q).1.inter h1,
    (isCell_closedBall q).2.inter_right (TauCeti.IsConvexPolyhedron.isClosed h1)⟩

/-- A coordinate and a sign realizing the sup norm. -/
theorem exists_sgn_mul_eq_norm (hq : 1 ≤ q) (s : Fin q → ℝ) :
    ∃ j b, MW.LinearFrame.sgn b * s j = ‖s‖ := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => ‖s l‖₊)
  have hjn : ‖s‖ = |s j| := by
    rw [Pi.norm_def, hj]; simp
  refine ⟨j, decide (0 ≤ s j), ?_⟩
  rw [hjn]
  by_cases h0 : 0 ≤ s j
  · simp [MW.LinearFrame.sgn, h0, abs_of_nonneg h0]
  · simp [MW.LinearFrame.sgn, h0, abs_of_neg (not_le.1 h0)]

theorem sgn_mul_le_norm (s : Fin q → ℝ) (j : Fin q) (b : Bool) :
    MW.LinearFrame.sgn b * s j ≤ ‖s‖ := by
  have h := norm_le_pi_norm s j
  rw [Real.norm_eq_abs] at h
  cases b
  · simp only [MW.LinearFrame.sgn]; norm_num; linarith [neg_le_abs (s j)]
  · simp only [MW.LinearFrame.sgn]; norm_num; linarith [le_abs_self (s j)]

theorem shell_eq_iUnion (hq : 1 ≤ q) : shell q = ⋃ p : Fin q × Bool, shellCell p.1 p.2 := by
  ext s
  simp only [shell, shellCell, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, b, hjb⟩ := exists_sgn_mul_eq_norm hq s
    exact ⟨j, b, mem_closedBall_zero_iff.2 h2, by rw [hjb]; exact h1⟩
  · rintro ⟨j, b, h1, h2⟩
    exact ⟨h2.trans (sgn_mul_le_norm s j b), mem_closedBall_zero_iff.1 h1⟩

theorem isCompactPolyhedron_shell (hq : 1 ≤ q) : IsCompactPolyhedron (shell q) := by
  rw [shell_eq_iUnion hq]
  exact IsCompactPolyhedron.iUnion fun p => (isConvexCell_shellCell p.1 p.2).isCompactPolyhedron

theorem isPolyhedron_shell (hq : 1 ≤ q) : IsPolyhedron (shell q) := by
  rw [shell_eq_iUnion hq]
  exact isPolyhedron_iUnion_of_isConvexPolyhedron fun p => (isConvexCell_shellCell p.1 p.2).1

/-! ### The collar -/

/-- The collar of `F`: `max ‖s‖ ½ · F(s / max ‖s‖ ½)`, the cone extension of `F|∂` on the shell. -/
def collar (F : (Fin q → ℝ) → Fin d → ℝ) (s : Fin q → ℝ) : Fin d → ℝ :=
  max ‖s‖ (1 / 2) • F ((max ‖s‖ (1 / 2))⁻¹ • s)

theorem norm_inv_max_smul_le (s : Fin q → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖(max ‖s‖ r)⁻¹ • s‖ ≤ 1 := by
  have hm : 0 < max ‖s‖ r := lt_max_of_lt_right hr
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
  exact le_max_left _ _

section Collar

variable (W : Submodule ℝ (Fin d → ℝ)) {F : (Fin q → ℝ) → Fin d → ℝ}

theorem smul_mem_Zs {y : Fin d → ℝ} (hy : y ∈ Zs W) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    m • y ∈ Zs W := by
  refine ⟨?_, fun h => hy.2 ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hm0.le]
    calc m * ‖y‖ ≤ 1 * 1 := mul_le_mul hm1 hy.1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have := W.smul_mem m⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hm0.ne', one_smul] at this

/-- **The collar homotopy** rel `∂`, in `[-1,1]^d − W`. -/
theorem agreeAlong_collar (hFc : ContinuousOn F (Cube q)) (hFZ : MapsTo F (Cube q) (Zs W)) :
    AgreeAlong (Zs W) F (collar F) (fun _ => F) := by
  let m : ℝ × (Fin q → ℝ) → ℝ := fun p => max ‖p.2‖ (1 - p.1 / 2)
  have hm : Continuous m := by fun_prop
  have hmpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin q → ℝ) 1, 1 / 2 ≤ m p := fun p hp =>
    le_max_of_le_right (by linarith [hp.1.2])
  have hmle : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin q → ℝ) 1, m p ≤ 1 := fun p hp =>
    max_le (mem_closedBall_zero_iff.1 hp.2) (by linarith [hp.1.1])
  have hin : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin q → ℝ) 1,
      (m p)⁻¹ • p.2 ∈ Cube q := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_inv_max_smul_le p.2 (by linarith [hp.1.2]))
  have hG : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => m p • F ((m p)⁻¹ • p.2))
      (Icc 0 1 ×ˢ closedBall 0 1) := by
    refine hm.continuousOn.smul (hFc.comp ?_ hin)
    exact (hm.continuousOn.inv₀ fun p hp => by linarith [hmpos p hp]).smul continuousOn_snd
  have h := MW.R2.AgreeAlong.of_homotopy (Z := Zs W)
    (G := fun t s => m (t, s) • F ((m (t, s))⁻¹ • s)) hG fun t ht s hs =>
      smul_mem_Zs W (hFZ (hin (t, s) ⟨ht, hs⟩)) (by linarith [hmpos (t, s) ⟨ht, hs⟩])
        (hmle (t, s) ⟨ht, hs⟩)
  refine h.congr (fun s hs => ?_) (fun s _ => ?_) fun t ht s hs => ?_
  · have : m (0, s) = 1 := by
      simp only [m]; norm_num; exact mem_closedBall_zero_iff.1 hs
    simp only [this, inv_one, one_smul]
  · simp only [collar, m]
    norm_num
  · have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
    have : m (t, s) = 1 := by
      simp only [m, hs1]
      exact max_eq_left (by linarith [ht.1])
    simp only [this, inv_one, one_smul]

omit W in
theorem continuousOn_collar (hFc : ContinuousOn F (Cube q)) : ContinuousOn (collar F) (Cube q) := by
  have hin : ∀ s ∈ Cube q, (max ‖s‖ (1 / 2))⁻¹ • s ∈ Cube q := fun s _ =>
    mem_closedBall_zero_iff.2 (norm_inv_max_smul_le s (by norm_num))
  refine (by fun_prop : Continuous fun s : Fin q → ℝ => max ‖s‖ (1 / 2)).continuousOn.smul
    (hFc.comp ?_ hin)
  exact ((by fun_prop : Continuous fun s : Fin q → ℝ => max ‖s‖ (1 / 2)).continuousOn.inv₀
    fun s _ => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul continuousOn_id

theorem mapsTo_collar (hFZ : MapsTo F (Cube q) (Zs W)) :
    MapsTo (collar F) (Cube q) (Zs W) := fun s hs =>
  smul_mem_Zs W (hFZ (mem_closedBall_zero_iff.2 (norm_inv_max_smul_le s (by norm_num))))
    (lt_max_of_lt_right (by norm_num)) (max_le (mem_closedBall_zero_iff.1 hs) (by norm_num))

theorem norm_collar_le_half (hFZ : MapsTo F (Cube q) (Zs W)) {s : Fin q → ℝ}
    (hs : ‖s‖ ≤ 1 / 2) : ‖collar F s‖ ≤ 1 / 2 := by
  have hm : max ‖s‖ (1 / 2) = 1 / 2 := max_eq_right hs
  have hm0 : 0 < max ‖s‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hin : (max ‖s‖ (1 / 2))⁻¹ • s ∈ Cube q :=
    mem_closedBall_zero_iff.2 (norm_inv_max_smul_le s (by norm_num))
  have h1 := (hFZ hin).1
  rw [collar, norm_smul, Real.norm_of_nonneg hm0.le]
  calc max ‖s‖ (1 / 2) * ‖F ((max ‖s‖ (1 / 2))⁻¹ • s)‖ ≤ max ‖s‖ (1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left h1 hm0.le
    _ = 1 / 2 := by rw [hm, mul_one]

omit W in
theorem norm_collar_of_mem_shell (hFp : ∀ s ∈ Cube q, ‖F s‖ = 1 ↔ s ∈ CubeBd q)
    {s : Fin q → ℝ} (hs : s ∈ shell q) : ‖collar F s‖ = ‖s‖ := by
  have hm : max ‖s‖ (1 / 2) = ‖s‖ := max_eq_left hs.1
  have hpos : 0 < ‖s‖ := by linarith [hs.1]
  have hu : ‖‖s‖⁻¹ • s‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hF1 : ‖F (‖s‖⁻¹ • s)‖ = 1 :=
    (hFp _ (mem_closedBall_zero_iff.2 hu.le)).2 (mem_sphere_zero_iff_norm.2 hu)
  rw [collar, hm, norm_smul, norm_norm, hF1, mul_one]

theorem collar_proper (hFZ : MapsTo F (Cube q) (Zs W))
    (hFp : ∀ s ∈ Cube q, ‖F s‖ = 1 ↔ s ∈ CubeBd q) (s : Fin q → ℝ) (hs : s ∈ Cube q) :
    ‖collar F s‖ = 1 ↔ s ∈ CubeBd q := by
  rw [mem_sphere_zero_iff_norm]
  by_cases hsh : 1 / 2 ≤ ‖s‖
  · rw [norm_collar_of_mem_shell hFp ⟨hsh, mem_closedBall_zero_iff.1 hs⟩]
  · push Not at hsh
    have := norm_collar_le_half W hFZ hsh.le
    constructor <;> intro h <;> linarith

omit W in
theorem collar_eq_of_norm_eq_one {s : Fin q → ℝ} (hs : s ∈ CubeBd q) : collar F s = F s := by
  have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
  have : max ‖s‖ (1 / 2) = 1 := by rw [hs1]; norm_num
  rw [collar, this, inv_one, one_smul, one_smul]

omit W in
theorem collar_eq_coneMap {s : Fin q → ℝ} (hs : 1 / 2 ≤ ‖s‖) :
    collar F s = MW.LinearFrame.coneMap 0 F s := by
  have hm : max ‖s‖ (1 / 2) = ‖s‖ := max_eq_left hs
  simp only [collar, hm, MW.LinearFrame.coneMap, AffineMap.lineMap_apply_module]
  simp

omit W in
theorem injOn_collar_shell (hFp : ∀ s ∈ Cube q, ‖F s‖ = 1 ↔ s ∈ CubeBd q)
    (hFi : InjOn F (CubeBd q)) : InjOn (collar F) (shell q) := by
  intro s hs s' hs' h
  have hn : ‖s‖ = ‖s'‖ := by
    rw [← norm_collar_of_mem_shell hFp hs, ← norm_collar_of_mem_shell hFp hs', h]
  have hpos : 0 < ‖s‖ := by linarith [hs.1]
  have hu : ‖s‖⁻¹ • s ∈ CubeBd q := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hu' : ‖s‖⁻¹ • s' ∈ CubeBd q := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, hn,
      inv_mul_cancel₀ (hn ▸ hpos.ne')]
  have hm : max ‖s‖ (1 / 2) = ‖s‖ := max_eq_left hs.1
  have hm' : max ‖s'‖ (1 / 2) = ‖s'‖ := max_eq_left hs'.1
  rw [collar, collar, hm, hm', ← hn] at h
  have h2 := hFi hu hu' (smul_right_injective _ hpos.ne' h)
  exact smul_right_injective _ (inv_ne_zero hpos.ne') h2

omit W in
theorem isPiecewiseAffineOn_collar_shell (hq : 1 ≤ q)
    (hFpl : TauCeti.IsPiecewiseAffineOn F (CubeBd q)) :
    TauCeti.IsPiecewiseAffineOn (collar F) (shell q) :=
  ((MW.LinearFrame.isPiecewiseAffineOn_coneMap hq 0 hFpl).mono shell_subset_cube).congr
    fun _ hs => collar_eq_coneMap hs.1

end Collar

/-! ### The singular set -/

/-- The singular set of `g` on the cube: points with a second preimage. -/
def singSet (g : (Fin q → ℝ) → Fin d → ℝ) : Set (Fin q → ℝ) :=
  {s | s ∈ Cube q ∧ ∃ s' ∈ Cube q, s' ≠ s ∧ g s' = g s}

/-- **The singular set of a map in general position** has dimension `≤ 2q - d`. -/
theorem dimLE_singSet {g : (Fin q → ℝ) → Fin d → ℝ}
    (hg : GPOn (fun _ : Unit => Cube q) (fun _ => q) g univ) :
    DimLE (singSet g) (2 * q - d) := by
  let π : (Fin 2 → Fin q → ℝ) →ᵃ[ℝ] (Fin q → ℝ) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin q → ℝ) 0).toAffineMap
  have hsub : singSet g ⊆ π '' multiSet (fun _ : Unit => Cube q) g univ (fun _ : Fin 2 => ()) := by
    rintro s ⟨hs, s', hs', hne, hgs⟩
    refine ⟨![s, s'], ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩, rfl⟩
    · fin_cases j
      · exact ⟨hs, mem_univ _⟩
      · exact ⟨hs', mem_univ _⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij (by simpa using hne.symm)
      · exact absurd hij (by simpa using hne)
      · rfl
    · fin_cases i <;> fin_cases j <;> simp [hgs]
  refine ((hg 2 _ le_rfl).image π).mono hsub ?_
  simp only [Fin.sum_univ_two]
  push_cast
  linarith

/-! ### The preparation -/

/-- **Preparation of the map.** A proper map `F : [-1,1]^q → [-1,1]^d − W` (`1 ≤ q`), a PL
embedding on `∂`, is homotopic rel `∂` in `[-1,1]^d − W` to a proper PL map `g` whose singular set
lies in `closedBall 0 (3/4)` and has dimension `≤ 2q - d`. -/
theorem exists_prep (W : Submodule ℝ (Fin d → ℝ)) (hq : 1 ≤ q) {F : (Fin q → ℝ) → Fin d → ℝ}
    (hFc : ContinuousOn F (Cube q)) (hFZ : MapsTo F (Cube q) (Zs W))
    (hFp : ∀ s ∈ Cube q, ‖F s‖ = 1 ↔ s ∈ CubeBd q)
    (hFpl : TauCeti.IsPiecewiseAffineOn F (CubeBd q)) (hFi : InjOn F (CubeBd q)) :
    ∃ g : (Fin q → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn g (Cube q) ∧
      EqOn g F (CubeBd q) ∧ MapsTo g (Cube q) (Zs W) ∧
      (∀ s ∈ Cube q, ‖g s‖ = 1 ↔ s ∈ CubeBd q) ∧
      singSet g ⊆ closedBall 0 (3 / 4) ∧ DimLE (singSet g) (2 * q - d) ∧
      AgreeAlong (Zs W) F g (fun _ => F) := by
  have hF₀c := continuousOn_collar hFc
  have hF₀Z := mapsTo_collar W hFZ
  have hF₀sh := isPiecewiseAffineOn_collar_shell hq hFpl
  have hF₀i := injOn_collar_shell hFp hFi
  have hF₀bd : EqOn (collar F) F (CubeBd q) := fun s hs => collar_eq_of_norm_eq_one hs
  have hhalf := fun {s : Fin q → ℝ} (hs : ‖s‖ ≤ 1 / 2) => norm_collar_le_half W hFZ hs
  have hnsh := fun {s : Fin q → ℝ} (hs : s ∈ shell q) => norm_collar_of_mem_shell hFp hs
  have hprop := collar_proper W hFZ hFp
  set F₀ := collar F with hF₀
  -- a margin `δ` from `W`
  have hWc : IsClosed (W : Set (Fin d → ℝ)) := W.isClosed_of_finiteDimensional
  obtain ⟨δ, hδ, hδW⟩ := ((isCompact_closedBall (0 : Fin q → ℝ) 1).image_of_continuousOn
    hF₀c).exists_thickening_subset_open hWc.isOpen_compl
      (by rintro _ ⟨s, hs, rfl⟩; exact (hF₀Z hs).2)
  set ε := min (δ / 2) (1 / 8) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  -- PL approximation rel the shell
  have hmapsSh : MapsTo F₀ (Cube q \ shell q) (ball 0 1) := by
    rintro s ⟨hs, hsh⟩
    have hlt : ‖s‖ < 1 / 2 := by
      by_contra h
      exact hsh ⟨not_lt.1 h, mem_closedBall_zero_iff.1 hs⟩
    exact mem_ball_zero_iff.2 ((hhalf hlt.le).trans_lt (by norm_num))
  obtain ⟨g₁, hg₁, hg₁e, -, hg₁d⟩ := MW.L4.relPLApproxStmt q d (shell q)
    (isCompactPolyhedron_shell hq) shell_subset_cube F₀ hF₀c hF₀sh hmapsSh ε hε0
  -- general position rel the shell
  have hpoly : ∀ _ : Unit, IsPolytopeLE (Cube q) q := fun _ =>
    ⟨(isCell_closedBall q).1, (isCell_closedBall q).2,
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le⟩
  have hU : (⋃ i : Unit, (fun _ : Unit => Cube q) i) = Cube q := iUnion_const _
  have hgp₁ : GPOn (fun _ : Unit => Cube q) (fun _ => q) g₁ (shell q) := by
    intro m k hm
    refine (dimLE_empty _).mono (fun z hz => ?_) le_rfl
    obtain ⟨hzm, hzi, hzg⟩ := hz
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    refine h01 (hzi (hF₀i (hzm _).2 (hzm _).2 ?_))
    rw [← hg₁e (hzm _).2, ← hg₁e (hzm _).2]
    exact hzg _ _
  have hinj₁ : IsPieceInjOn g₁ (shell q) := by
    refine ⟨1, fun _ => Cube q, fun _ => (isCell_closedBall q).1,
      fun s hs => mem_iUnion.2 ⟨0, shell_subset_cube hs⟩, fun _ => ?_⟩
    refine (hF₀i.mono inter_subset_left).congr ?_
    exact fun s hs => (hg₁e hs.1).symm
  obtain ⟨g, hg, hge, hgd, hggp⟩ := PLGen.exists_gpOn_approx_rel d q Unit (fun _ => Cube q)
    (fun _ => q) hpoly g₁ (by rw [hU]; exact hg₁) (shell q) (isPolyhedron_shell hq) hgp₁ hinj₁ ε hε0
  rw [hU] at hg hgd
  -- the estimates
  have hgF₀ : ∀ s ∈ Cube q, ‖g s - F₀ s‖ < 2 * ε := fun s hs => by
    have h1 := hgd s hs
    have h2 := hg₁d s hs
    rw [dist_eq_norm] at h1
    calc ‖g s - F₀ s‖ = ‖(g s - g₁ s) + (g₁ s - F₀ s)‖ := by congr 1; abel
      _ ≤ ‖g s - g₁ s‖ + ‖g₁ s - F₀ s‖ := norm_add_le _ _
      _ < ε + ε := add_lt_add h1 h2
      _ = 2 * ε := by ring
  have h2ε : 2 * ε ≤ δ := by have := min_le_left (δ / 2) (1 / 8 : ℝ); linarith
  have h2ε' : 2 * ε ≤ 1 / 4 := by have := min_le_right (δ / 2) (1 / 8 : ℝ); linarith
  have hgsh : EqOn g F₀ (shell q) := fun s hs => (hge hs).trans (hg₁e hs)
  have hgin : ∀ s ∈ Cube q, s ∉ shell q → ‖g s‖ < 3 / 4 := fun s hs hsh => by
    have hlt : ‖s‖ < 1 / 2 := by
      by_contra h
      exact hsh ⟨not_lt.1 h, mem_closedBall_zero_iff.1 hs⟩
    have := hhalf hlt.le
    have h3 := hgF₀ s hs
    calc ‖g s‖ = ‖F₀ s + (g s - F₀ s)‖ := by congr 1; abel
      _ ≤ ‖F₀ s‖ + ‖g s - F₀ s‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 4 := by linarith
      _ = 3 / 4 := by norm_num
  -- points near `F₀ s` miss `W`
  have hnearW : ∀ s ∈ Cube q, ∀ y : Fin d → ℝ, ‖y - F₀ s‖ < δ → y ∉ W := fun s hs y hy hyW =>
    hδW (Metric.mem_thickening_iff.2 ⟨F₀ s, ⟨s, hs, rfl⟩, by rwa [dist_eq_norm]⟩) hyW
  have hgZ : MapsTo g (Cube q) (Zs W) := fun s hs => by
    refine ⟨?_, hnearW s hs _ ((hgF₀ s hs).trans_le h2ε)⟩
    by_cases hsh : s ∈ shell q
    · rw [hgsh hsh]; exact (hF₀Z hs).1
    · exact (hgin s hs hsh).le.trans (by norm_num)
  refine ⟨g, hg, fun s hs => (hgsh (cubeBd_subset_shell hs)).trans (hF₀bd hs), hgZ,
    fun s hs => ?_, ?_, ?_, ?_⟩
  · -- properness
    by_cases hsh : s ∈ shell q
    · rw [hgsh hsh]; exact hprop s hs
    · have h1 := hgin s hs hsh
      refine ⟨fun h => by linarith, fun h => absurd (cubeBd_subset_shell h) hsh⟩
  · -- the singular set is inside `closedBall 0 (3/4)`
    rintro s ⟨hs, s', hs', hne, hgs⟩
    rw [mem_closedBall_zero_iff]
    by_cases hsh : s ∈ shell q
    · by_cases hsh' : s' ∈ shell q
      · exact absurd (hF₀i hsh' hsh (by rw [← hgsh hsh, ← hgsh hsh']; exact hgs)) hne
      · have h1 := hgin s' hs' hsh'
        rw [hgs, hgsh hsh, hnsh hsh] at h1
        exact h1.le
    · have : ‖s‖ < 1 / 2 := by
        by_contra h
        exact hsh ⟨not_lt.1 h, mem_closedBall_zero_iff.1 hs⟩
      linarith
  · exact dimLE_singSet hggp
  · -- the homotopy
    refine agreeAlong_trans (agreeAlong_collar W hFc hFZ) ?_ (fun s hs => (hF₀bd hs).symm)
    refine agreeAlong_segment hF₀c hg.continuousOn (fun t ht s hs => ?_)
      (fun s hs => (hgsh (cubeBd_subset_shell hs)).symm)
    refine ⟨?_, hnearW s hs _ ?_⟩
    · have h1 := (hF₀Z hs).1
      have h2 := (hgZ hs).1
      calc ‖(1 - t) • F₀ s + t • g s‖ ≤ ‖(1 - t) • F₀ s‖ + ‖t • g s‖ := norm_add_le _ _
        _ = (1 - t) * ‖F₀ s‖ + t * ‖g s‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * 1 + t * 1 := by
          gcongr
          · linarith [ht.2]
          · exact ht.1
        _ = 1 := by ring
    · have : (1 - t) • F₀ s + t • g s - F₀ s = t • (g s - F₀ s) := by module
      rw [this, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖g s - F₀ s‖ ≤ 1 * ‖g s - F₀ s‖ := by gcongr; exact ht.2
        _ < δ := by linarith [hgF₀ s hs]

end TopComb.HW
