module

public import TopComb.MW.LinearFrame.Stiefel
public import TopComb.Homotopy.Sphere
public import TauCeti.Topology.Homotopy.Extension.Ball
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# LF1, continuous form: extending frames from a sphere over the ball

The linear-frame lemma LF1 ("Stiefel extension"), proved for continuous maps first (with TauCeti's
sphere lemma; PL approximation then makes it PL).

Let `E` be a real normed space of dimension `j + 1`, `1 ≤ j`, with unit sphere `S^j` and closed
unit ball `D^{j+1}` (any norm; the library's cubes are the sup-norm case).

* `TopComb.MW.LinearFrame.exists_extension_ne_zero` (**punctured spaces**): a continuous
  `v : S^j → F − 0`, `F` of dimension `N` with `j + 1 < N`, extends over `D^{j+1}` into `F − 0`.
  The direction `v/‖v‖` is a map `S^j → S^{N−1}`, null-homotopic by TauCeti's
  `subsingleton_homotopyGroup_sphere_of_lt` (through `TopComb.nullhomotopic_sphere_of_lt`), hence
  extends (`ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`); the length extends as
  `exp` of a Tietze extension of `log ‖v‖`.
* `TopComb.MW.LinearFrame.exists_stief_extension` (**LF1, continuous**): a continuous
  `A : S^j → Stief(n, m)` with `j + m < n` extends over `D^{j+1}` into `Stief(n, m)`.

*Proof of LF1 (column compression).* Induct on `m`. Extend the first `m − 1`
columns `A′` to `Ā′` (induction). Lifting (`TopComb.MW.LinearFrame.exists_lift`) along the radial
family `t ↦ Ā′(t p)` gives `G : D → GL⁺_n` with `G p · Ā′(0) = Ā′(p)`, a trivialization over the
ball. Let `W = range Ā′(0)`, `P` a complement, `π` the projection onto `P` along `W`. The last
column `v` gives `w = G⁻¹ v` and `π w : S^j → P − 0`, `dim P = n − m + 1 > j + 1`; extend it by the
punctured case to `q̄`, extend `w` arbitrarily (Tietze) to `w̃`, correct its `P`-part to `q̄`, and
push back by `G`. The new column is independent of `Ā′(p)` because its `P`-part is `q̄ ≠ 0`.

`j = 0` (`S⁰ → D¹`, path-connectedness) is not needed (the `k = 0` case is sign bookkeeping) and
is not covered.
-/

namespace TopComb.MW.LinearFrame

open Matrix Set Metric Module

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-! ### Extensions from the sphere, unbundled -/

universe u

section Unbundle

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A null-homotopic map `S → T` (given unbundled, continuous on the unit sphere with values in
`T`) extends over the closed unit ball with values in `T`. -/
theorem exists_extension_of_nullhomotopic {M : Type*} [TopologicalSpace M] {T : Set M}
    (f : E → M) (hf : ContinuousOn f (sphere 0 1)) (hfT : MapsTo f (sphere 0 1) T)
    (hnull : (⟨hfT.restrict f _ _, hf.mapsToRestrict hfT⟩ : C(sphere (0 : E) 1, T)).Nullhomotopic) :
    ∃ F : E → M, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) T ∧
      EqOn F f (sphere 0 1) := by
  classical
  obtain ⟨G, hG⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1 hnull
  refine ⟨fun p => if h : p ∈ closedBall (0 : E) 1 then (G ⟨p, h⟩ : M) else f p, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedBall (0 : E) 1).domRestrict
        (fun p => if h : p ∈ closedBall (0 : E) 1 then (G ⟨p, h⟩ : M) else f p) =
        fun p => (G p : M) := by
      funext p
      simp [Set.domRestrict, p.2]
    rw [this]
    exact continuous_subtype_val.comp G.continuous
  · intro p hp
    simp only [hp, dite_true]
    exact (G ⟨p, hp⟩).2
  · intro p hp
    simp only [sphere_subset_closedBall hp, dite_true]
    have := hG ⟨p, hp⟩
    rw [this]
    rfl

omit [NormedSpace ℝ E] in
/-- Tietze extension from a closed set, unbundled. -/
theorem exists_continuous_extension {Y : Type*} [TopologicalSpace Y] [TietzeExtension.{u} Y]
    {s : Set E} (hs : IsClosed s) (f : E → Y) (hf : ContinuousOn f s) :
    ∃ g : E → Y, Continuous g ∧ EqOn g f s := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs ⟨s.domRestrict f, hf.domRestrict⟩
  refine ⟨g, g.continuous, fun x hx => ?_⟩
  have := DFunLike.congr_fun hg ⟨x, hx⟩
  simpa using this

end Unbundle

/-! ### Punctured spaces -/

section Punctured

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Maps from `S^j` to `F − 0` extend over the ball** when `dim F > j + 1`, `j ≥ 1`. -/
theorem exists_extension_ne_zero {j N : ℕ} (hE : finrank ℝ E = j + 1) (hF : finrank ℝ F = N)
    (hj : 1 ≤ j) (hjN : j + 1 < N) (v : E → F) (hv : ContinuousOn v (sphere 0 1))
    (hv0 : ∀ x ∈ sphere (0 : E) 1, v x ≠ 0) :
    ∃ v' : E → F, ContinuousOn v' (closedBall 0 1) ∧ (∀ x ∈ closedBall (0 : E) 1, v' x ≠ 0) ∧
      EqOn v' v (sphere 0 1) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  -- the direction map `S^j → S^{N-1}`
  set u : E → F := fun x => ‖v x‖⁻¹ • v x with hu
  have hu_c : ContinuousOn u (sphere 0 1) :=
    (hv.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (hv0 x hx)).smul hv
  have hu_m : MapsTo u (sphere 0 1) (sphere (0 : F) 1) := fun x hx => by
    simp [hu, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 x hx))]
  have hnull := TopComb.nullhomotopic_sphere_of_lt (n := j) (m := N - 1) hj (by omega) hE
    (by rw [hF]; omega) ⟨hu_m.restrict u _ _, hu_c.mapsToRestrict hu_m⟩
  obtain ⟨U, hUc, hUm, hUe⟩ := exists_extension_of_nullhomotopic u hu_c hu_m hnull
  -- the length
  have hl : ContinuousOn (fun x => Real.log ‖v x‖) (sphere (0 : E) 1) :=
    hv.norm.log fun x hx => norm_ne_zero_iff.2 (hv0 x hx)
  obtain ⟨L, hLc, hLe⟩ := exists_continuous_extension isClosed_sphere _ hl
  refine ⟨fun x => Real.exp (L x) • U x, (Real.continuous_exp.comp hLc).continuousOn.smul hUc,
    fun x hx => smul_ne_zero (Real.exp_pos _).ne' ?_, fun x hx => ?_⟩
  · have := hUm hx
    rw [mem_sphere_zero_iff_norm] at this
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  · simp only
    rw [hLe hx, hUe hx, Real.exp_log (norm_pos_iff.2 (hv0 x hx)), hu, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hv0 x hx)), one_smul]

end Punctured

/-! ### Appending a column -/

section Columns

variable {n m : ℕ}

/-- Append the column `v` to `A`. -/
def appendCol (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (v i) (fun j => A i j) j

/-- The first `m` columns. -/
def initCols (B : Matrix (Fin n) (Fin (m + 1)) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => B i j.castSucc

/-- The last column. -/
def lastCol (B : Matrix (Fin n) (Fin (m + 1)) ℝ) : Fin n → ℝ := fun i => B i (Fin.last m)

@[simp] theorem appendCol_initCols_lastCol (B : Matrix (Fin n) (Fin (m + 1)) ℝ) :
    appendCol (initCols B) (lastCol B) = B := by
  ext i j
  induction j using Fin.lastCases <;> simp [appendCol, initCols, lastCol]

theorem appendCol_mulVec (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) (c : Fin (m + 1) → ℝ) :
    appendCol A v *ᵥ c = A *ᵥ Fin.init c + c (Fin.last m) • v := by
  ext i
  simp [mulVec, dotProduct, appendCol, Fin.sum_univ_castSucc, Fin.init, mul_comm]

theorem stief_iff_ker {A : Matrix (Fin n) (Fin m) ℝ} :
    A ∈ Stief n m ↔ ∀ c, A *ᵥ c = 0 → c = 0 := by
  constructor
  · intro h c hc
    exact h (hc.trans (mulVec_zero A).symm)
  · intro h c c' hcc
    have := h (c - c') (by rw [mulVec_sub, hcc, sub_self])
    exact sub_eq_zero.1 this

/-- Appending a column keeps the columns independent iff the new column is not in the span of
the old ones. -/
theorem appendCol_mem_stief {A : Matrix (Fin n) (Fin m) ℝ} {v : Fin n → ℝ} (hA : A ∈ Stief n m)
    (hv : ∀ c, A *ᵥ c ≠ v) : appendCol A v ∈ Stief n (m + 1) := by
  rw [stief_iff_ker] at hA ⊢
  intro c hc
  rw [appendCol_mulVec] at hc
  by_cases ht : c (Fin.last m) = 0
  · rw [ht, zero_smul, add_zero] at hc
    have hi := hA _ hc
    ext j
    induction j using Fin.lastCases with
    | last => exact ht
    | cast j => exact congr_fun hi j
  · exfalso
    apply hv (-(c (Fin.last m))⁻¹ • Fin.init c)
    rw [mulVec_smul, neg_smul]
    have : A *ᵥ Fin.init c = -(c (Fin.last m) • v) := eq_neg_of_add_eq_zero_left hc
    rw [this, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem initCols_mem_stief {B : Matrix (Fin n) (Fin (m + 1)) ℝ} (hB : B ∈ Stief n (m + 1)) :
    initCols B ∈ Stief n m := by
  rw [stief_iff_ker] at hB ⊢
  intro c hc
  have h := hB (Fin.snoc c 0) (by
    rw [← appendCol_initCols_lastCol B, appendCol_mulVec]
    simp [hc])
  funext j
  simpa using congr_fun h j.castSucc

theorem lastCol_not_mem_span {B : Matrix (Fin n) (Fin (m + 1)) ℝ} (hB : B ∈ Stief n (m + 1)) :
    ∀ c, initCols B *ᵥ c ≠ lastCol B := by
  rw [stief_iff_ker] at hB
  intro c hc
  have h := hB (Fin.snoc c (-1)) (by
    rw [← appendCol_initCols_lastCol B, appendCol_mulVec]
    simp [hc])
  have := congr_fun h (Fin.last m)
  simp at this

theorem continuous_appendCol :
    Continuous fun p : Matrix (Fin n) (Fin m) ℝ × (Fin n → ℝ) => appendCol p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  induction j using Fin.lastCases with
  | last =>
    simp only [appendCol, Matrix.of_apply, Fin.lastCases_last]
    fun_prop
  | cast j => simpa [appendCol] using (continuous_fst.matrix_elem i j)

theorem continuous_initCols : Continuous (initCols (n := n) (m := m)) :=
  continuous_matrix fun i j => by simpa [initCols] using continuous_id.matrix_elem i j.castSucc

theorem continuous_lastCol : Continuous (lastCol (n := n) (m := m)) :=
  continuous_pi fun i => continuous_id.matrix_elem i (Fin.last m)

end Columns

/-! ### LF1, continuous -/

section LF1

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The trivialization over the ball: for `Ā : D → Stief` there is `G : D → GL⁺` with
`G p · Ā 0 = Ā p` (lifting along the radial family `t ↦ Ā (t p)`). -/
theorem exists_trivialization [FiniteDimensional ℝ E] {n m : ℕ}
    (A : E → Matrix (Fin n) (Fin m) ℝ) (hA : ContinuousOn A (closedBall 0 1))
    (hAS : MapsTo A (closedBall 0 1) (Stief n m)) :
    ∃ G : E → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (closedBall 0 1) ∧
      (∀ p ∈ closedBall (0 : E) 1, 0 < (G p).det) ∧
      (∀ p ∈ closedBall (0 : E) 1, G p * A 0 = A p) := by
  have hsm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : E) 1, t • p ∈ closedBall (0 : E) 1 :=
    fun t ht p hp => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have := mem_closedBall_zero_iff.1 hp
      nlinarith [ht.1, ht.2, norm_nonneg p]
  obtain ⟨G, hGc, hGd, hGm, -⟩ := exists_lift (isCompact_closedBall (0 : E) 1)
    (fun t p => A (t • p))
    (hA.comp (continuous_fst.smul continuous_snd).continuousOn fun q hq => hsm _ hq.1 _ hq.2)
    (fun t ht p hp => hAS (hsm t ht p hp))
  exact ⟨G, hGc, hGd, fun p hp => by simpa using hGm p hp⟩

/-- **LF1, continuous**: for `dim E = j + 1`, `1 ≤ j`, and `j + m < n`, every continuous
`A : S^j → Stief(n, m)` extends over the closed ball into `Stief(n, m)`. -/
theorem exists_stief_extension [FiniteDimensional ℝ E] {j : ℕ} (hE : finrank ℝ E = j + 1)
    (hj : 1 ≤ j) : ∀ (m n : ℕ), j + m < n → ∀ A : E → Matrix (Fin n) (Fin m) ℝ,
      ContinuousOn A (sphere 0 1) → MapsTo A (sphere 0 1) (Stief n m) →
      ∃ A' : E → Matrix (Fin n) (Fin m) ℝ, ContinuousOn A' (closedBall 0 1) ∧
        MapsTo A' (closedBall 0 1) (Stief n m) ∧ EqOn A' A (sphere 0 1) := by
  intro m
  induction m with
  | zero =>
    intro n _ A _ _
    refine ⟨fun _ => 0, continuousOn_const, fun p _ => ?_, fun p _ => Subsingleton.elim _ _⟩
    intro c c' _
    exact Subsingleton.elim _ _
  | succ m ih =>
    intro n hjm A hAc hAS
    -- the first `m` columns, extended
    obtain ⟨B, hBc, hBS, hBe⟩ := ih n (by omega) (fun p => initCols (A p))
      (continuous_initCols.comp_continuousOn hAc) fun p hp => initCols_mem_stief (hAS hp)
    obtain ⟨G, hGc, hGd, hGm⟩ := exists_trivialization B hBc hBS
    have hG0 : ∀ p ∈ closedBall (0 : E) 1, (G p).det ≠ 0 := fun p hp => (hGd p hp).ne'
    set A0 := B 0
    have hA0 : A0 ∈ Stief n m := hBS (mem_closedBall_self zero_le_one)
    -- the complement `P` of `W = range A0` and the projection `π` onto it
    set W : Submodule ℝ (Fin n → ℝ) := LinearMap.range A0.mulVecLin
    obtain ⟨P, hPW⟩ := Submodule.exists_isCompl W
    have hWP : IsCompl P W := hPW.symm
    set π := P.projectionOnto W hWP
    have hπW : ∀ c, π (A0 *ᵥ c) = 0 := fun c =>
      Submodule.projectionOnto_apply_right hWP ⟨A0 *ᵥ c, c, rfl⟩
    have hπP : ∀ x : P, π (x : Fin n → ℝ) = x := Submodule.projectionOnto_apply_left hWP
    have hπ_ker : ∀ x, π x = 0 → ∃ c, A0 *ᵥ c = x := fun x hx => by
      have : x ∈ LinearMap.ker π := hx
      rw [Submodule.ker_projectionOnto] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, hc⟩
    have hdimP : finrank ℝ P = n - m := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hWP
      have h2 : finrank ℝ W = m := by
        rw [LinearMap.finrank_range_of_inj (f := A0.mulVecLin) hA0]
        simp
      simp only [finrank_fin_fun] at h1
      omega
    have hπc : Continuous π := LinearMap.continuous_of_finiteDimensional _
    -- `w = G⁻¹ v` on the sphere, via the adjugate
    set v : E → Fin n → ℝ := fun p => lastCol (A p)
    set w : E → Fin n → ℝ := fun p => ((G p).det)⁻¹ • ((G p).adjugate *ᵥ v p) with hw
    have hGw : ∀ p ∈ closedBall (0 : E) 1, G p *ᵥ w p = v p := fun p hp => by
      rw [hw, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
        inv_mul_cancel₀ (hG0 p hp), one_smul]
    have hwc : ContinuousOn w (sphere 0 1) := by
      have hGs : ContinuousOn G (sphere 0 1) := hGc.mono sphere_subset_closedBall
      refine ContinuousOn.smul (f := fun p => ((G p).det)⁻¹)
        (g := fun p => (G p).adjugate *ᵥ v p) ?_ ?_
      · exact ((continuous_id.matrix_det).comp_continuousOn hGs).inv₀
          fun p hp => hG0 p (sphere_subset_closedBall hp)
      · exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
          (((continuous_id.matrix_adjugate).comp_continuousOn hGs).prodMk
            (continuous_lastCol.comp_continuousOn hAc))
    -- `π w ≠ 0` on the sphere
    have hq0 : ∀ p ∈ sphere (0 : E) 1, π (w p) ≠ 0 := by
      intro p hp h0
      obtain ⟨c, hc⟩ := hπ_ker _ h0
      apply lastCol_not_mem_span (hAS hp) c
      have hB' : B p = initCols (A p) := hBe hp
      rw [← hB', ← hGm p (sphere_subset_closedBall hp), ← mulVec_mulVec, hc,
        hGw p (sphere_subset_closedBall hp)]
    obtain ⟨q, hqc, hq0', hqe⟩ := exists_extension_ne_zero (F := P) hE hdimP hj (by omega)
      (fun p => π (w p)) (hπc.comp_continuousOn hwc) hq0
    obtain ⟨w', hw'c, hw'e⟩ := exists_continuous_extension isClosed_sphere w hwc
    -- the corrected column and the new frame
    set wb : E → Fin n → ℝ := fun p => w' p - (π (w' p) : Fin n → ℝ) + (q p : Fin n → ℝ) with hwb
    have hπwb : ∀ p, π (wb p) = q p := fun p => by
      simp [hwb, map_add, map_sub, hπP]
    refine ⟨fun p => appendCol (B p) (G p *ᵥ wb p), ?_, ?_, ?_⟩
    · refine continuous_appendCol.comp_continuousOn (hBc.prodMk ?_)
      refine (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hGc.prodMk ?_)
      refine ((hw'c.continuousOn.sub ?_).add ?_)
      · exact (continuous_subtype_val.comp (hπc.comp hw'c)).continuousOn
      · exact continuous_subtype_val.comp_continuousOn hqc
    · intro p hp
      refine appendCol_mem_stief (hBS hp) fun c hc => ?_
      rw [← hGm p hp, ← mulVec_mulVec] at hc
      have hinj : Function.Injective (G p).mulVec := Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hG0 p hp)))
      have h1 := hinj hc
      apply hq0' p hp
      rw [← hπwb p, ← h1, hπW]
    · intro p hp
      simp only
      have h1 : wb p = w p := by
        simp only [hwb]
        rw [hw'e hp, hqe hp, sub_add_cancel]
      rw [h1, hGw p (sphere_subset_closedBall hp), hBe hp]
      exact appendCol_initCols_lastCol (A p)

end LF1

end TopComb.MW.LinearFrame
