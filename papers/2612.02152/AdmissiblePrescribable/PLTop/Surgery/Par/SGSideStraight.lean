module

public import AdmissiblePrescribable.PLTop.Surgery.SGSide
public import AdmissiblePrescribable.PLTop.Surgery.Par.StraightPush
public import AdmissiblePrescribable.PLTop.Surgery.Par.GBaseStraight

@[expose] public section

/-!
# The `G`-side choices along the straight segment (C1♭ for `q = d − 2`)

`exists_gside_straight` has exactly the conclusion of `exists_gside`, with the apex
`c_G = midpoint v_X v_Y`. For it, the two-segment path `apexPath` is the straight segment
(`apexPath_midpoint`) and the path parameter is `segParam` (`pathParam_midpoint`). The local
structure comes from (N2) (`exists_straight_pushoff_margin`), and the `G`-domain base from
`GBase.exists_gbase_straight`, which needs `[β_X | v_Y − v_X]` and `[β_Y | v_Y − v_X]`
independent instead of the apex conditions.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

variable {q : ℕ}

/-- With the midpoint as apex, `apexPath` is the straight segment. -/
theorem apexPath_midpoint (a b : Fin q → ℝ) (s : ℝ) :
    apexPath a (midpoint ℝ a b) b s = AffineMap.lineMap a b s := by
  simp only [apexPath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, midpoint_eq_smul_add,
    invOf_eq_inv]
  split_ifs <;> module

/-- With the midpoint as apex, the path parameter `pathParam` is `segParam`. -/
theorem pathParam_midpoint {a b : Fin q → ℝ} (hab : a ≠ b) (w : Fin q → ℝ) :
    pathParam a (midpoint ℝ a b) b w = segParam a b w := by
  have hD : 0 < (b - a) ⬝ᵥ (b - a) := by
    have h0 : 0 ≤ (b - a) ⬝ᵥ (b - a) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h.symm)).symm hab
  have hm : (b - a) ⬝ᵥ (midpoint ℝ a b - a) = (b - a) ⬝ᵥ (b - a) / 2 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv,
      show (2⁻¹ : ℝ) • (a + b) - a = (1 / 2 : ℝ) • (b - a) by module,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [pathParam, segParam, hm, dotProduct_comm (w - a)]
  set u := (b - a) ⬝ᵥ (w - a)
  set D := (b - a) ⬝ᵥ (b - a)
  have e : D - D / 2 = D / 2 := by ring
  rw [e]
  have hmm := min_add_max u (D / 2)
  field_simp
  linarith

/-- **The `G`-side choices along the straight segment** (`exists_gside` for `q = d − 2`, with (N2)
instead of a generic apex). -/
theorem exists_gside_straight {q d k r n nN : ℕ} (hn : n + 1 = q) (hkr : k + r = n) (hr : 0 < r)
    (hd : nN + 1 + q = d) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUK : U ⊆ K) {vX vY : Fin q → ℝ} (hXY : vX ≠ vY)
    {ε : ℝ} (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) ε ⊆ U)
    (hN2 : N2Along G vX vY)
    {AX AY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hAX : ∀ x ∈ ball vX σX, G x = AX x) (hAY : ∀ x ∈ ball vY σY, G x = AY x)
    {βX βY : Matrix (Fin q) (Fin k) ℝ}
    (hβX : ∀ (z : Fin k → ℝ) (a : ℝ), βX *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0)
    (hβY : ∀ (z : Fin k → ℝ) (a : ℝ), βY *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0)
    {P₀ P₁ : Matrix (Fin d) (Fin (nN + 1)) ℝ} (hP₀ : 0 < (blk hd P₀ (linMat AX)).det)
    (hP₁ : 0 < (blk hd P₁ (linMat AY)).det) :
    ∃ cg ∈ ball (midpoint ℝ vX vY) ε,
      cg = midpoint ℝ vX vY ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath vX cg vY s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, pathParam vX cg vY (apexPath vX cg vY s) = s) ∧
      ∃ S : Steps d (nN + 1), S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        (∃ η > 0, ∃ C', 0 ≤ C' ∧ ChartLocal G (apexPath vX cg vY) (pathParam vX cg vY) S η C') ∧
        ∃ R₁ R₂ : Matrix (Fin q) (Fin r) ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ KG : ℝ, 0 ≤ KG ∧
          ∀ ε' ∈ Ioc 0 ε₀, ∃ ΨG : (Fin q → ℝ) → Fin q → ℝ, TauCeti.IsPiecewiseAffineOn ΨG univ ∧
            Function.Injective ΨG ∧ (∀ s, ΨG (Shear.ι hn s 0) = apexPath vX cg vY s) ∧
            (∀ s z, ‖z‖ ≤ ε' → dist (ΨG (Shear.ι hn s z)) (apexPath vX cg vY s) ≤ KG * ε') ∧
            (∀ s z, s ≤ 1 / 4 → ‖z‖ ≤ ε' →
              ΨG (Shear.ι hn s z) = apexPath vX cg vY s + catC hkr βX R₁ *ᵥ z) ∧
            ∀ s z, 3 / 4 ≤ s → ‖z‖ ≤ ε' →
              ΨG (Shear.ι hn s z) = apexPath vX cg vY s + catC hkr βY R₂ *ᵥ z := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap vX vY s ∈ U :=
    fun s hs => hUε s hs (mem_ball_self hε)
  have hγ : apexPath vX (midpoint ℝ vX vY) vY = AffineMap.lineMap vX vY :=
    funext (apexPath_midpoint vX vY)
  have hπ : pathParam vX (midpoint ℝ vX vY) vY = segParam vX vY :=
    funext (pathParam_midpoint hXY)
  obtain ⟨S, hS0, hS1, hab, -, η, hη, C', hC', hloc⟩ :=
    exists_straight_pushoff_margin hd (Nat.succ_pos _) hGpl hK hKc hinj hUo hUK hXY hseg hN2
      hσX hσY hAX hAY hP₀ hP₁
  obtain ⟨R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩ :=
    GBase.exists_gbase_straight hn hkr hr hβX hβY (lo := 1 / 4) (hi := 3 / 4) (by norm_num)
  refine ⟨midpoint ℝ vX vY, mem_ball_self hε, rfl, ?_, ?_, S, hS0, hS1, hab, ⟨η, hη, C', hC', ?_⟩,
    R₁, R₂, ε₀, hε₀, KG, hKG, ?_⟩
  · rw [hγ]; exact hseg
  · rw [hγ, hπ]; exact fun s _ => segParam_lineMap hXY s
  · rw [hγ, hπ]; exact hloc
  · rw [hγ]; exact hΨ

end AdmissiblePrescribable
