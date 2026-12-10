module

public import AdmissiblePrescribable.PLTop.Surgery.ApexPath
public import AdmissiblePrescribable.PLTop.Surgery.GBase
public import AdmissiblePrescribable.PLTop.Surgery.Chart
public import AdmissiblePrescribable.PLTop.Surgery.SFrames

@[expose] public section

/-!
# The `G`-side choices of the instantiation (C1♭)

`exists_gside` packages the push-off (`exists_pushoff_margin_avoid`, `ApexPath.lean`) with the
`G`-domain base (`GBase.exists_gbase`): an apex `c_G` near the midpoint of `[v_X, v_Y]`, off the
line `v_X v_Y` and off `v_X + range β_X`, `v_Y + range β_Y`; the path `γ = apexPath v_X c_G v_Y` in
`U`, with `π ∘ γ = id`; the fibre `Steps` from `P₀` to `P₁` with the collar and the local structure;
and, for every small `ε`, the PL injection `Ψ_G` with `Ψ_G (ι s 0) = γ s`, linear in the end frames
`[β_X | R₁]`, `[β_Y | R₂]` for `s ≤ 1/4`, `s ≥ 3/4`.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

/-- The pull-back of the path parameter is Lipschitz. -/
theorem exists_pathParam_lip {q : ℕ} (a c b : Fin q → ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ w w', |pathParam a c b w - pathParam a c b w'| ≤ L * ‖w - w'‖ :=
  ⟨_, by positivity, abs_pathParam_sub_le a c b⟩

/-- **The `G`-side choices.** -/
theorem exists_gside {q d k r n nN : ℕ} (hn : n + 1 = q) (hkr : k + r = n) (hr : 0 < r)
    (hd : nN + 1 + q = d) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {vX vY : Fin q → ℝ} (hXY : vX ≠ vY)
    {ε : ℝ} (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) ε ⊆ U)
    {AX AY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hAX : ∀ x ∈ ball vX σX, G x = AX x) (hAY : ∀ x ∈ ball vY σY, G x = AY x)
    {βX βY : Matrix (Fin q) (Fin k) ℝ} (hβX : Function.Injective βX.mulVec)
    (hβY : Function.Injective βY.mulVec)
    {P₀ P₁ : Matrix (Fin d) (Fin (nN + 1)) ℝ} (hP₀ : 0 < (blk hd P₀ (linMat AX)).det)
    (hP₁ : 0 < (blk hd P₁ (linMat AY)).det) :
    ∃ cg ∈ ball (midpoint ℝ vX vY) ε,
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
  -- the three affine functionals the apex must avoid
  have hk_lt : k < q := by omega
  have hrangeX : LinearMap.range (mulVecLin βX) ≠ ⊤ := by
    intro htop
    have := LinearMap.finrank_range_le (mulVecLin βX)
    rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    omega
  have hrangeY : LinearMap.range (mulVecLin βY) ≠ ⊤ := by
    intro htop
    have := LinearMap.finrank_range_le (mulVecLin βY)
    rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    omega
  have hline : Submodule.span ℝ {vY - vX} ≠ ⊤ := by
    intro htop
    have := finrank_span_singleton (K := ℝ) (sub_ne_zero.2 hXY.symm)
    rw [htop, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g₀, hg₀, hg₀z⟩ := exists_affine_vanishing' hline vX
  obtain ⟨g₁, hg₁, hg₁z⟩ := exists_affine_vanishing' hrangeX vX
  obtain ⟨g₂, hg₂, hg₂z⟩ := exists_affine_vanishing' hrangeY vY
  let g' : Fin 3 → (Fin q → ℝ) →ᴬ[ℝ] ℝ := ![g₀, g₁, g₂]
  have hp : 0 < nN + 1 := Nat.succ_pos _
  obtain ⟨cg, hcg, hg', hγU, hπγ, S, hS0, hS1, hab, hcol, η, hη, C', hC', hloc⟩ :=
    exists_pushoff_margin_avoid g' hd hp hGpl hK hKc hinj hUo hUI hUK hXY hε hUε hσX hσY hAX hAY
      hP₀ hP₁
  have hc0 : g₀ cg ≠ 0 := hg' 0 hg₀
  have hc1 : g₁ cg ≠ 0 := hg' 1 hg₁
  have hc2 : g₂ cg ≠ 0 := hg' 2 hg₂
  have hcl : ∀ a b : ℝ, a • (cg - vX) + b • (vY - cg) = 0 → a = 0 ∧ b = 0 :=
    indep_of_not_mem_span hXY fun h => hc0 (hg₀z cg h)
  have hXi : ∀ (z : Fin k → ℝ) (a : ℝ), βX *ᵥ z + a • (cg - vX) = 0 → z = 0 ∧ a = 0 :=
    inj_of_not_mem_range hβX fun h => hc1 (hg₁z cg h)
  have hYi : ∀ (z : Fin k → ℝ) (a : ℝ), βY *ᵥ z + a • (vY - cg) = 0 → z = 0 ∧ a = 0 := by
    refine inj_of_not_mem_range hβY fun h => hc2 (hg₂z cg ?_)
    have : cg - vY = -(vY - cg) := by abel
    rw [this]; exact Submodule.neg_mem _ h
  obtain ⟨R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩ :=
    GBase.exists_gbase hn hkr hr hcl hXi hYi (lo := 1 / 4) (hi := 3 / 4) (by norm_num)
      (by norm_num)
  exact ⟨cg, hcg, hγU, hπγ, S, hS0, hS1, hab, ⟨η, hη, C', hC', hloc⟩, R₁, R₂, ε₀, hε₀, KG, hKG,
    hΨ⟩

/-- **The `G`-side step as an oracle**, with an extra property `Φ` of the apex and the steps.
`exists_gside` gives it for `Φ = True` (bent path, `exists_gside_oracle`); the straight-path
construction for `q = d − 2` (`Par/SGSidePush.lean`) gives it with the push property
`Push.PushGood`, which needs the hypotheses (B) and (N2) of `SurgeryCone`. -/
def GSideOracle {q d k : ℕ} (G : (Fin q → ℝ) → Fin d → ℝ) (vX vY : Fin q → ℝ)
    (Φ : ∀ {nN : ℕ}, (Fin q → ℝ) → Steps d (nN + 1) → Prop) : Prop :=
  ∀ {r n nN : ℕ} (hn : n + 1 = q) (hkr : k + r = n), 0 < r → ∀ (hd : nN + 1 + q = d),
    TauCeti.IsPiecewiseAffineOn G (unitCube q) → ∀ {K U : Set (Fin q → ℝ)},
    IsCompact K → K ⊆ unitCube q → InjOn G K → IsOpen U → U ⊆ interior (unitCube q) → U ⊆ K →
    vX ≠ vY → ∀ {ε : ℝ}, 0 < ε → (∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) ε ⊆ U) →
    ∀ {AX AY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {σX σY : ℝ}, 0 < σX → 0 < σY →
    (∀ x ∈ ball vX σX, G x = AX x) → (∀ x ∈ ball vY σY, G x = AY x) →
    ∀ {βX βY : Matrix (Fin q) (Fin k) ℝ}, Function.Injective βX.mulVec →
    Function.Injective βY.mulVec →
    (∀ (z : Fin k → ℝ) (a : ℝ), βX *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0) →
    (∀ (z : Fin k → ℝ) (a : ℝ), βY *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0) →
    ∀ {P₀ P₁ : Matrix (Fin d) (Fin (nN + 1)) ℝ}, 0 < (blk hd P₀ (linMat AX)).det →
    0 < (blk hd P₁ (linMat AY)).det →
    ∃ cg ∈ ball (midpoint ℝ vX vY) ε,
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath vX cg vY s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, pathParam vX cg vY (apexPath vX cg vY s) = s) ∧
      ∃ S : Steps d (nN + 1), Φ cg S ∧ S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        (∃ η > 0, ∃ C', 0 ≤ C' ∧ ChartLocal G (apexPath vX cg vY) (pathParam vX cg vY) S η C') ∧
        ∃ R₁ R₂ : Matrix (Fin q) (Fin r) ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ KG : ℝ, 0 ≤ KG ∧
          ∀ ε' ∈ Ioc 0 ε₀, ∃ ΨG : (Fin q → ℝ) → Fin q → ℝ, TauCeti.IsPiecewiseAffineOn ΨG univ ∧
            Function.Injective ΨG ∧ (∀ s, ΨG (Shear.ι hn s 0) = apexPath vX cg vY s) ∧
            (∀ s z, ‖z‖ ≤ ε' → dist (ΨG (Shear.ι hn s z)) (apexPath vX cg vY s) ≤ KG * ε') ∧
            (∀ s z, s ≤ 1 / 4 → ‖z‖ ≤ ε' →
              ΨG (Shear.ι hn s z) = apexPath vX cg vY s + catC hkr βX R₁ *ᵥ z) ∧
            ∀ s z, 3 / 4 ≤ s → ‖z‖ ≤ ε' →
              ΨG (Shear.ι hn s z) = apexPath vX cg vY s + catC hkr βY R₂ *ᵥ z

/-- The bent-path oracle (any `q`, no extra property). -/
theorem exists_gside_oracle {q d k : ℕ} (G : (Fin q → ℝ) → Fin d → ℝ) (vX vY : Fin q → ℝ) :
    GSideOracle (k := k) G vX vY (fun _ _ => True) := by
  intro r n nN hn hkr hr hd hGpl K U hK hKc hinj hUo hUI hUK hXY ε hε hUε AX AY σX σY hσX hσY
    hAX hAY βX βY hβX hβY _ _ P₀ P₁ hP₀ hP₁
  obtain ⟨cg, hcg, hγU, hπγ, S, hS0, hS1, hab, hloc, R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩ :=
    exists_gside hn hkr hr hd hGpl hK hKc hinj hUo hUI hUK hXY hε hUε hσX hσY hAX hAY hβX hβY
      hP₀ hP₁
  exact ⟨cg, hcg, hγU, hπγ, S, trivial, hS0, hS1, hab, hloc, R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩

end AdmissiblePrescribable
