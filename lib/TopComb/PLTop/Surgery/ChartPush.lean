module

public import TopComb.PLTop.Whitney.Pushoff
public import TopComb.PLTop.Surgery.Margin
public import TopComb.PLTop.Surgery.PathParam

@[expose] public section

/-!
# The push-off with a uniform margin (C1♭)

`exists_pushoff_margin` is `exists_pushoff` (`PLTop/Whitney/Pushoff.lean`) with two more outputs,
both for the path parameter `π = pathParam a c b`:
* `π` recovers the parameter on the path (`0 < m < T` for the chosen apex);
* the uniform local structure of `local_of_cells` for the step frame of the push-off.

`exists_steps_margin_of_chainOK` is `exists_steps_of_chainOK` with the margin added.
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

variable {p q d : ℕ} {h : p + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}

/-- `exists_steps_of_chainOK`, with the uniform local margin for every parameter `π`. -/
theorem exists_steps_margin_of_chainOK {K : Set (Fin q → ℝ)} (hK : IsCompact K)
    (hGc : ContinuousOn G K) (hinj : InjOn G K) (hγ : ContinuousOn γ (Icc 0 1))
    (hγK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K) {l : List (Cell d p q)}
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hl : ChainOK h G γ l 0 1 P₀ P₁) :
    ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧ (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
      (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ → (∀ i, |z i| ≤ 1) →
        ∀ v ∈ K, G v ≠ G (γ s) + S.disp s z) ∧
      ∀ π : (Fin q → ℝ) → ℝ, Continuous π → (∀ s ∈ Icc (0 : ℝ) 1, π (γ s) = s) →
        ∃ η > 0, ∃ C', 0 ≤ C' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ)
          (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
          ball (γ s) η ⊆ ball c r ∧
          (∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
          ∀ x ∈ ball (γ s) η, ∀ N ∈ S.frames (π x), ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
            ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖ := by
  obtain ⟨R, σ, M, col, C, hσ0, hσR, hσ, hcol, hcell, hN₀, hNend, -⟩ := exists_cells_of_chainOK hl
  obtain ⟨hab, r₀, hr₀, hcol'⟩ := collar_of_cells h hK hGc hinj hγ hγK hσ0 hσR hσ hcol hcell
  exact ⟨stepsOfCells R σ M col, hN₀, hNend, hab, ⟨r₀, hr₀, hcol'⟩, fun π hπ hπγ =>
    local_of_cells h hγ hσ0 hσR hσ hcol hcell hπ hπγ⟩

/-- **`exists_pushoff_margin`, with an apex off the zero sets of extra functionals.** -/
theorem exists_pushoff_margin_avoid {ι' : Type*} [Finite ι'] (g' : ι' → (Fin q → ℝ) →ᴬ[ℝ] ℝ)
    (h : p + q = d) (hp : 0 < p) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ} (hab : a ≠ b) {ε : ℝ}
    (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x)
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hP₀ : 0 < (blk h P₀ (linMat Aa)).det)
    (hP₁ : 0 < (blk h P₁ (linMat Ab)).det) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ j, (g' j : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 → g' j c ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, pathParam a c b (apexPath a c b s) = s) ∧
      ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
          (∀ i, |z i| ≤ 1) → ∀ v ∈ K, G v ≠ G (apexPath a c b s) + S.disp s z) ∧
        ∃ η > 0, ∃ C', 0 ≤ C' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ)
          (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
          ball (apexPath a c b s) η ⊆ ball c' r ∧
          (∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
          ∀ x ∈ ball (apexPath a c b s) η, ∀ N ∈ S.frames (pathParam a c b x),
            ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
              ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖ := by
  set ε' := min ε (‖b - a‖ / (2 * q + 2)) with hε'
  have hε'0 : 0 < ε' := lt_min hε (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hab.symm))
    (by positivity))
  have hUε' : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε' ⊆ U :=
    fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hUε t ht)
  obtain ⟨c, hc, hg', hγU, hloc, hdense⟩ :=
    exists_good_path_avoid g' hGpl hUo hUI hUK hε'0 hUε' hρa hρb hAa hAb
  have hcε : c ∈ ball (midpoint ℝ a b) ε := ball_subset_ball (min_le_left _ _) hc
  obtain ⟨hm, hT⟩ := pathParam_ok hab
    (lt_of_lt_of_le (mem_ball_iff_norm.1 hc) (min_le_right _ _))
  have hπγ : ∀ s ∈ Icc (0 : ℝ) 1, pathParam a c b (apexPath a c b s) = s :=
    fun s _ => pathParam_apexPath hm hT s
  obtain ⟨l, hl⟩ := exists_chainOK h hp hinj (continuous_apexPath a c b) hloc hdense hρa hρb
    (by simpa [apexPath_zero] using hAa) (by simpa [apexPath_one] using hAb) hP₀ hP₁
  have hGc : ContinuousOn G K := hGpl.continuousOn.mono hKc
  obtain ⟨S, hS0, hS1, hab', hcol, hmar⟩ := exists_steps_margin_of_chainOK hK hGc hinj
    (continuous_apexPath a c b).continuousOn (fun s hs => hUK (hγU s hs)) hl
  exact ⟨c, hcε, hg', hγU, hπγ, S, hS0, hS1, hab', hcol,
    hmar _ (continuous_pathParam a c b) hπγ⟩

/-- **The push-off, with the path parameter and the uniform margin** (`exists_pushoff_margin_avoid`
with no extra functionals). -/
theorem exists_pushoff_margin (h : p + q = d) (hp : 0 < p) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ} (hab : a ≠ b) {ε : ℝ}
    (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x)
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hP₀ : 0 < (blk h P₀ (linMat Aa)).det)
    (hP₁ : 0 < (blk h P₁ (linMat Ab)).det) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, pathParam a c b (apexPath a c b s) = s) ∧
      ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
          (∀ i, |z i| ≤ 1) → ∀ v ∈ K, G v ≠ G (apexPath a c b s) + S.disp s z) ∧
        ∃ η > 0, ∃ C', 0 ≤ C' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ)
          (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
          ball (apexPath a c b s) η ⊆ ball c' r ∧
          (∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
          ∀ x ∈ ball (apexPath a c b s) η, ∀ N ∈ S.frames (pathParam a c b x),
            ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
              ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖ := by
  obtain ⟨c, hc, -, h⟩ := exists_pushoff_margin_avoid
    (Empty.elim : Empty → (Fin q → ℝ) →ᴬ[ℝ] ℝ) h hp hGpl hK hKc hinj hUo hUI hUK hab hε hUε
    hρa hρb hAa hAb hP₀ hP₁
  exact ⟨c, hc, h⟩

end TopComb
