module

public import AdmissiblePrescribable.PLTop.Whitney.Pushoff
public import AdmissiblePrescribable.PLTop.Surgery.Margin
public import AdmissiblePrescribable.PLTop.Surgery.PathParam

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

namespace AdmissiblePrescribable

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
  obtain ⟨hk, h0, hnil⟩ := hl.get
  have hlen : 0 < l.length := by
    rcases Nat.eq_zero_or_pos l.length with h' | h'
    · have := (hnil (List.eq_nil_of_length_eq_zero h')).1
      norm_num at this
    · exact h'
  set R := l.length
  let σ : ℕ → ℝ := fun k => if hk : k < R then l[k].s₀ else 1
  let M : ℕ → Matrix (Fin d) (Fin p) ℝ := fun k => if hk : k < R then l[k].M₀ else P₁
  let col : ℕ → Fin p := fun k => if hk : k < R then l[k].col else l[0].col
  let C : ℕ → CellData d q := fun k => if hk : k < R then l[k].C else l[0].C
  have hσ1 : ∀ k (hk : k < R), σ (k + 1) = l[k].s₁ ∧ M (k + 1) = l[k].M₁ := by
    intro k hk'
    obtain ⟨-, -, -, a4, a5⟩ := hk k hk'
    by_cases hk1 : k + 1 < R
    · simp only [σ, M, hk1, dite_true]
      exact ⟨(a4 hk1).1.symm, (a4 hk1).2.symm⟩
    · have := a5 (by omega)
      simp only [σ, M, hk1, dite_false]
      exact ⟨this.1.symm, this.2.symm⟩
  have hσk : ∀ k (hk : k < R), σ k = l[k].s₀ ∧ M k = l[k].M₀ ∧ col k = l[k].col ∧
      C k = l[k].C := by
    intro k hk'
    simp [σ, M, col, C, hk']
  have hσ0 : σ 0 = 0 := by rw [(hσk 0 hlen).1, (h0 hlen).1]
  have hM0 : M 0 = P₀ := by rw [(hσk 0 hlen).2.1, (h0 hlen).2]
  have hσR : σ R = 1 := by simp [σ]
  have hMR : M R = P₁ := by simp [M]
  have hσ : ∀ k < R, σ k < σ (k + 1) := by
    intro k hk'
    rw [(hσk k hk').1, (hσ1 k hk').1]
    exact (hk k hk').1
  have hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k) := by
    intro k hk'
    rw [(hσk k hk').2.1, (hσ1 k hk').2, (hσk k hk').2.2.1]
    exact (hk k hk').2.1
  have hcell : ∀ k < R, CellGood h G γ (σ k) (σ (k + 1)) (M k) (M (k + 1)) (C k) := by
    intro k hk'
    rw [(hσk k hk').1, (hσ1 k hk').1, (hσk k hk').2.1, (hσ1 k hk').2, (hσk k hk').2.2.2]
    exact (hk k hk').2.2.1
  obtain ⟨hab, r₀, hr₀, hcol'⟩ := collar_of_cells h hK hGc hinj hγ hγK hσ0 hσR hσ hcol hcell
  refine ⟨stepsOfCells R σ M col, hM0, ?_, hab, ⟨r₀, hr₀, hcol'⟩, fun π hπ hπγ =>
    local_of_cells h hγ hσ0 hσR hσ hcol hcell hπ hπγ⟩
  have := mix_stepsOfCells (σ := σ) hcol (show R - 1 < R by omega) (fun _ => 1)
    (fun _ _ => rfl) (fun k' hk' => absurd hk' (by omega))
  rw [sub_self, zero_smul, zero_add, one_smul, Nat.sub_add_cancel hlen, hMR] at this
  exact this

/-- **The push-off, with the path parameter and the uniform margin.** -/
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
  set ε' := min ε (‖b - a‖ / (2 * q + 2)) with hε'
  have hε'0 : 0 < ε' := lt_min hε (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hab.symm))
    (by positivity))
  have hUε' : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε' ⊆ U :=
    fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hUε t ht)
  obtain ⟨c, hc, hγU, hloc, hdense⟩ :=
    exists_good_path hGpl hUo hUI hUK hε'0 hUε' hρa hρb hAa hAb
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
  exact ⟨c, hcε, hγU, hπγ, S, hS0, hS1, hab', hcol,
    hmar _ (continuous_pathParam a c b) hπγ⟩

end AdmissiblePrescribable
