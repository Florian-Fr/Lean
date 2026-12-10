module

public import AdmissiblePrescribable.PLTop.Whitney.Path

@[expose] public section

/-!
# The pushed collar along `G` (C2♭)

`exists_pushoff`: for `G` PL on the cube and injective on a compact `K`, an open `U` inside the
open cube and inside `K` around the segment `[a, b]`, and end frames `P₀`, `P₁` positively
complementary to the affine sheets of `G` at `a` and `b`, there are a generic two-segment path
`γ = apexPath a c b` in `U` (with `c` near the midpoint) and a step frame from `P₀` to `P₁` with
steps inside `(0, 1)`, such that `G(γ s) + disp s z ∉ G(K)` for `0 < ‖z‖ ≤ r₀`, `|z i| ≤ 1`.
-/

noncomputable section

open Set Metric

namespace AdmissiblePrescribable

theorem exists_pushoff {p q d : ℕ} (h : p + q = d) (hp : 0 < p) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x)
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hP₀ : 0 < (blk h P₀ (linMat Aa)).det)
    (hP₁ : 0 < (blk h P₁ (linMat Ab)).det) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        ∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
          (∀ i, |z i| ≤ 1) → ∀ v ∈ K, G v ≠ G (apexPath a c b s) + S.disp s z := by
  obtain ⟨c, hc, hγU, hloc, hdense⟩ :=
    exists_good_path hGpl hUo hUI hUK hε hUε hρa hρb hAa hAb
  have hinjK := hinj
  obtain ⟨l, hl⟩ := exists_chainOK h hp hinj (continuous_apexPath a c b) hloc hdense hρa hρb
    (by simpa [apexPath_zero] using hAa) (by simpa [apexPath_one] using hAb) hP₀ hP₁
  have hGc : ContinuousOn G K := hGpl.continuousOn.mono hKc
  obtain ⟨S, hS0, hS1, hab, r₀, hr₀, hcol⟩ := exists_steps_of_chainOK hK hGc hinjK
    (continuous_apexPath a c b).continuousOn (fun s hs => hUK (hγU s hs)) hl
  exact ⟨c, hc, hγU, S, hS0, hS1, hab, r₀, hr₀, hcol⟩

end AdmissiblePrescribable
