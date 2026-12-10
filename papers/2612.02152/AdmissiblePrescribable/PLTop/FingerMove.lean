module

public import AdmissiblePrescribable.PLTop.Crossing
public import AdmissiblePrescribable.PL.Moves

@[expose] public section

/-!
# The `r`-fold finger move (Lemma 5.1) from its construction

[paper, Lemma 5.1] Let `r ≥ 2`, `d₁ ≤ ⋯ ≤ d_r ≤ d - 2`, `∑ dᵢ = (r-1)d`, and let `K` have
dimension `d_r`. Let `f : K → ℝ^d` be a general-position PL map, `ε = ±1`, and `μ` a
codimension-one cell of `Π_r^{d₁,…,d_r}(K)`. Then there is a general-position PL map `g` with
`φ_g = φ_f + ε δ c_μ`. This is `FingerMove` (`PL/Moves.lean`), without the paper's
`⌊d/2⌋ ≤ d₁`, as the remark after [paper, Thm. 7.1] allows.

`FingerConstructionInput` is the homotopy that the proof needs:
* `g` is in general position;
* `H^{×r}` misses the diagonal on `I × τ` for every cell `τ` of dimension `< (r-1)d` outside the
  orbit of `μ`;
* on `I × μ` it meets the diagonal in a single transverse crossing of prescribed sign `s`.

`fingerMove_of_inputs` is [paper, Step 3] in crossing form. By `DifferenceCochainInput`
(tom Dieck [tD87, Lem. II.3.14], `PLTop/Crossing.lean`; proved: `differenceCochainInput`), the
difference cochain `e` vanishes off the orbit of `μ`, so `e = e(μ) • c_μ`
(`eq_smul_orbitCochain`). Its value is `e(μ) = κ(μ) · s`, and the choice `s = ε κ(μ)` gives
`φ_g = φ_f + ε δ c_μ`. The paper's construction (auxiliary spheres
piped to `f(μⱼ)`, Steps 1–2) with the count at an extension cell `ν₀` is replaced by a direct
crossing construction (`PLTop/Finger.lean`; see `docs/routes.tex`). The final form of Lemma 5.1
is `fingerMove_unconditional`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- In a cell of dimension `∑ dᵢ - 1`, two factors together are at most one short of their
target dimensions. -/
theorem IsCell.add_le_add_dims_of_codim_one {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsCell K dd (∑ i, dd i - 1) μ)
    (hpos : 0 < ∑ i, dd i) :
    ∃ π : Equiv.Perm (Fin r), ∀ i j, i ≠ j → dd (π i) + dd (π j) ≤ dims μ i + dims μ j + 1 := by
  obtain ⟨⟨-, -, π, hπ⟩, hsum⟩ := hμ
  have hle : ∀ i, dims μ i ≤ dd (π i) := fun i => by
    have : #(μ i) ≤ dd (π i) + 1 := hπ i
    simp only [dims]
    omega
  refine ⟨π, fun i j hij => ?_⟩
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have e1 : ∑ l, dims μ l = dims μ i + (dims μ j + ∑ l ∈ (univ.erase i).erase j, dims μ l) := by
    rw [add_sum_erase _ _ hj, add_sum_erase _ _ (mem_univ i)]
  have e2 : ∑ l, dd (π l) = dd (π i) + (dd (π j) + ∑ l ∈ (univ.erase i).erase j, dd (π l)) := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj]
  have h3 : ∑ l ∈ (univ.erase i).erase j, dims μ l ≤ ∑ l ∈ (univ.erase i).erase j, dd (π l) :=
    sum_le_sum fun l _ => hle l
  have h4 : ∑ l, dd (π l) = ∑ l, dd l := Equiv.sum_comp π dd
  unfold prodDim at hsum
  omega

/-- [paper, proof of Lemma 5.1, Step 2 (b)]: for a codimension-one cell `μ` and `i ≠ j`, the faces
`μᵢ` and `μⱼ` have no common superface in a `d_r`-dimensional complex, so the cones `K_{≥μᵢ}` and
`K_{≥μⱼ}` are disjoint. Here `#μᵢ + #μⱼ ≥ d + 2r - 3 > d_r + 1`; this replaces the paper's use of
`⌊d/2⌋ ≤ d₁`. -/
theorem IsCell.disjoint_upCone_of_codim_one {K : Cx N} {dd : Fin r → ℕ} (hr : 2 ≤ r)
    (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hK : ∀ τ ∈ K.faces, ∃ k, #τ ≤ dd k + 1) {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsCell K dd ((r - 1) * d - 1) μ) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (K.space ∩ upCone (μ i)) (K.space ∩ upCone (μ j)) := by
  refine AdmissiblePrescribable.disjoint_upCone fun ρ hρ hsub => ?_
  have hd : 2 ≤ d := le_trans (by omega) (hdd ⟨0, by omega⟩)
  have hpos : 0 < ∑ i, dd i := by
    rw [hsum]
    exact Nat.mul_pos (by omega) (by omega)
  rw [← hsum] at hμ
  obtain ⟨π, hπ⟩ := hμ.add_le_add_dims_of_codim_one hpos
  have h1 := hπ i j hij
  have h2 := add_le_add_of_sum_eq hr hdd hsum (π.injective.ne hij)
  obtain ⟨k, hk⟩ := hK ρ hρ
  have h3 := hdd k
  have h4 := card_le_card hsub
  rw [card_union_of_disjoint (hμ.1.2.1 i j hij)] at h4
  have h5 := (hμ.1.nonempty i).card_pos
  have h6 := (hμ.1.nonempty j).card_pos
  simp only [dims] at h1
  omega

/-- **Finger construction** (the homotopy for [paper, Lemma 5.1]; constructed in
`PLTop/Finger.lean` from `PLApproxInput`). Let `μ` be a codimension-one cell and `s = ±1`. There
are a general-position PL map `g` (also strongly, `IsStrongGP`) and a homotopy `H : f ≃ g` on
`|K|` such that
* `H^{×r}` misses the diagonal on `I × τ` for every cell `τ` of dimension `< (r-1)d` that is not
  in the orbit of `μ`, and
* `H^{×r}` meets the diagonal on `I × μ` in exactly one point, a transverse crossing of sign
  `s`. -/
def FingerConstructionInput (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → (∀ i, dd i + 2 ≤ d) → ∑ i, dd i = (r - 1) * d →
    ∀ (N : ℕ) (K : Cx N), (∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) →
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f →
    ∀ μ, IsCell K dd ((r - 1) * d - 1) μ → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∃ (g : (Fin (N + 1) → ℝ) → Fin d → ℝ) (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ),
        IsGP K dd g ∧ IsStrongGP K g ∧ IsHomotopyOn K H f g ∧
        (∀ τ, IsPiCell K dd τ → prodDim τ + 1 ≤ (r - 1) * d →
          (∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ) → homInterPts H τ = ∅) ∧
        ∃ p, homInterPts H μ = {p} ∧ IsTransverseCrossing H μ p ∧ crossSign H μ p = s

/-- **Lemma 5.1** [paper], Step 3 in crossing form: the `r`-fold finger move, from the finger
construction and tom Dieck's difference cochains. -/
theorem fingerMove_of_inputs (hDC : DifferenceCochainInput r d)
    (hFC : FingerConstructionInput r d) : FingerMove r d := by
  intro dd hr _hmono hup hsum N K hK f hf μ hμ ε hε
  have hr0 : 0 < r := by omega
  have hd2 : 2 ≤ d := by have := hup ⟨0, hr0⟩; omega
  have hdd : ∀ i, dd i ≤ d := fun i => by have := hup i; omega
  have hrd : 2 ≤ (r - 1) * d := by
    have h1 : 1 ≤ r - 1 := by omega
    calc 2 ≤ 1 * d := by omega
      _ ≤ (r - 1) * d := Nat.mul_le_mul_right d h1
  obtain ⟨κ, hκ, hDC'⟩ := hDC dd hr hd2 hdd hsum N K
  have hs : ε * κ μ = 1 ∨ ε * κ μ = -1 := by
    rcases hε with rfl | rfl <;> rcases hκ μ with h | h <;> simp [h]
  obtain ⟨g, H, hg, hgs, hH, hloc, p, hp, hpT, hpS⟩ := hFC dd hr hup hsum N K hK f hf μ hμ _ hs
  -- the product homotopy misses the diagonal on the codimension-two skeleton
  have hcodim2 : ∀ τ, IsPiCell K dd τ → prodDim τ + 2 ≤ (r - 1) * d → homInterPts H τ = ∅ := by
    intro τ hτ hτd
    refine hloc τ hτ (by omega) fun π hπ => ?_
    have h := prodDim_tupAct π μ
    rw [hπ, hμ.2] at h
    omega
  obtain ⟨e, he_coch, he_eq, he_val, hphi⟩ := hDC' f g H hf hg hH hcodim2
  -- the difference cochain is supported on the orbit of `μ`
  have he : e = e μ • orbitCochain d μ := by
    refine eq_smul_orbitCochain hμ.1 he_eq fun ν hν' => ?_
    by_cases hc : IsCell K dd ((r - 1) * d - 1) ν
    · have hν0 : homInterPts H ν = ∅ := hloc ν hc.1 (by rw [hc.2]; omega) hν'
      rw [he_val ν hc (by rw [hν0]; exact Set.finite_empty) (by rw [hν0]; simp), hν0,
        finsum_mem_empty, mul_zero]
    · exact he_coch ν hc
  -- its value on `μ` is `κ(μ) · s = ε`
  have hμval : e μ = ε := by
    rw [he_val μ hμ (by rw [hp]; exact Set.finite_singleton p)
      (by rw [hp]; rintro q rfl; exact hpT), hp, finsum_mem_singleton, hpS, ← mul_assoc,
      mul_comm (κ μ) ε, mul_assoc]
    rcases hκ μ with h | h <;> simp [h]
  rw [he, cobdry_smul, hμval] at hphi
  exact ⟨g, hg, hgs, hphi⟩

end AdmissiblePrescribable

end
