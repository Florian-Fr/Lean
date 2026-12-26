module

public import TopComb.VanKampen.Cohomology
public import TopComb.VanKampen.Independence
public import TopComb.VanKampen.Extension
public import TopComb.PLApprox.Unconditional
public import TopComb.PLTop.PolyBasic
public import TopComb.Prescribable.Complex
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Restriction of general position maps, and maps from cohomologically trivial cocycles

* `isGP_restrict`, `phi_restrict`: a map in general position for `Π_r^{dd}(K)` is in general
  position for every `Π_r^{dd'}(K')` with `K' ⊆ K` whose cells are cells of `Π_r^{dd}(K)`, and its
  cocycle on `Π_r^{dd'}(K')` is the restriction of its cocycle on `Π_r^{dd}(K)`;
* `exists_isGP`: maps in general position exist (`dᵢ ≤ d`, `r ≥ 2`);
* `exists_srMap_of_isEqCoboundary`: if the cocycle `φ_f` of a map in general position is the
  coboundary of an equivariant cochain, `∑ dᵢ = (r - 1) d` and `dᵢ ≤ d - 2`, then there is an
  `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`. By finger moves (`corollary_5_2`) there is a map in
  general position whose cocycle vanishes, and `exists_srMap_of_phi_eq_zero` applies to it.
  With `isEqCoboundary_phi_of_exists_srMap` this characterizes the existence of an `𝔖_r`-map.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {r N d : ℕ} {K K' : Cx N} {dd dd' : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

theorem space_subset_of_faces_subset (h : K'.faces ⊆ K.faces) : K'.space ⊆ K.space :=
  fun _ hx => ⟨hx.1, hx.2.1, h hx.2.2⟩

/-- **Restriction of a map in general position** to a subcomplex. -/
theorem isGP_restrict (hf : IsGP K dd f) (h : K'.faces ⊆ K.faces)
    (hcell : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ) : IsGP K' dd' f :=
  ⟨isPLOn_of_isPiecewiseAffineOn
      (hf.1.isPiecewiseAffineOn.mono (space_subset_of_faces_subset h)),
    hf.2.1.mono (space_subset_of_faces_subset h),
    fun σ hσ hlt => hf.2.2.1 σ (hcell σ hσ) hlt,
    fun σ hσ => hf.2.2.2 σ ⟨hcell σ hσ.1, hσ.2⟩⟩

/-- **Naturality of the intersection cocycle** for subcomplexes. -/
theorem phi_restrict (hcell : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    phi K' dd' f = restrictCochain K' dd' ℤ (phi K dd f) := by
  classical
  funext μ
  by_cases hμ : IsPiCell K' dd' μ
  · rw [restrictCochain_of_cell hμ]
    simp only [phi, IsCell, hμ, hcell μ hμ, true_and]
  · rw [restrictCochain_of_not_cell hμ]
    simp only [phi, IsCell, hμ, false_and, ↓reduceIte]

/-- Every complex has a map to `ℝ^d` in general position for `Π_r^{d₁,…,d_r}(K)` that is also in
strong general position, if `r ≥ 2` and `dᵢ ≤ d`. -/
theorem exists_isGP (hr : 2 ≤ r) (hdd : ∀ i, dd i ≤ d) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f ∧ IsStrongGP K f := by
  obtain ⟨g, hg, hgs, -⟩ := exists_isGP_isStrongGP_approx r d dd hr hdd N K (fun _ => 0)
    continuousOn_const 1 one_pos
  exact ⟨g, hg, hgs⟩

theorem isPiCell_skel_iff {k : ℕ} (hk : ∀ i, dd i ≤ k) {μ : Fin r → Finset (Fin (N + 1))} :
    IsPiCell (K.skel k) dd μ ↔ IsPiCell K dd μ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (h1 i).1, h2⟩
  · rintro ⟨h1, h2, π, hπ⟩
    exact ⟨fun i => ⟨h1 i, (hπ i).trans (Nat.add_le_add_right (hk (π i)) 1)⟩, h2, π, hπ⟩

theorem isPiCell_comp_perm_iff (π : Equiv.Perm (Fin r)) {μ : Fin r → Finset (Fin (N + 1))} :
    IsPiCell K (dd ∘ π) μ ↔ IsPiCell K dd μ := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨π * ρ, hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨π⁻¹ * ρ, fun i => by simpa using hρ i⟩

/-- Whether an integral cochain is an equivariant coboundary depends only on the cells of
`Π_r^{d₁,…,d_r}(K)`. -/
theorem isEqCoboundary_congr_cells (h : ∀ μ, IsPiCell K' dd' μ ↔ IsPiCell K dd μ) {m : ℕ}
    {φ : Cochain r N} (hφ : IsEqCoboundary K dd d m φ) : IsEqCoboundary K' dd' d m φ := by
  classical
  obtain ⟨c, hc, he, rfl⟩ := hφ
  refine ⟨c, fun μ hμ => hc μ fun h' => hμ ⟨(h μ).2 h'.1, h'.2⟩, he, ?_⟩
  funext ν
  simp only [cobdry, h ν]

/-- **A map from a cohomologically trivial intersection cocycle.** Let `r ≥ 2`,
`∑ dᵢ = (r - 1) d` and `dᵢ ≤ d - 2`. If the equivariant cocycle `φ_f` of a map `f : |K| → ℝ^d` in
general position is an equivariant coboundary, there is an `𝔖_r`-map
`Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`. This is the converse of `isEqCoboundary_phi_of_exists_srMap`. -/
theorem exists_srMap_of_isEqCoboundary (hr : 2 ≤ r) (hdd : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hf : IsGP K dd f)
    (h : IsEqCoboundary K dd d ((r - 1) * d - 1) (phi K dd f)) :
    ∃ g, IsSrMap tupAct tupAct (PiK K dd) (SW r d) g := by
  classical
  have hr0 : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hd : 2 ≤ d := le_trans (Nat.le_add_left 2 _) (hdd ⟨0, by omega⟩)
  have hrd : 2 ≤ (r - 1) * d := le_trans hd (Nat.le_mul_of_pos_left d (by omega))
  -- order the dimensions and pass to the skeleton of the largest one
  set e : Fin r → ℕ := dd ∘ Tuple.sort dd with he
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' hr0 e
  set L := K.skel (e i₀) with hL
  have hle : ∀ i, e i ≤ e i₀ := fun i => hi₀ ▸ le_sup' e (mem_univ i)
  have hcell : ∀ μ, IsPiCell L e μ ↔ IsPiCell K dd μ := fun μ =>
    (isPiCell_skel_iff hle).trans (isPiCell_comp_perm_iff _)
  have hLK : L.faces ⊆ K.faces := fun σ hσ => hσ.1
  have hsume : ∑ i, e i = (r - 1) * d := by
    rw [← hsum]
    exact Equiv.sum_comp (Tuple.sort dd) dd
  have hphi : phi L e f = phi K dd f := by
    funext μ
    simp only [phi, IsCell, hcell μ]
    congr
  obtain ⟨g, hg, hgs⟩ := exists_isGP (K := L) (dd := e) (d := d) hr
    (fun i => le_trans (Nat.le_add_right _ 2) (hdd _))
  have hfL : IsGP L e f := isGP_restrict hf hLK fun μ => (hcell μ).1
  have hgco : IsEqCoboundary L e d ((r - 1) * d - 1) (phi L e g) := by
    obtain ⟨c, hc, hce, hcφ⟩ := isEqCoboundary_phi_sub_phi hr (by omega) hfL hg
    obtain ⟨b, hb, hbe, hbφ⟩ := isEqCoboundary_congr_cells hcell h
    refine ⟨c + b, hc.add hb, hce.add hbe, ?_⟩
    rw [cobdry_add, ← hcφ, ← hbφ, hphi, sub_add_cancel]
  obtain ⟨g', hg', -, h0⟩ := corollary_5_2 (fingerMove_unconditional r d) hr
    (Tuple.monotone_sort dd) (fun i => hdd _) hsume (fun σ (hσ : σ ∈ L.faces) => ⟨i₀, hσ.2⟩) hg hgs
    hgco
  obtain ⟨F, hF⟩ := exists_srMap_of_phi_eq_zero hrd hsume hg' h0
  refine ⟨F, ?_⟩
  have hPi : PiK L e = PiK K dd := by
    rw [hL, PiK_skel K hle]
    exact PiK_tupAct_right K (Tuple.sort dd)⁻¹ dd
  rwa [hPi] at hF

end TopComb.VanKampen

end
