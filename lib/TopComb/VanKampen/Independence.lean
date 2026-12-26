module

public import TopComb.DiffCochain.Assembly
public import TopComb.Obstruction.Homotopy

@[expose] public section

/-!
# The intersection cocycles of two maps are cohomologous

Let `f, g : |K| → ℝ^d` be PL maps in general position for `Π = Π_r^{d₁,…,d_r}(K)` (`IsGP K dd`).
Their cocycles `φ_f`, `φ_g` of intersection numbers (`phi`) differ by the coboundary of an
equivariant cochain (`isEqCoboundary_phi_sub_phi`). So the class of `φ_f` in the equivariant
cohomology of `Π` depends only on `K` and `(d₁, …, d_r)`, and not on `f`.

The proof replaces the straight-line homotopy between the target maps
`y ↦ (f yᵢ - f y_m)_{i < m}` of `f` and `g` by a generic equivariant interpolation `H`
(`Obstruction.exists_genericApprox`), which has no zeros over the cells of codimension two and
regular zeros elsewhere. By Rouché's theorem `φ_f` and `φ_g` are the signed zero counts of `H` at
the times `0` and `1`, and the collar identity `collar_identity_one` expresses their difference by
the zero counts of `H` on the cylinders over the cells of codimension one.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

open Obstruction DiffCochain

variable {N m d : ℕ} {K : Cx N} {dd : Fin (m + 1) → ℕ} {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}

variable (f g) in
/-- The straight-line homotopy from the target map of `f` to the target map of `g`. -/
def targetHomotopy (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ) : Fin (m * d) → ℝ :=
  (1 - t) • tgt f y + t • tgt g y

theorem continuousOn_targetHomotopy (hf : ContinuousOn f K.space) (hg : ContinuousOn g K.space) :
    ContinuousOn
      (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => targetHomotopy f g p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) := by
  have h (e : (Fin (N + 1) → ℝ) → Fin d → ℝ) (he : ContinuousOn e K.space) :
      ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => tgt e p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) :=
    (continuousOn_tgt (m := m) (dd := dd) he).comp continuous_snd.continuousOn fun p hp => hp.2
  exact ((continuous_const.sub continuous_fst).continuousOn.smul (h f hf)).add
    (continuous_fst.continuousOn.smul (h g hg))

/-- **Two maps in general position have cohomologous intersection cocycles**, for `m + 1`
factors. -/
theorem isEqCoboundary_phi_sub_phi_succ (hmd : 1 ≤ m * d) (hf : IsGP K dd f) (hg : IsGP K dd g) :
    IsEqCoboundary K dd d (m * d - 1) (phi K dd g - phi K dd f) := by
  classical
  have hX := isCompact_PiK K dd
  obtain ⟨η₀, hη₀, hη₀C, -⟩ := exists_eta_delta hX (isCompact_lowPart K dd (m * d))
    (lowPart_subset K dd (m * d)) (continuousOn_tgt (m := m) hf.2.1)
    fun y hy => tgt_ne_zero_of_mem_lowPart hf hy
  obtain ⟨η₁, hη₁, hη₁C, -⟩ := exists_eta_delta hX (isCompact_lowPart K dd (m * d))
    (lowPart_subset K dd (m * d)) (continuousOn_tgt (m := m) hg.2.1)
    fun y hy => tgt_ne_zero_of_mem_lowPart hg hy
  obtain ⟨q, hq, Z, hgen, hclose⟩ := exists_genericApprox (Φ := targetHomotopy f g)
    (continuousOn_targetHomotopy hf.2.1 hg.2.1)
    (fun π t _ y _ => by simp [targetHomotopy, tgt_tupAct]) (lt_min hη₀ hη₁)
  set H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ :=
    fun t y => Hint q (symL Z) t y with hH
  have hHc : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2 :=
    continuous_Hint q (symL Z)
  have hHe : ∀ (π : Equiv.Perm (Fin (m + 1))) (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ),
      H t (tupAct π y) = actE π (H t y) :=
    fun π t y => Hint_tupAct q π (actE π) (fun c => symL_lact Z π c) t y
  have hne_of_close : ∀ {a b : Fin (m * d) → ℝ}, ‖a - b‖ < ‖b‖ → a ≠ 0 := by
    intro a b h ha
    rw [ha, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  -- closeness at the two ends on the cells of dimension `< md`
  have hclose0 : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → prodDim (fun i => supp (y i)) + 1 ≤ m * d →
        ‖H 0 y - tgt f y‖ < ‖tgt f y‖ := by
    intro ν hν y hy hdim
    have hmem := mem_PiK_of_face hν hy
    have h := hclose 0 ⟨le_rfl, zero_le_one⟩ y hmem
    rw [show targetHomotopy f g 0 y = tgt f y by simp [targetHomotopy]] at h
    exact h.trans_le ((min_le_left _ _).trans (hη₀C y (mem_lowPart hmem hdim)))
  have hclose1 : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → prodDim (fun i => supp (y i)) + 1 ≤ m * d →
        ‖H 1 y - tgt g y‖ < ‖tgt g y‖ := by
    intro ν hν y hy hdim
    have hmem := mem_PiK_of_face hν hy
    have h := hclose 1 ⟨zero_le_one, le_rfl⟩ y hmem
    rw [show targetHomotopy f g 1 y = tgt g y by simp [targetHomotopy]] at h
    exact h.trans_le ((min_le_right _ _).trans (hη₁C y (mem_lowPart hmem hdim)))
  have hreg0 : ∀ μ, IsCell K dd (m * d) μ → ∀ hE : #(edgeSet μ) = m * d,
      IsRegZ (G0 H μ hE) (cellDom μ hE) := fun μ hμ hE => isRegZ_G0 hq hgen hμ hE
  have hreg1 : ∀ μ, IsCell K dd (m * d) μ → ∀ hE : #(edgeSet μ) = m * d,
      IsRegZ (G1 H μ hE) (cellDom μ hE) := fun μ hμ hE => isRegZ_G1 hq hgen hμ hE
  have hregt : ∀ τ, IsCell K dd (m * d - 1) τ → ∀ hk : #(edgeSet τ) + 1 = m * d,
      IsRegZ (Gt H τ hk) (tDom τ hk) := fun τ hτ hk => isRegZ_Gt hq hgen hτ hk
  -- the cochain of the zero counts on the cylinders
  set e : Cochain (m + 1) N := fun τ => if IsCell K dd (m * d - 1) τ then cz H τ else 0 with he
  refine ⟨e, fun τ hτ => by simp [he, hτ], fun π τ => ?_, ?_⟩
  · have h := isCell_tupAct_iff (K := K) (dd := dd) (m := m * d - 1) π (μ := τ)
    by_cases hτ : IsCell K dd (m * d - 1) τ
    · simp only [he, hτ, h.2 hτ, ↓reduceIte]
      exact cz_tupAct π (hHe π) τ
    · have hτ' : ¬ IsCell K dd (m * d - 1) (tupAct π τ) := fun h' => hτ (h.1 h')
      simp [he, hτ, hτ']
  · funext ν
    have hr : (m + 1 - 1) * d = m * d := by rw [Nat.add_sub_cancel]
    simp only [phi, cobdry, Pi.sub_apply]
    by_cases hν : IsPiCell K dd ν
    · by_cases hdim : prodDim ν = m * d
      · have hcell : IsCell K dd (m * d) ν := ⟨hν, hdim⟩
        have hE : #(edgeSet ν) = m * d := (card_edgeSet ν).trans hdim
        have hmin : ∀ i, minV (ν i) ∈ ν i := fun i => minV_mem_of_nonempty (hν.nonempty i)
        have hfac : ∀ k, ∀ v ∈ ν k, 2 ≤ #(ν k) → IsCell K dd (m * d - 1) (delFacet ν k v) :=
          fun k v hv h2 => ⟨hν.delFacet h2, by have := prodDim_delFacet hv h2; omega⟩
        have hid := collar_identity_one hE hmin hHc
          (fun y hy h1 => hne_of_close (hclose1 ν hν y hy h1))
          (fun t ht y hy h2 => Hint_ne_zero_low hq hgen ⟨ht.1, ht.2⟩ (mem_PiK_of_face hν hy) h2)
          (fun y hy h1 => hne_of_close (hclose0 ν hν y hy h1))
          (hreg0 ν hcell hE)
          (fun k v hv h2 hk => hregt _ (hfac k v hv h2) hk)
          (hreg1 ν hcell hE)
        have hterm : ∀ k, ∀ v ∈ ν k,
            (if 2 ≤ #(ν k) then incid ν k v * e (delFacet ν k v) else 0) =
              (if 2 ≤ #(ν k) then incid ν k v * cz H (delFacet ν k v) else 0) := by
          intro k v hv
          split_ifs with h2
          · simp [he, hfac k v hv h2]
          · rfl
        have hcellr : IsCell K dd ((m + 1 - 1) * d) ν := by rwa [hr]
        simp only [hcellr, hν, ↓reduceIte]
        rw [interNum_eq_zc_of_close hg 1 hHc hcell hE (fun y hy h1 => hclose1 ν hν y hy h1)
            (hreg1 ν hcell hE),
          interNum_eq_zc_of_close hf 0 hHc hcell hE (fun y hy h1 => hclose0 ν hν y hy h1)
            (hreg0 ν hcell hE),
          sum_congr rfl fun k _ => sum_congr rfl (hterm k), sub_eq_iff_eq_add']
        exact hid.symm
      · have hterm : ∀ k, ∀ v ∈ ν k,
            (if 2 ≤ #(ν k) then incid ν k v * e (delFacet ν k v) else 0) = 0 := by
          intro k v hv
          split_ifs with h2
          · have hnc : ¬ IsCell K dd (m * d - 1) (delFacet ν k v) := by
              rintro ⟨-, h⟩
              have := prodDim_delFacet hv h2
              omega
            simp [he, hnc]
          · rfl
        have hnc : ¬ IsCell K dd ((m + 1 - 1) * d) ν := fun h => hdim (h.2.trans hr)
        simp only [hnc, hν, ↓reduceIte]
        rw [sum_congr rfl fun k _ => sum_congr rfl (hterm k)]
        simp
    · have hnc : ¬ IsCell K dd (m * d) ν := fun h => hν h.1
      simp [hnc, hν]

/-- **Independence of the map** (E. R. van Kampen for `r = 2`; I. Mabillard and U. Wagner,
arXiv:1508.02349, for `r`-fold points). For two PL maps `f, g : |K| → ℝ^d` in general position, the
equivariant cocycles `φ_f` and `φ_g` of the `r`-fold intersection numbers on
`Π_r^{d₁,…,d_r}(K)` differ by an equivariant coboundary. -/
theorem isEqCoboundary_phi_sub_phi {r : ℕ} {dd : Fin r → ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hf : IsGP K dd f) (hg : IsGP K dd g) :
    IsEqCoboundary K dd d ((r - 1) * d - 1) (phi K dd g - phi K dd f) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : 1 ≤ m * d := Nat.mul_pos (by omega) hd
  simpa only [Nat.add_sub_cancel] using isEqCoboundary_phi_sub_phi_succ hm hf hg

end TopComb.VanKampen

end
