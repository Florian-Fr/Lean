module

public import HyperplaneEOT.BoundarySigns

@[expose] public section

/-!
# arXiv:1509.02959, Example 3.12: the boundary of the cell `θ`

The cellular chains of the relative complex `(X_{d,k}, X^{>1}_{d,k})` are the oriented chains of
the cone complex of Theorem 3.11 (`TopComb.CW.ConeChains.Chains`, `bdry`); `W_k` acts on them
(`chainAct`). An orientation `o` of the cell `θ` is an orientation of its span `S`
(`sliceS d k ℓ`), read as the radial direction followed by the orientation of the open cell. Each
facet `γ` of `θ` on the wall `V_r` is oriented by the orientation `o_r` of `V_r` induced by `o`
(`wallOr`, the boundary orientation: `o = p ∧ o_r` for `p ∈ θ`), so the facets on one wall are
oriented consistently with `V_r`, as in the example.

* `example_3_12_boundary`: `∂e_θ` is the sum, over the walls `r`, of the cells `γ` on `V_r`
  with the orientation `o_r`: `∂e_θ = (e_{γ_1} + e_{γ_2}) + ⋯ + (e_{γ_{2k−1}} + e_{γ_{2k}})`.
* `example_3_12_rel_1`, `example_3_12_rel_2`, `example_3_12_rel_3`: the relations (3.5), (3.6),
  (3.7) for `ℓ = 0`, `ℓ = 1` and `2 ≤ ℓ ≤ d − 1`, where `(1 + s g) · e = e + s (g · e)`.

Columns are numbered from `0`: the paper's `ε_1`, `ε_2`, `τ_{i−1,i}` are `Wk.flip 0`, `Wk.flip 1`,
`Wk.perm (Equiv.swap (i − 2) (i − 1))`, and the paper's `ε_1 τ_{1,2}` is
`Wk.perm (Equiv.swap 0 1) * Wk.flip 0` (see Example 3.12 in `StrataExamples.lean`).
-/

noncomputable section

open Set Module Submodule TopComb.MassPartition TopComb.CW TopComb.CW.ConeChains
open TopComb.Hyperoctahedral (Amb)

namespace HyperplaneEOT.Strata

variable {d k ℓ : ℕ} [NeZero k] {n : ℕ}

/-! ### Notation -/

/-- The chain group `C_n(X_{d,k}, X^{>1}_{d,k})`. -/
abbrev Ch (d k n : ℕ) := Chains (coneFamily d k) (nonFreeCones d k) n

/-- The action of `g ∈ W_k` on `C_n(X_{d,k}, X^{>1}_{d,k})`. -/
abbrev act (d k n : ℕ) (g : Wk k) : Ch d k n →ₗ[ℤ] Ch d k n :=
  chainAct isCellAction_wkLin g n

/-- The boundary `∂ : C_{n+1}(X_{d,k}, X^{>1}_{d,k}) → C_n(X_{d,k}, X^{>1}_{d,k})`. -/
abbrev bd (d k n : ℕ) : Ch d k (n + 1) →ₗ[ℤ] Ch d k n :=
  bdry (coneFamily d k) (nonFreeCones d k) n

theorem finrank_wallV_eq (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) :
    finrank ℝ (wallV (d := d) hℓ r) = n + 1 := by
  have h1 := finrank_wallV (d := d) (k := k) hℓ r
  have h2 := finrank_sliceS (d := d) (k := k) hℓ
  omega

theorem span_θF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    span ℝ (θF hℓ hn).1.1 = sliceS d k ℓ :=
  span_θC hℓ

/-- The basis element `e_θ` of the cell `θ` with an orientation `o` of its span `S`. -/
def eθ (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    Ch d k (n + 1) :=
  cellChain (θF hℓ hn) (span_θF hℓ hn) o

/-- The orientation `o_r` of the wall `V_r` induced by an orientation `o` of `S`. -/
def wallOr (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) (r : Fin k) :
    Orientation ℝ (wallV hℓ r) (Fin (n + 1)) :=
  inducedOr o (pt (θC d k ℓ)) (wallV hℓ r) (finrank_wallV_eq hℓ hn r)

/-! ### Spans and distinctness of the facets -/

theorem span_of_mem_wallCells (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k}
    {c : FCell d k n} (hc : c ∈ wallCells hℓ hn r) : span ℝ c.1.1 = wallV hℓ r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [wallCells_zero] at hc
    rcases hc with rfl | rfl
    · exact span_γ₁F hℓ hn
    · exact span_γ₂F hℓ hn
  · by_cases h1 : (r : ℕ) = 1 ∧ ℓ = 1
    · rw [wallCells_one_one hℓ hn hr0 h1] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact span_γOddF hℓ hn hr0
      · exact span_γSignF hℓ hn hr0 h1.1 (by omega)
      · exact span_γEvenF hℓ hn hr0 (by omega)
      · exact span_γ33F hℓ h1.2 hn hr0 h1.1
    · by_cases h2 : (r : ℕ) = 1 ∧ 2 ≤ ℓ
      · rw [wallCells_one_two hℓ hn hr0 h1 h2] at hc
        rcases hc with rfl | rfl
        · exact span_γOddF hℓ hn hr0
        · exact span_γSignF hℓ hn hr0 h2.1 (by omega)
      · rw [wallCells_gen hℓ hn hr0 h1 h2] at hc
        rcases hc with rfl | rfl
        · exact span_γOddF hℓ hn hr0
        · exact span_γEvenF hℓ hn hr0 (by have := fin_ne_zero_iff.1 hr0; omega)

theorem wallV_ne (hℓ : ℓ < d) {r r' : Fin k} (h : r ≠ r') :
    wallV (d := d) hℓ r ≠ wallV hℓ r' := by
  intro he
  have h1 : dualV ℓ r' ∈ wallV (d := d) hℓ r := by
    rw [wallV_mem_iff]
    refine ⟨dualV_mem r', ?_⟩
    rw [gapL_dualV]
    have : (r : ℕ) ≠ r' := fun h' => h (Fin.ext h')
    simp [this]
  rw [he, wallV_mem_iff, gapL_dualV] at h1
  simp at h1

theorem pairwise_disjoint_wallCells (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    Pairwise fun r r' => Disjoint (wallCells hℓ hn r) (wallCells hℓ hn r') := by
  intro r r' h
  refine Set.disjoint_left.2 fun c hc hc' => ?_
  exact wallV_ne hℓ h ((span_of_mem_wallCells hℓ hn hc).symm.trans
    (span_of_mem_wallCells hℓ hn hc'))

theorem finite_wallCells (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) :
    (wallCells hℓ hn r).Finite := by
  unfold wallCells
  split_ifs <;> exact Set.toFinite _

theorem freeCellOf_ne {σ σ' : Equiv.Perm (Fin k)} {I I' : Fin k → ℕ} {S S' : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hI' : IsSymbol d I') (hfree : ∀ t, I t ≤ d + 1)
    (hfree' : ∀ t, I' t ≤ d + 1) (hn : (d + 2) * k - ∑ t, I t = n + 1)
    (hn' : (d + 2) * k - ∑ t, I' t = n + 1) (h : σ ≠ σ' ∨ S ≠ S') :
    freeCellOf σ I S hI hfree hn ≠ freeCellOf σ' I' S' hI' hfree' hn' := by
  intro he
  have hc : cone (d := d) σ I S = cone σ' I' S' := congrArg (fun c : FCell d k n => c.1.1) he
  obtain ⟨x, hx⟩ := cone_nonempty (d := d) σ I S
  obtain ⟨h1, h2, -⟩ := symbol_unique hI hI' hfree hx (hc ▸ hx)
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem prevCol_ne {r : Fin k} (hr : r ≠ 0) : prevCol r ≠ r := fun h => by
  have := congrArg Fin.val h
  simp only [prevCol_val] at this
  have := fin_ne_zero_iff.1 hr
  omega

theorem swap_ne_one {r : Fin k} (hr : r ≠ 0) : Equiv.swap (prevCol r) r ≠ 1 := fun h => by
  have := congrArg (fun σ : Equiv.Perm (Fin k) => σ r) h
  simp only [Equiv.swap_apply_right, Equiv.Perm.one_apply] at this
  exact prevCol_ne hr this

omit [NeZero k] in
theorem single_ne_zero' (r : Fin k) : (Pi.single r 1 : Fin k → ZMod 2) ≠ 0 := fun h => by
  have := congrFun h r
  simp at this

/-! ### The boundary is the sum over the walls -/

/-- The term of a facet `c` in `∂e_θ`. -/
abbrev facetTerm (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) (c : FCell d k n) : Ch d k n :=
  cellChain c rfl (inducedOr o (pt (θC d k ℓ)) (span ℝ c.1.1) c.1.2.2.2)

theorem bd_eθ (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    bd d k n (eθ hℓ hn o) = ∑ r, ∑ᶠ c ∈ wallCells hℓ hn r, facetTerm o c := by
  rw [eθ, bd, bdry_cellChain isConePartition_coneFamily]
  have h : ∀ c' : FCell d k n, IsFacet (θF hℓ hn).1 c'.1 ↔ c' ∈ ⋃ r, wallCells hℓ hn r :=
    fun c' => (isFacet_θF_iff hℓ hn c').trans mem_iUnion.symm
  simp_rw [h]
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_iUnion (pairwise_disjoint_wallCells hℓ hn)
    (finite_wallCells hℓ hn)]
  rfl

/-- The term of a facet on the wall `r`, with the orientation `o_r` of `V_r`. -/
theorem facetTerm_eq (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) {r : Fin k} (c : FCell d k n)
    (h : span ℝ c.1.1 = wallV hℓ r) :
    facetTerm o c = cellChain c h (wallOr hℓ hn o r) :=
  cellChain_inducedOr_congr c o _ h

omit [NeZero k] in
/-- **A pair of facets exchanged by `g`**: if `g` maps the cell `c` to `c'`, both span `W` and
`det (g|W) = s`, then `e_{c'} = s · g e_c` (orientations of `W`). -/
theorem cellChain_eq_smul_act (g : Wk k) {c c' : FCell d k n}
    (hcc' : cellAct isCellAction_wkLin g c = c') {W : Submodule ℝ (Amb d k)}
    (hW : span ℝ c.1.1 = W) (hW' : span ℝ c'.1.1 = W) (hmaps : ∀ x ∈ W, ρL d g x ∈ W)
    (o : Orientation ℝ W (Fin (n + 1))) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hdet : LinearMap.det ((ρL d g).restrict hmaps) = (s : ℝ)) :
    cellChain c' hW' o = s • act d k n g (cellChain c hW o) := by
  obtain ⟨hpos, hneg⟩ := chainAct_cellChain_of_det isCellAction_wkLin g c c' hcc' hW hW' hmaps o
  rcases hs with rfl | rfl
  · rw [hpos (by rw [hdet]; norm_num), one_smul]
  · rw [hneg (by rw [hdet]; norm_num), neg_one_smul, neg_neg]

theorem neg_one_zpow_cases (m : ℕ) : ((-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1) :=
  neg_one_pow_eq_or ℤ m

/-! ### The walls -/

theorem cellAct_γ₁F (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    cellAct isCellAction_wkLin (Wk.flip 0) (γ₁F hℓ hn) = γ₂F hℓ hn :=
  Subtype.ext (Subtype.ext (image_γ₁C (d := d) (k := k) (ℓ := ℓ)))

theorem cellAct_γOddF_swap (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0) :
    cellAct isCellAction_wkLin (Wk.perm (Equiv.swap (prevCol r) r)) (γOddF hℓ hn r hr) =
      γEvenF hℓ hn r hr :=
  Subtype.ext (Subtype.ext (image_γOddC (d := d) (ℓ := ℓ) r))

theorem cellAct_γOddF_flip (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0) :
    cellAct isCellAction_wkLin (Wk.flip r) (γOddF hℓ hn r hr) = γSignF hℓ hn r hr :=
  Subtype.ext (Subtype.ext (image_γOddC_flip (d := d) (ℓ := ℓ) r))

theorem cellAct_γOddF_swap_flip (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k}
    (hr : r ≠ 0) (hr1 : (r : ℕ) = 1) :
    cellAct isCellAction_wkLin (Wk.perm (Equiv.swap 0 r) * Wk.flip 0) (γOddF hℓ hn r hr) =
      γ33F hℓ hn r hr :=
  Subtype.ext (Subtype.ext (image_γOddC_flip_perm (d := d) (ℓ := ℓ) hr1))

theorem neg_one_pow_cast (m : ℕ) : (((-1 : ℤ) ^ m : ℤ) : ℝ) = (-1 : ℝ) ^ m := by push_cast; rfl

/-- The wall `V_1` (`r = 0`): `e_{γ_1} + e_{γ_2} = (1 + (−1)^{d−ℓ} ε_1) · e_{γ_1}`. -/
theorem wall0_sum (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    ∑ᶠ c ∈ wallCells hℓ hn 0, facetTerm o c =
      cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0) +
        (-1 : ℤ) ^ (d - ℓ) • act d k n (Wk.flip 0)
          (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0)) := by
  have hne : γ₁F hℓ hn ≠ γ₂F (k := k) hℓ hn :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inr (single_ne_zero' 0).symm)
  have hV := mapsTo_wallV hℓ (Wk.flip (0 : Fin k)) 0 mapsTo_S_flip0 (-1)
    (fun x _ => gapL_flip0_zero hℓ x)
  rw [wallCells_zero, finsum_mem_pair hne, facetTerm_eq hℓ hn o _ (span_γ₁F hℓ hn),
    facetTerm_eq hℓ hn o _ (span_γ₂F hℓ hn)]
  congr 1
  refine cellChain_eq_smul_act (Wk.flip 0) (cellAct_γ₁F hℓ hn) _ _ hV _ _
    (neg_one_pow_eq_or ℤ _) ?_
  rw [det_V0_flip0 hℓ hV, neg_one_pow_cast, show d + ℓ = (d - ℓ) + 2 * ℓ by omega, pow_add,
    pow_mul]
  norm_num

theorem gapL_flip_one (hℓ : ℓ < d) (hℓ1 : 1 ≤ ℓ) {r : Fin k} (hr : (r : ℕ) = 1) :
    ∀ x ∈ sliceS d k ℓ, gapL hℓ r (ρL d (Wk.flip r) x) = -1 * gapL hℓ r x := by
  intro x hx
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  have hx0 : x 0 0 = 0 := hx 0 (by simp; omega)
  rw [gapL_ne hℓ hr0, gapL_ne hℓ hr0, ρL_apply, wkAct_flip_self, hp0,
    wkAct_flip_ne (Ne.symm hr0), PiLp.neg_apply, hx0]
  ring

/-- A generic wall `V_{r+1}` (`ℓ = 0` or `r ≥ 2`):
`e_{γ_{2r+1}} + e_{γ_{2r+2}} = (1 + (−1)^d τ_{r,r+1}) · e_{γ_{2r+1}}`. -/
theorem wall_gen_sum (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) {r : Fin k} (hr : r ≠ 0)
    (hgen : ℓ = 0 ∨ 2 ≤ (r : ℕ)) :
    ∑ᶠ c ∈ wallCells hℓ hn r, facetTerm o c =
      cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r) +
        (-1 : ℤ) ^ d • act d k n (Wk.perm (Equiv.swap (prevCol r) r))
          (cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r)) := by
  have h1 : ¬((r : ℕ) = 1 ∧ ℓ = 1) := by omega
  have h2 : ¬((r : ℕ) = 1 ∧ 2 ≤ ℓ) := by omega
  have hne : γOddF hℓ hn r hr ≠ γEvenF hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inl (swap_ne_one hr).symm)
  have hV := mapsTo_wallV hℓ _ r (mapsTo_S_swap (d := d) hgen) (-1) (fun x _ => gapL_swap hℓ hr x)
  rw [wallCells_gen hℓ hn hr h1 h2, finsum_mem_pair hne,
    facetTerm_eq hℓ hn o _ (span_γOddF hℓ hn hr),
    facetTerm_eq hℓ hn o _ (span_γEvenF hℓ hn hr (by omega))]
  congr 1
  refine cellChain_eq_smul_act _ (cellAct_γOddF_swap hℓ hn hr) _ _ hV _ _
    (neg_one_pow_eq_or ℤ _) ?_
  rw [det_V_swap hℓ hr hgen hV, neg_one_pow_cast]

/-- The wall `V_2` for `2 ≤ ℓ`: `e_{γ_3} + e_{γ_4} = (1 + (−1)^d ε_2) · e_{γ_3}`. -/
theorem wall1_sum_two (hℓ : ℓ < d) (hℓ2 : 2 ≤ ℓ) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) {r : Fin k} (hr : r ≠ 0) (hr1 : (r : ℕ) = 1) :
    ∑ᶠ c ∈ wallCells hℓ hn r, facetTerm o c =
      cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r) +
        (-1 : ℤ) ^ d • act d k n (Wk.flip r)
          (cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r)) := by
  have h1 : ¬((r : ℕ) = 1 ∧ ℓ = 1) := by omega
  have h2 : (r : ℕ) = 1 ∧ 2 ≤ ℓ := ⟨hr1, hℓ2⟩
  have hne : γOddF hℓ hn r hr ≠ γSignF hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inr (single_ne_zero' r).symm)
  have hV := mapsTo_wallV hℓ _ r (mapsTo_S_flip (d := d) (ℓ := ℓ) hr) (-1)
    (gapL_flip_one hℓ (by omega) hr1)
  rw [wallCells_one_two hℓ hn hr h1 h2, finsum_mem_pair hne,
    facetTerm_eq hℓ hn o _ (span_γOddF hℓ hn hr),
    facetTerm_eq hℓ hn o _ (span_γSignF hℓ hn hr hr1 (by omega))]
  congr 1
  refine cellChain_eq_smul_act _ (cellAct_γOddF_flip hℓ hn hr) _ _ hV _ _
    (neg_one_pow_eq_or ℤ _) ?_
  rw [det_V1_flip1 hℓ (by omega) hr1 hV, neg_one_pow_cast]

/-- The wall `V_2` for `ℓ = 1`: `e_{γ_3} + e_{γ_{31}} + e_{γ_{32}} + e_{γ_{33}} =
(1 + (−1)^d ε_2 + (−1)^d τ_{1,2} + (−1)^{d+d} τ_{1,2} ε_1) · e_{γ_3}`. -/
theorem wall1_sum_one (hℓ : ℓ < d) (hℓ1 : ℓ = 1) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) {r : Fin k} (hr : r ≠ 0) (hr1 : (r : ℕ) = 1) :
    ∑ᶠ c ∈ wallCells hℓ hn r, facetTerm o c =
      cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r) +
        (-1 : ℤ) ^ d • act d k n (Wk.flip r)
          (cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r)) +
        (-1 : ℤ) ^ d • act d k n (Wk.perm (Equiv.swap 0 r))
          (cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r)) +
        (-1 : ℤ) ^ (d + d) • act d k n (Wk.perm (Equiv.swap 0 r) * Wk.flip 0)
          (cellChain (γOddF hℓ hn r hr) (span_γOddF hℓ hn hr) (wallOr hℓ hn o r)) := by
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr1])
  have hsw : Equiv.swap (prevCol r) r ≠ 1 := swap_ne_one hr
  have hOS : γOddF hℓ hn r hr ≠ γSignF hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inr (single_ne_zero' r).symm)
  have hOE : γOddF hℓ hn r hr ≠ γEvenF hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inl hsw.symm)
  have hO3 : γOddF hℓ hn r hr ≠ γ33F hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inl hsw.symm)
  have hSE : γSignF hℓ hn r hr ≠ γEvenF hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inl hsw.symm)
  have hS3 : γSignF hℓ hn r hr ≠ γ33F hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inl hsw.symm)
  have hE3 : γEvenF hℓ hn r hr ≠ γ33F hℓ hn r hr :=
    freeCellOf_ne _ _ _ _ _ _ (Or.inr (single_ne_zero' _).symm)
  have hVf := mapsTo_wallV hℓ _ r (mapsTo_S_flip (d := d) (ℓ := ℓ) hr) (-1)
    (gapL_flip_one hℓ (by omega) hr1)
  have hVs := mapsTo_V1_swap hℓ hℓ1 hr1
  have hVsf := mapsTo_V1_swap_flip0 hℓ hℓ1 hr1
  rw [wallCells_one_one hℓ hn hr ⟨hr1, hℓ1⟩,
    finsum_mem_insert _ (by simp [hOS, hOE, hO3]) (Set.toFinite _),
    finsum_mem_insert _ (by simp [hSE, hS3]) (Set.toFinite _), finsum_mem_pair hE3,
    facetTerm_eq hℓ hn o _ (span_γOddF hℓ hn hr),
    facetTerm_eq hℓ hn o _ (span_γSignF hℓ hn hr hr1 (by omega)),
    facetTerm_eq hℓ hn o _ (span_γEvenF hℓ hn hr (by omega)),
    facetTerm_eq hℓ hn o _ (span_γ33F hℓ hℓ1 hn hr hr1)]
  have e1 := cellChain_eq_smul_act _ (cellAct_γOddF_flip hℓ hn hr) (span_γOddF hℓ hn hr)
    (span_γSignF hℓ hn hr hr1 (by omega)) hVf (wallOr hℓ hn o r) _ (neg_one_pow_eq_or ℤ d)
    (by rw [det_V1_flip1 hℓ (by omega) hr1 hVf, neg_one_pow_cast])
  have e2 := cellChain_eq_smul_act (Wk.perm (Equiv.swap 0 r))
    (by rw [← hp0]; exact cellAct_γOddF_swap hℓ hn hr) (span_γOddF hℓ hn hr)
    (span_γEvenF hℓ hn hr (by omega)) hVs (wallOr hℓ hn o r) _ (neg_one_pow_eq_or ℤ d)
    (by rw [det_V1_swap hℓ hℓ1 hr1 hVs, neg_one_pow_cast])
  have e3 := cellChain_eq_smul_act _ (cellAct_γOddF_swap_flip hℓ hn hr hr1) (span_γOddF hℓ hn hr)
    (span_γ33F hℓ hℓ1 hn hr hr1) hVsf (wallOr hℓ hn o r) _ (neg_one_pow_eq_or ℤ (d + d))
    (by rw [det_V1_swap_flip0 hℓ hℓ1 hr1 hVsf, neg_one_pow_cast])
  rw [e1, e2, e3]
  abel

/-! ### Splitting off the first walls -/

omit [NeZero k] in
theorem sum_eq_finsum_filter {M : Type*} [AddCommMonoid M] (f : Fin k → M) (P : Fin k → Prop)
    [DecidablePred P] : ∑ᶠ (r : Fin k) (_ : P r), f r = ∑ r ∈ Finset.univ.filter P, f r := by
  simp only [finsum_eq_if, finsum_eq_sum_of_fintype, Finset.sum_filter]

theorem sum_eq_add_finsum_one {M : Type*} [AddCommMonoid M] (f : Fin k → M) :
    ∑ r, f r = f 0 + ∑ᶠ (r : Fin k) (_ : 1 ≤ (r : ℕ)), f r := by
  rw [sum_eq_finsum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 2
  ext r
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  rw [fin_ne_zero_iff]
  omega

theorem sum_eq_add_add_finsum_two {M : Type*} [AddCommMonoid M] (hk : 2 ≤ k) (f : Fin k → M) :
    ∑ r, f r = f 0 + f ⟨1, hk⟩ + ∑ᶠ (r : Fin k) (_ : 2 ≤ (r : ℕ)), f r := by
  have h01 : (0 : Fin k) ≠ ⟨1, hk⟩ := fun h => by have := congrArg Fin.val h; simp at this
  rw [sum_eq_finsum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin k => 2 ≤ (r : ℕ)), add_comm]
  congr 1
  have : Finset.univ.filter (fun r : Fin k => ¬2 ≤ (r : ℕ)) = {0, ⟨1, hk⟩} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
      Finset.mem_singleton, fin_eq_iff_val, fin_val_zero]
    omega
  rw [this, Finset.sum_pair h01]

end HyperplaneEOT.Strata

namespace HyperplaneEOT

open Strata

variable {d k ℓ : ℕ} [NeZero k] {n : ℕ}

/-! ### The boundary formulas of Example 3.12 -/

/-- **Example 3.12, the facets of `θ` oriented by the walls.** For an orientation `o` of `θ`,
`∂e_θ` is the sum over the walls `V_r` of the cells `γ` of Example 3.12 on `V_r`, each oriented by
the orientation `o_r` of `V_r` induced by `o`:
`∂e_θ = (e_{γ_1} + e_{γ_2}) + ⋯ + (e_{γ_{2k−1}} + e_{γ_{2k}})` (with the four cells
`γ_3, γ_{31}, γ_{32}, γ_{33}` on `V_2` for `ℓ = 1`). -/
theorem example_3_12_boundary (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    bd d k n (eθ hℓ hn o) = ∑ r, ∑ᶠ (c : FCell d k n) (hc : c ∈ wallCells hℓ hn r),
      cellChain c (span_of_mem_wallCells hℓ hn hc) (wallOr hℓ hn o r) := by
  rw [bd_eθ]
  refine Finset.sum_congr rfl fun r _ => finsum_congr fun c => finsum_congr fun hc => ?_
  exact facetTerm_eq hℓ hn o c (span_of_mem_wallCells hℓ hn hc)

/-- **Relation (3.5) of Example 3.12** (`ℓ = 0`):
`∂e_θ = (1 + (−1)^d ε_1) · e_{γ_1} + ∑_{i=2}^{k} (1 + (−1)^d τ_{i−1,i}) · e_{γ_{2i−1}}`. -/
theorem example_3_12_rel_1 (hℓ : ℓ < d) (hℓ0 : ℓ = 0) (hn : n + 2 + ℓ = (d + 1) * k)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    bd d k n (eθ hℓ hn o) =
      (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0) +
        (-1 : ℤ) ^ d • act d k n (Wk.flip 0)
          (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0))) +
      ∑ᶠ (r : Fin k) (hr : 1 ≤ (r : ℕ)),
        (cellChain (γOddF hℓ hn r (fin_ne_zero_iff.2 (by omega)))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o r) +
          (-1 : ℤ) ^ d • act d k n (Wk.perm (Equiv.swap (prevCol r) r))
            (cellChain (γOddF hℓ hn r (fin_ne_zero_iff.2 (by omega)))
              (span_γOddF hℓ hn _) (wallOr hℓ hn o r))) := by
  rw [bd_eθ, sum_eq_add_finsum_one, wall0_sum, show d - ℓ = d by omega]
  congr 1
  refine finsum_congr fun r => finsum_congr fun hr => ?_
  exact wall_gen_sum hℓ hn o _ (Or.inl hℓ0)

/-- **Relation (3.6) of Example 3.12** (`ℓ = 1`):
`∂e_θ = (1 + (−1)^{d−1} ε_1) · e_{γ_1}
  + (1 + (−1)^d ε_2 + (−1)^d τ_{1,2} + (−1)^{d+d} τ_{1,2} ε_1) · e_{γ_3}
  + ∑_{i=3}^{k} (1 + (−1)^d τ_{i−1,i}) · e_{γ_{2i−1}}`. The paper writes `ε_1 τ_{1,2}` for the
element `τ_{1,2} ε_1` (first `ε_1`, then `τ_{1,2}`) that maps `γ_3` to `γ_{33}`. -/
theorem example_3_12_rel_2 (hℓ : ℓ < d) (hℓ1 : ℓ = 1) (hk : 2 ≤ k)
    (hn : n + 2 + ℓ = (d + 1) * k) (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    bd d k n (eθ hℓ hn o) =
      (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0) +
        (-1 : ℤ) ^ (d - 1) • act d k n (Wk.flip 0)
          (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0))) +
      (cellChain (γOddF hℓ hn ⟨1, hk⟩ (fin_ne_zero_iff.2 one_ne_zero))
          (span_γOddF hℓ hn _) (wallOr hℓ hn o ⟨1, hk⟩) +
        (-1 : ℤ) ^ d • act d k n (Wk.flip ⟨1, hk⟩)
          (cellChain (γOddF hℓ hn ⟨1, hk⟩ (fin_ne_zero_iff.2 one_ne_zero))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o ⟨1, hk⟩)) +
        (-1 : ℤ) ^ d • act d k n (Wk.perm (Equiv.swap 0 ⟨1, hk⟩))
          (cellChain (γOddF hℓ hn ⟨1, hk⟩ (fin_ne_zero_iff.2 one_ne_zero))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o ⟨1, hk⟩)) +
        (-1 : ℤ) ^ (d + d) • act d k n (Wk.perm (Equiv.swap 0 ⟨1, hk⟩) * Wk.flip 0)
          (cellChain (γOddF hℓ hn ⟨1, hk⟩ (fin_ne_zero_iff.2 one_ne_zero))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o ⟨1, hk⟩))) +
      ∑ᶠ (r : Fin k) (hr : 2 ≤ (r : ℕ)),
        (cellChain (γOddF hℓ hn r (fin_ne_zero_iff.2 (by omega)))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o r) +
          (-1 : ℤ) ^ d • act d k n (Wk.perm (Equiv.swap (prevCol r) r))
            (cellChain (γOddF hℓ hn r (fin_ne_zero_iff.2 (by omega)))
              (span_γOddF hℓ hn _) (wallOr hℓ hn o r))) := by
  rw [bd_eθ, sum_eq_add_add_finsum_two hk, wall0_sum,
    wall1_sum_one hℓ hℓ1 hn o (fin_ne_zero_iff.2 one_ne_zero) rfl, show d - ℓ = d - 1 by omega]
  congr 1
  refine finsum_congr fun r => finsum_congr fun hr => ?_
  exact wall_gen_sum hℓ hn o _ (Or.inr hr)

/-- **Relation (3.7) of Example 3.12** (`2 ≤ ℓ ≤ d − 1`):
`∂e_θ = (1 + (−1)^{d−ℓ} ε_1) · e_{γ_1} + (1 + (−1)^d ε_2) · e_{γ_3}
  + ∑_{i=3}^{k} (1 + (−1)^d τ_{i−1,i}) · e_{γ_{2i−1}}`. -/
theorem example_3_12_rel_3 (hℓ : ℓ < d) (hℓ2 : 2 ≤ ℓ) (hk : 2 ≤ k)
    (hn : n + 2 + ℓ = (d + 1) * k) (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    bd d k n (eθ hℓ hn o) =
      (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0) +
        (-1 : ℤ) ^ (d - ℓ) • act d k n (Wk.flip 0)
          (cellChain (γ₁F hℓ hn) (span_γ₁F hℓ hn) (wallOr hℓ hn o 0))) +
      (cellChain (γOddF hℓ hn ⟨1, hk⟩ (fin_ne_zero_iff.2 one_ne_zero))
          (span_γOddF hℓ hn _) (wallOr hℓ hn o ⟨1, hk⟩) +
        (-1 : ℤ) ^ d • act d k n (Wk.flip ⟨1, hk⟩)
          (cellChain (γOddF hℓ hn ⟨1, hk⟩ (fin_ne_zero_iff.2 one_ne_zero))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o ⟨1, hk⟩))) +
      ∑ᶠ (r : Fin k) (hr : 2 ≤ (r : ℕ)),
        (cellChain (γOddF hℓ hn r (fin_ne_zero_iff.2 (by omega)))
            (span_γOddF hℓ hn _) (wallOr hℓ hn o r) +
          (-1 : ℤ) ^ d • act d k n (Wk.perm (Equiv.swap (prevCol r) r))
            (cellChain (γOddF hℓ hn r (fin_ne_zero_iff.2 (by omega)))
              (span_γOddF hℓ hn _) (wallOr hℓ hn o r))) := by
  rw [bd_eθ, sum_eq_add_add_finsum_two hk, wall0_sum,
    wall1_sum_two hℓ hℓ2 hn o (fin_ne_zero_iff.2 one_ne_zero) rfl]
  congr 1
  refine finsum_congr fun r => finsum_congr fun hr => ?_
  exact wall_gen_sum hℓ hn o _ (Or.inr hr)

end HyperplaneEOT
