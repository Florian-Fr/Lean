module

public import AdmissiblePrescribable.PL.Inputs
public import AdmissiblePrescribable.Prescribable.Inputs

@[expose] public section

/-!
# The finger move and the global disjunction theorem

Statements of [paper, Lemma 5.1] (`FingerMove`) and [paper, Thm. 6.1] (`GlobalDisjunction`) in
the vocabulary of `PL/`, and what the paper derives from them by counting:
* [paper, Cor. 5.2] (`corollary_5_2`), from `FingerMove`;
* the last step of the proof of [paper, Thm. 7.1, (⇐)] (`exists_noCoincidence_of_phi_eq_zero`),
  from `GlobalDisjunction`: if `φ_f = 0`, the coincidences are removed in pairs of opposite
  signs.

`FingerMove` and `GlobalDisjunction` are results of the paper itself (adapting [MW14, Lem. 43]
and [AMSW, Thm. 1.11]), not cited results. Here they are hypotheses of the theorems that use
them. Both are proved: `fingerMove_unconditional` (`Results/CoreLemma.lean`) and
`Final.theorem_6_1` (`Results/Final.lean`).

## Hypotheses on the tuple

Both are stated as the paper uses them for Theorem 1.6 (b): for `r ≥ 2`, `d₁ ≤ ⋯ ≤ d_r ≤ d - 2`
and `∑ dᵢ = (r-1)d`, without the paper's `⌊d/2⌋ ≤ d₁`. By the remark after [paper, Thm. 7.1],
§§5–6 use that assumption only to see that two disjoint faces of dimensions `dᵢ` and `dⱼ` of a
`d_r`-dimensional complex have no common superface. That follows from the other assumptions:
`dᵢ + dⱼ ≥ d + 2r - 4 ≥ d > d_r - 1` (`add_le_add_of_sum_eq`, `not_subset_of_isExactCell`).

## Encoding

* "`K` is `d_r`-dimensional" is `∀ σ ∈ K.faces, ∃ i, #σ ≤ dᵢ + 1` (every face has dimension at
  most `max dᵢ`).
* `IsExactCell K dd σ`: `σ₁, …, σ_r` are pairwise disjoint faces of `K` with `dim σᵢ = dᵢ`. For
  `∑ dᵢ = (r-1)d` these are the top cells of `Π_r^{d₁,…,d_r}(K)` with factor dimensions in the
  order of `dd` (`IsExactCell.isCell`).
* Thm. 6.1 concludes that "the signed `(d₁, …, d_r)`-intersection points of `f'` are those of `f`,
  except `x` and `y`". `GlobalDisjunction` states this by counting: on every `τ` with
  `IsExactCell K dd τ`, for each sign `s = ±1`, `f'` has one coincidence of sign `s` fewer than
  `f` if `τ` is a permutation of `σ` (then `τ` has the coincidences of `σ`, permuted), and as many
  as `f` otherwise. The paper also has `f' = f` on `(K - σ₁) ∩ ⋯ ∩ (K - σ_r)`, which is not used.
* "General-position PL map" is `IsGP`, which lists the consequences of general position that
  §§5–7 use for intersection numbers (see `PL/Intersection.lean`), together with `IsStrongGP`
  (multiple-point sets of the expected dimension, `PL/StrongGP.lean`) where Thm. 6.1 needs it.
  `GlobalDisjunction` assumes and concludes `IsStrongGP`; `FingerMove` concludes it. Without it
  the point form of Thm. 6.1 is false: weak `IsGP` allows three sheets through one point, and
  then removing a coincidence of two of them while keeping the other coincidences is impossible.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-! ### Top cells in the order of `dd` -/

/-- `σ₁, …, σ_r` are pairwise disjoint faces of `K` with `dim σᵢ = dᵢ`. -/
def IsExactCell (K : Cx N) (dd : Fin r → ℕ) (σ : Fin r → Finset (Fin (N + 1))) : Prop :=
  (∀ i, σ i ∈ K.faces) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ∀ i, #(σ i) = dd i + 1

/-- `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces `σᵢ` of `K` with `dim σᵢ = dᵢ`
([paper, Thm. 7.1 (1)]). -/
def NoCoincidenceEq (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∀ σ, IsExactCell K dd σ → ¬ ImagesMeet f σ

theorem IsExactCell.disjFaces {K : Cx N} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : IsExactCell K dd σ) : DisjFaces dd σ :=
  ⟨fun i => ⟨K.nonempty_of_mem _ (h.1 i), (h.2.2 i).le⟩, h.2.1⟩

theorem NoCoincidence.noCoincidenceEq {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (h : NoCoincidence K dd f) : NoCoincidenceEq K dd f :=
  fun σ hσ => h σ hσ.disjFaces hσ.1

theorem DisjFaces.isPiCell {K : Cx N} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : DisjFaces dd σ) (hK : ∀ i, σ i ∈ K.faces) : IsPiCell K dd σ :=
  ⟨hK, h.2, 1, fun i => (h.1 i).2⟩

theorem IsExactCell.prodDim_eq {K : Cx N} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : IsExactCell K dd σ) : prodDim σ = ∑ i, dd i := by
  refine sum_congr rfl fun i _ => ?_
  rw [dims, h.2.2 i, Nat.add_sub_cancel]

theorem IsExactCell.isCell {K : Cx N} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : IsExactCell K dd σ) (hsum : ∑ i, dd i = (r - 1) * d) : IsCell K dd ((r - 1) * d) σ :=
  ⟨h.disjFaces.isPiCell h.1, by rw [h.prodDim_eq, hsum]⟩

/-- Faces with `dim σᵢ ≤ dᵢ` span a cell of `Π_r^{d₁,…,d_r}(K)` that has dimension `< (r-1)d` or
is a top cell with `dim σᵢ = dᵢ`. -/
theorem DisjFaces.prodDim_lt_or_isExactCell {K : Cx N} {dd : Fin r → ℕ}
    {σ : Fin r → Finset (Fin (N + 1))} (h : DisjFaces dd σ) (hK : ∀ i, σ i ∈ K.faces)
    (hsum : ∑ i, dd i = (r - 1) * d) : prodDim σ < (r - 1) * d ∨ IsExactCell K dd σ := by
  rcases lt_or_ge (prodDim σ) ((r - 1) * d) with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ⟨hK, h.2, fun i => ?_⟩
    have hle : ∀ i ∈ (univ : Finset (Fin r)), dims σ i ≤ dd i := fun i _ => by
      have := (h.1 i).2
      unfold dims
      omega
    have heq := (sum_eq_sum_iff_of_le hle).1
      (le_antisymm (sum_le_sum hle) (by rw [hsum]; exact hge)) i (mem_univ i)
    have hne := (h.1 i).1.card_pos
    unfold dims at heq
    omega

/-- A general-position map without coincidences on the top cells `IsExactCell` has none at all:
the other cells have dimension `< (r-1)d` [paper, end of proof of Thm. 7.1]. -/
theorem IsGP.noCoincidence {K : Cx N} {dd : Fin r → ℕ} {g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hg : IsGP K dd g) (hsum : ∑ i, dd i = (r - 1) * d)
    (hall : ∀ τ, IsExactCell K dd τ → interPts g τ = ∅) : NoCoincidence K dd g := by
  intro σ hσ hK hm
  rw [imagesMeet_iff_interPts_nonempty] at hm
  rcases hσ.prodDim_lt_or_isExactCell hK hsum with hlt | hex
  · rw [hg.interPts_eq_empty (hσ.isPiCell hK) hlt] at hm
    exact Set.not_nonempty_empty hm
  · rw [hall σ hex] at hm
    exact Set.not_nonempty_empty hm

/-! ### The remark after Theorem 7.1 -/

/-- [paper, remark after Thm. 7.1]: if `dᵢ ≤ d - 2` for all `i` and `∑ dᵢ = (r-1)d`, then
`dᵢ + dⱼ ≥ (r-1)d - (r-2)(d-2) = d + 2r - 4` for `i ≠ j`. -/
theorem add_le_add_of_sum_eq {dd : Fin r → ℕ} (hr : 2 ≤ r) (hdd : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) {i j : Fin r} (hij : i ≠ j) :
    d + 2 * r ≤ dd i + dd j + 4 := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have h1 : ∑ k, dd k = dd i + (dd j + ∑ k ∈ (univ.erase i).erase j, dd k) := by
    rw [add_sum_erase _ _ hj, add_sum_erase _ _ (mem_univ i)]
  have hcard : #((univ.erase i).erase j) = r - 2 := by
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have h2 : ∑ k ∈ (univ.erase i).erase j, dd k ≤ (r - 2) * (d - 2) := by
    calc ∑ k ∈ (univ.erase i).erase j, dd k ≤ ∑ _k ∈ (univ.erase i).erase j, (d - 2) :=
          sum_le_sum fun k _ => by have := hdd k; omega
      _ = (r - 2) * (d - 2) := by rw [sum_const, hcard, smul_eq_mul]
  have hd : 2 ≤ d := le_trans (by omega) (hdd i)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [show r' + 2 - 1 = r' + 1 by omega] at hsum
  rw [show r' + 2 - 2 = r' by omega, show d' + 2 - 2 = d' by omega] at h2
  have e : (r' + 1) * (d' + 2) = r' * d' + 2 * r' + d' + 2 := by ring
  linarith

/-- [paper, remark after Thm. 7.1]: `dᵢ ≤ d - 2` and `∑ dᵢ = (r-1)d` give `dᵢ ≥ 2`. -/
theorem two_le_of_sum_eq {dd : Fin r → ℕ} (hr : 2 ≤ r) (hdd : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (i : Fin r) : 2 ≤ dd i := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨j, hj⟩ := exists_ne i
  have := add_le_add_of_sum_eq hr hdd hsum hj.symm
  have := hdd j
  omega

/-- [paper, remark after Thm. 7.1]: `dᵢ ≤ d - 2` and `∑ dᵢ = (r-1)d` give `max dᵢ ≥ ⌈d/2⌉`. -/
theorem exists_le_two_mul_of_sum_eq {dd : Fin r → ℕ} (hr : 2 ≤ r) (hdd : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) : ∃ i, d ≤ 2 * dd i := by
  have i : Fin r := ⟨0, by omega⟩
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨j, hj⟩ := exists_ne i
  have := add_le_add_of_sum_eq hr hdd hsum hj.symm
  rcases le_total (dd i) (dd j) with h | h
  · exact ⟨j, by omega⟩
  · exact ⟨i, by omega⟩

/-- [paper, remark after Thm. 7.1]: under `dᵢ ≤ d - 2` and `∑ dᵢ = (r-1)d`, `d ≥ 5` iff
`d_r ≥ 3`. -/
theorem five_le_iff_exists_three_le {dd : Fin r → ℕ} (hr : 2 ≤ r) (hdd : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) : 5 ≤ d ↔ ∃ i, 3 ≤ dd i := by
  constructor
  · intro hd
    by_contra h
    push Not at h
    have h2 : ∑ i, dd i ≤ ∑ _i : Fin r, 2 := sum_le_sum fun i _ => by have := h i; omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum] at h2
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    rw [show r' + 2 - 1 = r' + 1 by omega] at h2
    nlinarith
  · rintro ⟨i, hi⟩
    have := hdd i
    omega

/-- [paper, remark after Thm. 7.1; remark after Thm. 6.1]: for `i ≠ j`, the faces `σᵢ` and `σⱼ`
of a top cell have no common superface in a `d_r`-dimensional complex. -/
theorem not_subset_of_isExactCell {K : Cx N} {dd : Fin r → ℕ} (hr : 2 ≤ r)
    (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hK : ∀ τ ∈ K.faces, ∃ k, #τ ≤ dd k + 1) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsExactCell K dd σ) {i j : Fin r} (hij : i ≠ j) {τ : Finset (Fin (N + 1))}
    (hτ : τ ∈ K.faces) : ¬ σ i ∪ σ j ⊆ τ := by
  intro hsub
  obtain ⟨k, hk⟩ := hK τ hτ
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint (hσ.2.1 i j hij), hσ.2.2 i, hσ.2.2 j] at h1
  have := add_le_add_of_sum_eq hr hdd hsum hij
  have := hdd k
  omega

/-! ### Lemma 5.1 and Theorem 6.1 as hypotheses -/

/-- **Lemma 5.1** (`r`-fold finger move) [paper]: let `r ≥ 2`, `d₁ ≤ ⋯ ≤ d_r ≤ d - 2` with
`∑ dᵢ = (r-1)d`, `K` a `d_r`-dimensional complex, `f : |K| → ℝ^d` a general-position PL map,
`ε = ±1`, and `μ` a codimension-one cell of `Π_r^{d₁,…,d_r}(K)`. Then there is a general-position
PL map `g` with `φ_g = φ_f + ε δ c_μ`.

This is a result of the paper (adapting [MW14, Lem. 43]), not a cited one. It is proved:
`fingerMove_unconditional` (`Results/CoreLemma.lean`). The paper's `⌊d/2⌋ ≤ d₁` is dropped, as
in the paper's own use for Theorem 1.6 (b) (see the module docstring). The map `g` is also
strongly in general position. -/
def FingerMove (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → Monotone dd → (∀ i, dd i + 2 ≤ d) → ∑ i, dd i = (r - 1) * d →
    ∀ (N : ℕ) (K : Cx N), (∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) →
      ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f →
      ∀ μ : Fin r → Finset (Fin (N + 1)), IsCell K dd ((r - 1) * d - 1) μ →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
        ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsStrongGP K g ∧
          phi K dd g = phi K dd f + ε • cobdry K dd (orbitCochain d μ)

/-- **Theorem 6.1** (global disjunction) [paper]: let `r ≥ 2`, `d ≥ 5`,
`d₁ ≤ ⋯ ≤ d_r ≤ d - 2` with `d_r ≥ 3` and `∑ dᵢ = (r-1)d`, `K` a `d_r`-dimensional complex and
`f : |K| → ℝ^d` a general-position PL map. If `x, y` are coincidences of opposite signs of `f` on
pairwise disjoint faces `σ₁, …, σ_r` with `dim σᵢ = dᵢ`, there is a general-position PL map `f'`
whose signed `(d₁, …, d_r)`-intersection points are those of `f` except `x` and `y`.

Counting form, see the module docstring. "General position" is `IsGP ∧ IsStrongGP`, for `f` and
for `f'`. This is a result of the paper (adapting [AMSW, Thm. 1.11]), not a cited one; the
paper's proof uses [AMSW, Lem. 2.1] (the paper's Lemma 6.2). It is proved: `Final.theorem_6_1`
(`Results/Final.lean`), along the route of `docs/routes.tex`. The paper's `⌊d/2⌋ ≤ d₁` is
dropped, as for `FingerMove`. -/
def GlobalDisjunction (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 5 ≤ d → Monotone dd → (∀ i, dd i + 2 ≤ d) → (∃ i, 3 ≤ dd i) →
    ∑ i, dd i = (r - 1) * d →
    ∀ (N : ℕ) (K : Cx N), (∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) →
      ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f → IsStrongGP K f →
      ∀ σ : Fin r → Finset (Fin (N + 1)), IsExactCell K dd σ →
      ∀ x ∈ interPts f σ, ∀ y ∈ interPts f σ, localSign f σ x = 1 → localSign f σ y = -1 →
        ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f' ∧ IsStrongGP K f' ∧
          ∀ τ, IsExactCell K dd τ → ∀ s : ℤ, (s = 1 ∨ s = -1) →
            ((∃ π : Equiv.Perm (Fin r), tupAct π σ = τ) →
                signCount f' τ s + 1 = signCount f τ s) ∧
              ((∀ π : Equiv.Perm (Fin r), tupAct π σ ≠ τ) → signCount f' τ s = signCount f τ s)

/-- `GlobalDisjunction` for one dimension vector `dd`: the conclusion of Theorem 6.1 for `dd`.
`GlobalDisjunction.at` checks that it is the body of `GlobalDisjunction`. -/
def GlobalDisjunctionAt (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N), (∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) →
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f → IsStrongGP K f →
    ∀ σ : Fin r → Finset (Fin (N + 1)), IsExactCell K dd σ →
    ∀ x ∈ interPts f σ, ∀ y ∈ interPts f σ, localSign f σ x = 1 → localSign f σ y = -1 →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f' ∧ IsStrongGP K f' ∧
        ∀ τ, IsExactCell K dd τ → ∀ s : ℤ, (s = 1 ∨ s = -1) →
          ((∃ π : Equiv.Perm (Fin r), tupAct π σ = τ) →
              signCount f' τ s + 1 = signCount f τ s) ∧
            ((∀ π : Equiv.Perm (Fin r), tupAct π σ ≠ τ) → signCount f' τ s = signCount f τ s)

theorem GlobalDisjunction.at {dd : Fin r → ℕ} (gd : GlobalDisjunction r d) (hr : 2 ≤ r)
    (hd : 5 ≤ d) (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) : GlobalDisjunctionAt r d dd :=
  gd dd hr hd hmono hdd h3 hsum

/-! ### Corollary 5.2 -/

/-- **Corollary 5.2** [paper]: under the hypotheses of Lemma 5.1, if
`[φ_f] = 0 ∈ H^{(r-1)d}_{𝔖_r}(Π_r^{d₁,…,d_r}(K); ±ℤ)` then `φ_g = 0` for some general-position PL
map `g` (strongly in general position if `f` is). Write `φ_f = δ c` and remove `c` one orbit
cochain at a time: induction on `‖c‖` (`exists_cnorm_sub_orbitCochain_lt`). -/
theorem corollary_5_2 (fm : FingerMove r d) (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) {K : Cx N}
    (hK : ∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) (hfs : IsStrongGP K f)
    (hφ : IsEqCoboundary K dd d ((r - 1) * d - 1) (phi K dd f)) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsStrongGP K g ∧ phi K dd g = 0 := by
  obtain ⟨c, hc, he, hfc⟩ := hφ
  induction hn : cnorm c using Nat.strong_induction_on generalizing c f with
  | _ n ih =>
    by_cases h0 : c = 0
    · exact ⟨f, hf, hfs, by rw [hfc, h0, cobdry_zero]⟩
    obtain ⟨μ, hμ, ε, hε, hlt⟩ := exists_cnorm_sub_orbitCochain_lt hc he h0
    obtain ⟨g, hg, hgs, hgφ⟩ := fm dd hr hmono hdd hsum N K hK f hf μ hμ (-ε)
      (by rcases hε with rfl | rfl <;> simp)
    refine ih _ (hn ▸ hlt) (c := c - ε • orbitCochain d μ) (f := g) hg hgs
      (hc.sub ((isCochain_orbitCochain hμ d).smul ε))
      (he.sub ((isEquivariant_orbitCochain hμ.1 d).smul ε)) ?_ rfl
    rw [hgφ, hfc, cobdry_sub, cobdry_smul, neg_smul, ← sub_eq_add_neg]

/-! ### Removing the coincidences in pairs -/

/-- [paper, proof of Thm. 7.1, (⇐)], last step: if `φ_f = 0`, the coincidences on each top cell
come in pairs of opposite signs (`IsGP.exists_opposite`). Removing one pair at a time with
`GlobalDisjunction` (induction on the number of coincidences on the top cells) gives a
general-position map without coincidences on faces with `dim σᵢ ≤ dᵢ` (`IsGP.noCoincidence`).
Strong general position is kept along the induction, as `GlobalDisjunction` requires it.
This form uses Theorem 6.1 only for `dd` (`GlobalDisjunctionAt`). -/
theorem exists_noCoincidence_of_phi_eq_zero_at {dd : Fin r → ℕ}
    (gd : GlobalDisjunctionAt r d dd) (hsum : ∑ i, dd i = (r - 1) * d) {K : Cx N}
    (hK : ∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) (hfs : IsStrongGP K f) (hφ : phi K dd f = 0) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsStrongGP K g ∧ NoCoincidence K dd g := by
  classical
  let T : Finset (Fin r → Finset (Fin (N + 1))) := univ.filter (IsExactCell K dd)
  let M : ((Fin (N + 1) → ℝ) → Fin d → ℝ) → ℕ := fun g => ∑ τ ∈ T, (interPts g τ).ncard
  suffices key : ∀ n, ∀ g, IsGP K dd g → IsStrongGP K g →
      (∀ τ, IsExactCell K dd τ → interNum g τ = 0) →
      M g = n → ∃ g', IsGP K dd g' ∧ IsStrongGP K g' ∧ NoCoincidence K dd g' by
    refine key _ f hf hfs (fun τ hτ => ?_) rfl
    have := congrFun hφ τ
    simpa [phi, hτ.isCell hsum] using this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hg hgs h0 hn
  by_cases hall : ∀ τ, IsExactCell K dd τ → interPts g τ = ∅
  · exact ⟨g, hg, hgs, hg.noCoincidence hsum hall⟩
  push Not at hall
  obtain ⟨σ, hσ, hne⟩ := hall
  obtain ⟨x, hx, y, hy, hx1, hy1⟩ :=
    hg.exists_opposite (hσ.isCell hsum) (h0 σ hσ) hne
  obtain ⟨g', hg', hgs', hcount⟩ := gd N K hK g hg hgs σ hσ x hx y hy hx1 hy1
  have hstep : ∀ τ, IsExactCell K dd τ →
      (interPts g' τ).ncard ≤ (interPts g τ).ncard ∧ interNum g' τ = interNum g τ ∧
        ((∃ π : Equiv.Perm (Fin r), tupAct π σ = τ) →
          (interPts g' τ).ncard < (interPts g τ).ncard) := by
    intro τ hτ
    have hτc := hτ.isCell hsum
    have e1 := hg.ncard_interPts hτc
    have e1' := hg'.ncard_interPts hτc
    have e2 := hg.interNum_eq hτc
    have e2' := hg'.interNum_eq hτc
    obtain ⟨a1, b1⟩ := hcount τ hτ 1 (Or.inl rfl)
    obtain ⟨a2, b2⟩ := hcount τ hτ (-1) (Or.inr rfl)
    by_cases horb : ∃ π : Equiv.Perm (Fin r), tupAct π σ = τ
    · have h1 := a1 horb
      have h2 := a2 horb
      exact ⟨by omega, by rw [e2, e2']; omega, fun _ => by omega⟩
    · push Not at horb
      have h1 := b1 horb
      have h2 := b2 horb
      exact ⟨by omega, by rw [e2, e2', h1, h2], fun ⟨π, hπ⟩ => absurd hπ (horb π)⟩
  refine ih (M g') ?_ g' hg' hgs' (fun τ hτ => (hstep τ hτ).2.1.trans (h0 τ hτ)) rfl
  rw [← hn]
  exact sum_lt_sum (fun τ hτ => (hstep τ (mem_filter.1 hτ).2).1)
    ⟨σ, mem_filter.2 ⟨mem_univ σ, hσ⟩, (hstep σ hσ).2.2 ⟨1, tupAct_one σ⟩⟩

/-- [paper, proof of Thm. 7.1, (⇐)], last step, from `GlobalDisjunction`
(`exists_noCoincidence_of_phi_eq_zero_at`). -/
theorem exists_noCoincidence_of_phi_eq_zero (gd : GlobalDisjunction r d) (hr : 2 ≤ r)
    (hd : 5 ≤ d) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) {K : Cx N}
    (hK : ∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) (hfs : IsStrongGP K f) (hφ : phi K dd f = 0) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsStrongGP K g ∧ NoCoincidence K dd g :=
  exists_noCoincidence_of_phi_eq_zero_at (gd.at hr hd hmono hdd h3 hsum) hsum hK hf hfs hφ

end AdmissiblePrescribable

end
