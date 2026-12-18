module

public import HyperplaneEOT.StrataExamples

@[expose] public section

/-!
# arXiv:1509.02959, Section 3: statements under the paper's numbering

The results of Section 3 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane
mass partitions via relative equivariant obstruction theory* (arXiv:1509.02959), restated from
`HyperplaneEOT.StrataBasic`, `HyperplaneEOT.StrataCones`, `HyperplaneEOT.StrataModel` and
`HyperplaneEOT.StrataExamples`.

Conventions: `Amb d k = (ℝ^{d+1})^k` with columns `x 0, …, x (k−1)`; a symbol `(σ|I|S)` is a
permutation `σ` of `Fin k` (the position `t` holds the column `σ t`), indices `I t ∈ {1, …, d+2}`
(`IsSymbol d I`) and signs `S t ∈ ℤ/2` (`0` for `+`, `1` for `−`); `cone σ I S = C^S_I(σ)`,
`cell σ I S = D^S_I(σ) = C^S_I(σ) ∩ S(ℝ^{(d+1)×k})`; the group `W_k = (ℤ/2)^k ⋊ 𝔖_k` acts by
`wkAct` (`ε_r = Wk.flip r` negates the column `r`, `π = Wk.perm π` moves the column `r` to `π r`).
The join `X_{d,k}` is the unit sphere `joinSphere d k`, with `λ_i = |x_i|²`.

The regular CW structure (Proposition 3.7 and the CW part of Theorem 3.11) is in
`HyperplaneEOT.StrataCW`; the cellular boundary formulas of Example 3.12 are not formalized. The
dimension of a stratum `D^S_I(σ)` is `cellDim σ I S = dim C^S_I(σ) − 1`, with `dim` the dimension
of the linear span.
-/

noncomputable section

open Set TopComb.MassPartition HyperplaneEOT.Strata
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree)

namespace HyperplaneEOT

/-! ### Section 3.1 -/

/-- **Definition 3.1** of arXiv:1509.02959: a stratification of `V` by cones associated to the
arrangement `A` is a finite family of nonempty relatively open polyhedral cones partitioning `V`
such that the closure of each cone and each subspace of `A` are unions of cones of the family. -/
theorem definition_3_1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Set (Submodule ℝ V)) (C : Set (Set V)) :
    IsConeStratification A C ↔
      C.Finite ∧ (∀ c ∈ C, c.Nonempty) ∧ (∀ c ∈ C, IsRelOpenPolyCone c) ∧ ⋃₀ C = univ ∧
        C.PairwiseDisjoint id ∧ (∀ c ∈ C, IsUnionOf C (closure c)) ∧
          ∀ L ∈ A, IsUnionOf C (L : Set V) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- **Example 3.2** of arXiv:1509.02959: the flag `V ⊃ L⁽¹⁾ ⊃ ⋯ ⊃ L⁽ʳ⁾ = L`,
`L⁽ⁱ⁾ = ker φ₁ ∩ ⋯ ∩ ker φᵢ`, with `dim L⁽ⁱ⁾ = dim V − i` (the functionals `φ` are jointly
surjective) gives a stratification by cones associated to `{L}`. -/
theorem example_3_2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}
    {φ : Fin r → V →L[ℝ] ℝ} (hφ : Function.Surjective (flagVal φ)) :
    IsConeStratification {flagSubspace φ} (flagStrata φ) :=
  isConeStratification_flagStrata hφ

/-- **Definition 3.3** of arXiv:1509.02959: the common refinement of stratifications `C i`
consists of the nonempty intersections `⋂ i, c i` with `c i ∈ C i`. -/
theorem definition_3_3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    (C : ι → Set (Set V)) (c : Set V) :
    c ∈ commonRefinement C ↔ c.Nonempty ∧ ∃ f : ι → Set V, (∀ i, f i ∈ C i) ∧ c = ⋂ i, f i :=
  Iff.rfl

/-- **Lemma 3.4** of arXiv:1509.02959: for relatively open convex sets with nonempty intersection,
the closure of the intersection is the intersection of the closures. -/
theorem lemma_3_4 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} {A : ι → Set V} (hconv : ∀ i, Convex ℝ (A i))
    (hrel : ∀ i, intrinsicInterior ℝ (A i) = A i) (hne : (⋂ i, A i).Nonempty) :
    closure (⋂ i, A i) = ⋂ i, closure (A i) :=
  closure_iInter_eq_iInter_closure hconv hrel hne

/-- **Proposition 3.5** of arXiv:1509.02959: the common refinement of stratifications by cones
associated to arrangements `A i` is a stratification by cones associated to `⋃ i, A i`. -/
theorem proposition_3_5 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Finite ι] {A : ι → Set (Submodule ℝ V)}
    {C : ι → Set (Set V)} (hC : ∀ i, IsConeStratification (A i) (C i)) :
    IsConeStratification (⋃ i, A i) (commonRefinement C) :=
  IsConeStratification.commonRefinement hC

/-- **Example 3.6** of arXiv:1509.02959: the common refinement of the flag stratifications of
the subspaces `L_a` of an arrangement is a stratification by cones associated to it. -/
theorem example_3_6 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι] {r : ι → ℕ} (φ : (a : ι) → Fin (r a) → V →L[ℝ] ℝ)
    (hφ : ∀ a, Function.Surjective (flagVal (φ a))) :
    IsConeStratification (range fun a => flagSubspace (φ a))
      (commonRefinement fun a => flagStrata (φ a)) :=
  isConeStratification_refinement_flagStrata φ hφ

/-! ### Section 3.2 -/

/-- Section 3.2 of arXiv:1509.02959: the stratification `𝒞` of `ℝ^{(d+1)×k}` (common refinement
of the flag stratifications of the subspaces `L_r`, `L^±_{r,s}`, `arrFlag`) is a stratification by
cones associated to the arrangement `𝒜 = {L_r, L^+_{r,s}, L^-_{r,s}}`, and it coincides with the
family `𝒞'` of the cones `C^S_I(σ)`. -/
theorem section_3_2_coneStrat_eq_coneFamily (d k : ℕ) :
    IsConeStratification (range fun a : ArrIdx k => flagSubspace (arrFlag (d := d) a))
      (coneStrat d k) ∧ coneStrat d k = coneFamily d k :=
  ⟨isConeStratification_coneStrat, coneStrat_eq_coneFamily⟩

/-- Section 3.2 of arXiv:1509.02959: `dim C^S_I(σ) = (d + 2) k − (i_1 + ⋯ + i_k)`. -/
theorem section_3_2_cone_dim {d k : ℕ} (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ}
    (S : Fin k → ZMod 2) (hI : IsSymbol d I) :
    coneDim (cone (d := d) σ I S) = (d + 2) * k - ∑ t, I t :=
  coneDim_cone σ S hI

/-- Section 3.2 of arXiv:1509.02959: two cones `C^S_I(σ)`, `C^{S'}_{I'}(σ')` that meet are equal
(the paper states this for `σ = σ'`). -/
theorem section_3_2_cone_eq_of_mem {d k : ℕ} {σ σ' : Equiv.Perm (Fin k)} {I I' : Fin k → ℕ}
    {S S' : Fin k → ZMod 2} (hI : IsSymbol d I) (hI' : IsSymbol d I') {x : Amb d k}
    (hx : x ∈ cone σ I S) (hx' : x ∈ cone σ' I' S') : cone (d := d) σ I S = cone σ' I' S' :=
  cone_eq_of_mem hI hI' hx hx'

/-- **Lemma 3.8** of arXiv:1509.02959: `⋃ 𝒞' = ℝ^{(d+1)×k}`. -/
theorem lemma_3_8 (d k : ℕ) : ⋃₀ coneFamily d k = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨σ, I, S, hI, hx⟩ := exists_mem_cone x
    exact ⟨_, ⟨σ, I, S, hI, rfl⟩, hx⟩

/-- **Example 3.9** of arXiv:1509.02959: for `d = 0` and `k = 2`, `𝒞'` consists of exactly the
17 cones `ex39Cone` (the identities for the 32 symbols are `Strata.ex39_…`). -/
theorem example_3_9 : coneFamily 0 2 = range ex39Cone ∧ (coneFamily 0 2).ncard = 17 :=
  ex39_family

/-- **Example 3.9** of arXiv:1509.02959: the dimensions `2`, `1`, `1`, `0` of the cones with
`I = (1, 1)`, `(1, 2)`, `(2, 1)`, `(2, 2)`. -/
theorem example_3_9_dim (σ : Equiv.Perm (Fin 2)) (S : Fin 2 → ZMod 2) :
    coneDim (cone (d := 0) σ ![1, 1] S) = 2 ∧ coneDim (cone (d := 0) σ ![1, 2] S) = 1 ∧
      coneDim (cone (d := 0) σ ![2, 1] S) = 1 ∧ coneDim (cone (d := 0) σ ![2, 2] S) = 0 :=
  ex39_dim σ S

/-- **Example 3.10** of arXiv:1509.02959: the stratum of the symbol `(2143 | 2,3,1,4 | +,−,+,−)`
for `d = 2`, `k = 4`, and `C^{+,−,+,−}_{2,3,1,4}(2143) = C^{+,−,−,+}_{2,3,1,4}(2134)`. -/
theorem example_3_10 :
    cone (d := 2) (k := 4) perm2143 ![2, 3, 1, 4] ![0, 1, 0, 1] =
      {x | 0 = x 1 0 ∧ x 1 0 = -x 0 0 ∧ -x 0 0 < x 3 0 ∧ x 3 0 = -x 2 0 ∧
        0 < x 1 1 ∧ x 1 1 = -x 0 1 ∧ x 3 1 = -x 2 1 ∧
        x 1 2 < -x 0 2 ∧ x 3 2 = -x 2 2} ∧
    cone (d := 2) (k := 4) perm2143 ![2, 3, 1, 4] ![0, 1, 0, 1] =
      cone (Equiv.swap 0 1) ![2, 3, 1, 4] ![0, 1, 1, 0] :=
  ⟨ex310_cone, ex310_eq⟩

/-! ### Section 3.3: Theorem 3.11 without the CW structure -/

/-- **Theorem 3.11** of arXiv:1509.02959, the strata: the sets `D^S_I(σ)` with
`I ≠ (d + 2, …, d + 2)` are nonempty (exactly these are), cover `X_{d,k}`, and two of them are
equal or disjoint. -/
theorem theorem_3_11_strata (d k : ℕ) :
    (∀ σ I S, IsSymbol d I → ((cell (d := d) (k := k) σ I S).Nonempty ↔ ∃ t, I t ≠ d + 2)) ∧
    ⋃₀ {c | ∃ σ I S, IsSymbol d I ∧ (∃ t, I t ≠ d + 2) ∧ c = cell (d := d) (k := k) σ I S} =
      joinSphere d k ∧
    ∀ σ σ' I I' S S', IsSymbol d I → IsSymbol d I' →
      cell (d := d) (k := k) σ I S = cell σ' I' S' ∨ Disjoint (cell (d := d) σ I S) (cell σ' I' S')
    :=
  ⟨fun _ _ S hI => cell_nonempty_iff S hI, sUnion_cell,
    fun σ σ' _ _ S S' hI hI' => cell_eq_or_disjoint σ σ' S S' hI hI'⟩

/-- **Theorem 3.11** of arXiv:1509.02959: `D^S_I(σ)` has dimension
`(d + 2) k − (i_1 + ⋯ + i_k) − 1` (dimension of the spanned cone minus one). -/
theorem theorem_3_11_dim {d k : ℕ} (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ}
    (S : Fin k → ZMod 2) (hI : IsSymbol d I) :
    cellDim (d := d) σ I S = (((d + 2) * k - ∑ t, I t : ℕ) : ℤ) - 1 := by
  rw [cellDim, coneDim_cone σ S hI]

/-- **Theorem 3.11** of arXiv:1509.02959, formula (3.3): `π · D^S_I(σ) = D^S_I(πσ)`. -/
theorem theorem_3_11_action_perm {d k : ℕ} (π σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ)
    (S : Fin k → ZMod 2) : wkAct (Wk.perm π) '' cell (d := d) σ I S = cell (π * σ) I S :=
  wkAct_perm_image_cell π σ I S

/-- **Theorem 3.11** of arXiv:1509.02959, formula (3.4): the antipode `ε_r` of the column `r`
changes the sign at the position `σ⁻¹(r)` holding that column; for `σ = id` this is the printed
`ε_t · D^{…,s_t,…}_I(σ) = D^{…,−s_t,…}_I(σ)`. -/
theorem theorem_3_11_action_flip {d k : ℕ} (r : Fin k) (σ : Equiv.Perm (Fin k))
    (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    wkAct (Wk.flip r) '' cell (d := d) σ I S = cell σ I (S + Pi.single (σ.symm r) 1) ∧
      wkAct (Wk.flip r) '' cell (d := d) 1 I S = cell 1 I (S + Pi.single r 1) :=
  ⟨wkAct_flip_image_cell r σ I S, wkAct_flip_image_cell_one r I S⟩

/-- **Theorem 3.11** of arXiv:1509.02959 (without the CW structure): the strata of dimension
`N₁ = (d + 1) k − 1` form one free `W_k`-orbit. -/
theorem theorem_3_11_top_orbit {d k : ℕ} (hk : 1 ≤ k) :
    (∀ σ I S, IsSymbol d I → cellDim (d := d) σ I S = N₁ d k →
      ∃ g : Wk k, cell σ I S = wkAct g '' topCell d k) ∧
    (∀ g h : Wk k, wkAct g '' topCell d k = wkAct h '' topCell d k → g = h) :=
  top_cells_one_orbit hk

/-- **Theorem 3.11** of arXiv:1509.02959 (without the CW structure): for `d ≥ 1` the strata of
dimension `N₁ − 1` form `k` free `W_k`-orbits. -/
theorem theorem_3_11_codim_one_orbits {d k : ℕ} (hd : 1 ≤ d) :
    (∀ σ I S, IsSymbol d I → cellDim (d := d) σ I S = N₁ d k - 1 →
      ∃ (t : Fin k) (g : Wk k), cell σ I S = wkAct g '' codimOneCell d t) ∧
    (∀ (t t' : Fin k) (g g' : Wk k),
      wkAct g '' codimOneCell d t = wkAct g' '' codimOneCell d t' → t = t' ∧ g = g') :=
  codim_one_cells_k_orbits hd

/-- **Theorem 3.11** of arXiv:1509.02959, last statement (without the CW structure): the union
of the strata with `i_s = d + 2` for some `s` is `X^{>1}_{d,k}`, the set of points of `X_{d,k}`
with a nontrivial stabilizer in `W_k`. -/
theorem theorem_3_11_nonFree (d k : ℕ) :
    ⋃₀ {c | ∃ σ I S, IsSymbol d I ∧ (∃ t, I t = d + 2) ∧ c = cell (d := d) (k := k) σ I S} =
      {z | z ∈ joinSphere d k ∧ ∃ g : Wk k, g ≠ 1 ∧ wkAct g z = z} := by
  rw [sUnion_cell_nonFree]
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_joinNonFree_iff]

/-! ### Example 3.12 -/

/-- **Example 3.12** of arXiv:1509.02959: `θ = D^{+,…,+}_{ℓ+1,1,…,1}(id)` is given by
`0 <_{ℓ+1} x_1 <_1 x_2 <_1 ⋯ <_1 x_k`, has dimension `N₁ − ℓ`, and its boundary lies in
`V_1 ∪ ⋯ ∪ V_k`. -/
theorem example_3_12_theta {d k ℓ : ℕ} [NeZero k] (hℓ : ℓ ≤ d + 1) :
    cone (d := d) (k := k) 1 (ex312ThetaIdx ℓ) 0 =
      {x : Amb d k | LexPos (ℓ + 1) ⇑(x 0) ∧
        ∀ r : Fin k, (r : ℕ) ≠ 0 → LexPos 1 ⇑(x r - x (prevCol r))} ∧
    cellDim (d := d) (k := k) 1 (ex312ThetaIdx ℓ) 0 = N₁ d k - ℓ ∧
    closure (ex312Theta (k := k) d ℓ) \ ex312Theta d ℓ ⊆
      (ex312V₁ d k ℓ : Set (Amb d k)) ∪ ⋃ r : Fin k, ⋃ (_ : (r : ℕ) ≠ 0), (ex312V d k ℓ r : Set _)
    :=
  ⟨ex312Theta_cone ℓ, ex312Theta_dim hℓ, ex312Theta_boundary ℓ⟩

/-- **Example 3.12** of arXiv:1509.02959, wall `V_1`: `γ_2 = ε_1 · γ_1`, and `γ_1, γ_2 ⊆ V_1`. -/
theorem example_3_12_gamma_1_2 (d k ℓ : ℕ) [NeZero k] :
    wkAct (Wk.flip 0) '' ex312γ₁ (k := k) d ℓ = ex312γ₂ d ℓ ∧
      ex312γ₁ (k := k) d ℓ ⊆ ex312V₁ d k ℓ ∧ ex312γ₂ (k := k) d ℓ ⊆ ex312V₁ d k ℓ :=
  ⟨ex312γ₂_eq d ℓ, ex312γ₁_subset d ℓ 0, ex312γ₁_subset d ℓ _⟩

/-- **Example 3.12** of arXiv:1509.02959, the walls `x_{1,r} = x_{1,r+1}` (`0`-based column
`r ≠ 0`, the paper's `x_{1,r'−1} = x_{1,r'}` with `r' = r + 1`):
`γ_{2r'} = τ_{r'−1,r'} · γ_{2r'−1}`, and both lie in `V_{r'}` (for `r' ≥ 3`, or `ℓ ≤ 1`). -/
theorem example_3_12_gamma_wall (d k ℓ : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) ≠ 0)
    (hℓ : ℓ ≤ 1 ∨ 2 ≤ (r : ℕ)) :
    wkAct (Wk.perm (Equiv.swap (prevCol r) r)) '' ex312γOdd d ℓ r = ex312γEven d ℓ r ∧
      ex312γOdd d ℓ r ⊆ ex312V d k ℓ r ∧ ex312γEven d ℓ r ⊆ ex312V d k ℓ r :=
  ⟨ex312γEven_eq d ℓ r, ex312γOdd_subset d ℓ 0 hr rfl, ex312γEven_subset d ℓ hr hℓ⟩

/-- **Example 3.12** of arXiv:1509.02959, the wall `x_{1,1} = x_{1,2}` for `ℓ ≥ 1` (`r = 1`
`0`-based): `γ_4 = ε_2 · γ_3` (`γ_{31}` for `ℓ = 1`), and both lie in `V_2`. -/
theorem example_3_12_gamma_sign (d k ℓ : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) = 1)
    (hℓ : 1 ≤ ℓ) :
    wkAct (Wk.flip r) '' ex312γOdd d ℓ r = ex312γSign d ℓ r ∧
      ex312γOdd d ℓ r ⊆ ex312V d k ℓ r ∧ ex312γSign d ℓ r ⊆ ex312V d k ℓ r :=
  ⟨ex312γSign_eq d ℓ r, ex312γOdd_subset d ℓ 0 (by omega) rfl, ex312γSign_subset d ℓ hr hℓ⟩

/-- **Example 3.12** of arXiv:1509.02959, `ℓ = 1`: `γ_{32} = τ_{1,2} · γ_3`, and
`γ_{33} = D^{−,+,…,+}_{2,2,1,…,1}(2,1,3,…,k)` is the image of `γ_3` under
`τ_{1,2} ε_1 = ε_2 τ_{1,2}` (the paper writes `ε_1 τ_{1,2}`, reading `ε_1` as a change of the
first sign of the symbol, as in formula (3.4)); `γ_{32}, γ_{33} ⊆ V_2`. -/
theorem example_3_12_gamma_33 (d k : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) = 1) :
    wkAct (Wk.perm (Equiv.swap 0 r)) '' ex312γOdd d 1 r = ex312γEven d 1 r ∧
      wkAct (Wk.perm (Equiv.swap 0 r) * Wk.flip 0) '' ex312γOdd d 1 r = ex312γ₃₃ d 1 r ∧
      wkAct (Wk.flip r * Wk.perm (Equiv.swap 0 r)) '' ex312γOdd d 1 r = ex312γ₃₃ d 1 r ∧
      ex312γEven d 1 r ⊆ ex312V d k 1 r ∧ ex312γ₃₃ d 1 r ⊆ ex312V d k 1 r := by
  refine ⟨?_, (ex312γ₃₃_eq d 1 hr).1, (ex312γ₃₃_eq d 1 hr).2,
    ex312γEven_subset d 1 (by omega) (Or.inl le_rfl), ex312γ₃₃_subset d hr⟩
  rw [← prevCol_eq_zero hr]
  exact ex312γEven_eq d 1 r

end HyperplaneEOT
