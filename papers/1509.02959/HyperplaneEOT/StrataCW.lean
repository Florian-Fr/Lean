module

public import HyperplaneEOT.StrataModel
public import TopComb.CW.ConeComplex

@[expose] public section

/-!
# arXiv:1509.02959, Proposition 3.7 and the CW structure of Theorem 3.11

The regular CW complexes of Section 3 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler,
*Hyperplane mass partitions via relative equivariant obstruction theory* (arXiv:1509.02959),
as Mathlib `CWComplex` structures, from the library's CW complexes of partitions into cones
(`TopComb.CW.ConeComplex`).

* `IsConeStratification.isConePartition`, `IsConeStratification.zero_mem`: a stratification by
  cones associated to an essential arrangement has `{0}` as a stratum and is a partition into
  cones in the sense of the library.
* `joinCW d k`: the CW structure on `X_{d,k} = joinSphere d k` whose open cells are the strata
  `D^S_I(σ)`, `I ≠ (d + 2, …, d + 2)`; `joinSubcomplex d k`: the subcomplex of the strata with
  some `i_s = d + 2`, with underlying set `X^{>1}_{d,k}`.
* `wkAct_eq_self_of_image_cell_eq`: an element of `W_k` that maps a stratum onto itself fixes it
  pointwise (the lexicographically sorted absolute values of the columns are invariants).
-/

noncomputable section

open Set Metric Topology Module TopComb.MassPartition TopComb.CW
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree)

namespace HyperplaneEOT.Strata

/-! ### Stratifications by cones are partitions into cones -/

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A stratification by cones with `{0}` as a stratum is a partition into cones in the sense of
`TopComb.CW.ConeComplex`. -/
theorem IsConeStratification.isConePartition {A : Set (Submodule ℝ V)} {C : Set (Set V)}
    (hC : IsConeStratification A C) (h0 : ({0} : Set V) ∈ C) :
    ConeComplex.IsConePartition C where
  finite := hC.finite
  polyCone c hc := by
    obtain ⟨F, G, -, hG, rfl⟩ := hC.relOpenPolyCone c hc
    exact ⟨F, G, hG, rfl⟩
  nonempty := hC.nonempty
  sUnion_eq := hC.sUnion_eq
  pairwiseDisjoint := hC.pairwiseDisjoint
  closure_subset c hc c' hc' h :=
    (isUnionOf_iff hC.sUnion_eq hC.pairwiseDisjoint).1 (hC.closure_isUnionOf c hc) c' hc' h
  zero_mem := h0

/-- For an essential arrangement (the subspaces meet only in `0`), `{0}` is a stratum. -/
theorem IsConeStratification.zero_mem {A : Set (Submodule ℝ V)} {C : Set (Set V)}
    (hC : IsConeStratification A C) (hA : ∀ x : V, (∀ L ∈ A, x ∈ L) → x = 0) :
    ({0} : Set V) ∈ C := by
  obtain ⟨c, hc, h0c⟩ : ∃ c ∈ C, (0 : V) ∈ c := by
    have : (0 : V) ∈ ⋃₀ C := hC.sUnion_eq ▸ mem_univ _
    simpa using this
  have hsub : c ⊆ {0} := fun x hx => hA x fun L hL =>
    (isUnionOf_iff hC.sUnion_eq hC.pairwiseDisjoint).1 (hC.subspace_isUnionOf L hL) c hc
      ⟨0, h0c, L.zero_mem⟩ hx
  rwa [← Subset.antisymm hsub (singleton_subset_iff.2 h0c)]

theorem IsRelOpenPolyCone.two_smul_mem {c : Set V} (hc : IsRelOpenPolyCone c) {x : V}
    (hx : x ∈ c) : (2 : ℝ) • x ∈ c := by
  obtain ⟨F, G, -, -, rfl⟩ := hc
  refine ⟨fun f hf => by simp [hx.1 f hf], fun g hg => ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_pos two_pos (hx.2 g hg)

/-- The dimension of a relatively open polyhedral cone is the dimension of its linear span. -/
theorem IsRelOpenPolyCone.coneDim_eq {c : Set V} (hc : IsRelOpenPolyCone c) :
    coneDim c = finrank ℝ (Submodule.span ℝ c) := by
  rw [coneDim, ConeCell.vectorSpan_eq_span fun x hx => hc.two_smul_mem hx]

end General

/-! ### The join as a radial sphere -/

variable {d k : ℕ}

/-- `‖z‖ = √(∑ |z_i|²)`, the Euclidean norm of `ℝ^{(d+1)×k}`; the join is `{‖z‖ = 1}`. -/
def joinNorm (z : Amb d k) : ℝ := Real.sqrt (jnK z)

theorem jnK_smul (t : ℝ) (z : Amb d k) : jnK (t • z) = t ^ 2 * jnK z := by
  simp only [jnK, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem jnK_pos {z : Amb d k} (hz : z ≠ 0) : 0 < jnK z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

theorem isRadial_joinNorm : ConeCell.IsRadial (joinNorm (d := d) (k := k)) where
  continuous := by unfold joinNorm jnK; fun_prop
  smul {t} ht z := by
    rw [joinNorm, joinNorm, jnK_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  pos hz := Real.sqrt_pos.2 (jnK_pos hz)

theorem mem_joinSphere_iff (z : Amb d k) : z ∈ joinSphere d k ↔ joinNorm z = 1 := by
  change jnK z = 1 ↔ Real.sqrt (jnK z) = 1
  rw [Real.sqrt_eq_one]

theorem cone_top (S : Fin k → ZMod 2) (σ : Equiv.Perm (Fin k)) :
    cone (d := d) σ (fun _ => d + 2) S = {0} := by
  refine Subset.antisymm (fun x hx => eq_zero_of_mem_cone hx fun _ => rfl) ?_
  rintro _ rfl t
  simpa using (lexPos_top (n := d + 1)).2 rfl

theorem zero_mem_coneFamily : ({0} : Set (Amb d k)) ∈ coneFamily d k :=
  ⟨1, fun _ => d + 2, 0, fun _ => by simp, (cone_top 0 1).symm⟩

theorem isConePartition_coneFamily : ConeComplex.IsConePartition (coneFamily d k) :=
  isConeStratification_coneFamily.isConePartition zero_mem_coneFamily

/-- The regular CW structure on `X_{d,k}` of Theorem 3.11 of arXiv:1509.02959: its open cells
are the strata `D^S_I(σ)` with `I ≠ (d + 2, …, d + 2)`. -/
@[instance_reducible]
def joinCW (d k : ℕ) : CWComplex (univ : Set (joinSphere d k)) :=
  ConeComplex.cw isConePartition_coneFamily isRadial_joinNorm mem_joinSphere_iff

theorem coneFamily_coneDim {c : Set (Amb d k)} (hc : c ∈ coneFamily d k) :
    coneDim c = finrank ℝ (Submodule.span ℝ c) :=
  (isConeStratification_coneFamily.relOpenPolyCone c hc).coneDim_eq

/-- A cell of level `n` of `joinCW` is a stratum `D^S_I(σ)` of dimension `n`. -/
theorem exists_symbol_of_cell (n : ℕ) (i : ConeComplex.Cell (coneFamily d k) n) :
    ∃ σ I S, IsSymbol d I ∧ (∃ t, I t ≠ d + 2) ∧ i.1 = cone σ I S ∧
      cellDim (d := d) σ I S = n := by
  obtain ⟨σ, I, S, hI, hc⟩ := i.2.1
  refine ⟨σ, I, S, hI, ?_, hc, ?_⟩
  · by_contra h
    push Not at h
    exact i.2.2.1 (by rw [hc, show I = fun _ => d + 2 from funext h, cone_top])
  · rw [cellDim, ← hc, coneFamily_coneDim i.2.1, i.2.2.2]
    push_cast
    ring

/-- The cell of `joinCW` of a stratum. -/
def cellOf {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} (S : Fin k → ZMod 2) (hI : IsSymbol d I)
    (ht : ∃ t, I t ≠ d + 2) :
    ConeComplex.Cell (coneFamily d k) (coneDim (cone (d := d) σ I S) - 1) :=
  ⟨cone σ I S, cone_mem_coneFamily σ S hI, fun h => by
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx, -⟩ := cell_nonempty (σ := σ) S hI ht
    exact ne_zero_of_mem_cone hI ht hx (by simpa [h] using hx), by
    have h1 := isConePartition_coneFamily.one_le_finrank (cone_mem_coneFamily (d := d) σ S hI)
      (fun h => by
        obtain ⟨t, ht⟩ := ht
        obtain ⟨x, hx, -⟩ := cell_nonempty (σ := σ) S hI ht
        exact ne_zero_of_mem_cone hI ht hx (by simpa [h] using hx))
    rw [coneFamily_coneDim (cone_mem_coneFamily σ S hI)]
    omega⟩

/-! ### Stabilizers of cells -/

/-- The lexicographically nonnegative one of `±v`. -/
def lexAbs (v : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  if toLex (0 : Fin (d + 1) → ℝ) ≤ toLex ⇑v then v else -v

theorem lexAbs_eq {b : ZMod 2} {v : EuclideanSpace ℝ (Fin (d + 1))}
    (h : toLex (0 : Fin (d + 1) → ℝ) ≤ toLex ⇑(signFlip b v)) : lexAbs v = signFlip b v := by
  rcases zmod2_cases b with rfl | rfl
  · simp only [signFlip_zero] at h ⊢
    unfold lexAbs
    simp only [h, ↓reduceIte]
  · simp only [signFlip_one] at h ⊢
    unfold lexAbs
    split_ifs with h'
    · have h1 : toLex (⇑v) ≤ toLex (0 : Fin (d + 1) → ℝ) := by
        simpa [toLex_neg] using h
      have : (⇑v : Fin (d + 1) → ℝ) = 0 := toLex.injective (le_antisymm h1 h')
      have hv : v = 0 := by
        ext i; simpa using congrFun this i
      simp [hv]
    · rfl

theorem lexAbs_signFlip (b : ZMod 2) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    lexAbs (signFlip b v) = lexAbs v := by
  obtain ⟨c, hc⟩ : ∃ c : ZMod 2, toLex (0 : Fin (d + 1) → ℝ) ≤ toLex ⇑(signFlip c v) := by
    rcases le_total (toLex (0 : Fin (d + 1) → ℝ)) (toLex ⇑v) with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa [toLex_neg] using h⟩
  have hc' : toLex (0 : Fin (d + 1) → ℝ) ≤ toLex ⇑(signFlip (c + b) (signFlip b v)) := by
    rwa [← signFlip_add, add_assoc, zmod2_add_self, add_zero]
  rw [lexAbs_eq hc', lexAbs_eq hc, ← signFlip_add, add_assoc, zmod2_add_self, add_zero]

/-- On a cone the chain is lexicographically nondecreasing. -/
theorem chain_toLex_le {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) {x : Amb d k} (hx : x ∈ cone σ I S) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ k) : toLex ⇑(chain σ S x a) ≤ toLex ⇑(chain σ S x b) := by
  have h := lexPos_chain_sub hx a (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at h
  have := h.toLex_nonneg (runMin_mem hI a (b - a))
  rwa [WithLp.ofLp_sub, toLex_sub, toLex_zero, sub_nonneg] at this

theorem chain_succ_eq_lexAbs {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) {x : Amb d k} (hx : x ∈ cone σ I S) (t : Fin k) :
    chain σ S x ((t : ℕ) + 1) = lexAbs (x (σ t)) := by
  have h := chain_toLex_le hI hx (Nat.zero_le ((t : ℕ) + 1)) (by omega)
  rw [chain_succ] at h ⊢
  simp only [chain] at h
  exact (lexAbs_eq (by simpa using h)).symm

/-- **The stabilizer of a stratum fixes it pointwise**: if `g ∈ W_k` maps `D^S_I(σ)` onto itself,
then `g` fixes every point of it. -/
theorem wkAct_eq_self_of_image_cell_eq {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ}
    {S : Fin k → ZMod 2} (hI : IsSymbol d I) (g : Wk k)
    (hg : wkAct g '' cell (d := d) σ I S = cell σ I S) {x : Amb d k} (hx : x ∈ cell σ I S) :
    wkAct g x = x := by
  have hy : wkAct g x ∈ cell σ I S := hg ▸ mem_image_of_mem _ hx
  set y := wkAct g x
  let f : Fin k → Lex (Fin (d + 1) → ℝ) := fun t => toLex ⇑(lexAbs (x (σ t)))
  have hf : Monotone f := fun a b hab => by
    simp only [f, ← chain_succ_eq_lexAbs hI hx.1]
    exact chain_toLex_le hI hx.1 (by have := Fin.le_def.1 hab; omega) b.isLt
  let τ : Equiv.Perm (Fin k) := σ.trans (g.right.symm.trans σ.symm)
  have hyx : ∀ t, lexAbs (y (σ t)) = lexAbs (x (σ (τ t))) := fun t => by
    simp only [y, wkAct, lexAbs_signFlip, τ, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hfτ : Monotone (f ∘ τ) := fun a b hab => by
    simp only [Function.comp_apply, f, ← hyx, ← chain_succ_eq_lexAbs hI hy.1]
    exact chain_toLex_le hI hy.1 (by have := Fin.le_def.1 hab; omega) b.isLt
  have h1 := (Tuple.comp_sort_eq_comp_iff_monotone (σ := τ)).2 hfτ
  have h2 := (Tuple.comp_sort_eq_comp_iff_monotone (f := f) (σ := 1)).2 (by simpa using hf)
  have hfeq : f ∘ τ = f := by rw [h1, ← h2]; rfl
  have hc : ∀ t : Fin k, chain σ S y ((t : ℕ) + 1) = chain σ S x ((t : ℕ) + 1) := fun t => by
    rw [chain_succ_eq_lexAbs hI hy.1, chain_succ_eq_lexAbs hI hx.1, hyx]
    have h' : (⇑(lexAbs (x (σ (τ t)))) : Fin (d + 1) → ℝ) = ⇑(lexAbs (x (σ t))) :=
      toLex.injective (congrFun hfeq t)
    ext i
    exact congrFun h' i
  funext r
  rw [apply_eq_chain' σ S y r, apply_eq_chain' σ S x r, hc]

theorem cone_ne_zero {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) (ht : ∃ t, I t ≠ d + 2) : cone (d := d) σ I S ≠ {0} := fun h => by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨x, hx, -⟩ := cell_nonempty (σ := σ) S hI ht
  exact ne_zero_of_mem_cone hI ht hx (by simpa [h] using hx)

theorem exists_ne_top_of_mem_joinSphere {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ}
    {S : Fin k → ZMod 2} {z : Amb d k} (hz : z ∈ cone σ I S) (hzs : z ∈ joinSphere d k) :
    ∃ t, I t ≠ d + 2 := by
  by_contra h
  push Not at h
  rw [eq_zero_of_mem_cone hz h] at hzs
  exact not_joinSphere_zero hzs

theorem isClosed_joinNonFree : IsClosed (joinNonFree d k) := by
  have : joinNonFree d k = (⋃ i, {z : Amb d k | z i = 0}) ∪
      ⋃ r, ⋃ s, ⋃ (_ : r ≠ s), ({z : Amb d k | z r = z s} ∪ {z | z r = -z s}) := by
    ext z
    simp [joinNonFree]
  rw [this]
  exact (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun s =>
      isClosed_iUnion_of_finite fun _ =>
        (isClosed_eq (continuous_apply r) (continuous_apply s)).union
          (isClosed_eq (continuous_apply r) (continuous_apply s).neg))

/-! ### The CW structure of Theorem 3.11 -/

section CW

attribute [local instance] joinCW

theorem val_image_openCell_joinCW (n : ℕ) (i : ConeComplex.Cell (coneFamily d k) n) :
    Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
      i.1 ∩ joinSphere d k :=
  ConeComplex.val_image_openCell _ _ _ n i

theorem openCell_joinCW (n : ℕ) (i : ConeComplex.Cell (coneFamily d k) n) :
    RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i = {z | z.1 ∈ i.1} :=
  ConeComplex.openCell_eq _ _ _ n i

/-- The cells of `joinCW` are the strata `D^S_I(σ)`, `I ≠ (d + 2, …, d + 2)`, with the level
the dimension. -/
theorem exists_symbol_openCell (n : ℕ) (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n) :
    ∃ σ I S, IsSymbol d I ∧ (∃ t, I t ≠ d + 2) ∧
      Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
        cell σ I S ∧ cellDim (d := d) σ I S = n := by
  obtain ⟨σ, I, S, hI, ht, hi, hdim⟩ := exists_symbol_of_cell n i
  refine ⟨σ, I, S, hI, ht, ?_, hdim⟩
  rw [val_image_openCell_joinCW, cell]
  exact congrArg (· ∩ joinSphere d k) hi

theorem exists_openCell_eq_cell {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) (ht : ∃ t, I t ≠ d + 2) :
    ∃ n, ∃ i : RelCWComplex.cell (univ : Set (joinSphere d k)) n,
      Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
        cell σ I S :=
  ⟨_, cellOf S hI ht, by rw [val_image_openCell_joinCW]; rfl⟩

/-- `W_k` permutes the open cells of each level. -/
theorem exists_wkAct_image_openCell (g : Wk k) (n : ℕ)
    (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n) :
    ∃ i' : RelCWComplex.cell (univ : Set (joinSphere d k)) n,
      wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i) =
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i' := by
  obtain ⟨σ, I, S, hI, ht, hi, -⟩ := exists_symbol_of_cell n i
  set σ' := g.right * σ
  set S' : Fin k → ZMod 2 := fun t => S t + Multiplicative.toAdd g.left (g.right (σ t))
  have hdim : finrank ℝ (Submodule.span ℝ (cone (d := d) σ' I S')) = n + 1 := by
    rw [← coneFamily_coneDim (cone_mem_coneFamily σ' S' hI), coneDim_cone σ' S' hI,
      ← coneDim_cone σ S hI, ← hi, coneFamily_coneDim i.2.1]
    exact i.2.2.2
  let i' : ConeComplex.Cell (coneFamily d k) n :=
    ⟨cone σ' I S', cone_mem_coneFamily σ' S' hI, cone_ne_zero S' hI ht, hdim⟩
  refine ⟨i', ?_⟩
  rw [val_image_openCell_joinCW, val_image_openCell_joinCW, hi]
  exact wkAct_image_cell g σ I S

/-- An element of `W_k` that maps an open cell onto itself fixes its closed cell pointwise. -/
theorem wkAct_eq_self_of_image_openCell_eq (g : Wk k) (n : ℕ)
    (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n)
    (hg : wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i)
      = Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i) :
    ∀ z ∈ Subtype.val '' RelCWComplex.closedCell (C := (univ : Set (joinSphere d k))) n i,
      wkAct g z = z := by
  obtain ⟨σ, I, S, hI, -, hi, -⟩ := exists_symbol_openCell n i
  rw [hi] at hg
  have hcl : Subtype.val '' RelCWComplex.closedCell (C := (univ : Set (joinSphere d k))) n i =
      closure (cell σ I S) := by
    rw [ConeComplex.val_image_closedCell, ← val_image_openCell_joinCW, hi]
  rw [hcl]
  have hfix : IsClosed {z : Amb d k | wkAct g z = z} :=
    isClosed_eq (continuous_wkAct g) continuous_id
  exact closure_minimal (fun z hz => wkAct_eq_self_of_image_cell_eq hI g hg hz) hfix

/-- `joinCW` has dimension `N₁ = (d + 1) k − 1`: a cell of level `N₁` for `k ≥ 1`. -/
theorem nonempty_cell_N₁ (hk : 1 ≤ k) :
    Nonempty (RelCWComplex.cell (univ : Set (joinSphere d k)) ((d + 1) * k - 1)) := by
  have ht : ∃ t : Fin k, (fun _ : Fin k => 1) t ≠ d + 2 := ⟨⟨0, hk⟩, by simp⟩
  have h : coneDim (cone (d := d) (1 : Equiv.Perm (Fin k)) (fun _ => 1) 0) - 1 =
      (d + 1) * k - 1 := by
    rw [coneDim_cone 1 0 isSymbol_one]
    have hs : ∑ _t : Fin k, (1 : ℕ) = k := by simp
    rw [hs, show (d + 2) * k = (d + 1) * k + k by ring]
    omega
  exact ⟨h ▸ cellOf 0 isSymbol_one ht⟩

/-- `joinCW` has no cells of level above `N₁ = (d + 1) k − 1`. -/
theorem isEmpty_cell_of_lt {n : ℕ} (hn : (d + 1) * k - 1 < n) :
    IsEmpty (RelCWComplex.cell (univ : Set (joinSphere d k)) n) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨σ, I, S, hI, -, hi, -⟩ := exists_symbol_of_cell n i
  have h1 := i.2.2.2
  rw [← coneFamily_coneDim i.2.1, hi, coneDim_cone σ S hI] at h1
  have h2 : k ≤ ∑ t, I t := by
    calc k = ∑ _t : Fin k, 1 := by simp
      _ ≤ ∑ t, I t := Finset.sum_le_sum fun t _ => (mem_Icc.1 (hI t)).1
  have h3 : (d + 2) * k = (d + 1) * k + k := by ring
  omega

/-- The subcomplex of `joinCW` formed by the strata with some `i_s = d + 2`; its underlying set
is `X^{>1}_{d,k}`. -/
def joinSubcomplex (d k : ℕ) : RelCWComplex.Subcomplex (univ : Set (joinSphere d k)) where
  carrier := {z | z.1 ∈ joinNonFree d k}
  I n := {i | ∃ σ I S, IsSymbol d I ∧ (∃ t, I t = d + 2) ∧
    (i : ConeComplex.Cell (coneFamily d k) n).1 = cone σ I S}
  closed' := isClosed_joinNonFree.preimage continuous_subtype_val
  union' := by
    ext z
    simp only [empty_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, ⟨j, σ, I, S, hI, ht, hj⟩, hz⟩
      rw [openCell_joinCW] at hz
      exact (mem_joinNonFree_iff_of_mem_cone hI (hj ▸ hz)).2 ht
    · intro hz
      obtain ⟨σ, I, S, hI, hzc⟩ := exists_mem_cone z.1
      have ht := (mem_joinNonFree_iff_of_mem_cone hI hzc).1 hz
      refine ⟨_, ⟨cellOf S hI (exists_ne_top_of_mem_joinSphere hzc z.2), σ, I, S, hI, ht, rfl⟩, ?_⟩
      rw [openCell_joinCW]
      exact hzc

theorem val_image_joinSubcomplex :
    Subtype.val '' (joinSubcomplex d k : Set (joinSphere d k)) = joinNonFree d k ∩ joinSphere d k := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.2⟩
  · rintro ⟨hz, hzs⟩
    exact ⟨⟨z, hzs⟩, hz, rfl⟩

theorem mem_joinSubcomplex_I_iff (n : ℕ) (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n) :
    i ∈ (joinSubcomplex d k).I n ↔ ∃ σ I S, IsSymbol d I ∧ (∃ t, I t = d + 2) ∧
      Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
        cell σ I S := by
  constructor
  · rintro ⟨σ, I, S, hI, ht, hi⟩
    refine ⟨σ, I, S, hI, ht, ?_⟩
    rw [val_image_openCell_joinCW, cell]
    exact congrArg (· ∩ joinSphere d k) hi
  · rintro ⟨σ, I, S, hI, ht, hi⟩
    refine ⟨σ, I, S, hI, ht, ?_⟩
    obtain ⟨σ₀, I₀, S₀, hI₀, ht₀, hi₀, -⟩ := exists_symbol_of_cell n i
    obtain ⟨x, hx, hxs⟩ := cell_nonempty (σ := σ₀) S₀ hI₀ ht₀.choose_spec
    have hx' : x ∈ cell σ I S := by
      rw [← hi, val_image_openCell_joinCW, hi₀]
      exact ⟨hx, hxs⟩
    rw [hi₀]
    exact cone_eq_of_mem hI₀ hI hx hx'.1

/-- `W_k` acts freely on the cells outside the subcomplex `X^{>1}_{d,k}`. -/
theorem eq_one_of_image_openCell_eq (g : Wk k) (n : ℕ)
    (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n) (hi : i ∉ (joinSubcomplex d k).I n)
    (hg : wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i)
      = Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i) :
    g = 1 := by
  obtain ⟨σ, I, S, hI, ⟨t, ht⟩, hc, -⟩ := exists_symbol_openCell n i
  have hfree : ∀ t, I t ≤ d + 1 := fun s => by
    have := mem_Icc.1 (hI s)
    by_contra h
    exact hi ((mem_joinSubcomplex_I_iff n i).2 ⟨σ, I, S, hI, ⟨s, by omega⟩, hc⟩)
  rw [hc] at hg
  exact (wkAct_image_cell_eq_iff (Nat.one_le_iff_ne_zero.2 fun h => (h ▸ t).elim0) hI hfree g).1 hg

end CW

end HyperplaneEOT.Strata

/-! ### Statements under the paper's numbering -/

namespace HyperplaneEOT

open Strata

/-- **Proposition 3.7** of arXiv:1509.02959: the intersection of a stratification `C` of `E` by
cones associated to an essential arrangement `A` with the unit sphere `S(E)` gives a finite regular
CW complex: there is a CW structure on `S(E)` whose open cells are the sets `c ∩ S(E)`,
`c ∈ C ∖ {{0}}` (a cell of level `n` coming from a cone of dimension `n + 1`), and whose
characteristic maps are embeddings of the closed cube. -/
theorem proposition_3_7 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Set (Submodule ℝ V)} {C : Set (Set V)}
    (hC : IsConeStratification A C) (hA : ∀ x : V, (∀ L ∈ A, x ∈ L) → x = 0) :
    ∃ cw : CWComplex (univ : Set (sphere (0 : V) 1)),
      letI := cw
      RelCWComplex.Finite (univ : Set (sphere (0 : V) 1)) ∧
      (∀ n (i : RelCWComplex.cell (univ : Set (sphere (0 : V) 1)) n),
        IsEmbedding (TopComb.CW.characteristic i)) ∧
      (∀ n (i : RelCWComplex.cell (univ : Set (sphere (0 : V) 1)) n), ∃ c ∈ C,
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (sphere (0 : V) 1))) n i =
          c ∩ sphere 0 1 ∧ coneDim c = n + 1) ∧
      ∀ c ∈ C, c ≠ {0} → ∃ n, ∃ i : RelCWComplex.cell (univ : Set (sphere (0 : V) 1)) n,
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (sphere (0 : V) 1))) n i =
          c ∩ sphere 0 1 := by
  have hP := hC.isConePartition (hC.zero_mem hA)
  have hT : ∀ x : V, x ∈ sphere (0 : V) 1 ↔ ‖x‖ = 1 := fun x => mem_sphere_zero_iff_norm
  refine ⟨ConeComplex.cw hP ConeCell.isRadial_norm hT, ConeComplex.finite hP _ hT,
    ConeComplex.isEmbedding_characteristic hP _ hT, fun n i => ?_, fun c hc h0 => ?_⟩
  · refine ⟨i.1, i.2.1, ConeComplex.val_image_openCell hP _ hT n i, ?_⟩
    rw [(hC.relOpenPolyCone _ i.2.1).coneDim_eq]
    exact i.2.2.2
  · have h1 := hP.one_le_finrank hc h0
    let j : ConeComplex.Cell C (finrank ℝ (Submodule.span ℝ c) - 1) := ⟨c, hc, h0, by omega⟩
    exact ⟨_, j, ConeComplex.val_image_openCell hP _ hT _ j⟩

/-- **Theorem 3.11** of arXiv:1509.02959, the CW structure: the strata `D^S_I(σ)` with
`I ≠ (d + 2, …, d + 2)` are the open cells of a finite regular CW structure `joinCW d k` on
`X_{d,k}`, a cell of level `n` being a stratum of dimension `n`; for `k ≥ 1` it has dimension
`N₁ = (d + 1) k − 1`. `W_k` acts by homeomorphisms of `X_{d,k}` that permute the open cells of
each level, and an element mapping a cell onto itself fixes its closed cell pointwise. -/
theorem theorem_3_11_cw (d k : ℕ) :
    letI := joinCW d k
    RelCWComplex.Finite (univ : Set (joinSphere d k)) ∧
    (∀ n (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n),
      IsEmbedding (TopComb.CW.characteristic i)) ∧
    (∀ n (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n), ∃ σ I S, IsSymbol d I ∧
      (∃ t, I t ≠ d + 2) ∧
      Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
        cell σ I S ∧ cellDim (d := d) σ I S = n) ∧
    (∀ σ I S, IsSymbol d I → (∃ t, I t ≠ d + 2) →
      ∃ n, ∃ i : RelCWComplex.cell (univ : Set (joinSphere d k)) n,
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
          cell σ I S) ∧
    (1 ≤ k → Nonempty (RelCWComplex.cell (univ : Set (joinSphere d k)) ((d + 1) * k - 1)) ∧
      ∀ n, (d + 1) * k - 1 < n → IsEmpty (RelCWComplex.cell (univ : Set (joinSphere d k)) n)) ∧
    (∀ g : Wk k, Continuous (wkAct (α := EuclideanSpace ℝ (Fin (d + 1))) g) ∧
      wkAct g '' joinSphere d k = joinSphere d k) ∧
    (∀ (g : Wk k) n (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n),
      ∃ i' : RelCWComplex.cell (univ : Set (joinSphere d k)) n,
        wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i) =
          Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i') ∧
    (∀ (g : Wk k) n (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n),
      wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i) =
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i →
      ∀ z ∈ Subtype.val '' RelCWComplex.closedCell (C := (univ : Set (joinSphere d k))) n i,
        wkAct g z = z) :=
  ⟨ConeComplex.finite _ _ _, ConeComplex.isEmbedding_characteristic _ _ _,
    exists_symbol_openCell, fun _ _ S hI ht => exists_openCell_eq_cell S hI ht,
    fun hk => ⟨nonempty_cell_N₁ hk, fun _ hn => isEmpty_cell_of_lt hn⟩,
    fun g => ⟨continuous_wkAct g, wkAct_image_joinSphere g⟩,
    exists_wkAct_image_openCell, wkAct_eq_self_of_image_openCell_eq⟩

/-- **Theorem 3.11** of arXiv:1509.02959, last statement: the cells `D^S_I(σ)` with `i_s = d + 2`
for some `s` form a subcomplex `joinSubcomplex d k` of `joinCW d k` (a Mathlib `Subcomplex`)
with underlying set `X^{>1}_{d,k}`; `W_k` acts freely on the cells outside it. -/
theorem theorem_3_11_subcomplex (d k : ℕ) :
    letI := joinCW d k
    Subtype.val '' (joinSubcomplex d k : Set (joinSphere d k)) =
      joinNonFree d k ∩ joinSphere d k ∧
    (∀ n (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n),
      i ∈ (joinSubcomplex d k).I n ↔ ∃ σ I S, IsSymbol d I ∧ (∃ t, I t = d + 2) ∧
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i =
          cell σ I S) ∧
    (∀ (g : Wk k) n (i : RelCWComplex.cell (univ : Set (joinSphere d k)) n),
      i ∉ (joinSubcomplex d k).I n →
      wkAct g '' (Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i) =
        Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere d k))) n i →
      g = 1) :=
  ⟨val_image_joinSubcomplex, mem_joinSubcomplex_I_iff, eq_one_of_image_openCell_eq⟩

end HyperplaneEOT
