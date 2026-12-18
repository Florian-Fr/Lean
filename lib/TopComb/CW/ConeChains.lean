module

public import TopComb.CW.ConeComplex
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Oriented cellular chains of a complex of cones

Let `C` be a partition of a finite-dimensional real normed space `E` into relatively open
polyhedral cones (`ConeComplex.IsConePartition`), whose members `c ≠ {0}` give the cells `c ∩ T`
of the regular CW complex `ConeComplex.cw` on a radial sphere `T`. This file defines the oriented
cellular chains of this complex relative to a set `A` of members, and the boundary operator given
by the incidence numbers of the regular complex.

* An **orientation** of a cell `c` of level `n` is an orientation of the subspace `span c` of
  dimension `n + 1` (Mathlib's `Orientation`); it is read as the radial direction followed by an
  orientation of the open cell `c ∩ T`.
* For a facet `c'` of `c` (a member of one dimension less in the closure of `c`) and a point
  `p ∈ c`, which does not lie in `span c'` (`notMem_span_of_subset_closure`), an orientation `o` of
  `span c` **induces** the orientation `o'` of `span c'` with `o = p ∧ o'`
  (`inducedOr`, `orientation_consBasis_eq_iff_inducedOrM`): `p` points into `c`, so on the cells
  `c ∩ T` this is the boundary orientation (outward normal first).
* The **chains** `C_n(X, A)` are the finitely supported integer functions on the cells of level `n`
  not in `A` (`Chains`), a free `ℤ`-module; `cellChain c o` is the basis vector of `c` with the
  sign of `o` relative to a reference orientation, and `cellChain c (-o) = -cellChain c o`.
* The **boundary** `bdry` sends `cellChain c o` to the sum of `cellChain c' o'` over the facets `c'`
  of `c` not in `A`, with the induced orientations (`bdry_cellChain`).
* A group acting linearly on `E` and permuting the members (`IsCellAction`) acts on the chains by
  `g · cellChain c o = cellChain (g c) (g_* o)` (`chainAct_cellChain`); when `g` preserves a
  subspace `W` this is `± cellChain (g c) o` with the sign of `det (g|W)`
  (`chainAct_cellChain_of_det`).
* **Cochains with twisted coefficients**: for a character `χ : G →* ℤˣ`, an integer cochain `b` is
  `χ`-equivariant if `b (g · x) = χ g · b x` (`IsTwisted`); the coboundary is `δ b = b ∘ ∂`
  (`cobdry`).

This is the cellular chain complex used in Example 3.12 and Section 2.6 of arXiv:1509.02959.
-/

noncomputable section

open Set Module Submodule

namespace TopComb.CW.ConeChains

/-! ### Bases with a first vector added -/

section ConsBasis

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {N : Submodule ℝ M} {m : ℕ}

theorem span_range_coe (b : Basis (Fin m) ℝ N) :
    Submodule.span ℝ (range fun i => (b i : M)) = N := by
  have : (range fun i => (b i : M)) = N.subtype '' range b := by
    rw [← range_comp]; rfl
  rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem linearIndependent_cons (b : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N) :
    LinearIndependent ℝ (Fin.cons p (fun i => (b i : M)) : Fin (m + 1) → M) :=
  (b.linearIndependent.map' N.subtype N.ker_subtype).finCons (by
    rw [show range (⇑N.subtype ∘ ⇑b) = range fun i => (b i : M) from rfl, span_range_coe]
    exact hp)

/-- The basis `(p, b₁, …, b_m)` of `M`, for a basis `b` of a hyperplane `N` and `p ∉ N`. -/
def consBasis (b : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N) (hM : finrank ℝ M = m + 1) :
    Basis (Fin (m + 1)) ℝ M :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_cons b hp) (by simp [hM])

theorem consBasis_zero (b : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N) (hM : finrank ℝ M = m + 1) :
    consBasis b hp hM 0 = p := by
  simp [consBasis]

theorem consBasis_succ (b : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N) (hM : finrank ℝ M = m + 1)
    (i : Fin m) : consBasis b hp hM i.succ = b i := by
  simp [consBasis]

theorem repr_consBasis_succ (b₁ b₂ : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N)
    (hM : finrank ℝ M = m + 1) (j : Fin m) (i : Fin (m + 1)) :
    (consBasis b₁ hp hM).repr (b₂ j : M) i =
      Fin.cases 0 (fun i' => b₁.repr (b₂ j) i') i := by
  have h : (b₂ j : M) = ∑ i', b₁.repr (b₂ j) i' • consBasis b₁ hp hM i'.succ := by
    have h1 : (b₂ j : M) = ((∑ i', b₁.repr (b₂ j) i' • b₁ i' : N) : M) := by
      rw [b₁.sum_repr]
    rw [h1, Submodule.coe_sum]
    simp only [Submodule.coe_smul, consBasis_succ]
  rw [h, map_sum]
  simp only [map_smul, Basis.repr_self, Finset.sum_apply']
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.succ_ne_zero]
  · rw [Fin.cases_succ, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      have : i'.succ ≠ i.succ := fun h => hi' (Fin.succ_injective _ h)
      simp [this]
    · simp

theorem repr_consBasis_zero (b : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N)
    (hM : finrank ℝ M = m + 1) (i : Fin (m + 1)) :
    (consBasis b hp hM).repr p i = if i = 0 then 1 else 0 := by
  have h := (consBasis b hp hM).repr_self 0
  rw [consBasis_zero] at h
  rw [h, Finsupp.single_apply]
  simp [eq_comm]

/-- Changing the basis of the hyperplane changes the determinant of the extended bases by the
same factor. -/
theorem det_consBasis (b₁ b₂ : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N)
    (hM : finrank ℝ M = m + 1) :
    (consBasis b₁ hp hM).det (consBasis b₂ hp hM) = b₁.det b₂ := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin m, (consBasis b₁ hp hM).toMatrix (consBasis b₂ hp hM) i.succ 0 = 0 := by
    intro i
    rw [Basis.toMatrix_apply, consBasis_zero, repr_consBasis_zero]
    simp [Fin.succ_ne_zero]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Basis.toMatrix_apply, consBasis_zero, repr_consBasis_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, ite_true]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Basis.toMatrix_apply, Fin.succAbove_zero, consBasis_succ,
    repr_consBasis_succ, Fin.cases_succ]

theorem orientation_consBasis_eq_iff (b₁ b₂ : Basis (Fin m) ℝ N) {p : M} (hp : p ∉ N)
    (hM : finrank ℝ M = m + 1) :
    (consBasis b₁ hp hM).orientation = (consBasis b₂ hp hM).orientation ↔
      b₁.orientation = b₂.orientation := by
  rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos, det_consBasis]

end ConsBasis

/-! ### Induced orientations -/

theorem orientation_neg_neg {M ι : Type*} [AddCommGroup M] [Module ℝ M]
    (x : Orientation ℝ M ι) : - -x = x :=
  neg_neg x

theorem orientation_map_map {M N P ι : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [AddCommGroup P] [Module ℝ P] (e : M ≃ₗ[ℝ] N) (f : N ≃ₗ[ℝ] P)
    (x : Orientation ℝ M ι) :
    Orientation.map ι f (Orientation.map ι e x) = Orientation.map ι (e.trans f) x := by
  induction x using Module.Ray.ind with
  | h v hv =>
    simp only [Orientation.map_apply]
    congr 1

section Induced

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {m : ℕ}

/-- The orientation `o'` of a hyperplane `N` of `M` with `o = p ∧ o'`, for `p ∉ N`. -/
def inducedOrM (o : Orientation ℝ M (Fin (m + 1))) (p : M) (N : Submodule ℝ M)
    (hN : finrank ℝ N = m) : Orientation ℝ N (Fin m) :=
  open Classical in
  if h : p ∉ N ∧ finrank ℝ M = m + 1 then
    if (consBasis (finBasisOfFinrankEq ℝ N hN) h.1 h.2).orientation = o then
      (finBasisOfFinrankEq ℝ N hN).orientation
    else -(finBasisOfFinrankEq ℝ N hN).orientation
  else (finBasisOfFinrankEq ℝ N hN).orientation

/-- **The induced orientation**: `(p, b₁, …, b_m)` has the orientation `o` iff `b` has the induced
orientation. -/
theorem orientation_consBasis_eq_iff_inducedOrM (o : Orientation ℝ M (Fin (m + 1))) {p : M}
    {N : Submodule ℝ M} (hp : p ∉ N) (hM : finrank ℝ M = m + 1) (hN : finrank ℝ N = m)
    (b : Basis (Fin m) ℝ N) :
    (consBasis b hp hM).orientation = o ↔ b.orientation = inducedOrM o p N hN := by
  set b₀ := finBasisOfFinrankEq ℝ N hN
  have hcard : Fintype.card (Fin (m + 1)) = finrank ℝ M := by simp [hM]
  have hcardN : Fintype.card (Fin m) = finrank ℝ N := by simp [hN]
  have hpM : p ∉ N ∧ finrank ℝ M = m + 1 := ⟨hp, hM⟩
  simp only [inducedOrM, hpM, not_false_eq_true, and_self, ↓reduceDIte]
  by_cases h0 : (consBasis b₀ hp hM).orientation = o
  · simp only [b₀] at h0
    simp only [h0, ↓reduceIte]
    rw [← h0, orientation_consBasis_eq_iff]
  · simp only [b₀] at h0
    simp only [h0, ↓reduceIte]
    have h0' : (consBasis b₀ hp hM).orientation = -o :=
      (Orientation.eq_or_eq_neg _ _ hcard).resolve_left h0
    constructor
    · intro h
      have hne : (consBasis b hp hM).orientation ≠ (consBasis b₀ hp hM).orientation := by
        rw [h, h0']; exact Module.Ray.ne_neg_self o
      rw [Ne, orientation_consBasis_eq_iff] at hne
      exact (Orientation.eq_or_eq_neg _ _ hcardN).resolve_left hne
    · intro h
      have hne : b.orientation ≠ b₀.orientation := by
        rw [h]; exact (Module.Ray.ne_neg_self _).symm
      rw [Ne, ← orientation_consBasis_eq_iff b b₀ hp hM] at hne
      rcases Orientation.eq_or_eq_neg (consBasis b hp hM).orientation o hcard with h1 | h1
      · exact h1
      · exact absurd (h1.trans h0'.symm) hne

theorem inducedOrM_neg (o : Orientation ℝ M (Fin (m + 1))) {p : M} {N : Submodule ℝ M}
    (hp : p ∉ N) (hM : finrank ℝ M = m + 1) (hN : finrank ℝ N = m) :
    inducedOrM (-o) p N hN = -inducedOrM o p N hN := by
  have hcard : Fintype.card (Fin (m + 1)) = finrank ℝ M := by simp [hM]
  have hpM : p ∉ N ∧ finrank ℝ M = m + 1 := ⟨hp, hM⟩
  simp only [inducedOrM, hpM, not_false_eq_true, and_self, ↓reduceDIte]
  split_ifs with h1 h2 h2
  · exact absurd (h2.symm.trans h1) (Module.Ray.ne_neg_self o)
  · exact (orientation_neg_neg _).symm
  · rfl
  · exact absurd ((Orientation.eq_or_eq_neg _ _ hcard).resolve_left h2) h1

end Induced

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- The orientation `o'` of a subspace `W' ≤ W` of `E` of codimension one with `o = p ∧ o'`, for
`p ∈ W ∖ W'` (`orientation_consBasis_eq_iff_inducedOrM` in `W`). -/
def inducedOr {W : Submodule ℝ E} (o : Orientation ℝ W (Fin (m + 1))) (p : E)
    (W' : Submodule ℝ E) (hW' : finrank ℝ W' = m) : Orientation ℝ W' (Fin m) :=
  open Classical in
  if h : p ∈ W ∧ W' ≤ W then
    Orientation.map (Fin m) (Submodule.comapSubtypeEquivOfLe h.2)
      (inducedOrM o ⟨p, h.1⟩ (W'.comap W.subtype)
        (by rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe h.2), hW']))
  else (finBasisOfFinrankEq ℝ W' hW').orientation

theorem inducedOr_neg {W : Submodule ℝ E} (o : Orientation ℝ W (Fin (m + 1))) {p : E}
    {W' : Submodule ℝ E} (hW' : finrank ℝ W' = m) (hp : p ∈ W) (hle : W' ≤ W) (hpW' : p ∉ W')
    (hW : finrank ℝ W = m + 1) :
    inducedOr (-o) p W' hW' = -inducedOr o p W' hW' := by
  have h : p ∈ W ∧ W' ≤ W := ⟨hp, hle⟩
  simp only [inducedOr, h, and_self, ↓reduceDIte]
  rw [inducedOrM_neg _ (by simpa using hpW') hW, Orientation.map_neg]

/-! ### Facets -/

open ConeComplex ConeCell Topology Filter

variable {C : Set (Set E)}

theorem closure_subset_span (c : Set E) : closure c ⊆ span ℝ c :=
  closure_minimal subset_span (Submodule.isClosed_of_finiteDimensional _)

theorem span_le_of_subset_closure {c c' : Set E} (h : c' ⊆ closure c) : span ℝ c' ≤ span ℝ c :=
  span_le.2 (h.trans (closure_subset_span c))

omit [FiniteDimensional ℝ E] in
/-- **A cell lies on one side of the span of a facet**: if a member `c'` lies in the closure of
another member `c`, no point of `c` lies in `span c'`. -/
theorem notMem_span_of_subset_closure (hC : IsConePartition C) {c c' : Set E} (hc : c ∈ C)
    (hc' : c' ∈ C) (hne : c ≠ c') (hsub : c' ⊆ closure c) {x : E} (hx : x ∈ c) :
    x ∉ span ℝ c' := by
  intro hxs
  have hdisj := hC.pairwiseDisjoint hc hc' hne
  obtain ⟨q, hq⟩ := hC.nonempty _ hc'
  obtain ⟨F, G, hG, rfl⟩ := hC.polyCone c hc
  obtain ⟨F', G', hG', rfl⟩ := hC.polyCone c' hc'
  rw [span_polyCone hG' ⟨q, hq⟩] at hxs
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ g ∈ G', 0 < g (q + s • (q - x)) := by
    refine (Filter.eventually_all_finite hG').2 fun g hg => ?_
    have hcont : Continuous fun s : ℝ => g (q + s • (q - x)) := by fun_prop
    have h0 : 0 < g (q + (0 : ℝ) • (q - x)) := by simpa using hq.2 g hg
    exact hcont.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨s, hsG, hs⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set y := q + s • (q - x)
  have hy : y ∈ polyCone F' G' := ⟨fun f hf => by simp [y, hq.1 f hf, hxs f hf], hsG⟩
  have hyc := hsub hy
  have hyF : ∀ f ∈ F, f y = 0 := fun f hf =>
    (isClosed_eq f.continuous continuous_const).closure_subset_iff.2
      (fun z (hz : z ∈ polyCone F G) => hz.1 f hf) hyc
  have hyG : ∀ g ∈ G, 0 ≤ g y := fun g hg =>
    (isClosed_le continuous_const g.continuous).closure_subset_iff.2
      (fun z (hz : z ∈ polyCone F G) => (hz.2 g hg).le) hyc
  have hs1 : (0 : ℝ) < 1 + s := by have : (0 : ℝ) < s := hs; linarith
  have hqy : q = (1 + s)⁻¹ • (y + s • x) := by
    rw [eq_inv_smul_iff₀ hs1.ne']
    simp only [y, smul_sub, add_smul, one_smul]
    abel
  have hqc : q ∈ polyCone F G := by
    refine ⟨fun f hf => ?_, fun g hg => ?_⟩
    · rw [hqy, map_smul, map_add, map_smul, hyF f hf, hx.1 f hf]; simp
    · rw [hqy, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]
      have : (0 : ℝ) < s := hs
      have := hx.2 g hg
      have := hyG g hg
      positivity
  exact hdisj.le_bot ⟨hqc, hq⟩

/-- The reference point of a nonempty set. -/
def pt (c : Set E) : E := Classical.epsilon (· ∈ c)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pt_mem {c : Set E} (h : c.Nonempty) : pt c ∈ c := Classical.epsilon_spec h

/-- The cells of level `n` (members of dimension `n + 1`) not in `A`. -/
def FreeCell (C A : Set (Set E)) (n : ℕ) : Type _ := {c : ConeComplex.Cell C n // c.1 ∉ A}

/-- `c'` is a facet of `c`: a member of one dimension less in the closure of `c`. -/
def IsFacet {n : ℕ} (c : ConeComplex.Cell C (n + 1)) (c' : ConeComplex.Cell C n) : Prop :=
  c'.1 ⊆ closure c.1

omit [FiniteDimensional ℝ E] in
theorem ne_of_isFacet {n : ℕ} {c : ConeComplex.Cell C (n + 1)} {c' : ConeComplex.Cell C n} :
    c.1 ≠ c'.1 := fun h => by
  have h1 := c.2.2.2
  have h2 := c'.2.2.2
  rw [h] at h1
  omega

/-! ### Chains -/

/-- The reference orientation of a cell. -/
def refOr {n : ℕ} (c : ConeComplex.Cell C n) : Orientation ℝ (span ℝ c.1) (Fin (n + 1)) :=
  (finBasisOfFinrankEq ℝ _ c.2.2.2).orientation

/-- The sign of an orientation of `span c` (given as a subspace `W = span c`) relative to the
reference orientation. -/
def orSign {n : ℕ} (c : ConeComplex.Cell C n) {W : Submodule ℝ E} (hW : span ℝ c.1 = W)
    (o : Orientation ℝ W (Fin (n + 1))) : ℤ :=
  open Classical in
  if o = Orientation.map _ (LinearEquiv.ofEq _ _ hW) (refOr c) then 1 else -1

theorem orSign_neg {n : ℕ} (c : ConeComplex.Cell C n) {W : Submodule ℝ E} (hW : span ℝ c.1 = W)
    (o : Orientation ℝ W (Fin (n + 1))) : orSign c hW (-o) = -orSign c hW o := by
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ W := by rw [← hW, c.2.2.2]; simp
  unfold orSign
  rcases Orientation.eq_or_eq_neg o (Orientation.map _ (LinearEquiv.ofEq _ _ hW) (refOr c))
    hcard with h | h
  · rw [← h]
    simp [(Module.Ray.ne_neg_self o).symm]
  · rw [h, orientation_neg_neg]
    simp [(Module.Ray.ne_neg_self (Orientation.map _ (LinearEquiv.ofEq _ _ hW) (refOr c))).symm]

/-- The chains of level `n` relative to `A`: the free `ℤ`-module on the cells of level `n` not
in `A`. -/
abbrev Chains (C A : Set (Set E)) (n : ℕ) := FreeCell C A n →₀ ℤ

variable {A : Set (Set E)}

/-- The basis vector of an oriented cell: `± c`, with the sign of `o` relative to the reference
orientation. -/
def cellChain {n : ℕ} (c : FreeCell C A n) {W : Submodule ℝ E} (hW : span ℝ c.1.1 = W)
    (o : Orientation ℝ W (Fin (n + 1))) : Chains C A n :=
  Finsupp.single c (orSign c.1 hW o)

theorem cellChain_neg {n : ℕ} (c : FreeCell C A n) {W : Submodule ℝ E} (hW : span ℝ c.1.1 = W)
    (o : Orientation ℝ W (Fin (n + 1))) : cellChain c hW (-o) = -cellChain c hW o := by
  rw [cellChain, cellChain, orSign_neg, Finsupp.single_neg]

/-- Changing the name of the subspace. -/
theorem cellChain_ofEq {n : ℕ} (c : FreeCell C A n) {W W' : Submodule ℝ E}
    (hW : span ℝ c.1.1 = W) (hWW' : W = W') (o : Orientation ℝ W (Fin (n + 1))) :
    cellChain c hW o =
      cellChain c (hW.trans hWW') (Orientation.map _ (LinearEquiv.ofEq W W' hWW') o) := by
  subst hWW'
  simp [LinearEquiv.ofEq_rfl, Orientation.map_refl]

variable (A) in
/-- The boundary of a cell: the sum of its facets not in `A`, with the induced orientations. -/
def bdryCell {n : ℕ} (c : FreeCell C A (n + 1)) : Chains C A n :=
  ∑ᶠ (c' : FreeCell C A n) (_ : IsFacet c.1 c'.1),
    cellChain c' rfl (inducedOr (refOr c.1) (pt c.1.1) (span ℝ c'.1.1) c'.1.2.2.2)

variable (C A) in
/-- **The boundary operator** `∂ : C_{n+1}(X, A) → C_n(X, A)`. -/
def bdry (n : ℕ) : Chains C A (n + 1) →ₗ[ℤ] Chains C A n :=
  Finsupp.linearCombination ℤ (bdryCell A)

/-- **The boundary of an oriented cell** is the sum of its facets not in `A` with the induced
orientations. -/
theorem bdry_cellChain (hC : IsConePartition C) {n : ℕ} (c : FreeCell C A (n + 1))
    {W : Submodule ℝ E} (hW : span ℝ c.1.1 = W) (o : Orientation ℝ W (Fin (n + 1 + 1))) :
    bdry C A n (cellChain c hW o) =
      ∑ᶠ (c' : FreeCell C A n) (_ : IsFacet c.1 c'.1),
        cellChain c' rfl (inducedOr o (pt c.1.1) (span ℝ c'.1.1) c'.1.2.2.2) := by
  subst hW
  have hcard : Fintype.card (Fin (n + 1 + 1)) = finrank ℝ (span ℝ c.1.1) := by
    rw [c.1.2.2.2]; simp
  have hp : pt c.1.1 ∈ c.1.1 := pt_mem (hC.nonempty _ c.1.2.1)
  rw [cellChain, bdry, Finsupp.linearCombination_single, bdryCell]
  rcases Orientation.eq_or_eq_neg o (refOr c.1) hcard with h | h
  · subst h
    have : orSign c.1 rfl (refOr c.1) = 1 := by
      simp [orSign, LinearEquiv.ofEq_rfl, Orientation.map_refl]
    rw [this, one_smul]
  · have hs : orSign c.1 rfl o = -1 := by
      have : o ≠ Orientation.map _ (LinearEquiv.ofEq _ _ rfl) (refOr c.1) := by
        simp only [LinearEquiv.ofEq_rfl, Orientation.map_refl, Equiv.refl_apply, h]
        exact (Module.Ray.ne_neg_self _).symm
      simp only [orSign, this, ↓reduceIte]
    rw [hs, neg_one_smul, ← finsum_neg_distrib]
    refine finsum_congr fun c' => ?_
    rw [← finsum_neg_distrib]
    refine finsum_congr fun hf => ?_
    rw [h, inducedOr_neg _ _ (subset_span hp) (span_le_of_subset_closure hf)
      (notMem_span_of_subset_closure hC c.1.2.1 c'.1.2.1 ne_of_isFacet hf hp) c.1.2.2.2,
      cellChain_neg]

/-- The boundary orientation on a facet `c'`, named by any subspace `W' = span c'`. -/
theorem cellChain_inducedOr_congr {n : ℕ} (c' : FreeCell C A n) {W : Submodule ℝ E}
    (o : Orientation ℝ W (Fin (n + 1 + 1))) (p : E) {W' : Submodule ℝ E}
    (h : span ℝ c'.1.1 = W') :
    cellChain c' rfl (inducedOr o p (span ℝ c'.1.1) c'.1.2.2.2) =
      cellChain c' h (inducedOr o p W' (h ▸ c'.1.2.2.2)) := by
  subst h
  rfl

/-! ### Generic points of a cell and dimensions of hyperplanes -/

omit [FiniteDimensional ℝ E] in
/-- A member of a cone partition is open in its span. -/
theorem isOpen_preimage_span (hC : IsConePartition C) {c : Set E} (hc : c ∈ C) :
    IsOpen ((span ℝ c).subtype ⁻¹' c) := by
  obtain ⟨F, G, hG, rfl⟩ := hC.polyCone c hc
  have hspan := span_polyCone hG (hC.nonempty _ hc)
  have h1 : (span ℝ (polyCone F G)).subtype ⁻¹' polyCone F G =
      ⋂ g ∈ G, {w : span ℝ (polyCone F G) | 0 < g w} := by
    ext w
    have hw : (w : E) ∈ kerSub F := hspan ▸ w.2
    rw [mem_iInter₂]
    exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  rw [h1]
  exact hG.isOpen_biInter fun g _ =>
    isOpen_lt continuous_const (g.continuous.comp continuous_subtype_val)

/-- **Generic points**: a member `c` of a cone partition contains a point outside finitely many
subspaces none of which contains `span c`. -/
theorem exists_mem_forall_notMem (hC : IsConePartition C) {c : Set E} (hc : c ∈ C)
    {ι : Type*} [Finite ι] (B : ι → Submodule ℝ E) (hB : ∀ i, ¬span ℝ c ≤ B i) :
    ∃ x ∈ c, ∀ i, x ∉ B i := by
  set W := span ℝ c
  set O : Set W := W.subtype ⁻¹' c
  have hO : IsOpen O := isOpen_preimage_span hC hc
  have hOne : O.Nonempty := by
    obtain ⟨x, hx⟩ := hC.nonempty c hc
    exact ⟨⟨x, subset_span hx⟩, hx⟩
  by_contra hcon
  push Not at hcon
  let f : Option ι → Set W := fun o => o.elim Oᶜ fun i => ((B i).comap W.subtype : Set W)
  have hcl : ∀ o, IsClosed (f o) := by
    rintro (_ | i)
    · exact hO.isClosed_compl
    · exact Submodule.isClosed_of_finiteDimensional _
  have hU : ⋃ o, f o = univ := by
    refine eq_univ_of_forall fun w => mem_iUnion.2 ?_
    by_cases hw : w ∈ O
    · obtain ⟨i, hi⟩ := hcon w hw
      exact ⟨some i, hi⟩
    · exact ⟨none, hw⟩
  obtain ⟨w, hwO, hw⟩ := (dense_iUnion_interior_of_closed hcl hU).inter_open_nonempty O hO hOne
  obtain ⟨o, ho⟩ := mem_iUnion.1 hw
  rcases o with _ | i
  · exact interior_subset ho hwO
  · have htop := Submodule.eq_top_of_nonempty_interior' ((B i).comap W.subtype) ⟨w, ho⟩
    exact hB i fun x hx => by
      have : (⟨x, hx⟩ : W) ∈ (B i).comap W.subtype := htop ▸ Submodule.mem_top
      exact this

/-- A functional that does not vanish on `U` cuts out a hyperplane of `U`. -/
theorem finrank_inf_ker_add_one (U : Submodule ℝ E) (φ : E →ₗ[ℝ] ℝ) (h : ∃ x ∈ U, φ x ≠ 0) :
    finrank ℝ (U ⊓ LinearMap.ker φ : Submodule ℝ E) + 1 = finrank ℝ U := by
  obtain ⟨x₀, hx₀U, hx₀⟩ := h
  have hker : finrank ℝ (LinearMap.ker (φ ∘ₗ U.subtype)) =
      finrank ℝ (U ⊓ LinearMap.ker φ : Submodule ℝ E) := by
    have : LinearMap.ker (φ ∘ₗ U.subtype) = (U ⊓ LinearMap.ker φ).comap U.subtype := by
      ext x; simp
    rw [this, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)]
  have hne : LinearMap.range (φ ∘ₗ U.subtype) ≠ ⊥ := by
    intro h
    have : φ x₀ ∈ LinearMap.range (φ ∘ₗ U.subtype) := ⟨⟨x₀, hx₀U⟩, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hx₀ this
  have h1 := Submodule.finrank_le (LinearMap.range (φ ∘ₗ U.subtype))
  have h2 : finrank ℝ (LinearMap.range (φ ∘ₗ U.subtype)) ≠ 0 :=
    fun h => hne (Submodule.finrank_eq_zero.1 h)
  have := LinearMap.finrank_range_add_finrank_ker (φ ∘ₗ U.subtype)
  rw [hker] at this
  simp only [finrank_self] at h1
  omega

/-- A subspace of codimension one in `U` does not lie in the intersection of `U` with the kernels
of two functionals that are independent on `U`. -/
theorem not_le_inf_ker_inf_ker {U W : Submodule ℝ E} (φ ψ : E →ₗ[ℝ] ℝ)
    (hW : finrank ℝ W + 1 = finrank ℝ U) {u v : E} (hu : u ∈ U) (hv : v ∈ U) (hφu : φ u = 1)
    (hψu : ψ u = 0) (hψv : ψ v = 1) :
    ¬W ≤ U ⊓ LinearMap.ker φ ⊓ LinearMap.ker ψ := by
  intro hle
  have h1 := finrank_inf_ker_add_one U φ ⟨u, hu, by rw [hφu]; exact one_ne_zero⟩
  have hv' : v - φ v • u ∈ U ⊓ LinearMap.ker φ :=
    ⟨Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hu), by simp [hφu]⟩
  have h2 := finrank_inf_ker_add_one (U ⊓ LinearMap.ker φ) ψ
    ⟨_, hv', by simp [hψu, hψv]⟩
  have h3 := Submodule.finrank_mono hle
  omega

/-! ### The action of a group -/

variable {G : Type*} [Group G]

/-- `ρ` acts on `E` by linear automorphisms that permute the members of `C` and preserve `A`. -/
structure IsCellAction (ρ : G →* (E ≃ₗ[ℝ] E)) (C A : Set (Set E)) : Prop where
  mem : ∀ g, ∀ c ∈ C, ρ g '' c ∈ C
  mem_iff : ∀ g, ∀ c ∈ C, ρ g '' c ∈ A ↔ c ∈ A

omit [FiniteDimensional ℝ E] in
theorem span_image_eq (e : E ≃ₗ[ℝ] E) (c : Set E) :
    span ℝ (e '' c) = (span ℝ c).map (e : E →ₗ[ℝ] E) := by
  rw [← Submodule.span_image]
  rfl

omit [FiniteDimensional ℝ E] in
theorem image_ne_singleton_zero (e : E ≃ₗ[ℝ] E) {c : Set E} (hc : c ≠ {0}) : e '' c ≠ {0} := by
  intro h
  apply hc
  have : c = e.symm '' (e '' c) := by rw [Set.image_image]; simp
  rw [this, h, Set.image_singleton, map_zero]

variable {ρ : G →* (E ≃ₗ[ℝ] E)}

/-- The image `g · c` of a cell. -/
def cellAct (hρ : IsCellAction ρ C A) (g : G) {n : ℕ} (c : FreeCell C A n) : FreeCell C A n :=
  ⟨⟨ρ g '' c.1.1, hρ.mem g _ c.1.2.1, image_ne_singleton_zero _ c.1.2.2.1, by
    rw [span_image_eq, LinearEquiv.finrank_map_eq]; exact c.1.2.2.2⟩,
    fun h => c.2 ((hρ.mem_iff g _ c.1.2.1).1 h)⟩

omit [FiniteDimensional ℝ E] in
theorem cellAct_val (hρ : IsCellAction ρ C A) (g : G) {n : ℕ} (c : FreeCell C A n) :
    (cellAct hρ g c).1.1 = ρ g '' c.1.1 := rfl

/-- **The action on chains**: `g · cellChain c o = cellChain (g c) (g_* o)`. -/
def chainAct (hρ : IsCellAction ρ C A) (g : G) (n : ℕ) : Chains C A n →ₗ[ℤ] Chains C A n :=
  Finsupp.linearCombination ℤ fun c => cellChain (cellAct hρ g c) (span_image_eq (ρ g) c.1.1)
    (Orientation.map _ ((ρ g).submoduleMap (span ℝ c.1.1)) (refOr c.1))

theorem orSign_refOr {n : ℕ} (c : ConeComplex.Cell C n) : orSign c rfl (refOr c) = 1 := by
  simp [orSign, LinearEquiv.ofEq_rfl, Orientation.map_refl]

theorem chainAct_cellChain (hρ : IsCellAction ρ C A) (g : G) {n : ℕ} (c : FreeCell C A n)
    {W : Submodule ℝ E} (hW : span ℝ c.1.1 = W) (o : Orientation ℝ W (Fin (n + 1))) :
    chainAct hρ g n (cellChain c hW o) =
      cellChain (cellAct hρ g c) (by rw [← hW]; exact span_image_eq (ρ g) c.1.1)
        (Orientation.map _ ((ρ g).submoduleMap W) o) := by
  subst hW
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (span ℝ c.1.1) := by rw [c.1.2.2.2]; simp
  rw [cellChain, chainAct, Finsupp.linearCombination_single]
  rcases Orientation.eq_or_eq_neg o (refOr c.1) hcard with h | h
  · subst h
    rw [orSign_refOr, one_smul]
  · rw [h, orSign_neg, orSign_refOr, neg_one_smul, Orientation.map_neg, cellChain_neg]

/-- If `g` maps a cell `c` to a cell `c'` and preserves the common span `W` of both, it sends
`cellChain c o` to `± cellChain c' o`, with the sign of `det (g|W)`. -/
theorem chainAct_cellChain_of_det (hρ : IsCellAction ρ C A) (g : G) {n : ℕ}
    (c c' : FreeCell C A n) (hcc' : cellAct hρ g c = c') {W : Submodule ℝ E}
    (hW : span ℝ c.1.1 = W) (hW' : span ℝ c'.1.1 = W) (hmaps : ∀ x ∈ W, ρ g x ∈ W)
    (o : Orientation ℝ W (Fin (n + 1))) :
    (0 < LinearMap.det ((ρ g : E →ₗ[ℝ] E).restrict hmaps) →
      chainAct hρ g n (cellChain c hW o) = cellChain c' hW' o) ∧
    (LinearMap.det ((ρ g : E →ₗ[ℝ] E).restrict hmaps) < 0 →
      chainAct hρ g n (cellChain c hW o) = -cellChain c' hW' o) := by
  subst hcc'
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ W := by rw [← hW, c.1.2.2.2]; simp
  have heq : W.map (ρ g : E →ₗ[ℝ] E) = W := by
    have h := hW'
    rw [cellAct_val, span_image_eq, hW] at h
    exact h
  set f : W ≃ₗ[ℝ] W := ((ρ g).submoduleMap W).trans (LinearEquiv.ofEq _ _ heq)
  have hf : (f : W →ₗ[ℝ] W) = (ρ g : E →ₗ[ℝ] E).restrict hmaps := by
    ext x; rfl
  rw [chainAct_cellChain, cellChain_ofEq _ _ heq, orientation_map_map]
  refine ⟨fun hdet => ?_, fun hdet => ?_⟩
  · rw [show ((ρ g).submoduleMap W).trans (LinearEquiv.ofEq _ _ heq) = f from rfl,
      (Orientation.map_eq_iff_det_pos o f hcard).2 (by rwa [hf])]
  · rw [show ((ρ g).submoduleMap W).trans (LinearEquiv.ofEq _ _ heq) = f from rfl,
      (Orientation.map_eq_neg_iff_det_neg o f hcard).2 (by rwa [hf]), cellChain_neg]

/-! ### Cochains with twisted coefficients -/

/-- An integer cochain `b` is equivariant with coefficients twisted by a sign character `χ`:
`b (g · x) = χ g · b x`. -/
def IsTwisted (hρ : IsCellAction ρ C A) (χ : G →* ℤˣ) {n : ℕ} (b : Chains C A n →ₗ[ℤ] ℤ) :
    Prop :=
  ∀ g x, b (chainAct hρ g n x) = (χ g : ℤ) * b x

variable (C A) in
/-- **The coboundary** `δ b = b ∘ ∂`. -/
def cobdry {n : ℕ} (b : Chains C A n →ₗ[ℤ] ℤ) : Chains C A (n + 1) →ₗ[ℤ] ℤ :=
  b ∘ₗ bdry C A n

/-! ### Determinants on hyperplanes -/

section Det

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- If `f` acts as the scalar `a` on the quotient `M / U`, then `det f = det (f|U) · a^codim U`. -/
theorem det_eq_det_restrict_mul_pow (U : Submodule ℝ M) (f : M →ₗ[ℝ] M)
    (hU : ∀ x ∈ U, f x ∈ U) (a : ℝ) (hq : ∀ x, f x - a • x ∈ U) :
    LinearMap.det f = LinearMap.det (f.restrict hU) * a ^ (finrank ℝ M - finrank ℝ U) := by
  have hU' : U ≤ U.comap f := fun x hx => hU x hx
  rw [LinearMap.det_eq_det_mul_det U f hU']
  have hQ : U.mapQ U f hU' = a • LinearMap.id := by
    refine Submodule.linearMap_qext U (LinearMap.ext fun x => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact hq x
  rw [hQ, LinearMap.det_smul, LinearMap.det_id, mul_one]
  congr 2
  rw [← Submodule.finrank_quotient_add_finrank U]
  omega

/-- **Determinant on a hyperplane.** If `f` preserves `U` and the hyperplane
`W = U ∩ ker φ` of `U`, and `φ (f x) = a φ x` on `U`, then `det (f|U) = det (f|W) · a`. -/
theorem det_restrict_eq_mul (U W : Submodule ℝ M) (φ : M →ₗ[ℝ] ℝ)
    (hW : ∀ x, x ∈ W ↔ x ∈ U ∧ φ x = 0) (hφ : ∃ x ∈ U, φ x ≠ 0) (f : M →ₗ[ℝ] M)
    (hU : ∀ x ∈ U, f x ∈ U) (hfW : ∀ x ∈ W, f x ∈ W) (a : ℝ)
    (ha : ∀ x ∈ U, φ (f x) = a * φ x) :
    LinearMap.det (f.restrict hU) = LinearMap.det (f.restrict hfW) * a := by
  set W' : Submodule ℝ U := W.comap U.subtype
  have hWU : W ≤ U := fun x hx => ((hW x).1 hx).1
  have hW'U : ∀ x ∈ W', f.restrict hU x ∈ W' := fun x hx => hfW _ hx
  have hq : ∀ x, f.restrict hU x - a • x ∈ W' := by
    intro x
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul,
      LinearMap.coe_restrict_apply, hW]
    refine ⟨Submodule.sub_mem _ (hU _ x.2) (Submodule.smul_mem _ _ x.2), ?_⟩
    simp only [map_sub, map_smul, ha x x.2, smul_eq_mul, sub_self]
  rw [det_eq_det_restrict_mul_pow W' _ hW'U a hq]
  -- the restriction to `W'` is the restriction to `W`
  have hconj : (f.restrict hU).restrict hW'U = ((Submodule.comapSubtypeEquivOfLe hWU).symm :
      W →ₗ[ℝ] W') ∘ₗ f.restrict hfW ∘ₗ (Submodule.comapSubtypeEquivOfLe hWU : W' →ₗ[ℝ] W) := by
    ext x; rfl
  have hdc := LinearMap.det_conj (f.restrict hfW) (Submodule.comapSubtypeEquivOfLe hWU).symm
  rw [LinearEquiv.symm_symm] at hdc
  rw [hconj, hdc]
  -- the codimension is one
  obtain ⟨x₀, hx₀U, hx₀⟩ := hφ
  have hrank : finrank ℝ U = finrank ℝ W' + 1 := by
    have hker : LinearMap.ker (φ ∘ₗ U.subtype) = W' := by
      ext x; simp [W', hW x, x.2]
    have hne : LinearMap.range (φ ∘ₗ U.subtype) ≠ ⊥ := by
      intro h
      have : φ x₀ ∈ LinearMap.range (φ ∘ₗ U.subtype) := ⟨⟨x₀, hx₀U⟩, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hx₀ this
    have h1 := Submodule.finrank_le (LinearMap.range (φ ∘ₗ U.subtype))
    have h2 : finrank ℝ (LinearMap.range (φ ∘ₗ U.subtype)) ≠ 0 :=
      fun h => hne (Submodule.finrank_eq_zero.1 h)
    have := LinearMap.finrank_range_add_finrank_ker (φ ∘ₗ U.subtype)
    rw [hker] at this
    simp only [finrank_self] at h1
    omega
  rw [hrank, Nat.add_sub_cancel_left, pow_one]

end Det

end TopComb.CW.ConeChains
