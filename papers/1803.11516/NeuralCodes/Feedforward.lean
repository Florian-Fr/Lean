module

public import NeuralCodes.ConvexSets
public import NeuralCodes.Mandatory
public import TopComb.Nerve.OpenConvexNerve
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Codes of one-layer feedforward networks

C. Giusti and V. Itskov, *A no-go theorem for one-layer feedforward networks* (2014,
arXiv:1310.3796). A network with `m` input and `n` output neurons, connection matrix `U` and
thresholds `θ` answers an input `y ≥ 0` with the set of the output neurons `i` for which
`(U y)_i > θ_i`. Its code consists of the answers to all inputs, hence of the regions into which
the hyperplanes `(U y)_i = θ_i` divide the orthant.

## Main results

* `NeuralCodes.Realization.isContractible_link_of_notMem`: for a realization by convex sets that
  are relatively open in the stimulus space, the link of `ν ∉ C` in `Δ(C)` is contractible
  (Theorem 5).
* `NeuralCodes.not_isRelOpenConvex_of_restrict`, `NeuralCodes.feedforwardCode_ne_of_restrict`: a
  family of codes that no network realizes (Theorem 1).
* `NeuralCodes.exists_feedforwardCode_maximalWords_eq`: every antichain is the set of maximal words
  of the code of a network (Theorem 2).
* `NeuralCodes.exists_homotopyEquiv_orthant_diff`: every finite homotopy type is the complement of
  a polyhedron in an orthant (Corollary 3).
* `NeuralCodes.existsUnique_maximal_feedforwardCode`: a network that respects Dale's law has one
  maximal word (Proposition 4).

The numbers are those of the arXiv version.

The receptive fields `{y ≥ 0 | (U y)_i > θ_i}` are relatively open in the orthant. The topological
obstruction uses this property: `NeuralCodes.exists_restrict_isConvexRealizable` is a code that
satisfies the conditions of Theorem 1 and has a realization by convex sets that are not relatively
open.
-/

@[expose] public section

open Set Finset PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace NeuralCodes

/-! ### Realizations by relatively open convex sets -/

/-- `C` has a realization by convex sets that are relatively open in the stimulus space. -/
def Code.IsRelOpenConvex {n : ℕ} (C : Code n) : Prop :=
  ∃ (d : ℕ) (R : Realization C d), ∀ i, Convex ℝ (R.U i) ∧ ∃ O, IsOpen O ∧ R.U i = O ∩ R.X

theorem Code.IsConvex.isRelOpenConvex {n : ℕ} {C : Code n} (h : C.IsConvex) :
    C.IsRelOpenConvex := by
  obtain ⟨d, R, hR⟩ := h
  exact ⟨d, R, fun i => ⟨(hR i).2, R.U i, (hR i).1, (inter_eq_left.mpr (R.subset i)).symm⟩⟩

/-- After **Theorem 5 of arXiv:1310.3796.** Let `C` be realized by convex sets that are relatively
open in the stimulus space `X`, and let `ν` be a subset of a codeword that is not itself a
codeword. Then the link of `ν` in `Δ(C)` is contractible. For `ν = ∅` the link is `Δ(C)`, and the
stimulus space is assumed to be convex. -/
theorem Realization.isContractible_link_of_notMem {n d : ℕ} {C : Code n} (R : Realization C d)
    (hconv : ∀ i, Convex ℝ (R.U i)) (hopen : ∀ i, ∃ O, IsOpen O ∧ R.U i = O ∩ R.X)
    {ν : Finset (Fin n)} (hX : ν = ∅ → Convex ℝ R.X) (hν : ∃ c ∈ C, ν ⊆ c) (hνC : ν ∉ C) :
    IsContractible (link C.complex ν) := by
  classical
  let A : Fin n → Set (E d) := fun j => {x | j ∉ ν ∧ x ∈ R.U j ∧ x ∈ R.inter ν}
  have hinter : Convex ℝ (R.inter ν) := by
    rcases ν.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [inter, h]
      simpa using hX h
    · have : R.inter ν = ⋂ i ∈ ν, R.U i :=
        inter_eq_right.mpr ((biInter_subset_of_mem (s := {i | i ∈ ν}) hi).trans (R.subset i))
      rw [this]
      exact convex_iInter₂ fun i _ => hconv i
  have hA : ⋃ j, A j = R.inter ν := by
    refine Subset.antisymm (iUnion_subset fun j x hx => hx.2.2) fun x hx => ?_
    obtain ⟨hxX, hsub⟩ := R.mem_inter.mp hx
    obtain ⟨j, hj, hjν⟩ := Finset.not_subset.mp fun h =>
      hνC ((hsub.antisymm h) ▸ R.codeAt_mem hxX)
    exact mem_iUnion.mpr ⟨j, hjν, R.mem_codeAt.mp hj, hx⟩
  obtain ⟨e⟩ := TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex (A := A)
    (fun j => by
      rw [hA]
      by_cases hj : j ∈ ν
      · exact ⟨∅, isOpen_empty, by simp [A, hj]⟩
      · obtain ⟨O, hO, hU⟩ := hopen j
        refine ⟨O, hO, ?_⟩
        ext x
        constructor
        · rintro ⟨-, hxU, hx⟩
          exact ⟨(hU ▸ hxU).1, hx⟩
        · rintro ⟨hxO, hx⟩
          exact ⟨hj, hU ▸ ⟨hxO, (R.mem_inter.mp hx).1⟩, hx⟩)
    fun j => by
      by_cases hj : j ∈ ν
      · simpa [A, hj] using convex_empty
      · have : A j = R.U j ∩ R.inter ν := by ext x; simp [A, hj]
        exact this ▸ (hconv j).inter hinter
  have hne : (R.inter ν).Nonempty := by
    obtain ⟨c, hc, hνc⟩ := hν
    obtain ⟨x, hxX, rfl⟩ := R.exists_codeAt_eq hc
    exact ⟨x, R.mem_inter.mpr ⟨hxX, hνc⟩⟩
  have hN : PreAbstractSimplicialComplex.nerve univ A = link C.complex ν := by
    refine SetLike.ext fun ρ => ?_
    rw [mem_nerve_iff, mem_link_nonempty, Code.mem_complex]
    constructor
    · rintro ⟨hρ, -, x, hx⟩
      have hx' := fun j hj => mem_iInter₂.mp hx j hj
      obtain ⟨j, hj⟩ := hρ
      obtain ⟨hxX, hsub⟩ := R.mem_inter.mp (hx' j hj).2.2
      exact ⟨⟨j, hj⟩, Finset.disjoint_left.mpr fun i hi => (hx' i hi).1,
        ⟨j, Finset.mem_union_left _ hj⟩, _, R.codeAt_mem hxX,
        Finset.union_subset (fun i hi => R.mem_codeAt.mpr (hx' i hi).2.1) hsub⟩
    · rintro ⟨hρ, hdisj, -, c, hc, hsub⟩
      obtain ⟨x, hxX, rfl⟩ := R.exists_codeAt_eq hc
      obtain ⟨hs1, hs2⟩ := Finset.union_subset_iff.mp hsub
      exact ⟨hρ, subset_univ _, x, mem_iInter₂.mpr fun j hj =>
        ⟨Finset.disjoint_left.mp hdisj hj, R.mem_codeAt.mp (hs1 hj), R.mem_inter.mpr ⟨hxX, hs2⟩⟩⟩
  have : ContractibleSpace ↥(⋃ j, A j) := hA ▸ hinter.contractibleSpace hne
  exact hN ▸ e.symm.contractibleSpace

/-! ### Restricted codes -/

/-- The code `{σ ∩ c | c ∈ C}` of the neurons in `σ`. -/
def Code.restrict {n : ℕ} (C : Code n) (σ : Finset (Fin n)) : Code n :=
  C.image (σ ∩ ·)

open Classical in
/-- The restriction of a realization to the neurons in `σ`: the other receptive fields become
empty. -/
noncomputable def Realization.restrict {n d : ℕ} {C : Code n} (R : Realization C d)
    (σ : Finset (Fin n)) : Realization (C.restrict σ) d where
  X := R.X
  U i := if i ∈ σ then R.U i else ∅
  subset i := by split_ifs; exacts [R.subset i, empty_subset _]
  code ρ := by
    have key : ∀ x, {i | x ∈ if i ∈ σ then R.U i else ∅} =
        ((σ ∩ R.codeAt x : Finset _) : Set _) := by
      intro x
      ext i
      by_cases hi : i ∈ σ <;> simp [hi, R.mem_codeAt]
    simp only [key, Code.restrict, Finset.mem_image, Finset.coe_inj]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨x, hx, rfl⟩ := R.exists_codeAt_eq hc
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, R.codeAt_mem hx, rfl⟩

/-- A restriction of a code with a realization by relatively open convex sets has such a
realization. -/
theorem Code.IsRelOpenConvex.restrict {n : ℕ} {C : Code n} (h : C.IsRelOpenConvex)
    (σ : Finset (Fin n)) : (C.restrict σ).IsRelOpenConvex := by
  obtain ⟨d, R, hR⟩ := h
  refine ⟨d, R.restrict σ, fun i => ?_⟩
  by_cases hi : i ∈ σ
  · simpa [Realization.restrict, hi] using hR i
  · simpa [Realization.restrict, hi, convex_empty] using
      (⟨∅, isOpen_empty, by simp⟩ : ∃ O, IsOpen O ∧ ∅ = O ∩ R.X)

/-- After **Theorem 1 of arXiv:1310.3796.** Suppose that a restriction `C(σ)` does not contain `σ`,
does not contain a nonempty subset `ν ⊆ σ` with `|ν| ≤ |σ| - 2`, and contains every subset of `σ`
with `|σ| - 1` elements that contains `ν`. Then `C` has no realization by convex sets that are
relatively open in the stimulus space. -/
theorem not_isRelOpenConvex_of_restrict {n : ℕ} {C : Code n} {σ ν : Finset (Fin n)}
    (h1 : σ ∉ C.restrict σ) (hν : ν.Nonempty) (hνσ : ν ⊆ σ) (hcard : ν.card + 2 ≤ σ.card)
    (h2 : ν ∉ C.restrict σ)
    (h3 : ∀ σ' ⊆ σ, σ'.card + 1 = σ.card → ν ⊆ σ' → σ' ∈ C.restrict σ) :
    ¬ C.IsRelOpenConvex := by
  intro h
  obtain ⟨d, R, hR⟩ := h.restrict σ
  -- subsets of `σ` that omit an element outside `ν` lie in a codeword
  have hface : ∀ i ∈ σ, i ∉ ν → σ.erase i ∈ C.restrict σ := fun i hi hiν =>
    h3 _ (Finset.erase_subset i σ) (Finset.card_erase_add_one hi)
      fun j hj => Finset.mem_erase.mpr ⟨fun h => hiν (h ▸ hj), hνσ hj⟩
  have hcard' : (σ \ ν).card = σ.card - ν.card := Finset.card_sdiff_of_subset hνσ
  obtain ⟨i₀, hi₀⟩ : (σ \ ν).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hi₀σ, hi₀ν⟩ := Finset.mem_sdiff.mp hi₀
  have hc := R.isContractible_link_of_notMem (fun i => (hR i).1) (fun i => (hR i).2)
    (fun h => absurd h hν.ne_empty) ⟨_, hface i₀ hi₀σ hi₀ν, fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hi₀ν (h ▸ hj), hνσ hj⟩⟩ h2
  have hlink : link (C.restrict σ).complex ν = simplexBoundary (σ \ ν) := by
    refine SetLike.ext fun ρ => ?_
    rw [mem_link_nonempty, mem_simplexBoundary, Code.mem_complex]
    constructor
    · rintro ⟨hρ, hdisj, -, c, hc, hsub⟩
      obtain ⟨hs1, hs2⟩ := Finset.union_subset_iff.mp hsub
      have hcσ : c ⊆ σ := by
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.inter_subset_left
      refine ⟨hρ, Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => Finset.mem_sdiff.mpr
        ⟨hcσ (hs1 hi), Finset.disjoint_left.mp hdisj hi⟩, fun h => h1 ?_⟩⟩
      have hcσ' : c = σ := hcσ.antisymm fun i hi => by
        by_cases hiν : i ∈ ν
        · exact hs2 hiν
        · exact hs1 (h ▸ Finset.mem_sdiff.mpr ⟨hi, hiν⟩)
      exact hcσ' ▸ hc
    · rintro ⟨hρ, hss⟩
      obtain ⟨i, hi, hiρ⟩ := Finset.exists_of_ssubset hss
      obtain ⟨hiσ, hiν⟩ := Finset.mem_sdiff.mp hi
      refine ⟨hρ, Finset.disjoint_left.mpr fun j hj => (Finset.mem_sdiff.mp (hss.1 hj)).2,
        hρ.mono Finset.subset_union_left, _, hface i hiσ hiν, Finset.union_subset ?_ ?_⟩
      · exact fun j hj => Finset.mem_erase.mpr
          ⟨fun h => hiρ (h ▸ hj), (Finset.mem_sdiff.mp (hss.1 hj)).1⟩
      · exact fun j hj => Finset.mem_erase.mpr ⟨fun h => hiν (h ▸ hj), hνσ hj⟩
  rw [hlink] at hc
  exact (isCombinatorialSphere_simplexBoundary (V := σ \ ν) (n := (σ \ ν).card - 2)
    (by omega)).not_contractibleSpace (A := ⊤) (le_top _) hc

/-- The code `{2, 3, 12, 13}` of Section 3 of arXiv:1310.3796, with neurons numbered from zero. It
satisfies the conditions of `not_isRelOpenConvex_of_restrict` for `σ = {0, 1, 2}` and `ν = {0}`,
and by `exists_isConvexRealizable` it has a realization by convex sets, which are then not all
relatively open. -/
theorem exists_restrict_isConvexRealizable : ∃ (C : Code 3) (σ ν : Finset (Fin 3)),
    σ ∉ C.restrict σ ∧ ν.Nonempty ∧ ν ⊆ σ ∧ ν.card + 2 ≤ σ.card ∧ ν ∉ C.restrict σ ∧
      (∀ σ' ⊆ σ, σ'.card + 1 = σ.card → ν ⊆ σ' → σ' ∈ C.restrict σ) ∧
        ∃ d, C.IsConvexRealizable d :=
  ⟨{{1}, {2}, {0, 1}, {0, 2}}, {0, 1, 2}, {0}, by decide, by decide, by decide, by decide,
    by decide, by decide, exists_isConvexRealizable _⟩

/-! ### Networks -/

section Network

variable {n m : ℕ}

open Classical in
/-- The code of the one-layer feedforward network with connection matrix `U` and thresholds `θ`:
the sets `{i | (U y)_i > θ_i}` for the inputs `y ≥ 0`. -/
noncomputable def feedforwardCode (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) : Code n :=
  univ.filter fun σ => ∃ y : Fin m → ℝ, 0 ≤ y ∧ ∀ i, i ∈ σ ↔ θ i < U.mulVec y i

theorem mem_feedforwardCode {U : Matrix (Fin n) (Fin m) ℝ} {θ : Fin n → ℝ}
    {σ : Finset (Fin n)} :
    σ ∈ feedforwardCode U θ ↔ ∃ y : Fin m → ℝ, 0 ≤ y ∧ ∀ i, i ∈ σ ↔ θ i < U.mulVec y i := by
  simp [feedforwardCode]

/-- The code of a network in terms of the firing rates `x_i = φ_i((U y)_i - θ_i)`: for transfer
functions `φ_i` that are positive exactly on the positive numbers, the codewords are the supports
of the firing rate vectors. -/
theorem mem_feedforwardCode_iff_support {U : Matrix (Fin n) (Fin m) ℝ} {θ : Fin n → ℝ}
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i t, 0 < φ i t ↔ 0 < t) {σ : Finset (Fin n)} :
    σ ∈ feedforwardCode U θ ↔
      ∃ y : Fin m → ℝ, 0 ≤ y ∧ (σ : Set (Fin n)) = {i | 0 < φ i (U.mulVec y i - θ i)} := by
  simp only [mem_feedforwardCode, hφ, sub_pos, Set.ext_iff, Finset.mem_coe, mem_ofPred_eq]

theorem feedforwardCode_nonempty (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) :
    (feedforwardCode U θ).Nonempty := by
  classical
  exact ⟨univ.filter fun i => θ i < U.mulVec 0 i, mem_feedforwardCode.mpr ⟨0, le_rfl, by simp⟩⟩

theorem mulVec_apply_eq_sum (U : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ) (i : Fin n) :
    U.mulVec y i = ∑ a, U i a * y a := by
  simp [Matrix.mulVec, dotProduct]

theorem convex_mulVec_lt (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    Convex ℝ {y : E m | θ i < U.mulVec y.ofLp i} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  exact convex_Ioi (θ i) hx hy ha hb hab

theorem isOpen_mulVec_lt (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    IsOpen {y : E m | θ i < U.mulVec y.ofLp i} := by
  refine isOpen_lt continuous_const ?_
  unfold Matrix.mulVec dotProduct
  fun_prop

/-- The orthant of `ℝ^m`. -/
def orthant (m : ℕ) : Set (E m) := {y | ∀ a, 0 ≤ y a}

theorem convex_orthant (m : ℕ) : Convex ℝ (orthant m) := by
  intro x hx y hy a b ha hb _ j
  have := mul_nonneg ha (hx j)
  have := mul_nonneg hb (hy j)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- The realization of the code of a network by half-spaces of the orthant. -/
def feedforwardRealization (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) :
    Realization (feedforwardCode U θ) m where
  X := orthant m
  U i := {y | θ i < U.mulVec y.ofLp i} ∩ orthant m
  subset _ := inter_subset_right
  code σ := by
    rw [mem_feedforwardCode]
    constructor
    · rintro ⟨y, hy, h⟩
      have hy' : WithLp.toLp 2 y ∈ orthant m := fun a => hy a
      exact ⟨WithLp.toLp 2 y, hy', by ext i; simp [h i, hy']⟩
    · rintro ⟨y, hy, h⟩
      refine ⟨y.ofLp, hy, fun i => ?_⟩
      rw [← Finset.mem_coe, ← h]
      exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

/-- The code of a network has a realization by relatively open convex sets. -/
theorem isRelOpenConvex_feedforwardCode (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) :
    (feedforwardCode U θ).IsRelOpenConvex :=
  ⟨m, feedforwardRealization U θ, fun i => ⟨(convex_mulVec_lt U θ i).inter (convex_orthant m),
    _, isOpen_mulVec_lt U θ i, rfl⟩⟩

/-- **Theorem 1 of C. Giusti and V. Itskov**, *A no-go theorem for one-layer feedforward networks*
(2014, arXiv:1310.3796), for networks. Suppose that a restriction `C(σ)` does not contain `σ`, does
not contain a nonempty subset `ν ⊆ σ` with `|ν| ≤ |σ| - 2`, and contains every subset of `σ` with
`|σ| - 1` elements that contains `ν`. Then `C` is not the code of a one-layer feedforward
network. -/
theorem feedforwardCode_ne_of_restrict {C : Code n} {σ ν : Finset (Fin n)}
    (h1 : σ ∉ C.restrict σ) (hν : ν.Nonempty) (hνσ : ν ⊆ σ) (hcard : ν.card + 2 ≤ σ.card)
    (h2 : ν ∉ C.restrict σ)
    (h3 : ∀ σ' ⊆ σ, σ'.card + 1 = σ.card → ν ⊆ σ' → σ' ∈ C.restrict σ)
    (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ) : feedforwardCode U θ ≠ C := fun h =>
  not_isRelOpenConvex_of_restrict h1 hν hνσ hcard h2 h3 (h ▸ isRelOpenConvex_feedforwardCode U θ)

/-! ### Every antichain occurs -/

open Classical in
/-- The connection matrix with one input neuron for every word `w a`: excitatory of strength `1`
to the neurons in `w a` and inhibitory of strength `n` to the others. -/
noncomputable def wordMatrix (w : Fin m → Finset (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  fun i a => if i ∈ w a then 1 else -n

/-- The words `w a` belong to the code of `wordMatrix w` with thresholds `1/2`. -/
theorem word_mem_feedforwardCode (w : Fin m → Finset (Fin n)) (a : Fin m) :
    w a ∈ feedforwardCode (wordMatrix w) fun _ => 1 / 2 := by
  classical
  refine mem_feedforwardCode.mpr ⟨Pi.single a 1, Pi.single_nonneg.mpr zero_le_one, fun i => ?_⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, wordMatrix]
  split_ifs with h
  · simp only [h, true_iff]
    norm_num
  · simp only [h, false_iff, not_lt]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- Every word of the code of `wordMatrix w` with thresholds `1/2` lies in one of the words `w a`,
if there are any. -/
theorem exists_subset_word [Nonempty (Fin m)] (w : Fin m → Finset (Fin n)) {σ : Finset (Fin n)}
    (hσ : σ ∈ feedforwardCode (wordMatrix w) fun _ => 1 / 2) : ∃ a, σ ⊆ w a := by
  classical
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary _, Finset.empty_subset _⟩
  by_contra! hsub
  obtain ⟨y, hy, h⟩ := mem_feedforwardCode.mp hσ
  have hpos : 0 < ∑ i ∈ σ, (wordMatrix w).mulVec y i :=
    Finset.sum_pos (fun i hi => lt_trans (by norm_num) ((h i).mp hi)) hne
  have hle : ∑ i ∈ σ, (wordMatrix w).mulVec y i ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun a _ => ?_
    rw [← Finset.sum_mul]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hy a)
    obtain ⟨j, hj, hja⟩ := Finset.not_subset.mp (hsub a)
    rw [← Finset.add_sum_erase _ _ hj]
    have h1 : ∑ i ∈ σ.erase j, wordMatrix w i a ≤ ∑ _i ∈ σ.erase j, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [wordMatrix]
      split_ifs
      · exact le_rfl
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    have h2 : (((σ.erase j).card : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [wordMatrix, ite_eq_right hja]
    linarith
  linarith

/-- The maximal words of a code. -/
def Code.maximalWords (C : Code n) : Finset (Finset (Fin n)) :=
  C.filter fun σ => ∀ c ∈ C, σ ⊆ c → c = σ

theorem Code.mem_maximalWords {C : Code n} {σ : Finset (Fin n)} :
    σ ∈ C.maximalWords ↔ σ ∈ C ∧ ∀ c ∈ C, σ ⊆ c → c = σ := Finset.mem_filter

/-- **Theorem 2 of C. Giusti and V. Itskov** (the no-go theorem), *A no-go theorem for one-layer
feedforward networks* (2014, arXiv:1310.3796). Every nonempty antichain `M` of subsets of `[n]` is
the set of maximal words of the code of a one-layer feedforward network with positive
thresholds. -/
theorem exists_feedforwardCode_maximalWords_eq {M : Finset (Finset (Fin n))} (hne : M.Nonempty)
    (hM : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n)))) :
    ∃ (m : ℕ) (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ), (∀ i, 0 < θ i) ∧
      (feedforwardCode U θ).maximalWords = M := by
  let e : Fin M.card ≃ {c // c ∈ M} := M.equivFin.symm
  let w : Fin M.card → Finset (Fin n) := fun a => e a
  have : Nonempty (Fin M.card) := ⟨⟨0, hne.card_pos⟩⟩
  have hw : ∀ c ∈ M, ∃ a, w a = c := fun c hc => ⟨e.symm ⟨c, hc⟩, by simp [w]⟩
  refine ⟨M.card, wordMatrix w, fun _ => 1 / 2, fun _ => by norm_num, ?_⟩
  ext σ
  rw [Code.mem_maximalWords]
  constructor
  · rintro ⟨hσ, hmax⟩
    obtain ⟨a, ha⟩ := exists_subset_word w hσ
    rw [← hmax _ (word_mem_feedforwardCode w a) ha]
    exact (e a).2
  · intro hσ
    obtain ⟨a, rfl⟩ := hw σ hσ
    refine ⟨word_mem_feedforwardCode w a, fun c hc hac => ?_⟩
    obtain ⟨b, hb⟩ := exists_subset_word w hc
    have hab : w a = w b := hM.eq (e a).2 (e b).2 (hac.trans hb)
    exact (hb.trans hab.ge).antisymm hac

/-- The maximal words of the code of a network form a nonempty antichain, hence the hypotheses of
`exists_feedforwardCode_maximalWords_eq` are necessary. -/
theorem maximalWords_nonempty_and_isAntichain {C : Code n} (hC : C.Nonempty) :
    C.maximalWords.Nonempty ∧ IsAntichain (· ⊆ ·) (C.maximalWords : Set (Finset (Fin n))) := by
  constructor
  · obtain ⟨σ, hσ⟩ := C.exists_maximal hC
    exact ⟨σ, Code.mem_maximalWords.mpr ⟨hσ.1, fun c hc h => (hσ.2 hc h).antisymm h⟩⟩
  · intro σ hσ τ hτ hne hsub
    exact hne ((Code.mem_maximalWords.mp hσ).2 τ (Code.mem_maximalWords.mp hτ).1 hsub).symm

/-- **Corollary 3 of C. Giusti and V. Itskov**, *A no-go theorem for one-layer feedforward
networks* (2014, arXiv:1310.3796). For every simplicial complex `K` on `[n]` there are a dimension
`m` and `n` inequalities `(U y)_i ≤ θ_i` such that the complement in the orthant of `ℝ^m` of the
polyhedron that they define is homotopy equivalent to `K`. -/
theorem exists_homotopyEquiv_orthant_diff (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    ∃ (m : ℕ) (U : Matrix (Fin n) (Fin m) ℝ) (θ : Fin n → ℝ),
      Nonempty (↥(orthant m \ {y | ∀ i, U.mulVec y.ofLp i ≤ θ i}) ≃ₕ TopComb.Nerve.Poly K) := by
  classical
  let M : Finset (Finset (Fin n)) := insert ∅ (univ.filter (· ∈ K))
  let e : Fin M.card ≃ {c // c ∈ M} := M.equivFin.symm
  let w : Fin M.card → Finset (Fin n) := fun a => e a
  have : Nonempty (Fin M.card) := ⟨⟨0, Finset.card_pos.mpr ⟨∅, Finset.mem_insert_self _ _⟩⟩⟩
  let R := feedforwardRealization (wordMatrix w) fun _ => 1 / 2
  refine ⟨M.card, wordMatrix w, fun _ => 1 / 2, ?_⟩
  have hU : ⋃ i, R.U i = orthant M.card \ {y | ∀ i, (wordMatrix w).mulVec y.ofLp i ≤ 1 / 2} := by
    ext y
    simp only [R, feedforwardRealization, mem_iUnion, Set.mem_inter_iff, mem_sdiff, mem_ofPred_eq,
      not_forall, not_le, exists_and_right]
    exact and_comm
  have hN : PreAbstractSimplicialComplex.nerve Set.univ R.U = K := by
    refine SetLike.ext fun ρ => ?_
    rw [mem_nerve_iff]
    constructor
    · rintro ⟨hρ, -, y, hy⟩
      have hyU := fun i hi => mem_iInter₂.mp hy i hi
      obtain ⟨j, hj⟩ := hρ
      obtain ⟨a, ha⟩ := exists_subset_word w (R.codeAt_mem (hyU j hj).2)
      have hsub : ρ ⊆ w a := fun i hi => ha (R.mem_codeAt.mpr (hyU i hi))
      have haM : w a ∈ M := (e a).2
      rcases Finset.mem_insert.mp haM with h | h
      · exact absurd (hsub hj) (by simp [h])
      · exact (K.isRelLowerSet_faces (Finset.mem_filter.mp h).2).2 hsub ⟨j, hj⟩
    · intro hρ
      refine ⟨(K.isRelLowerSet_faces hρ).1, Set.subset_univ _, ?_⟩
      have hρM : ρ ∈ M := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
      have hw : w (e.symm ⟨ρ, hρM⟩) = ρ := by simp [w]
      obtain ⟨y, -, hy⟩ := R.exists_codeAt_eq (hw ▸ word_mem_feedforwardCode w _)
      exact ⟨y, mem_iInter₂.mpr fun i hi => R.mem_codeAt.mp (hy ▸ hi)⟩
  obtain ⟨f⟩ := TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex (A := R.U)
    (fun i => ⟨_, isOpen_mulVec_lt (wordMatrix w) (fun _ => 1 / 2) i, by
      ext y
      exact ⟨fun hy => ⟨hy.1, mem_iUnion.mpr ⟨i, hy⟩⟩, fun hy => ⟨hy.1, by
        obtain ⟨j, hj⟩ := mem_iUnion.mp hy.2
        exact hj.2⟩⟩⟩)
    fun i => (convex_mulVec_lt (wordMatrix w) (fun _ => 1 / 2) i).inter (convex_orthant _)
  rw [hU, hN] at f
  exact ⟨f⟩

/-! ### Dale's law -/

/-- **Proposition 4 of C. Giusti and V. Itskov**, *A no-go theorem for one-layer feedforward
networks* (2014, arXiv:1310.3796). If every input neuron is purely excitatory or purely inhibitory
(Dale's law), then the code of the network has exactly one maximal word, and it contains every
codeword. The thresholds are arbitrary real numbers. -/
theorem existsUnique_maximal_feedforwardCode {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : ∀ a, (∀ i, 0 ≤ U i a) ∨ ∀ i, U i a ≤ 0) (θ : Fin n → ℝ) :
    ∃ σ ∈ feedforwardCode U θ, (feedforwardCode U θ).maximalWords = {σ} ∧
      ∀ c ∈ feedforwardCode U θ, c ⊆ σ := by
  classical
  let σ : Finset (Fin n) := univ.filter fun i => θ i < 0 ∨ ∃ a, 0 < U i a
  have hmem : ∀ i, i ∈ σ ↔ θ i < 0 ∨ ∃ a, 0 < U i a := fun i => by simp [σ]
  have hsub : ∀ c ∈ feedforwardCode U θ, c ⊆ σ := by
    intro c hc i hi
    obtain ⟨y, hy, h⟩ := mem_feedforwardCode.mp hc
    rw [hmem]
    by_contra! hcon
    refine absurd ((h i).mp hi) (not_lt.mpr (le_trans ?_ hcon.1))
    rw [mulVec_apply_eq_sum]
    exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg (hcon.2 a) (hy a)
  have hσ : σ ∈ feedforwardCode U θ := by
    -- a common strength `t` of the excitatory inputs that exceeds all thresholds
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ ∀ i a, 0 < U i a → θ i < U i a * t := by
      have : ∀ p : Fin n × Fin m, ∃ t : ℝ, 0 < U p.1 p.2 → ∀ s ≥ t, θ p.1 < U p.1 p.2 * s := by
        intro p
        by_cases hp : 0 < U p.1 p.2
        · refine ⟨θ p.1 / U p.1 p.2 + 1, fun _ s hs => ?_⟩
          have := (div_lt_iff₀' hp).mp (lt_of_lt_of_le (lt_add_one _) hs)
          exact this
        · exact ⟨0, fun h => absurd h hp⟩
      choose f hf using this
      obtain ⟨t, ht⟩ := (Set.finite_range f).bddAbove
      exact ⟨max t 0, le_max_right _ _, fun i a h =>
        hf (i, a) h _ ((ht (mem_range_self _)).trans (le_max_left _ _))⟩
    let y : Fin m → ℝ := fun a => if ∀ i, 0 ≤ U i a then t else 0
    have hy : ∀ a, 0 ≤ y a := fun a => by
      simp only [y]; split_ifs; exacts [ht0, le_rfl]
    refine mem_feedforwardCode.mpr ⟨y, hy, fun i => ?_⟩
    have hterm : ∀ a, 0 ≤ U i a * y a := fun a => by
      simp only [y]
      split_ifs with h
      · exact mul_nonneg (h i) ht0
      · simp
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rcases (hmem i).mp hi with h | ⟨a, ha⟩
      · rw [mulVec_apply_eq_sum]
        exact h.trans_le (Finset.sum_nonneg fun a _ => hterm a)
      · have hya : y a = t := ite_eq_left ((hU a).resolve_right fun h => not_lt.mpr (h i) ha)
        refine (ht i a ha).trans_le ?_
        rw [← hya, mulVec_apply_eq_sum]
        exact Finset.single_le_sum (f := fun a => U i a * y a) (fun a _ => hterm a)
          (Finset.mem_univ a)
    · rw [hmem]
      by_contra! hcon
      rw [mulVec_apply_eq_sum] at hi
      exact absurd hi (not_lt.mpr (le_trans (Finset.sum_nonpos fun a _ =>
        mul_nonpos_of_nonpos_of_nonneg (hcon.2 a) (hy a)) hcon.1))
  refine ⟨σ, hσ, ?_, hsub⟩
  ext c
  rw [Code.mem_maximalWords, Finset.mem_singleton]
  constructor
  · exact fun h => (h.2 σ hσ (hsub c h.1)).symm
  · rintro rfl
    exact ⟨hσ, fun c hc h => (hsub c hc).antisymm h⟩

end Network

end NeuralCodes
