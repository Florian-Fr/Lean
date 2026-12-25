module

public import TopComb.Index.LovaszComplex

/-!
# The Lovász complex as an equivariant deformation retract of the box complex

P. Csorba, C. Lange, I. Schurr and A. Wassmer, *Box complexes, neighborhood complexes, and the
chromatic number* (2004), arXiv:math/0310339, Section 5: for a finite graph `G` the Lovász complex
`L(G)` is a strong `ℤ/2`-deformation retract of the box complex `B(G)`.

* `exists_equivariant_deformationRetraction`: there are equivariant maps `i : |L(G)| → |B(G)|` and
  `r : |B(G)| → |L(G)|` such that `i` is an embedding, `r ∘ i = id`, and `i ∘ r` is equivariantly
  homotopic to the identity relative to the image of `i`.
* `ind_boxComplex_eq_ind_lovaszComplex`: the two complexes have the same index.

The maps are explicit. The points of `|L(G)|` are chains `A₁ ⊂ ⋯ ⊂ A_k` of closed sets with weights
that add up to `1`. For a real number `c` the point `cut c z` of `|B(G)|` has the barycenters of the
sets that make up the lower part of the chain, of total weight `c`, on the first shore, and the
barycenters of the sets `CN(A)`, for the sets `A` in the upper part, on the second shore. The
embedding is `i = cut (1/2)`. A point of `|B(G)|` is a pair of weighted chains of sets, one on each
shore, and `r` applies `CN²` to the sets on the first shore and `CN` to those on the second shore.
The homotopy goes along a straight line from a point `p` to `cut s (r p)`, where `s` is the weight
of the first shore in `p`, and then moves the position of the cut from `s` to `1/2`.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace TopComb

/-! ### Weighted chains of sets -/

section Chains

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- In a weighted chain of sets, a point of a set `A` with nonzero weight is covered with larger
weight than a point outside `A`. -/
theorem sum_lt_sum_of_chain {c : Finset W → ℝ} (h0 : ∀ A, 0 ≤ c A)
    (hc : ∀ A B, c A ≠ 0 → c B ≠ 0 → A ⊆ B ∨ B ⊆ A) {A : Finset W} (hA : c A ≠ 0) {a b : W}
    (ha : a ∈ A) (hb : b ∉ A) : ∑ C with b ∈ C, c C < ∑ C with a ∈ C, c C := by
  have h1 : ∑ C with b ∈ C, c C + c A ≤ ∑ C with a ∈ C, c C := by
    rw [sum_filter, sum_filter, ← sum_ite_eq' univ A c |>.trans (ite_eq_left (mem_univ A)),
      ← sum_add_distrib]
    refine sum_le_sum fun C _ => ?_
    by_cases hC : c C = 0
    · simp [hC]
    · rcases hc A C hA hC with h | h
      · have haC := h ha
        by_cases hCA : C = A
        · subst hCA
          simp [ha, hb]
        · simp only [haC, hCA, ite_true, ite_false, add_zero]
          split_ifs
          exacts [le_rfl, h0 C]
      · have hbC : b ∉ C := fun h' => hb (h h')
        by_cases hCA : C = A
        · subst hCA
          simp [ha, hb]
        · simp only [hbC, hCA, ite_false, add_zero]
          split_ifs
          exacts [h0 C, le_rfl]
  have h2 : 0 < c A := lt_of_le_of_ne (h0 A) (Ne.symm hA)
  linarith

/-- The weights of a chain of nonempty sets are determined by the function
`v ↦ ∑_{A ∋ v} c A`. -/
theorem chain_weights_unique {c d : Finset W → ℝ} (hc0 : ∀ A, 0 ≤ c A) (hd0 : ∀ A, 0 ≤ d A)
    (hce : c ∅ = 0) (hde : d ∅ = 0) (hc : ∀ A B, c A ≠ 0 → c B ≠ 0 → A ⊆ B ∨ B ⊆ A)
    (hd : ∀ A B, d A ≠ 0 → d B ≠ 0 → A ⊆ B ∨ B ⊆ A)
    (h : ∀ v, ∑ A with v ∈ A, c A = ∑ A with v ∈ A, d A) (A : Finset W) : c A = d A := by
  have hcd : ∀ A B, c A ≠ 0 → d B ≠ 0 → A ⊆ B ∨ B ⊆ A := by
    intro A B hA hB
    by_contra hcon
    push Not at hcon
    obtain ⟨a, haA, haB⟩ := not_subset.mp hcon.1
    obtain ⟨b, hbB, hbA⟩ := not_subset.mp hcon.2
    have h1 := sum_lt_sum_of_chain hc0 hc hA haA hbA
    have h2 := sum_lt_sum_of_chain hd0 hd hB hbB haB
    rw [h a, h b] at h1
    exact lt_asymm h1 h2
  let S : Finset (Finset W) := univ.filter fun A => c A ≠ 0 ∨ d A ≠ 0
  have hS : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    rcases (mem_filter.mp hA).2 with h1 | h1 <;> rcases (mem_filter.mp hB).2 with h2 | h2
    exacts [hc A B h1 h2, hcd A B h1 h2, (hcd B A h2 h1).symm, hd A B h1 h2]
  by_contra hne
  obtain ⟨M, hM, hmax⟩ := exists_max_image (univ.filter fun A => c A ≠ d A) card
    ⟨A, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  have hMne : c M ≠ d M := (mem_filter.mp hM).2
  have hMS : M ∈ S := mem_filter.mpr ⟨mem_univ _, by
    by_contra h'
    push Not at h'
    exact hMne (h'.1.trans h'.2.symm)⟩
  -- a point of `M` outside the smaller sets of the chain
  obtain ⟨v, hv, hvS⟩ : ∃ v ∈ M, ∀ C ∈ S, C ⊂ M → v ∉ C := by
    rcases (S.filter (· ⊂ M)).eq_empty_or_nonempty with hT | hT
    · have hMe : M.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        exact hMne (hce.trans hde.symm)
      obtain ⟨v, hv⟩ := hMe
      refine ⟨v, hv, fun C hC hCM => ?_⟩
      have h1 : C ∈ S.filter (· ⊂ M) := mem_filter.mpr ⟨hC, hCM⟩
      rw [hT] at h1
      exact absurd h1 (notMem_empty C)
    · obtain ⟨T, hT, hTm⟩ := exists_max_image _ card hT
      obtain ⟨hTS, hTM⟩ := mem_filter.mp hT
      obtain ⟨v, hv, hvT⟩ := exists_of_ssubset hTM
      refine ⟨v, hv, fun C hC hCM hvC => hvT ?_⟩
      rcases hS C hC T hTS with h1 | h1
      · exact h1 hvC
      · rw [eq_of_subset_of_card_le h1 (hTm C (mem_filter.mpr ⟨hC, hCM⟩))]
        exact hvC
  have h1 := h v
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single M] at h1
  · exact hMne (sub_eq_zero.mp h1)
  · intro C hC hCM
    by_contra h2
    have h2' : c C ≠ d C := fun h' => h2 (sub_eq_zero.mpr h')
    have hCS : C ∈ S := mem_filter.mpr ⟨mem_univ _, by
      by_contra h'
      push Not at h'
      exact h2' (h'.1.trans h'.2.symm)⟩
    rcases hS C hCS M hMS with h3 | h3
    · exact hvS C hCS (ssubset_of_subset_of_ne h3 hCM) (mem_filter.mp hC).2
    · exact hCM (eq_of_subset_of_card_le h3
        (hmax C (mem_filter.mpr ⟨mem_univ _, h2'⟩))).symm
  · intro h'
    exact absurd (by simpa using hv) h'

/-- The sum over all points of the weights of the sets containing them. -/
theorem sum_sum_mem_eq {κ : Type*} [Fintype κ] (S : κ → Finset W) (f : κ → ℝ) :
    ∑ v, ∑ k with v ∈ S k, f k = ∑ k, (S k).card * f k := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- For a monotone chain of partial sums the differences of the values of a function add up to the
total difference. -/
theorem sum_sub_partialSum {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLT P] {z : P → ℝ}
    (hz : ∀ A B, z A ≠ 0 → z B ≠ 0 → A ≤ B ∨ B ≤ A) (g : ℝ → ℝ) :
    ∑ A, (g (∑ B with B < A, z B + z A) - g (∑ B with B < A, z B)) = g (∑ A, z A) - g 0 := by
  have key : ∀ n : ℕ, ∀ z : P → ℝ, (∀ A B, z A ≠ 0 → z B ≠ 0 → A ≤ B ∨ B ≤ A) →
      (univ.filter fun A => z A ≠ 0).card = n →
      ∑ A, (g (∑ B with B < A, z B + z A) - g (∑ B with B < A, z B)) = g (∑ A, z A) - g 0 := by
    intro n
    induction n with
    | zero =>
      intro z _ hn
      have h0 : ∀ A, z A = 0 := fun A => by
        by_contra h
        have h1 : A ∈ univ.filter fun A => z A ≠ 0 := mem_filter.mpr ⟨mem_univ A, h⟩
        rw [card_eq_zero.mp hn] at h1
        exact notMem_empty A h1
      simp [h0]
    | succ n ih =>
      intro z hz hn
      -- the largest element `M` of the chain
      obtain ⟨M, hM, hmax⟩ : ∃ M, z M ≠ 0 ∧ ∀ A, z A ≠ 0 → A ≤ M := by
        have hne : (univ.filter fun A => z A ≠ 0).Nonempty := card_pos.mp (by omega)
        obtain ⟨M, hM⟩ := (univ.filter fun A => z A ≠ 0).exists_maximal hne
        refine ⟨M, (mem_filter.mp hM.1).2, fun A hA => ?_⟩
        rcases hz A M hA (mem_filter.mp hM.1).2 with h | h
        · exact h
        · exact hM.2 (mem_filter.mpr ⟨mem_univ _, hA⟩) h
      let z' := Function.update z M 0
      have hz'M : z' M = 0 := Function.update_self _ _ _
      have hz'A : ∀ A, A ≠ M → z' A = z A := fun A hA => Function.update_of_ne hA _ _
      have hz'0 : ∀ A, z' A ≠ 0 → z A ≠ 0 := fun A hA h => hA (by
        by_cases hAM : A = M
        · rw [hAM, hz'M]
        · rw [hz'A A hAM, h])
      have h1 := ih z' (fun A B hA hB => hz A B (hz'0 A hA) (hz'0 B hB)) (by
        have : (univ.filter fun A => z' A ≠ 0) = (univ.filter fun A => z A ≠ 0).erase M := by
          ext A
          rw [mem_erase, mem_filter, mem_filter]
          constructor
          · rintro ⟨-, h⟩
            exact ⟨fun h' => h (h' ▸ hz'M), mem_univ _, hz'0 A h⟩
          · rintro ⟨h, -, h'⟩
            exact ⟨mem_univ _, by rw [hz'A A h]; exact h'⟩
        have hM' : M ∈ univ.filter fun A => z A ≠ 0 := mem_filter.mpr ⟨mem_univ M, hM⟩
        rw [this, card_erase_of_mem hM', hn, Nat.add_sub_cancel])
      have hlow : ∀ A, ¬ M < A → ∑ B with B < A, z' B = ∑ B with B < A, z B := fun A hA =>
        sum_congr rfl fun B hB => hz'A B fun h => hA (h ▸ (mem_filter.mp hB).2)
      have htot : ∑ A, z A = ∑ A, z' A + z M := by
        rw [← add_sum_erase univ z (mem_univ M), ← add_sum_erase univ z' (mem_univ M), hz'M,
          sum_congr rfl fun A hA => (hz'A A (ne_of_mem_erase hA))]
        ring
      have hMlow : ∑ B with B < M, z B = ∑ A, z' A := by
        rw [← hlow M (lt_irrefl M), sum_filter]
        refine sum_congr rfl fun B _ => ?_
        by_cases hB : z' B = 0
        · simp [hB]
        · rw [ite_eq_left]
          refine lt_of_le_of_ne (hmax B (hz'0 B hB)) fun h => hB (h ▸ hz'M)
      rw [← add_sum_erase univ _ (mem_univ M)] at h1 ⊢
      rw [hz'M, add_zero, sub_self, zero_add] at h1
      rw [hMlow, htot]
      have h2 : ∑ A ∈ univ.erase M, (g (∑ B with B < A, z B + z A) - g (∑ B with B < A, z B)) =
          ∑ A ∈ univ.erase M, (g (∑ B with B < A, z' B + z' A) - g (∑ B with B < A, z' B)) := by
        refine sum_congr rfl fun A hA => ?_
        by_cases hA0 : z A = 0
        · rw [hz'A A (ne_of_mem_erase hA), hA0]
          simp
        · have hAM : ¬ M < A := fun h => absurd (hmax A hA0) (not_le_of_gt h)
          rw [hlow A hAM, hz'A A (ne_of_mem_erase hA)]
      rw [h2, h1]
      ring
  exact key _ z hz rfl

end Chains

namespace Lovasz

open Shores

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The points of the box complex as pairs of weighted chains -/

instance : Fintype (Face (boxComplex G)) :=
  Fintype.ofInjective (fun σ => σ.1) Subtype.val_injective

instance : DecidablePred (IsCNClosed G) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The coordinates of a point `p` of `|B(G)|` in the barycentric subdivision. -/
def sdCoord (p : (boxComplex G).Realization)
    (σ : Face (boxComplex G)) : ℝ :=
  ((barycentricSubdivisionRealizationHomeomorph (boxComplex G)).symm p).1 σ

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sdCoord_nonneg (p : (boxComplex G).Realization)
    (σ : Face (boxComplex G)) : 0 ≤ sdCoord p σ :=
  Realization.nonneg _ _ _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem continuous_sdCoord (σ : Face (boxComplex G)) :
    Continuous fun p : (boxComplex G).Realization => sdCoord p σ :=
  (continuous_apply σ).comp ((continuous_realization_coe _).comp
    (barycentricSubdivisionRealizationHomeomorph (boxComplex G)).symm.continuous)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sdCoord_chain (p : (boxComplex G).Realization)
    {σ τ : Face (boxComplex G)}
    (hσ : sdCoord p σ ≠ 0) (hτ : sdCoord p τ ≠ 0) : σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1 := by
  have hz := support_mem _ ((barycentricSubdivisionRealizationHomeomorph (boxComplex G)).symm p)
  exact (le_or_le_of_mem_orderComplex hz (Finsupp.mem_support_iff.mpr hσ)
    (Finsupp.mem_support_iff.mpr hτ)).imp face_le_iff.1 face_le_iff.1

theorem apply_eq_sum_sdCoord (p : (boxComplex G).Realization) (x : Shores (Vert G)) :
    p.1 x = ∑ σ : Face (boxComplex G) with x ∈ σ.1,
      sdCoord p σ * (σ.1.card : ℝ)⁻¹ := by
  obtain ⟨z, rfl⟩ := (barycentricSubdivisionRealizationHomeomorph (boxComplex G)).surjective p
  rw [barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply, sum_filter]
  rw [sum_subset (subset_univ _) fun σ _ hσ => by
    rw [Finsupp.notMem_support_iff.mp hσ, zero_mul]]
  refine sum_congr rfl fun σ _ => ?_
  rw [sdCoord, ← barycentricSubdivisionRealizationHomeomorph_apply, Homeomorph.symm_apply_apply]
  split_ifs
  exacts [rfl, mul_zero _]

/-- The trace of a set of vertices of `B(G)` on the shore given by `j`. -/
def trace (j : Vert G → Shores (Vert G)) (s : Finset (Shores (Vert G))) : Finset (Vert G) :=
  univ.filter fun v => j v ∈ s

theorem mem_trace {j : Vert G → Shores (Vert G)} {s : Finset (Shores (Vert G))} {v : Vert G} :
    v ∈ trace j s ↔ j v ∈ s := by
  rw [trace, mem_filter]
  exact and_iff_right (mem_univ v)

/-- The weights of the chain of sets on the shore given by `j`: the coordinate of `p` at `j v` is
the sum of the weights of the sets that contain `v`, see `sum_shoreWeight`. -/
def shoreWeight (j : Vert G → Shores (Vert G)) (p : (boxComplex G).Realization)
    (A : Finset (Vert G)) : ℝ :=
  if A = ∅ then 0 else ∑ σ : Face (boxComplex G) with
    trace j σ.1 = A, sdCoord p σ * (σ.1.card : ℝ)⁻¹

variable {j : Vert G → Shores (Vert G)} {p : (boxComplex G).Realization}

theorem shoreWeight_empty : shoreWeight j p ∅ = 0 := ite_eq_left rfl

theorem shoreWeight_nonneg (A : Finset (Vert G)) : 0 ≤ shoreWeight j p A := by
  rw [shoreWeight]
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun σ _ => mul_nonneg (sdCoord_nonneg p σ) (by positivity)

theorem continuous_shoreWeight (j : Vert G → Shores (Vert G)) (A : Finset (Vert G)) :
    Continuous fun p : (boxComplex G).Realization => shoreWeight j p A := by
  by_cases hA : A = ∅
  · simp only [shoreWeight, hA, ite_true]
    exact continuous_const
  · simp only [shoreWeight, hA, ite_false]
    exact continuous_finsetSum _ fun σ _ => (continuous_sdCoord σ).mul continuous_const

theorem exists_of_shoreWeight_ne_zero {A : Finset (Vert G)} (h : shoreWeight j p A ≠ 0) :
    ∃ σ : Face (boxComplex G), sdCoord p σ ≠ 0 ∧
      trace j σ.1 = A := by
  rw [shoreWeight] at h
  split_ifs at h with hA
  · exact absurd rfl h
  · obtain ⟨σ, hσ, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨σ, left_ne_zero_of_mul h1, (mem_filter.mp hσ).2⟩

theorem nonempty_of_shoreWeight_ne_zero {A : Finset (Vert G)} (h : shoreWeight j p A ≠ 0) :
    A.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact h shoreWeight_empty

theorem shoreWeight_chain {A B : Finset (Vert G)} (hA : shoreWeight j p A ≠ 0)
    (hB : shoreWeight j p B ≠ 0) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨σ, hσ, rfl⟩ := exists_of_shoreWeight_ne_zero hA
  obtain ⟨τ, hτ, rfl⟩ := exists_of_shoreWeight_ne_zero hB
  refine (sdCoord_chain p hσ hτ).imp ?_ ?_ <;>
    exact fun h v hv => mem_trace.mpr (h (mem_trace.mp hv))

/-- The coordinates of a point on a shore are the sums of the weights of the sets. -/
theorem sum_shoreWeight (j : Vert G → Shores (Vert G)) (p : (boxComplex G).Realization)
    (v : Vert G) : ∑ A with v ∈ A, shoreWeight j p A = p.1 (j v) := by
  rw [apply_eq_sum_sdCoord]
  have h1 : ∀ A ∈ (univ.filter fun A : Finset (Vert G) => v ∈ A), shoreWeight j p A =
      ∑ σ : Face (boxComplex G) with trace j σ.1 = A,
        sdCoord p σ * (σ.1.card : ℝ)⁻¹ := fun A hA =>
    ite_eq_right fun h => by simp [h] at hA
  rw [sum_congr rfl h1, sum_filter, sum_filter]
  have h2 : ∀ A : Finset (Vert G), (if v ∈ A then ∑ σ : Face (boxComplex G) with trace j σ.1 = A,
      sdCoord p σ * (σ.1.card : ℝ)⁻¹ else 0) = ∑ σ : Face (boxComplex G),
        if trace j σ.1 = A then (if v ∈ A then sdCoord p σ * (σ.1.card : ℝ)⁻¹ else 0) else 0 := by
    intro A
    split_ifs with hA
    · rw [sum_filter]
    · simp
  rw [sum_congr rfl fun A _ => h2 A, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  simp only [mem_trace]

/-- Weights of a chain of nonempty sets with the coordinates of `p` as sums are the weights of
`p`. -/
theorem shoreWeight_eq {d : Finset (Vert G) → ℝ} (h0 : ∀ A, 0 ≤ d A) (he : d ∅ = 0)
    (hd : ∀ A B, d A ≠ 0 → d B ≠ 0 → A ⊆ B ∨ B ⊆ A)
    (h : ∀ v, ∑ A with v ∈ A, d A = p.1 (j v)) (A : Finset (Vert G)) :
    shoreWeight j p A = d A :=
  chain_weights_unique shoreWeight_nonneg h0 shoreWeight_empty he
    (fun _ _ => shoreWeight_chain) hd (fun v => (sum_shoreWeight j p v).trans (h v).symm) A

/-- The exchange of the shores exchanges the weights on the two shores. -/
theorem shoreWeight_neg_inl (p : (boxComplex G).Realization) (A : Finset (Vert G)) :
    shoreWeight inl ((-1 : ℤˣ) • p) A = shoreWeight inr p A :=
  shoreWeight_eq shoreWeight_nonneg shoreWeight_empty (fun _ _ => shoreWeight_chain)
    (fun v => by rw [sum_shoreWeight, boxComplex_neg_one_smul_apply]; rfl) A

theorem shoreWeight_neg_inr (p : (boxComplex G).Realization) (A : Finset (Vert G)) :
    shoreWeight inr ((-1 : ℤˣ) • p) A = shoreWeight inl p A :=
  shoreWeight_eq shoreWeight_nonneg shoreWeight_empty (fun _ _ => shoreWeight_chain)
    (fun v => by rw [sum_shoreWeight, boxComplex_neg_one_smul_apply]; rfl) A

/-- Sets of the two chains are completely joined. -/
theorem subset_cn_of_shoreWeight {A B : Finset (Vert G)} (hA : shoreWeight inl p A ≠ 0)
    (hB : shoreWeight inr p B ≠ 0) : A ⊆ cn G B := by
  obtain ⟨σ, hσ, rfl⟩ := exists_of_shoreWeight_ne_zero hA
  obtain ⟨τ, hτ, rfl⟩ := exists_of_shoreWeight_ne_zero hB
  intro a ha
  refine mem_cn.mpr fun b hb => ?_
  rw [mem_trace] at ha hb
  rcases sdCoord_chain p hσ hτ with h | h
  · exact ((mem_boxComplex.mp τ.2).2.1 a (mem_left.mpr (h ha)) b (mem_right.mpr hb)).symm
  · exact ((mem_boxComplex.mp σ.2).2.1 a (mem_left.mpr ha) b (mem_right.mpr (h hb))).symm

theorem cn_nonempty_of_shoreWeight_inl {A : Finset (Vert G)} (hA : shoreWeight inl p A ≠ 0) :
    A ∈ nbhdComplex G := by
  have hne := nonempty_of_shoreWeight_ne_zero hA
  obtain ⟨σ, hσ, rfl⟩ := exists_of_shoreWeight_ne_zero hA
  obtain ⟨v, hv⟩ := (mem_boxComplex.mp σ.2).2.2.1
  exact ⟨hne, v, fun a ha => hv a (mem_left.mpr (mem_trace.mp ha))⟩

theorem cn_nonempty_of_shoreWeight_inr {A : Finset (Vert G)} (hA : shoreWeight inr p A ≠ 0) :
    A ∈ nbhdComplex G := by
  rw [← shoreWeight_neg_inl] at hA
  exact cn_nonempty_of_shoreWeight_inl hA

/-! ### The cuts of a point of the Lovász complex -/

section Cut

variable {z : (lovaszComplex G).Realization} {c : ℝ}

theorem coord_chain (z : (lovaszComplex G).Realization) {C D : Closed G} (hC : z.1 C ≠ 0)
    (hD : z.1 D ≠ 0) : C ≤ D ∨ D ≤ C :=
  le_or_le_of_mem_orderComplex (support_mem _ z) (Finsupp.mem_support_iff.mpr hC)
    (Finsupp.mem_support_iff.mpr hD)

theorem coord_nonneg (z : (lovaszComplex G).Realization) (C : Closed G) : 0 ≤ z.1 C :=
  Realization.nonneg _ z C

theorem sum_coord (z : (lovaszComplex G).Realization) : ∑ C, z.1 C = 1 := by
  rw [← Realization.sum_eq_one _ z, Finsupp.sum_fintype _ _ fun _ => rfl]

theorem exists_coord_ne_zero (z : (lovaszComplex G).Realization) : ∃ C, z.1 C ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := sum_coord z
  rw [sum_eq_zero fun C _ => h C] at h1
  exact zero_ne_one h1

theorem exists_greatest_coord (z : (lovaszComplex G).Realization) :
    ∃ C, z.1 C ≠ 0 ∧ ∀ D, z.1 D ≠ 0 → D ≤ C := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_coord_ne_zero z
  obtain ⟨C, hC⟩ := (univ.filter fun C => z.1 C ≠ 0).exists_maximal
    ⟨C₀, mem_filter.mpr ⟨mem_univ _, hC₀⟩⟩
  refine ⟨C, (mem_filter.mp hC.1).2, fun D hD => ?_⟩
  rcases coord_chain z hD (mem_filter.mp hC.1).2 with h | h
  · exact h
  · exact hC.2 (mem_filter.mpr ⟨mem_univ _, hD⟩) h

theorem exists_least_coord (z : (lovaszComplex G).Realization) :
    ∃ C, z.1 C ≠ 0 ∧ ∀ D, z.1 D ≠ 0 → C ≤ D := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_coord_ne_zero z
  obtain ⟨C, hC⟩ := (univ.filter fun C => z.1 C ≠ 0).exists_minimal
    ⟨C₀, mem_filter.mpr ⟨mem_univ _, hC₀⟩⟩
  refine ⟨C, (mem_filter.mp hC.1).2, fun D hD => ?_⟩
  rcases coord_chain z hD (mem_filter.mp hC.1).2 with h | h
  · exact hC.2 (mem_filter.mpr ⟨mem_univ _, hD⟩) h
  · exact h

open Classical in
/-- The total weight of the sets of the chain below `C`. -/
def lowWeight (z : (lovaszComplex G).Realization) (C : Closed G) : ℝ := ∑ D with D < C, z.1 D

/-- The part of the weight of `C` in the lower part of the chain, of total weight `c`. -/
def lowerPart (c : ℝ) (z : (lovaszComplex G).Realization) (C : Closed G) : ℝ :=
  min c (lowWeight z C + z.1 C) - min c (lowWeight z C)

theorem lowerPart_nonneg (c : ℝ) (z : (lovaszComplex G).Realization) (C : Closed G) :
    0 ≤ lowerPart c z C :=
  sub_nonneg.mpr (min_le_min_left _ (le_add_of_nonneg_right (coord_nonneg z C)))

theorem lowerPart_le (c : ℝ) (z : (lovaszComplex G).Realization) (C : Closed G) :
    lowerPart c z C ≤ z.1 C := by
  have h := coord_nonneg z C
  rw [lowerPart]
  rcases min_cases c (lowWeight z C + z.1 C) with h1 | h1 <;>
    rcases min_cases c (lowWeight z C) with h2 | h2 <;> linarith

theorem lowerPart_eq_zero {C₀ : Closed G} (h : z.1 C₀ = 0) : lowerPart c z C₀ = 0 := by
  rw [lowerPart, h, add_zero, sub_self]

theorem lt_of_lowerPart_ne_zero {C : Closed G} (h : lowerPart c z C ≠ 0) : lowWeight z C < c := by
  by_contra h1
  push Not at h1
  refine h ?_
  rw [lowerPart, min_eq_left h1, min_eq_left (by linarith [coord_nonneg z C]), sub_self]

theorem lt_of_sub_lowerPart_ne_zero {C : Closed G} (h : z.1 C - lowerPart c z C ≠ 0) :
    c < lowWeight z C + z.1 C := by
  by_contra h1
  push Not at h1
  refine h ?_
  rw [lowerPart, min_eq_right h1, min_eq_right (by linarith [coord_nonneg z C])]
  ring

/-- The lower part has total weight `c`. -/
theorem sum_lowerPart (h0 : 0 ≤ c) (h1 : c ≤ 1) (z : (lovaszComplex G).Realization) :
    ∑ C, lowerPart c z C = c := by
  classical
  have h := sum_sub_partialSum (z := z.1) (fun _ _ => coord_chain z) (min c)
  rw [sum_coord, min_eq_left h1, min_eq_right h0, sub_zero] at h
  exact h

/-- The coordinates of the point `cut c z`. -/
def cutCoord (c : ℝ) (z : (lovaszComplex G).Realization) : Shores (Vert G) → ℝ :=
  Sum.elim (fun v => ∑ C : Closed G with v ∈ C.1, (C.1.card : ℝ)⁻¹ * lowerPart c z C)
    (fun v => ∑ C : Closed G with v ∈ cn G C.1,
      ((cn G C.1).card : ℝ)⁻¹ * (z.1 C - lowerPart c z C))

theorem cutCoord_inl (v : Vert G) : cutCoord c z (inl v) =
    ∑ C : Closed G with v ∈ C.1, (C.1.card : ℝ)⁻¹ * lowerPart c z C := rfl

theorem cutCoord_inr (v : Vert G) : cutCoord c z (inr v) =
    ∑ C : Closed G with v ∈ cn G C.1, ((cn G C.1).card : ℝ)⁻¹ * (z.1 C - lowerPart c z C) := rfl

theorem sum_shores {W : Type*} [Fintype W] (f : Shores W → ℝ) :
    ∑ x, f x = ∑ v, f (inl v) + ∑ v, f (inr v) := Fintype.sum_sum_type f

theorem cutCoord_nonneg (x : Shores (Vert G)) : 0 ≤ cutCoord c z x := by
  induction x using Shores.rec' with
  | hl v => exact sum_nonneg fun C _ => mul_nonneg (by positivity) (lowerPart_nonneg c z C)
  | hr v =>
    exact sum_nonneg fun C _ => mul_nonneg (by positivity) (sub_nonneg.mpr (lowerPart_le c z C))

theorem sum_cutCoord_inl : ∑ v, cutCoord c z (inl v) = ∑ C, lowerPart c z C := by
  simp only [cutCoord_inl]
  rw [sum_sum_mem_eq (fun C : Closed G => C.1)]
  refine sum_congr rfl fun C _ => ?_
  rw [mul_inv_cancel_left₀ (by exact_mod_cast C.2.1.card_pos.ne')]

theorem sum_cutCoord_inr : ∑ v, cutCoord c z (inr v) = ∑ C, (z.1 C - lowerPart c z C) := by
  simp only [cutCoord_inr]
  rw [sum_sum_mem_eq (fun C : Closed G => cn G C.1)]
  refine sum_congr rfl fun C _ => ?_
  rw [mul_inv_cancel_left₀ (by exact_mod_cast C.2.2.1.card_pos.ne')]

theorem sum_cutCoord : ∑ x, cutCoord c z x = 1 := by
  rw [sum_shores, sum_cutCoord_inl, sum_cutCoord_inr, ← sum_add_distrib, ← sum_coord z]
  exact sum_congr rfl fun C _ => by ring

theorem exists_of_cutCoord_inl {v : Vert G} (h : cutCoord c z (inl v) ≠ 0) :
    ∃ C : Closed G, lowerPart c z C ≠ 0 ∧ v ∈ C.1 := by
  obtain ⟨C, hC, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨C, right_ne_zero_of_mul h1, (mem_filter.mp hC).2⟩

theorem exists_of_cutCoord_inr {v : Vert G} (h : cutCoord c z (inr v) ≠ 0) :
    ∃ C : Closed G, z.1 C - lowerPart c z C ≠ 0 ∧ v ∈ cn G C.1 := by
  obtain ⟨C, hC, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨C, right_ne_zero_of_mul h1, (mem_filter.mp hC).2⟩

theorem coord_ne_zero_of_lowerPart {C : Closed G} (h : lowerPart c z C ≠ 0) : z.1 C ≠ 0 :=
  fun h' => h (lowerPart_eq_zero h')

theorem coord_ne_zero_of_sub_lowerPart {C : Closed G} (h : z.1 C - lowerPart c z C ≠ 0) :
    z.1 C ≠ 0 :=
  fun h' => h (by rw [h', lowerPart_eq_zero h', sub_self])

/-- The sets in the lower part are contained in the sets in the upper part. -/
theorem le_of_lowerPart {C D : Closed G} (hC : lowerPart c z C ≠ 0)
    (hD : z.1 D - lowerPart c z D ≠ 0) : C ≤ D := by
  classical
  rcases coord_chain z (coord_ne_zero_of_lowerPart hC) (coord_ne_zero_of_sub_lowerPart hD)
    with h | h
  · exact h
  rcases h.eq_or_lt with h' | h'
  · exact h'.ge
  exfalso
  have h1 := lt_of_lowerPart_ne_zero hC
  have h2 := lt_of_sub_lowerPart_ne_zero hD
  have h3 : lowWeight z D + z.1 D ≤ lowWeight z C := by
    rw [lowWeight, lowWeight, add_comm,
      ← sum_insert (s := univ.filter fun E => E < D) (a := D) (f := fun E => z.1 E) (by simp)]
    refine sum_le_sum_of_subset_of_nonneg (fun E hE => ?_) fun E _ _ => coord_nonneg z E
    rcases mem_insert.mp hE with rfl | hE
    · exact mem_filter.mpr ⟨mem_univ _, h'⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hE).2.trans h'⟩
  linarith

/-- The point `cut c z` of `|B(G)|`: the lower part of the chain of `z`, of total weight `c`, on the
first shore, and the common neighbors of the sets of the upper part on the second shore. -/
def cut (c : ℝ) (z : (lovaszComplex G).Realization) : (boxComplex G).Realization :=
  Nerve.realizationMk (Finsupp.equivFunOnFinite.symm (cutCoord c z))
    (univ.filter fun x => cutCoord c z x ≠ 0) (by
      refine mem_boxComplex.mpr ⟨?_, fun a ha b hb => ?_, ?_, ?_⟩
      · by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have h1 := sum_cutCoord (c := c) (z := z)
        rw [sum_eq_zero fun x _ => ?_] at h1
        · exact zero_ne_one h1
        · by_contra h2
          have h3 : x ∈ univ.filter fun x => cutCoord c z x ≠ 0 := mem_filter.mpr ⟨mem_univ _, h2⟩
          rw [h] at h3
          exact notMem_empty _ h3
      · obtain ⟨C, hC, haC⟩ := exists_of_cutCoord_inl (mem_filter.mp (mem_left.mp ha)).2
        obtain ⟨D, hD, hbD⟩ := exists_of_cutCoord_inr (mem_filter.mp (mem_right.mp hb)).2
        exact mem_cn.mp hbD a (le_of_lowerPart hC hD haC)
      · obtain ⟨T, -, hT⟩ := exists_greatest_coord z
        obtain ⟨w, hw⟩ := T.2.2.1
        refine ⟨w, fun a ha => ?_⟩
        obtain ⟨C, hC, haC⟩ := exists_of_cutCoord_inl (mem_filter.mp (mem_left.mp ha)).2
        exact mem_cn.mp hw a (hT C (coord_ne_zero_of_lowerPart hC) haC)
      · obtain ⟨T, -, hT⟩ := exists_least_coord z
        obtain ⟨w, hw⟩ := T.2.1
        refine ⟨w, fun b hb => ?_⟩
        obtain ⟨D, hD, hbD⟩ := exists_of_cutCoord_inr (mem_filter.mp (mem_right.mp hb)).2
        exact (mem_cn.mp hbD w (hT D (coord_ne_zero_of_sub_lowerPart hD) hw)).symm)
    cutCoord_nonneg
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact sum_cutCoord)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, Finsupp.mem_support_iff.mp hx⟩)

@[simp] theorem cut_apply (x : Shores (Vert G)) : (cut c z).1 x = cutCoord c z x := rfl

/-- The cut point depends continuously on the position of the cut and on the point. -/
theorem continuous_cut {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f)
    {g : Z → (lovaszComplex G).Realization} (hg : Continuous g) :
    Continuous fun y => cut (f y) (g y) := by
  classical
  have hcoord : ∀ C, Continuous fun y => (g y).1 C := fun C =>
    (continuous_apply C).comp ((continuous_realization_coe _).comp hg)
  have hlow : ∀ C, Continuous fun y => lowWeight (g y) C := fun C =>
    continuous_finsetSum _ fun D _ => hcoord D
  have hpart : ∀ C, Continuous fun y => lowerPart (f y) (g y) C := fun C =>
    (hf.min ((hlow C).add (hcoord C))).sub (hf.min (hlow C))
  refine Nerve.continuous_realization_of_support_subset univ (fun _ => subset_univ _) fun x => ?_
  simp only [cut_apply]
  induction x using Shores.rec' with
  | hl v =>
    simp only [cutCoord_inl]
    exact continuous_finsetSum _ fun C _ => continuous_const.mul (hpart C)
  | hr v =>
    simp only [cutCoord_inr]
    exact continuous_finsetSum _ fun C _ => continuous_const.mul ((hcoord C).sub (hpart C))

theorem neg_coord (z : (lovaszComplex G).Realization) (C : Closed G) :
    ((-1 : ℤˣ) • z).1 C = z.1 (cnClosed C) := by
  have h : ((-1 : ℤˣ) • z).1 = Finsupp.mapDomain ((-1 : ℤˣ) • ·) z.1 :=
    (lovaszComplex G).realizationMulAction_smul_val _ z
  rw [h]
  conv_lhs => rw [← cnClosed_involutive C]
  rw [show ((-1 : ℤˣ) • · : Closed G → Closed G) = cnClosed from funext closed_neg_one_smul]
  exact Finsupp.mapDomain_apply_of_injective cnClosed_involutive.injective _ _

theorem cnClosed_lt_iff {C D : Closed G} : cnClosed C < cnClosed D ↔ D < C := by
  have key : ∀ {C D : Closed G}, D < C → cnClosed C < cnClosed D := fun {C D} h =>
    lt_of_le_of_ne (cnClosed_antitone h.le) fun h' => h.ne (cnClosed_involutive.injective h').symm
  exact ⟨fun h => by have := key h; rwa [cnClosed_involutive, cnClosed_involutive] at this, key⟩

/-- The involution exchanges the lower and the upper part. -/
theorem lowerPart_neg (c : ℝ) (z : (lovaszComplex G).Realization) (C : Closed G) :
    lowerPart (1 - c) ((-1 : ℤˣ) • z) C =
      z.1 (cnClosed C) - lowerPart c z (cnClosed C) := by
  classical
  by_cases h0 : z.1 (cnClosed C) = 0
  · rw [lowerPart_eq_zero (by rw [neg_coord, h0]), lowerPart_eq_zero h0, h0, sub_zero]
  have h1 : lowWeight ((-1 : ℤˣ) • z) C =
      1 - lowWeight z (cnClosed C) - z.1 (cnClosed C) := by
    have h2 : lowWeight ((-1 : ℤˣ) • z) C = ∑ D with cnClosed C < D, z.1 D := by
      rw [lowWeight, sum_filter, sum_filter]
      refine Fintype.sum_equiv cnClosed_involutive.toPerm _ _ fun D => ?_
      rw [neg_coord]
      change _ = if cnClosed C < cnClosed D then z.1 (cnClosed D) else 0
      simp only [cnClosed_lt_iff]
    have h3 : ∑ D, z.1 D = lowWeight z (cnClosed C) + z.1 (cnClosed C) +
        ∑ D with cnClosed C < D, z.1 D := by
      rw [lowWeight, sum_filter, sum_filter,
        ← (sum_ite_eq' univ (cnClosed C) z.1).trans (ite_eq_left (mem_univ _)),
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun D _ => ?_
      by_cases hD : z.1 D = 0
      · simp [hD]
      · rcases coord_chain z hD h0 with h | h
        · rcases h.eq_or_lt with rfl | h
          · simp
          · simp [h, h.ne, h.not_gt]
        · rcases h.eq_or_lt with h' | h
          · subst h'
            simp
          · simp [h, h.ne', h.not_gt]
    rw [sum_coord] at h3
    rw [h2]
    linarith
  have h2 := coord_nonneg z (cnClosed C)
  rw [lowerPart, lowerPart, neg_coord, h1]
  rcases min_cases c (lowWeight z (cnClosed C) + z.1 (cnClosed C)) with h3 | h3 <;>
    rcases min_cases c (lowWeight z (cnClosed C)) with h4 | h4 <;>
    rcases min_cases (1 - c) (1 - lowWeight z (cnClosed C) - z.1 (cnClosed C) + z.1 (cnClosed C))
      with h5 | h5 <;>
    rcases min_cases (1 - c) (1 - lowWeight z (cnClosed C) - z.1 (cnClosed C)) with h6 | h6 <;>
    linarith

theorem cutCoord_neg_inl (c : ℝ) (z : (lovaszComplex G).Realization) (v : Vert G) :
    cutCoord (1 - c) ((-1 : ℤˣ) • z) (inl v) = cutCoord c z (inr v) := by
  rw [cutCoord_inl, cutCoord_inr, sum_filter, sum_filter]
  refine Fintype.sum_equiv cnClosed_involutive.toPerm _ _ fun C => ?_
  change _ = if v ∈ cn G (cn G C.1) then ((cn G (cn G C.1)).card : ℝ)⁻¹ *
    (z.1 (cnClosed C) - lowerPart c z (cnClosed C)) else 0
  rw [lowerPart_neg, C.2.2.2]

/-- The involution exchanges the shores and reflects the position of the cut. -/
theorem neg_cut (c : ℝ) (z : (lovaszComplex G).Realization) :
    (-1 : ℤˣ) • cut c z = cut (1 - c) ((-1 : ℤˣ) • z) := by
  refine Subtype.ext (Finsupp.ext fun x => ?_)
  rw [boxComplex_neg_one_smul_apply, cut_apply, cut_apply]
  induction x using Shores.rec' with
  | hl v => exact (cutCoord_neg_inl c z v).symm
  | hr v =>
    have h := cutCoord_neg_inl (1 - c) ((-1 : ℤˣ) • z) v
    rw [sub_sub_cancel, smul_smul, Int.units_mul_self, one_smul] at h
    exact h

/-- The weights of the sets on the first shore of `cut c z`. -/
theorem shoreWeight_cut (A : Finset (Vert G)) : shoreWeight inl (cut c z) A =
    if h : IsCNClosed G A then (A.card : ℝ)⁻¹ * lowerPart c z ⟨A, h⟩ else 0 := by
  let d : Finset (Vert G) → ℝ := fun A =>
    if h : IsCNClosed G A then (A.card : ℝ)⁻¹ * lowerPart c z ⟨A, h⟩ else 0
  have hd : ∀ A, d A ≠ 0 → ∃ h : IsCNClosed G A, z.1 ⟨A, h⟩ ≠ 0 := by
    intro A hA
    by_cases h : IsCNClosed G A
    · refine ⟨h, coord_ne_zero_of_lowerPart (c := c) fun h' => hA ?_⟩
      simp only [d, dite_eq_left h, h', mul_zero]
    · exact absurd (by simp only [d, dite_eq_right h]) hA
  refine shoreWeight_eq (p := cut c z) (d := d) (fun A => ?_) ?_ (fun A B hA hB => ?_)
    (fun v => ?_) A
  · simp only [d]
    split_ifs
    exacts [mul_nonneg (by positivity) (lowerPart_nonneg _ _ _), le_rfl]
  · have h : ¬ IsCNClosed G (∅ : Finset (Vert G)) := fun h => Finset.not_nonempty_empty h.1
    simp only [d, dite_eq_right h]
  · obtain ⟨h, h'⟩ := hd A hA
    obtain ⟨k, k'⟩ := hd B hB
    exact coord_chain z h' k'
  · rw [cut_apply, cutCoord_inl, sum_filter, sum_filter]
    have h2 : ∀ A : Finset (Vert G), ¬ IsCNClosed G A → (if v ∈ A then d A else 0) = 0 :=
      fun A hA => by simp only [d, dite_eq_right hA, ite_self]
    rw [← sum_filter_add_sum_filter_not univ (fun A => IsCNClosed G A),
      sum_eq_zero (s := univ.filter fun A => ¬ IsCNClosed G A)
        (fun A hA => h2 A (mem_filter.mp hA).2), add_zero,
      sum_subtype _ (p := fun A => IsCNClosed G A) (fun A => by simp)]
    refine sum_congr rfl fun D _ => ?_
    simp only [d, dite_eq_left D.2]

theorem shoreWeight_cut_inl_of_not_closed {A : Finset (Vert G)} (h : ¬ IsCNClosed G A) :
    shoreWeight inl (cut c z) A = 0 := by
  rw [shoreWeight_cut, dite_eq_right h]

theorem shoreWeight_cut_inl (C : Closed G) :
    (C.1.card : ℝ) * shoreWeight inl (cut c z) C.1 = lowerPart c z C := by
  rw [shoreWeight_cut, dite_eq_left C.2]
  rw [mul_inv_cancel_left₀ (by exact_mod_cast C.2.1.card_pos.ne')]

theorem shoreWeight_cut_inr (C : Closed G) :
    ((cn G C.1).card : ℝ) * shoreWeight inr (cut c z) (cn G C.1) =
      z.1 C - lowerPart c z C := by
  have h := shoreWeight_cut_inl (c := 1 - c) (z := (-1 : ℤˣ) • z) (cnClosed C)
  rw [lowerPart_neg, cnClosed_involutive, ← neg_cut, shoreWeight_neg_inl] at h
  exact h

end Cut

/-! ### The retraction -/

section Retraction

/-- The total weight of the first shore. -/
def shoreMass (p : (boxComplex G).Realization) : ℝ := ∑ v, p.1 (inl v)

omit [DecidableEq V] in
theorem sum_coord_box (p : (boxComplex G).Realization) : ∑ x, p.1 x = 1 := by
  rw [← Realization.sum_eq_one _ p, Finsupp.sum_fintype _ _ fun _ => rfl]

omit [DecidableEq V] in
theorem shoreMass_nonneg (p : (boxComplex G).Realization) : 0 ≤ shoreMass p :=
  sum_nonneg fun _ _ => Realization.nonneg _ p _

omit [DecidableEq V] in
theorem shoreMass_neg (p : (boxComplex G).Realization) :
    shoreMass ((-1 : ℤˣ) • p) = 1 - shoreMass p := by
  have h := sum_coord_box p
  rw [sum_shores] at h
  rw [shoreMass, sum_congr rfl fun v _ => boxComplex_neg_one_smul_apply p (inl v), shoreMass]
  change ∑ v, p.1 (inr v) = _
  linarith

omit [DecidableEq V] in
theorem continuous_shoreMass : Continuous (shoreMass (G := G)) :=
  continuous_finsetSum _ fun v _ =>
    (continuous_apply (inl v)).comp (continuous_realization_coe (boxComplex G))

theorem sum_card_mul_shoreWeight (j : Vert G → Shores (Vert G)) (p : (boxComplex G).Realization) :
    ∑ A, (A.card : ℝ) * shoreWeight j p A = ∑ v, p.1 (j v) := by
  rw [← sum_sum_mem_eq (fun A : Finset (Vert G) => A)]
  exact sum_congr rfl fun v _ => sum_shoreWeight j p v

/-- The weight of a closed set `C` from the sets `A` on the first shore with `CN²(A) = C`. -/
def fstPart (p : (boxComplex G).Realization) (C : Closed G) : ℝ :=
  ∑ A with cn G (cn G A) = C.1, (A.card : ℝ) * shoreWeight inl p A

/-- The weight of a closed set `C` from the sets `B` on the second shore with `CN(B) = C`. -/
def sndPart (p : (boxComplex G).Realization) (C : Closed G) : ℝ :=
  ∑ B with cn G B = C.1, (B.card : ℝ) * shoreWeight inr p B

theorem fstPart_nonneg (p : (boxComplex G).Realization) (C : Closed G) : 0 ≤ fstPart p C :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (shoreWeight_nonneg _)

theorem sndPart_nonneg (p : (boxComplex G).Realization) (C : Closed G) : 0 ≤ sndPart p C :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (shoreWeight_nonneg _)

theorem exists_of_fstPart_ne_zero {C : Closed G} (h : fstPart p C ≠ 0) :
    ∃ A, shoreWeight inl p A ≠ 0 ∧ cn G (cn G A) = C.1 := by
  obtain ⟨A, hA, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨A, right_ne_zero_of_mul h1, (mem_filter.mp hA).2⟩

theorem exists_of_sndPart_ne_zero {C : Closed G} (h : sndPart p C ≠ 0) :
    ∃ B, shoreWeight inr p B ≠ 0 ∧ cn G B = C.1 := by
  obtain ⟨A, hA, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨A, right_ne_zero_of_mul h1, (mem_filter.mp hA).2⟩

/-- `CN(B)` is closed for a face `B` of the neighborhood complex. -/
theorem isCNClosed_cn {B : Finset (Vert G)} (hB : B ∈ nbhdComplex G) : IsCNClosed G (cn G B) :=
  ⟨cn_nonempty_of_mem hB, hB.1.mono (subset_cn_cn B), cn_cn_cn B⟩

theorem sum_fiber_closed {f : Finset (Vert G) → ℝ} {g : Finset (Vert G) → Finset (Vert G)}
    (h : ∀ A, f A ≠ 0 → IsCNClosed G (g A)) (P : Finset (Closed G)) :
    ∑ C ∈ P, ∑ A with g A = C.1, f A = ∑ A with ∃ C ∈ P, g A = C.1, f A := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : f A = 0
  · simp [hA]
  · by_cases hP : (⟨g A, h A hA⟩ : Closed G) ∈ P
    · rw [ite_eq_left ⟨_, hP, rfl⟩, sum_eq_single (⟨g A, h A hA⟩ : Closed G), ite_eq_left rfl]
      · exact fun C _ hC => ite_eq_right fun h' => hC (Subtype.ext h'.symm)
      · exact fun h' => absurd hP h'
    · rw [ite_eq_right, sum_eq_zero]
      · refine fun C hC => ite_eq_right fun h' : g A = C.1 => hP ?_
        exact (show C = (⟨g A, h A hA⟩ : Closed G) from Subtype.ext h'.symm) ▸ hC
      · rintro ⟨C, hC, h'⟩
        exact hP ((show C = (⟨g A, h A hA⟩ : Closed G) from Subtype.ext h'.symm) ▸ hC)

theorem closed_of_fst {A : Finset (Vert G)}
    (h : (A.card : ℝ) * shoreWeight inl p A ≠ 0) : IsCNClosed G (cn G (cn G A)) :=
  isCNClosed_cn_cn (cn_nonempty_of_shoreWeight_inl (right_ne_zero_of_mul h))

theorem closed_of_snd {B : Finset (Vert G)}
    (h : (B.card : ℝ) * shoreWeight inr p B ≠ 0) : IsCNClosed G (cn G B) :=
  isCNClosed_cn (cn_nonempty_of_shoreWeight_inr (right_ne_zero_of_mul h))

theorem sum_fstPart (p : (boxComplex G).Realization) : ∑ C, fstPart p C = shoreMass p := by
  rw [shoreMass, ← sum_card_mul_shoreWeight]
  simp only [fstPart]
  rw [sum_fiber_closed (fun A => closed_of_fst), sum_filter]
  refine sum_congr rfl fun A _ => ?_
  split_ifs with h
  · rfl
  · by_contra h'
    exact h ⟨⟨_, closed_of_fst (Ne.symm h')⟩, mem_univ _, rfl⟩

theorem sum_sndPart (p : (boxComplex G).Realization) :
    ∑ C, sndPart p C = ∑ v, p.1 (inr v) := by
  rw [← sum_card_mul_shoreWeight]
  simp only [sndPart]
  rw [sum_fiber_closed (fun A => closed_of_snd), sum_filter]
  refine sum_congr rfl fun A _ => ?_
  split_ifs with h
  · rfl
  · by_contra h'
    exact h ⟨⟨_, closed_of_snd (Ne.symm h')⟩, mem_univ _, rfl⟩

/-- The closed sets with nonzero weight form a chain, with the sets from the first shore below
those from the second one. -/
theorem fstPart_le_sndPart {C D : Closed G} (hC : fstPart p C ≠ 0) (hD : sndPart p D ≠ 0) :
    C ≤ D := by
  obtain ⟨A, hA, h⟩ := exists_of_fstPart_ne_zero hC
  obtain ⟨B, hB, h'⟩ := exists_of_sndPart_ne_zero hD
  change C.1 ⊆ D.1
  rw [← h, ← h', ← cn_cn_cn B]
  exact cn_anti (cn_anti (subset_cn_of_shoreWeight hA hB))

theorem part_chain {C D : Closed G} (hC : fstPart p C + sndPart p C ≠ 0)
    (hD : fstPart p D + sndPart p D ≠ 0) : C ≤ D ∨ D ≤ C := by
  have key : ∀ C, fstPart p C + sndPart p C ≠ 0 → fstPart p C ≠ 0 ∨ sndPart p C ≠ 0 := by
    intro C h
    by_contra h'
    push Not at h'
    exact h (by rw [h'.1, h'.2, add_zero])
  rcases key C hC with hC | hC <;> rcases key D hD with hD | hD
  · obtain ⟨A, hA, h⟩ := exists_of_fstPart_ne_zero hC
    obtain ⟨B, hB, h'⟩ := exists_of_fstPart_ne_zero hD
    change C.1 ⊆ D.1 ∨ D.1 ⊆ C.1
    rw [← h, ← h']
    exact (shoreWeight_chain hA hB).imp (fun k => cn_anti (cn_anti k)) fun k => cn_anti (cn_anti k)
  · exact Or.inl (fstPart_le_sndPart hC hD)
  · exact Or.inr (fstPart_le_sndPart hD hC)
  · obtain ⟨A, hA, h⟩ := exists_of_sndPart_ne_zero hC
    obtain ⟨B, hB, h'⟩ := exists_of_sndPart_ne_zero hD
    change C.1 ⊆ D.1 ∨ D.1 ⊆ C.1
    rw [← h, ← h']
    exact (shoreWeight_chain hA hB).symm.imp (fun k => cn_anti k) fun k => cn_anti k

/-- The retraction `|B(G)| → |L(G)|`: it applies `CN²` to the sets on the first shore and `CN` to
the sets on the second shore. -/
def boxRetract (p : (boxComplex G).Realization) : (lovaszComplex G).Realization :=
  Nerve.realizationMk (Finsupp.equivFunOnFinite.symm fun C => fstPart p C + sndPart p C)
    (univ.filter fun C => fstPart p C + sndPart p C ≠ 0) (by
      refine mem_orderComplex_iff.mpr ⟨?_, fun C hC D hD _ => ?_⟩
      · by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have h1 : ∑ C, (fstPart p C + sndPart p C) = 1 := by
          rw [sum_add_distrib, sum_fstPart, sum_sndPart, shoreMass, ← sum_shores, sum_coord_box]
        rw [sum_eq_zero fun C _ => ?_] at h1
        · exact zero_ne_one h1
        · by_contra h2
          have h3 : C ∈ univ.filter fun C => fstPart p C + sndPart p C ≠ 0 :=
            mem_filter.mpr ⟨mem_univ _, h2⟩
          rw [h] at h3
          exact notMem_empty _ h3
      · exact part_chain (mem_filter.mp (mem_coe.mp hC)).2 (mem_filter.mp (mem_coe.mp hD)).2)
    (fun C => add_nonneg (fstPart_nonneg p C) (sndPart_nonneg p C))
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      change ∑ C, (fstPart p C + sndPart p C) = 1
      rw [sum_add_distrib, sum_fstPart, sum_sndPart, shoreMass, ← sum_shores, sum_coord_box])
    (fun x hx => mem_filter.mpr ⟨mem_univ _, Finsupp.mem_support_iff.mp hx⟩)

theorem boxRetract_apply (p : (boxComplex G).Realization) (C : Closed G) :
    (boxRetract p).1 C = fstPart p C + sndPart p C := rfl

theorem continuous_boxRetract : Continuous (boxRetract (G := G)) := by
  refine Nerve.continuous_realization_of_support_subset univ (fun _ => subset_univ _) fun C => ?_
  simp only [boxRetract_apply]
  exact (continuous_finsetSum _ fun A _ => continuous_const.mul (continuous_shoreWeight inl A)).add
    (continuous_finsetSum _ fun A _ => continuous_const.mul (continuous_shoreWeight inr A))

theorem fstPart_neg (p : (boxComplex G).Realization) (C : Closed G) :
    fstPart ((-1 : ℤˣ) • p) C = sndPart p (cnClosed C) := by
  rw [fstPart, sndPart]
  refine sum_congr (filter_congr fun A _ => ?_) fun A _ => by rw [shoreWeight_neg_inl]
  rw [cnClosed_val]
  constructor
  · intro h
    rw [← h, cn_cn_cn]
  · intro h
    rw [h, C.2.2.2]

theorem sndPart_neg (p : (boxComplex G).Realization) (C : Closed G) :
    sndPart ((-1 : ℤˣ) • p) C = fstPart p (cnClosed C) := by
  have h := fstPart_neg ((-1 : ℤˣ) • p) (cnClosed C)
  rw [smul_smul, Int.units_mul_self, one_smul, cnClosed_involutive] at h
  exact h.symm

theorem boxRetract_neg (p : (boxComplex G).Realization) :
    boxRetract ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • boxRetract p := by
  refine Subtype.ext (Finsupp.ext fun C => ?_)
  rw [neg_coord, boxRetract_apply, boxRetract_apply, fstPart_neg, sndPart_neg, add_comm]

/-- The retraction takes every cut of `z` to `z`. -/
theorem boxRetract_cut (c : ℝ) (z : (lovaszComplex G).Realization) : boxRetract (cut c z) = z := by
  have key : ∀ (c : ℝ) (z : (lovaszComplex G).Realization) (C : Closed G),
      fstPart (cut c z) C = lowerPart c z C := by
    intro c z C
    rw [← shoreWeight_cut_inl, fstPart, sum_filter, sum_eq_single C.1]
    · rw [ite_eq_left C.2.2.2]
    · intro A _ hA
      by_cases h : shoreWeight inl (cut c z) A = 0
      · simp [h]
      · -- the sets on the first shore of a cut are closed
        refine ite_eq_right fun hAC => hA ?_
        rw [← hAC]
        by_contra hne
        have h1 : ¬ IsCNClosed G A := fun h' => hne h'.2.2.symm
        exact h (shoreWeight_cut_inl_of_not_closed h1)
    · exact fun h => absurd (mem_univ _) h
  refine Subtype.ext (Finsupp.ext fun C => ?_)
  have h2 : sndPart (cut c z) C = z.1 C - lowerPart c z C := by
    have h := fstPart_neg (cut c z) (cnClosed C)
    rw [cnClosed_involutive, neg_cut, key, lowerPart_neg, cnClosed_involutive] at h
    exact h.symm
  rw [boxRetract_apply, key, h2]
  ring

/-! ### The homotopy -/

theorem exists_top_weight (j : Vert G → Shores (Vert G)) (p : (boxComplex G).Realization) :
    ∃ M : Finset (Vert G), (∀ A, shoreWeight j p A ≠ 0 → A ⊆ M) ∧
      ∀ A, shoreWeight j p A ≠ 0 → shoreWeight j p M ≠ 0 := by
  by_cases h : ∃ A, shoreWeight j p A ≠ 0
  · obtain ⟨A₀, hA₀⟩ := h
    obtain ⟨M, hM⟩ := (univ.filter fun A => shoreWeight j p A ≠ 0).exists_maximal
      ⟨A₀, mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
    refine ⟨M, fun A hA => ?_, fun _ _ => (mem_filter.mp hM.1).2⟩
    rcases shoreWeight_chain hA (mem_filter.mp hM.1).2 with h | h
    · exact h
    · exact hM.2 (mem_filter.mpr ⟨mem_univ _, hA⟩) h
  · push Not at h
    exact ⟨∅, fun A hA => absurd (h A) hA, fun A hA => absurd (h A) hA⟩

/-- A set in the lower part of the chain of `r p`, cut at the weight of the first shore, is
contained in `CN²(A)` for a set `A` on the first shore of `p`. -/
theorem exists_of_lowerPart_boxRetract {C : Closed G}
    (h : lowerPart (shoreMass p) (boxRetract p) C ≠ 0) :
    ∃ A, shoreWeight inl p A ≠ 0 ∧ C.1 ⊆ cn G (cn G A) := by
  classical
  by_contra hcon
  push Not at hcon
  refine absurd (lt_of_lowerPart_ne_zero h) (not_lt.mpr ?_)
  rw [← sum_fstPart, lowWeight, sum_filter]
  refine sum_le_sum fun D _ => ?_
  by_cases hD : fstPart p D = 0
  · rw [hD]
    split_ifs
    exacts [coord_nonneg _ _, le_rfl]
  · obtain ⟨A, hA, hAD⟩ := exists_of_fstPart_ne_zero hD
    have h1 : ¬ C ≤ D := fun h' => hcon A hA (hAD ▸ h')
    have hDp : (boxRetract p).1 D ≠ 0 := by
      rw [boxRetract_apply]
      have := lt_of_le_of_ne (fstPart_nonneg p D) (Ne.symm hD)
      have := sndPart_nonneg p D
      positivity
    have h2 : D < C := by
      rcases coord_chain _ hDp (coord_ne_zero_of_lowerPart h) with h' | h'
      · exact lt_of_le_of_ne h' fun h'' => h1 h''.ge
      · exact absurd h' h1
    rw [ite_eq_left h2, boxRetract_apply]
    exact le_add_of_nonneg_right (sndPart_nonneg p D)

theorem exists_of_upperPart_boxRetract {C : Closed G}
    (h : (boxRetract p).1 C - lowerPart (shoreMass p) (boxRetract p) C ≠ 0) :
    ∃ B, shoreWeight inr p B ≠ 0 ∧ cn G C.1 ⊆ cn G (cn G B) := by
  have h1 := exists_of_lowerPart_boxRetract (p := (-1 : ℤˣ) • p) (C := cnClosed C) (by
    rwa [shoreMass_neg, boxRetract_neg, lowerPart_neg, cnClosed_involutive])
  obtain ⟨B, hB, hBC⟩ := h1
  exact ⟨B, by rwa [shoreWeight_neg_inl] at hB, hBC⟩

/-- A point `p` and the cut of `r p` at the weight of the first shore lie in a common face. -/
theorem support_union_cut_mem (p : (boxComplex G).Realization) :
    p.1.support ∪ (cut (shoreMass p) (boxRetract p)).1.support ∈ boxComplex G := by
  obtain ⟨M, hM, hM0⟩ := exists_top_weight inl p
  obtain ⟨N, hN, hN0⟩ := exists_top_weight inr p
  have hex : ∀ (j : Vert G → Shores (Vert G)) (v : Vert G), p.1 (j v) ≠ 0 →
      ∃ A, shoreWeight j p A ≠ 0 ∧ v ∈ A := by
    intro j v hv
    rw [← sum_shoreWeight] at hv
    obtain ⟨A, hA, h1⟩ := exists_ne_zero_of_sum_ne_zero hv
    exact ⟨A, h1, (mem_filter.mp hA).2⟩
  have hl : ∀ a, inl a ∈ p.1.support ∪ (cut (shoreMass p) (boxRetract p)).1.support →
      shoreWeight inl p M ≠ 0 ∧ a ∈ cn G (cn G M) := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨A, hA, haA⟩ := hex inl a (Finsupp.mem_support_iff.mp ha)
      exact ⟨hM0 A hA, subset_cn_cn M (hM A hA haA)⟩
    · obtain ⟨C, hC, haC⟩ := exists_of_cutCoord_inl (Finsupp.mem_support_iff.mp ha)
      obtain ⟨A, hA, hCA⟩ := exists_of_lowerPart_boxRetract hC
      exact ⟨hM0 A hA, cn_anti (cn_anti (hM A hA)) (hCA haC)⟩
  have hr : ∀ b, inr b ∈ p.1.support ∪ (cut (shoreMass p) (boxRetract p)).1.support →
      shoreWeight inr p N ≠ 0 ∧ b ∈ cn G (cn G N) := by
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨A, hA, hbA⟩ := hex inr b (Finsupp.mem_support_iff.mp hb)
      exact ⟨hN0 A hA, subset_cn_cn N (hN A hA hbA)⟩
    · obtain ⟨C, hC, hbC⟩ := exists_of_cutCoord_inr (Finsupp.mem_support_iff.mp hb)
      obtain ⟨A, hA, hCA⟩ := exists_of_upperPart_boxRetract hC
      exact ⟨hN0 A hA, cn_anti (cn_anti (hN A hA)) (hCA hbC)⟩
  refine mem_boxComplex.mpr ⟨?_, fun a ha b hb => ?_, ?_, ?_⟩
  · exact (mem_boxComplex.mp (support_mem _ p)).1.mono subset_union_left
  · obtain ⟨hMw, ha'⟩ := hl a (mem_left.mp ha)
    obtain ⟨hNw, hb'⟩ := hr b (mem_right.mp hb)
    have h1 := cn_anti (cn_anti (subset_cn_of_shoreWeight hMw hNw)) ha'
    rw [cn_cn_cn, ← cn_cn_cn] at h1
    exact (mem_cn.mp h1 b hb').symm
  · by_cases h : (left (p.1.support ∪
      (cut (shoreMass p) (boxRetract p)).1.support)).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨w, hw⟩ := cn_nonempty_of_mem
        (cn_nonempty_of_shoreWeight_inl (hl a (mem_left.mp ha)).1)
      exact ⟨w, fun a' ha' => (mem_cn.mp (hl a' (mem_left.mp ha')).2 w hw).symm⟩
    · rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨x, hx⟩ := (mem_boxComplex.mp (support_mem _ p)).1
      exact ⟨x.elim Subtype.val Subtype.val, fun a ha =>
        absurd ha (by rw [h]; exact notMem_empty a)⟩
  · by_cases h : (right (p.1.support ∪
      (cut (shoreMass p) (boxRetract p)).1.support)).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨w, hw⟩ := cn_nonempty_of_mem
        (cn_nonempty_of_shoreWeight_inr (hr a (mem_right.mp ha)).1)
      exact ⟨w, fun a' ha' => (mem_cn.mp (hr a' (mem_right.mp ha')).2 w hw).symm⟩
    · rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨x, hx⟩ := (mem_boxComplex.mp (support_mem _ p)).1
      exact ⟨x.elim Subtype.val Subtype.val, fun a ha =>
        absurd ha (by rw [h]; exact notMem_empty a)⟩

theorem shoreMass_cut {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (z : (lovaszComplex G).Realization) :
    shoreMass (cut c z) = c := by
  exact sum_cutCoord_inl.trans (sum_lowerPart h0 h1 z)

variable (G)

/-- The embedding `|L(G)| → |B(G)|`, `z ↦ cut (1/2) z`. -/
def lovaszEmbedding :
    EquivariantMap ℤˣ (lovaszComplex G).Realization (boxComplex G).Realization where
  toContinuousMap := ⟨cut (1 / 2), continuous_cut continuous_const continuous_id⟩
  map_smul' g z := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · change cut _ _ = _ • cut _ _
      rw [neg_cut]
      norm_num

/-- The retraction `|B(G)| → |L(G)|` as an equivariant map. -/
def lovaszRetraction :
    EquivariantMap ℤˣ (boxComplex G).Realization (lovaszComplex G).Realization where
  toContinuousMap := ⟨boxRetract, continuous_boxRetract⟩
  map_smul' g p := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · exact boxRetract_neg p

/-- The map `p ↦ cut (s p) (r p)`, where `s p` is the weight of the first shore. -/
def straighten : C((boxComplex G).Realization, (boxComplex G).Realization) :=
  ⟨fun p => cut (shoreMass p) (boxRetract p),
    continuous_cut continuous_shoreMass continuous_boxRetract⟩

theorem straighten_eq (z : (lovaszComplex G).Realization) :
    straighten G (cut (1 / 2) z) = cut (1 / 2) z := by
  change cut (shoreMass _) (boxRetract _) = _
  rw [boxRetract_cut, shoreMass_cut (by norm_num) (by norm_num)]

/-- The first part of the homotopy: the straight line from `p` to `cut (s p) (r p)`. -/
def straightenHomotopy : (ContinuousMap.id (boxComplex G).Realization).HomotopyRel (straighten G)
    (Set.range (cut (G := G) (1 / 2))) :=
  Nerve.lineHomotopy _ _ (support_union_cut_mem (G := G)) _ (by
    rintro _ ⟨z, rfl⟩
    exact (straighten_eq G z).symm)

open unitInterval in
/-- The second part of the homotopy moves the position of the cut from `s p` to `1 / 2`. -/
def moveCutHomotopy : (straighten G).HomotopyRel
    ((lovaszEmbedding G).toContinuousMap.comp (lovaszRetraction G).toContinuousMap)
    (Set.range (cut (G := G) (1 / 2))) where
  toFun q := cut ((1 - (q.1 : ℝ)) * shoreMass q.2 + q.1 * (1 / 2)) (boxRetract q.2)
  continuous_toFun := by
    have h1 : Continuous fun q : I × (boxComplex G).Realization => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact continuous_cut (((continuous_const.sub h1).mul
      (continuous_shoreMass.comp continuous_snd)).add (h1.mul continuous_const))
      (continuous_boxRetract.comp continuous_snd)
  map_zero_left p := by
    change cut _ _ = cut _ _
    congr 1
    simp
  map_one_left p := by
    change cut _ _ = cut _ _
    congr 1
    simp
  prop' := by
    rintro t _ ⟨z, rfl⟩
    change cut _ _ = straighten G _
    rw [straighten_eq, boxRetract_cut, shoreMass_cut (by norm_num) (by norm_num)]
    congr 1
    ring

/-- **The Lovász complex is a strong `ℤ/2`-deformation retract of the box complex** (P. Csorba,
C. Lange, I. Schurr and A. Wassmer, *Box complexes, neighborhood complexes, and the chromatic
number* (2004), arXiv:math/0310339, Section 5). For a finite graph `G` there are equivariant maps
`i : |L(G)| → |B(G)|` and `r : |B(G)| → |L(G)|` such that `i` is an embedding, `r ∘ i = id`, and
there is a homotopy `H` from the identity to `i ∘ r` that is equivariant at every time and fixes the
image of `i`. -/
theorem exists_equivariant_deformationRetraction :
    ∃ (i : EquivariantMap ℤˣ (lovaszComplex G).Realization (boxComplex G).Realization)
      (r : EquivariantMap ℤˣ (boxComplex G).Realization (lovaszComplex G).Realization)
      (H : (ContinuousMap.id (boxComplex G).Realization).HomotopyRel
        (i.toContinuousMap.comp r.toContinuousMap) (Set.range i.toContinuousMap)),
      Topology.IsEmbedding i.toContinuousMap ∧
        Function.LeftInverse r.toContinuousMap i.toContinuousMap ∧
        ∀ (g : ℤˣ) (t : unitInterval) (p : (boxComplex G).Realization),
          H (t, g • p) = g • H (t, p) := by
  have hri : Function.LeftInverse (lovaszRetraction G).toContinuousMap
      (lovaszEmbedding G).toContinuousMap := fun z => boxRetract_cut _ z
  refine ⟨lovaszEmbedding G, lovaszRetraction G, (straightenHomotopy G).trans (moveCutHomotopy G),
    hri.isEmbedding (lovaszRetraction G).toContinuousMap.continuous
      (lovaszEmbedding G).toContinuousMap.continuous, hri, fun g t p => ?_⟩
  have hs : ∀ p : (boxComplex G).Realization, straighten G ((-1 : ℤˣ) • p) =
      (-1 : ℤˣ) • straighten G p := fun p => by
    change cut _ _ = _ • cut _ _
    rw [neg_cut, shoreMass_neg, boxRetract_neg]
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · refine (ContinuousMap.HomotopyRel.trans_apply (straightenHomotopy G) (moveCutHomotopy G)
      (t, (-1 : ℤˣ) • p)).trans (Eq.trans ?_ (congrArg ((-1 : ℤˣ) • ·)
        (ContinuousMap.HomotopyRel.trans_apply (straightenHomotopy G) (moveCutHomotopy G)
          (t, p)).symm))
    dsimp only
    split_ifs
    · refine Subtype.ext (Finsupp.ext fun x => ?_)
      rw [boxComplex_neg_one_smul_apply]
      change (Nerve.realizationLine _ _ _ (support_union_cut_mem (G := G) _)).1 x =
        (Nerve.realizationLine _ _ _ (support_union_cut_mem (G := G) _)).1 (swap x)
      rw [Nerve.realizationLine_apply, Nerve.realizationLine_apply]
      have h1 : (cut (shoreMass ((-1 : ℤˣ) • p)) (boxRetract ((-1 : ℤˣ) • p))).1 x =
          (cut (shoreMass p) (boxRetract p)).1 (swap x) :=
        (congrArg (fun q : (boxComplex G).Realization => q.1 x) (hs p)).trans
          (boxComplex_neg_one_smul_apply _ x)
      have h2 : ((-1 : ℤˣ) • p).1 x = p.1 (swap x) := boxComplex_neg_one_smul_apply p x
      exact congrArg₂ (· + ·) (congrArg _ h2) (congrArg _ h1)
    · change cut _ _ = _ • cut _ _
      rw [neg_cut, shoreMass_neg, boxRetract_neg]
      congr 1
      ring

/-- The box complex and the Lovász complex have the same index. -/
theorem ind_boxComplex_eq_ind_lovaszComplex :
    Z2.ind (boxComplex G).Realization = Z2.ind (lovaszComplex G).Realization :=
  le_antisymm (Z2.ind_le_of_equivariantMap (lovaszRetraction G))
    (Z2.ind_le_of_equivariantMap (lovaszEmbedding G))

end Retraction

end Lovasz

end TopComb
