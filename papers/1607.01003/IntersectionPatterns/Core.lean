module

public import TopComb.Kneser.Sarkaria
public import TopComb.Kneser.Greedy
public import TopComb.ColoredTverberg.Main

/-!
# Intersection patterns and color constraints

The constraint statements of Sections 3 and 4 of arXiv:1607.01003, including the generalized
Sarkaria theorem, its prime-power and colored consequences, and the greedy coloring bound.
Conjecture 4.12 is represented by a proposition.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r d k m n N : ℕ} {K L : Cx N}

/-- Lemma 3.1 of arXiv:1607.01003. Membership in the `(n - 2)`-skeleton is expressed by
support cardinality less than `n`, which also represents the empty `(-1)`-skeleton at `n = 1`. -/
theorem lemma_3_1 (hn : 1 ≤ n)
    (hc : (kneserGraph {σ : Finset (Fin (N + 1)) | #σ = n}).Colorable k) :
    ∃ C : (Fin (N + 1) → ℝ) → Fin k → ℝ, Continuous C ∧
      ∀ x : Fin 2 → Fin (N + 1) → ℝ, (∀ i, x i ∈ Simplex N) →
        (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) →
        (∀ i j, C (x i) = C (x j)) → ∀ i, #(supp (x i)) < n := by
  classical
  let G : Set (Finset (Fin (N + 1))) := {σ | #σ = n}
  let K : Cx N := Cx.ofMissing G
  have hne : ∀ σ ∈ G, σ.Nonempty := fun σ hσ => card_pos.mp (by change #σ = n at hσ; omega)
  have hanti : IsAntichain (· ⊆ ·) G := by
    intro σ hσ τ hτ hneq hsub
    apply hneq
    exact eq_of_subset_of_card_le hsub (by change #σ = n at hσ; change #τ = n at hτ; omega)
  have hmin : K.minNonfaces (Cx.full N) = G := Cx.minNonfaces_ofMissing hne hanti
  have hcolor : KGColorable 2 k K (Cx.full N) := by
    unfold KGColorable
    rw [hmin]
    exact (familyColorable_two_iff (fun h => (hne ∅ h).ne_empty rfl)).mpr hc
  obtain ⟨C, hC, hforce⟩ := exists_kgConstraint K.faces_subset_full hcolor
  refine ⟨C, hC, ?_⟩
  intro x hx hd heq i
  have hi := hforce x (fun j => by simpa only [Cx.full_space] using hx j) hd heq i
  by_contra hnlt
  obtain ⟨τ, hτ, hcard⟩ := exists_subset_card_eq (show n ≤ #(supp (x i)) by omega)
  exact hi.2.2.2 τ hcard hτ

/-- Lemma 4.1 of arXiv:1607.01003: deleting nonminimal members preserves the chromatic
number of a finite family hypergraph. -/
theorem lemma_4_1 (_hr : 2 ≤ r) (G : Set (Finset (Fin (N + 1)))) (_hne : ∅ ∉ G) :
    familyChromatic r G =
      familyChromatic r {σ | σ ∈ G ∧ ∀ τ ∈ G, τ ⊆ σ → τ = σ} :=
  familyChromatic_minimals

/-- Lemma 4.2 of arXiv:1607.01003: the forbidden antichain is exactly the vertex family
of the generalized Kneser hypergraph of its avoidance complex. -/
theorem lemma_4_2 (G : Set (Finset (Fin (N + 1)))) (hne : ∀ σ ∈ G, σ.Nonempty)
    (hG : IsAntichain (· ⊆ ·) G) :
    (Cx.ofMissing G).minNonfaces (Cx.full N) = G :=
  Cx.minNonfaces_ofMissing hne hG

/-- Lemma 4.4 of arXiv:1607.01003, with points in disjoint faces represented by their
pairwise disjoint supports. -/
theorem lemma_4_4 (_hr : 2 ≤ r) (hKL : K.faces ⊆ L.faces)
    (hc : KGColorable r k K L) :
    ∃ C : (Fin (N + 1) → ℝ) → Fin k → ℝ, Continuous C ∧
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ L.space) →
        (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) →
        (∀ i j, C (x i) = C (x j)) → ∀ i, x i ∈ K.space :=
  exists_kgConstraint hKL hc

/-- Theorem 4.5 of arXiv:1607.01003, the common generalization of chromatic bounds and
Tverberg-type intersection theorems. -/
theorem theorem_4_5 (_hr : 2 ≤ r) (hKL : K.faces ⊆ L.faces)
    (hL : TverbergCx r (d + k) L) (hc : KGColorable r k K L)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  exists_tverberg_of_kgColorable hKL hL hc f hf

/-- Corollary 4.6 of arXiv:1607.01003. -/
theorem corollary_4_6 (hpp : IsPrimePow r) (hN : (r - 1) * (d + k + 1) ≤ N)
    (K : Cx N) (hc : KGColorable r k K (Cx.full N))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  exists_tverberg_of_kgColorable_simplex hpp hN K hc f hf

/-- Corollary 4.7 of arXiv:1607.01003, in its chromatic-number form. -/
theorem corollary_4_7 (hpp : IsPrimePow r) (hN : (r - 1) * (d + 1) ≤ N)
    (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space)
    (hno : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) :
    N / (r - 1) - d ≤ familyChromatic r (K.minNonfaces (Cx.full N)) :=
  le_familyChromatic_of_noCoincidence hpp hN K f hf hno

/-- Theorem 2.3 of arXiv:1607.01003, derived by the one-coloring after Corollary 4.6. -/
theorem theorem_2_3 (hpp : IsPrimePow r)
    (hk : (r - 1) * (d + 2) + 1 < r * (m + 2))
    (f : (Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f ((Cx.full ((r - 1) * (d + 2))).skel m).space) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 2) + 1)),
      (∀ i, σ i ∈ ((Cx.full ((r - 1) * (d + 2))).skel m).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  have hc : KGColorable r 1 ((Cx.full ((r - 1) * (d + 2))).skel m)
      (Cx.full ((r - 1) * (d + 2))) := by
    unfold KGColorable
    rw [Cx.minNonfaces_skel]
    exact familyColorable_one_iff.mpr (noDisjointFamily_card hk)
  exact corollary_4_6 hpp (by simp [Nat.add_assoc]) _ hc f hf

/-- Remark 4.10 of arXiv:1607.01003: labeling a face by the final vertices gives the
greedy chromatic upper bound. -/
theorem remark_4_10_labeled (hr : 2 ≤ r) (hdiv : r - 1 ∣ N) (K : Cx N)
    (htail : (univ.filter fun v : Fin (N + 1) => N - (r - 1) * d ≤ v.val) ∈ K.faces) :
    familyChromatic r (K.minNonfaces (Cx.full N)) ≤ N / (r - 1) - d :=
  familyChromatic_minNonfaces_le_of_tail_face_div K hr hdiv htail

/-- Remark 4.10 of arXiv:1607.01003: if `dim K ≥ (r - 1) * d` and `r - 1` divides
`N`, a greedy coloring uses at most `N / (r - 1) - d` colors. -/
theorem remark_4_10 (hr : 2 ≤ r) (hdiv : r - 1 ∣ N) (K : Cx N)
    (hdim : ∃ σ ∈ K.faces, (r - 1) * d + 1 ≤ σ.card) :
    familyChromatic r (K.minNonfaces (Cx.full N)) ≤ N / (r - 1) - d :=
  familyChromatic_minNonfaces_le_of_large_face_div K hr hdiv hdim

/-- Conjecture 4.12 of arXiv:1607.01003, stated as a proposition: the chromatic lower bound
for affine maps and every multiplicity at least two. -/
def Conjecture_4_12 (r : ℕ) : Prop :=
  2 ≤ r → ∀ (d N : ℕ) (K : Cx N)
    (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)),
    (r - 1) * (d + 1) ≤ N →
    (∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) →
    N / (r - 1) - d ≤ familyChromatic r (K.minNonfaces (Cx.full N))

/-- Corollary 4.13 of arXiv:1607.01003: the optimal colored Tverberg theorem supplies
the ambient intersection property for a join of color classes of size at most `r - 1`. -/
theorem corollary_4_13 (hr : Nat.Prime r) (hN : (r - 1) * (d + k + 1) ≤ N)
    {ι : Type*} [DecidableEq ι] (col : Fin (N + 1) → ι)
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (K : Cx N) (hKL : K.faces ⊆ (Cx.rainbow col).faces)
    (hc : KGColorable r k K (Cx.rainbow col))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  theorem_4_5 hr.two_le hKL (fun F hF => optimal_colored_tverberg hr hN col hcol F hF)
    hc f hf

end IntersectionPatterns
