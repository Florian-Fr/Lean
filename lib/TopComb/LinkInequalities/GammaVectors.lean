module

public import TopComb.LinkInequalities.LinkSums
public import TopComb.StellarMoves.EdgeSubdivisions
public import TopComb.StellarMoves.FaceNumbers

/-!
# The link conjecture for subdivisions of crosspolytopes

If the h-polynomial of a sphere of dimension `n - 1` is `∑ j, γ j * X ^ j * (1 + X) ^ (n - 2 j)`,
then `γ` is the *γ-vector* of the sphere. By a conjecture of M. Chudnovsky and E. Nevo the γ-vector
of the link of a vertex of a flag homology sphere is at most that of the sphere. This would imply
the conjecture of S. R. Gal that γ-vectors of flag homology spheres are nonnegative.

* `TopComb.LinkInequalities.IsGammaVector`: the γ-vector of a polynomial, which is unique by
  `TopComb.LinkInequalities.IsGammaVector.eq`.
* `TopComb.LinkInequalities.exists_isGammaVector_link_le`: **the link conjecture holds for the
  complexes that arise from the boundary complex of a crosspolytope by subdivisions of edges**
  (Proposition 1.4 in arXiv:1908.08727). More generally,
  `TopComb.LinkInequalities.exists_isGammaVector_link_antitone` compares the links of all faces.

For the proof let `γ σ` be the γ-vector of the link of `σ` in `K`, and let `L` be the subdivision of
`K` at an edge `e` with the new vertex `w`. In `L` the γ-vector of the link of `σ` is one of `γ σ`,
`γ σ + t γ (σ ∪ e)` and `γ ((σ \ {w}) ∪ e)`.

## References

* M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727.
* S. R. Gal, *Real root conjecture fails for five- and higher-dimensional spheres*, Discrete
  Comput. Geom. 34 (2005), 269–284.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.StellarMoves
  TopComb.MissingFaces Polynomial

namespace TopComb.LinkInequalities

/-! ### γ-vectors -/

/-- The numbers `γ j` with `γ j = 0` for `2 j > n` are the **γ-vector** of the polynomial `p` with
respect to `n` if `p = ∑ j, γ j * X ^ j * (1 + X) ^ (n - 2 j)`. -/
def IsGammaVector (n : ℕ) (p : ℤ[X]) (γ : ℕ → ℤ) : Prop :=
  (∀ j, n < 2 * j → γ j = 0) ∧ p = ∑ j ∈ range (n + 1),
    Polynomial.C (γ j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (n - 2 * j)

namespace IsGammaVector

variable {n : ℕ} {p q : ℤ[X]} {γ δ : ℕ → ℤ}

/-- **The γ-vector of a polynomial is unique.** -/
theorem eq (h : IsGammaVector n p γ) (h' : IsGammaVector n p δ) : γ = δ := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : n < 2 * j
    · rw [h.1 j hj, h'.1 j hj]
    have key : ∀ ε : ℕ → ℤ, (∑ i ∈ range (n + 1), Polynomial.C (ε i) * Polynomial.X ^ i *
        (1 + Polynomial.X) ^ (n - 2 * i)).coeff j = ε j + ∑ i ∈ range j,
          ε i * ((1 + Polynomial.X : ℤ[X]) ^ (n - 2 * i)).coeff (j - i) := by
      intro ε
      rw [Polynomial.finsetSum_coeff, ← sum_range_add_sum_Ico _ (by omega : j ≤ n + 1),
        sum_eq_sum_Ico_succ_bot (by omega : j < n + 1), add_comm, add_right_comm]
      have h1 : ∀ i, (Polynomial.C (ε i) * Polynomial.X ^ i *
          (1 + Polynomial.X) ^ (n - 2 * i)).coeff j = if i ≤ j then
            ε i * ((1 + Polynomial.X : ℤ[X]) ^ (n - 2 * i)).coeff (j - i) else 0 := fun i => by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', mul_ite, mul_zero]
      simp only [h1]
      rw [Finset.sum_eq_zero (s := Ico (j + 1) (n + 1)) fun i hi => by
        rw [ite_eq_right (by have := mem_Ico.1 hi; omega)], add_zero, ite_eq_left le_rfl,
        Nat.sub_self, Finset.sum_congr rfl fun i hi => ite_eq_left (mem_range.1 hi).le]
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have h1 := key γ
    have h2 := key δ
    rw [← h.2] at h1
    rw [← h'.2, h1, Finset.sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)]] at h2
    linarith

theorem one_add_X_pow (n : ℕ) :
    IsGammaVector n ((1 + Polynomial.X) ^ n) fun j => if j = 0 then 1 else 0 := by
  refine ⟨fun j hj => ite_eq_right (by omega), ?_⟩
  rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem add (h : IsGammaVector n p γ) (h' : IsGammaVector n q δ) :
    IsGammaVector n (p + q) fun j => γ j + δ j := by
  refine ⟨fun j hj => by simp [h.1 j hj, h'.1 j hj], ?_⟩
  conv_lhs => rw [h.2, h'.2]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [map_add]; ring

/-- The γ-vector of a suspension. -/
theorem one_add_X_mul (h : IsGammaVector n p γ) :
    IsGammaVector (n + 1) ((1 + Polynomial.X) * p) γ := by
  refine ⟨fun j hj => h.1 j (by omega), ?_⟩
  conv_lhs => rw [h.2]
  rw [Finset.sum_range_succ _ (n + 1), h.1 (n + 1) (by omega), map_zero, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : n < 2 * j
  · simp [h.1 j hj]
  · rw [show n + 1 - 2 * j = n - 2 * j + 1 by omega, pow_succ]
    ring

/-- Multiplication by `X` shifts the γ-vector. -/
theorem X_mul (h : IsGammaVector n p γ) :
    IsGammaVector (n + 2) (Polynomial.X * p) fun j => if j = 0 then 0 else γ (j - 1) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · exact (ite_eq_right (by omega)).trans (h.1 _ (by omega))
  conv_lhs => rw [h.2]
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ _ (n + 1), Finset.mul_sum]
  simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, map_zero, zero_mul,
    add_zero, h.1 (n + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n + 2 - 2 * (j + 1) = n - 2 * j by omega, pow_succ]
  ring

end IsGammaVector

/-! ### The h-polynomials of all links -/

section Links

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The h-polynomial of the link of `σ` as a sum over the faces that contain `σ`. -/
theorem hPolynomial_link_eq_sum (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n) {σ : Finset ι}
    (hσ : AugMem K σ) : (link K σ).hPolynomial (n - #σ) =
      ∑ τ ∈ augFaceFinset hK, if σ ⊆ τ then
        Polynomial.X ^ (#τ - #σ) * (1 - Polynomial.X) ^ (n - #τ) else 0 := by
  have h1 : ∀ μ, AugMem (link K σ) μ ↔ Disjoint μ σ ∧ AugMem K (μ ∪ σ) := by
    intro μ
    rcases hσ with rfl | hσ
    · simp
    · rw [augMem_link hσ]
      refine and_congr_right fun _ => ⟨.inr, fun h => h.resolve_left fun h => ?_⟩
      exact (nonempty_of_mem hσ).ne_empty (union_eq_empty.1 h).2
  rw [hPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := finite_faces_link hK σ))
    fun μ hμ => ?_, ← Finset.sum_filter]
  · refine Finset.sum_nbij' (fun μ => μ ∪ σ) (fun τ => τ \ σ) (fun μ hμ => ?_) (fun τ hτ => ?_)
      (fun μ hμ => ?_) (fun τ hτ => ?_) fun μ hμ => ?_
    · exact mem_filter.2 ⟨mem_augFaceFinset.2 ((h1 μ).1 (mem_augFaceFinset.1 hμ)).2,
        subset_union_right⟩
    · obtain ⟨h2, h3⟩ := mem_filter.1 hτ
      refine mem_augFaceFinset.2 ((h1 _).2 ⟨sdiff_disjoint, ?_⟩)
      rw [sdiff_union_of_subset h3]
      exact mem_augFaceFinset.1 h2
    · exact union_sdiff_cancel_right ((h1 μ).1 (mem_augFaceFinset.1 hμ)).1
    · exact sdiff_union_of_subset (mem_filter.1 hτ).2
    · rw [card_union_of_disjoint ((h1 μ).1 (mem_augFaceFinset.1 hμ)).1, Nat.add_sub_cancel,
        Nat.sub_sub, add_comm #μ]
  · obtain ⟨h2, h3⟩ := (h1 μ).1 (.inr hμ)
    rcases h3 with h3 | h3
    · rw [(union_eq_empty.1 h3).1]
      exact Nat.zero_le _
    · have := hn _ h3
      rw [card_union_of_disjoint h2] at this
      omega

/-- The part of a face `τ` in the h-polynomial of the link of `σ`. -/
noncomputable def linkTerm (n : ℕ) (σ τ : Finset ι) : ℤ[X] :=
  if σ ⊆ τ then Polynomial.X ^ (#τ - #σ) * (1 - Polynomial.X) ^ (n - #τ) else 0

variable {σ ρ : Finset ι} {a b w : ι}

/-- The h-polynomials of the links in the subdivision of the edge `{a, b}` with the new vertex `w`,
in terms of the faces `μ` of the link of the edge. -/
theorem hPolynomial_link_stellarSubdivision (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n)
    (hab : a ≠ b) (he : {a, b} ∈ K) (hw : {w} ∉ K)
    (hσ : AugMem (stellarSubdivision K {a, b} w) σ) :
    (link (stellarSubdivision K {a, b} w) σ).hPolynomial (n - #σ) =
      ∑ τ ∈ augFaceFinset hK, linkTerm n σ τ +
        ∑ μ ∈ augFaceFinset (finite_faces_link hK {a, b}),
          (linkTerm n σ (insert w μ) + linkTerm n σ (insert w (insert a μ)) +
            linkTerm n σ (insert w (insert b μ)) - linkTerm n σ (insert a (insert b μ))) := by
  have h1 : ({a, b} : Finset ι).ssubsets = {∅, {a}, {b}} := by
    ext α
    simp only [mem_ssubsets, mem_insert, mem_singleton]
    constructor
    · intro h
      have h2 : ∀ x ∈ α, x = a ∨ x = b := fun x hx => by simpa using h.subset hx
      by_cases ha : a ∈ α <;> by_cases hb : b ∈ α
      · exact absurd (insert_subset ha (singleton_subset_iff.2 hb)) h.not_subset
      · exact .inr (.inl (eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx =>
          (h2 x hx).resolve_right fun h' => hb (h' ▸ hx)⟩))
      · exact .inr (.inr (eq_singleton_iff_unique_mem.2 ⟨hb, fun x hx =>
          (h2 x hx).resolve_left fun h' => ha (h' ▸ hx)⟩))
      · refine .inl (eq_empty_of_forall_notMem fun x hx => ?_)
        rcases h2 x hx with rfl | rfl
        exacts [ha hx, hb hx]
    · rintro (rfl | rfl | rfl)
      · exact empty_ssubset.2 (insert_nonempty _ _)
      · exact Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => hab
          (mem_singleton.1 (h ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ {a})).symm⟩
      · exact Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => hab
          (mem_singleton.1 (h.symm.subset (mem_insert_self a {b})))⟩
  rw [hPolynomial_link_eq_sum (finite_faces_stellarSubdivision hK)
    (card_le_of_mem_stellarSubdivision hn) hσ]
  refine (sum_augFaces_stellarSubdivision hK he hw (linkTerm n σ)).trans ?_
  rw [h1, sum_insert (by simp), sum_pair (by simpa using hab), sub_add_eq_add_sub, add_sub_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [empty_union, singleton_union, insert_union, add_assoc]

/-- The h-polynomial of the link of `ρ ∪ {a, b}` in terms of the faces of the link of the edge. -/
theorem hPolynomial_link_union_edge (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n) (hab : a ≠ b)
    (he : {a, b} ∈ K) (hρ : Disjoint ρ {a, b}) (hρe : ρ ∪ {a, b} ∈ K) :
    (link K (ρ ∪ {a, b})).hPolynomial (n - #ρ - 2) =
      ∑ μ ∈ augFaceFinset (finite_faces_link hK {a, b}), if ρ ⊆ μ then
        Polynomial.X ^ (#μ - #ρ) * (1 - Polynomial.X) ^ (n - 2 - #μ) else 0 := by
  have hρ' : AugMem (link K {a, b}) ρ := (augMem_link he).2 ⟨hρ, hρe⟩
  have h1 : link K (ρ ∪ {a, b}) = link (link K {a, b}) ρ := by
    refine ext_augMem fun μ => ?_
    rw [augMem_link hρe]
    rcases hρ' with rfl | hρ'
    · rw [empty_union, ← augMem_link he]
      simp
    · rw [augMem_link hρ', mem_link, disjoint_union_right, disjoint_union_left, union_assoc]
      refine ⟨fun h => ⟨h.1.1, ?_, ⟨h.1.2, hρ⟩, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1.1⟩, h.2.2.2⟩⟩
      exact mem_of_subset h.2 (union_subset_union_right subset_union_left)
        ((nonempty_of_mem hρ').mono subset_union_right)
  rw [h1, Nat.sub_right_comm, hPolynomial_link_eq_sum (finite_faces_link hK _) (fun τ hτ => ?_) hρ']
  have := StellarMoves.card_le_of_mem_link he hn τ (.inr hτ)
  rwa [card_pair hab] at this

/-- The numbers of vertices of the faces of the subdivision. -/
private theorem card_facts (hn : ∀ τ ∈ K, #τ ≤ n) (hab : a ≠ b) (hw : {w} ∉ K) {μ : Finset ι}
    (hμ : Disjoint μ {a, b}) (hμK : μ ∪ {a, b} ∈ K) :
    a ∉ μ ∧ b ∉ μ ∧ w ∉ μ ∧ w ≠ a ∧ w ≠ b ∧ #(insert w μ) = #μ + 1 ∧
      #(insert w (insert a μ)) = #μ + 2 ∧ #(insert w (insert b μ)) = #μ + 2 ∧
        #(insert a (insert b μ)) = #μ + 2 ∧ #μ + 2 ≤ n := by
  have h1 : a ∉ μ ∧ b ∉ μ := by
    rw [disjoint_insert_right, disjoint_singleton_right] at hμ
    exact hμ
  have h2 := notMem_of_singleton_notMem hw hμK
  simp only [mem_union, mem_insert, mem_singleton, not_or] at h2
  have h3 := hn _ hμK
  rw [card_union_of_disjoint hμ, card_pair hab] at h3
  refine ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2, card_insert_of_notMem h2.1, ?_, ?_, ?_, h3⟩
  · rw [card_insert_of_notMem (by simp [h2]), card_insert_of_notMem h1.1]
  · rw [card_insert_of_notMem (by simp [h2]), card_insert_of_notMem h1.2]
  · rw [card_insert_of_notMem (by simp [hab, h1]), card_insert_of_notMem h1.2]

/-- Sums over the faces of the link of the edge `{a, b}`. -/
private theorem sum_link_edge (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n) (hab : a ≠ b)
    (he : {a, b} ∈ K) (hρ : Disjoint ρ {a, b}) (hρe : ρ ∪ {a, b} ∈ K) (q : ℤ[X])
    (g : Finset ι → ℤ[X]) (hg : ∀ μ, Disjoint μ {a, b} → μ ∪ {a, b} ∈ K →
      g μ = q * if ρ ⊆ μ then
        Polynomial.X ^ (#μ - #ρ) * (1 - Polynomial.X) ^ (n - 2 - #μ) else 0) :
    ∑ μ ∈ augFaceFinset (finite_faces_link hK {a, b}), g μ =
      q * (link K (ρ ∪ {a, b})).hPolynomial (n - #ρ - 2) := by
  rw [hPolynomial_link_union_edge hK hn hab he hρ hρe, Finset.mul_sum]
  exact sum_link_eq hK he _ _ hg

/-- The link of a face `σ` of `K` that is disjoint from the edge and spans a face with it. -/
theorem hPolynomial_link_of_disjoint (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n)
    (hab : a ≠ b) (he : {a, b} ∈ K) (hw : {w} ∉ K)
    (hσ : AugMem (stellarSubdivision K {a, b} w) σ) (hσK : AugMem K σ) (hσe : Disjoint σ {a, b})
    (hσe' : σ ∪ {a, b} ∈ K) :
    (link (stellarSubdivision K {a, b} w) σ).hPolynomial (n - #σ) =
      (link K σ).hPolynomial (n - #σ) +
        Polynomial.X * (link K (σ ∪ {a, b})).hPolynomial (n - #σ - 2) := by
  rw [hPolynomial_link_stellarSubdivision hK hn hab he hw hσ, hPolynomial_link_eq_sum hK hn hσK]
  congr 1
  refine sum_link_edge hK hn hab he hσe hσe' Polynomial.X _ fun μ hμ hμK => ?_
  obtain ⟨h1, h2, h3, h4, h5, c1, c2, c3, c4, h6⟩ := card_facts hn hab hw hμ hμK
  have hwσ : w ∉ σ := fun h => notMem_of_singleton_notMem hw hσe' (mem_union_left _ h)
  rw [disjoint_insert_right, disjoint_singleton_right] at hσe
  simp only [linkTerm, subset_insert_iff_of_notMem hwσ, subset_insert_iff_of_notMem hσe.1,
    subset_insert_iff_of_notMem hσe.2, c1, c2, c3, c4]
  split_ifs with h
  · have h7 := card_le_card h
    rw [show #μ + 1 - #σ = #μ - #σ + 1 by omega, show #μ + 2 - #σ = #μ - #σ + 2 by omega,
      show n - (#μ + 1) = n - 2 - #μ + 1 by omega, show n - (#μ + 2) = n - 2 - #μ by omega]
    ring
  · ring

/-- The link of a face `σ` of `K` that spans no face with the edge or contains one of its vertices.
The h-polynomial does not change. -/
theorem hPolynomial_link_of_notMem (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n)
    (hab : a ≠ b) (he : {a, b} ∈ K) (hw : {w} ∉ K) (hwσ : w ∉ σ)
    (hσ : AugMem (stellarSubdivision K {a, b} w) σ) (hσK : AugMem K σ)
    (hσe : ¬(Disjoint σ {a, b} ∧ σ ∪ {a, b} ∈ K)) :
    (link (stellarSubdivision K {a, b} w) σ).hPolynomial (n - #σ) =
      (link K σ).hPolynomial (n - #σ) := by
  rw [hPolynomial_link_stellarSubdivision hK hn hab he hw hσ, hPolynomial_link_eq_sum hK hn hσK]
  refine add_eq_left.2 ((sum_link_eq hK he _ (fun _ => 0) fun μ hμ hμK => ?_).trans
    sum_const_zero)
  obtain ⟨h1, h2, h3, h4, h5, c1, c2, c3, c4, h6⟩ := card_facts hn hab hw hμ hμK
  have hedge : ¬{a, b} ⊆ σ := by
    rcases hσ with rfl | hσ
    · exact fun h => absurd (h (mem_insert_self _ _)) (notMem_empty a)
    · exact ((mem_stellarSubdivision_iff_of_notMem hwσ).1 hσ).2
  simp only [linkTerm, subset_insert_iff_of_notMem hwσ, c1, c2, c3, c4]
  by_cases ha : a ∈ σ <;> by_cases hb : b ∈ σ
  · exact absurd (insert_subset ha (singleton_subset_iff.2 hb)) hedge
  · have h7 : ¬σ ⊆ μ := fun h => h1 (h ha)
    have h8 : ¬σ ⊆ insert b μ := fun h => by simpa [hab, h1] using h ha
    have h9 : σ ⊆ insert a (insert b μ) ↔ σ ⊆ insert a μ := by
      rw [insert_comm, subset_insert_iff_of_notMem hb]
    simp [h7, h8, h9]
  · have h7 : ¬σ ⊆ μ := fun h => h2 (h hb)
    have h8 : ¬σ ⊆ insert a μ := fun h => by simpa [hab.symm, h2] using h hb
    simp [h7, h8, subset_insert_iff_of_notMem ha]
  · have h7 : ¬σ ⊆ μ := fun h => hσe ⟨disjoint_of_subset_left h hμ, by
      rcases hσK with rfl | hσK
      · simpa using he
      · exact mem_of_subset hμK (union_subset_union_left h)
          ((nonempty_of_mem hσK).mono subset_union_left)⟩
    simp [h7, subset_insert_iff_of_notMem ha, subset_insert_iff_of_notMem hb]

/-- No face of `K` contains the new vertex. -/
private theorem sum_linkTerm_eq_zero (hK : K.faces.Finite) (hw : {w} ∉ K) (hwσ : w ∈ σ) :
    ∑ τ ∈ augFaceFinset hK, linkTerm n σ τ = 0 :=
  Finset.sum_eq_zero fun τ hτ => ite_eq_right fun h => by
    rcases mem_augFaceFinset.1 hτ with rfl | hτ
    · exact notMem_empty w (h hwσ)
    · exact notMem_of_singleton_notMem hw hτ (h hwσ)

/-- The link of a face that contains the new vertex and no vertex of the edge is a suspension of the
link of a face of `K`. -/
theorem hPolynomial_link_insert (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n)
    (hab : a ≠ b) (he : {a, b} ∈ K) (hw : {w} ∉ K) (hρ : Disjoint ρ {a, b})
    (hρe : ρ ∪ {a, b} ∈ K) :
    (link (stellarSubdivision K {a, b} w) (insert w ρ)).hPolynomial (n - #(insert w ρ)) =
      (1 + Polynomial.X) * (link K (ρ ∪ {a, b})).hPolynomial (n - #ρ - 2) := by
  have hwρ : w ∉ ρ := fun h => notMem_of_singleton_notMem hw hρe (mem_union_left _ h)
  have hσ : insert w ρ ∈ stellarSubdivision K {a, b} w :=
    (insert_mem_stellarSubdivision_iff hwρ).2 ⟨fun h =>
      disjoint_left.1 hρ (h (mem_insert_self _ _)) (mem_insert_self _ _), hρe⟩
  rw [hPolynomial_link_stellarSubdivision hK hn hab he hw (.inr hσ),
    sum_linkTerm_eq_zero hK hw (mem_insert_self w _), zero_add]
  · refine sum_link_edge hK hn hab he hρ hρe (1 + Polynomial.X) _ fun μ hμ hμK => ?_
    obtain ⟨h1, h2, h3, h4, h5, c1, c2, c3, c4, h6⟩ := card_facts hn hab hw hμ hμK
    rw [disjoint_insert_right, disjoint_singleton_right] at hρ
    have h7 : ¬insert w ρ ⊆ insert a (insert b μ) := fun h => by
      simpa [h3, h4, h5] using h (mem_insert_self w ρ)
    simp only [linkTerm, h7, ite_false, insert_subset_insert_iff hwρ,
      subset_insert_iff_of_notMem hρ.1, subset_insert_iff_of_notMem hρ.2, c1, c2, c3,
      card_insert_of_notMem hwρ]
    split_ifs with h
    · have h7 := card_le_card h
      rw [show #μ + 1 - (#ρ + 1) = #μ - #ρ by omega, show #μ + 2 - (#ρ + 1) = #μ - #ρ + 1 by omega,
        show n - (#μ + 1) = n - 2 - #μ + 1 by omega, show n - (#μ + 2) = n - 2 - #μ by omega]
      ring
    · ring

/-- The link of a face that contains the new vertex and one vertex of the edge is the link of a face
of `K`. -/
theorem hPolynomial_link_insert_insert (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n)
    (hab : a ≠ b) (he : {a, b} ∈ K) (hw : {w} ∉ K) (hρ : Disjoint ρ {a, b})
    (hρe : ρ ∪ {a, b} ∈ K) :
    (link (stellarSubdivision K {a, b} w) (insert w (insert a ρ))).hPolynomial
      (n - #(insert w (insert a ρ))) = (link K (ρ ∪ {a, b})).hPolynomial (n - #ρ - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, c1, c2, c3, c4, h6⟩ := card_facts hn hab hw hρ hρe
  have hwρ : w ∉ insert a ρ := by simp [h3, h4]
  have hσ : insert w (insert a ρ) ∈ stellarSubdivision K {a, b} w := by
    refine (insert_mem_stellarSubdivision_iff hwρ).2 ⟨fun h => ?_, ?_⟩
    · simpa [hab.symm, h2] using h (mem_insert_of_mem (mem_singleton_self b))
    · rwa [insert_union, insert_eq_of_mem (by simp)]
  rw [hPolynomial_link_stellarSubdivision hK hn hab he hw (.inr hσ),
    sum_linkTerm_eq_zero hK hw (mem_insert_self w _), zero_add]
  · refine (sum_link_edge hK hn hab he hρ hρe 1 _ fun μ hμ hμK => ?_).trans (one_mul _)
    obtain ⟨h1', h2', h3', -, -, c1', c2', c3', c4', h6'⟩ := card_facts hn hab hw hμ hμK
    have h7 : ¬insert w (insert a ρ) ⊆ insert a (insert b μ) := fun h => by
      simpa [h3', h4, h5] using h (mem_insert_self w _)
    have h8 : ¬insert a ρ ⊆ μ := fun h => h1' (h (mem_insert_self _ _))
    have h9 : ¬insert a ρ ⊆ insert b μ := fun h => by
      simpa [hab, h1'] using h (mem_insert_self _ _)
    simp only [linkTerm, h7, h8, h9, ite_false, insert_subset_insert_iff hwρ,
      insert_subset_insert_iff h1, c2, c2']
    split_ifs with h
    · rw [show #μ + 2 - (#ρ + 2) = #μ - #ρ by omega, show n - (#μ + 2) = n - 2 - #μ by omega]
      ring
    · ring

/-! ### Monotone γ-vectors -/

/-- The links of all faces of the complex `K` have nonnegative γ-vectors, and the γ-vector of the
link of a face is at most the γ-vector of the link of each smaller face. -/
def HasAntitoneGammaVectors (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ γ : Finset ι → ℕ → ℤ,
    (∀ σ, AugMem K σ → IsGammaVector (n - #σ) ((link K σ).hPolynomial (n - #σ)) (γ σ) ∧
      ∀ j, 0 ≤ γ σ j) ∧
    ∀ σ τ, σ ⊆ τ → AugMem K τ → ∀ j, γ τ j ≤ γ σ j

/-- Subdivisions of edges preserve complexes with monotone γ-vectors. -/
theorem HasAntitoneGammaVectors.stellarSubdivision (h : HasAntitoneGammaVectors K n)
    (hK : K.faces.Finite) (hn : ∀ τ ∈ K, #τ ≤ n) (hab : a ≠ b) (he : {a, b} ∈ K) (hw : {w} ∉ K) :
    HasAntitoneGammaVectors (stellarSubdivision K {a, b} w) n := by
  obtain ⟨γ, h1, h2⟩ := h
  set L := PreAbstractSimplicialComplex.stellarSubdivision K {a, b} w with hL
  -- the faces of the subdivision
  have hold : ∀ {σ}, AugMem L σ → w ∉ σ → AugMem K σ := fun hσ hwσ =>
    hσ.imp id fun hσ => ((mem_stellarSubdivision_iff_of_notMem hwσ).1 hσ).1
  have hnew : ∀ {σ}, AugMem L σ → w ∈ σ → ¬{a, b} ⊆ σ.erase w ∧ σ.erase w ∪ {a, b} ∈ K := by
    intro σ hσ hwσ
    have hσ' := hσ.resolve_left fun h => notMem_empty w (h ▸ hwσ)
    rw [← insert_erase hwσ] at hσ'
    exact (insert_mem_stellarSubdivision_iff (notMem_erase _ _)).1 hσ'
  classical
  let δ : Finset ι → ℕ → ℤ := fun σ j =>
    if w ∈ σ then γ (σ.erase w ∪ {a, b}) j
    else if Disjoint σ {a, b} ∧ σ ∪ {a, b} ∈ K then
      γ σ j + if j = 0 then 0 else γ (σ ∪ {a, b}) (j - 1)
    else γ σ j
  have hcard : ∀ {ρ : Finset ι}, Disjoint ρ {a, b} → #(ρ ∪ {a, b}) = #ρ + 2 := fun hρ => by
    rw [card_union_of_disjoint hρ, card_pair hab]
  refine ⟨δ, fun σ hσ => ?_, fun σ τ hστ hτ j => ?_⟩
  · by_cases hwσ : w ∈ σ
    · obtain ⟨h3, h4⟩ := hnew hσ hwσ
      have h5 := h1 _ (.inr h4)
      have h6 : δ σ = γ (σ.erase w ∪ {a, b}) := funext fun j => ite_eq_left hwσ
      rw [h6]
      refine ⟨?_, h5.2⟩
      -- a face that contains the vertex `x` of the edge `{x, y}`
      have key : ∀ x y, x ≠ y → ({x, y} : Finset ι) = {a, b} → x ∈ σ.erase w → y ∉ σ.erase w →
          IsGammaVector (n - #σ) ((link L σ).hPolynomial (n - #σ)) (γ (σ.erase w ∪ {a, b})) := by
        intro x y hxy hxyab hx hy
        have h7 : Disjoint ((σ.erase w).erase x) {x, y} := by
          rw [disjoint_insert_right, disjoint_singleton_right]
          exact ⟨notMem_erase _ _, fun h => hy (mem_of_mem_erase h)⟩
        have h8 : (σ.erase w).erase x ∪ {x, y} = σ.erase w ∪ {a, b} := by
          rw [← hxyab, union_insert, ← insert_union, insert_erase hx, union_insert,
            insert_eq_of_mem (mem_union_left _ hx)]
        have h9 := hPolynomial_link_insert_insert (w := w) hK hn hxy (hxyab ▸ he) hw h7 (h8 ▸ h4)
        have h10 : #(σ.erase w ∪ {a, b}) = #((σ.erase w).erase x) + 2 := by
          rw [← h8, card_union_of_disjoint h7, card_pair hxy]
        rw [insert_erase hx, insert_erase hwσ, h8, hxyab, ← hL] at h9
        rw [h9, Nat.sub_sub, ← h10]
        convert h5.1 using 1
        have h11 : #σ = #((σ.erase w).erase x) + 2 := by
          rw [card_erase_of_mem hx, card_erase_of_mem hwσ]
          have := card_pos.2 ⟨x, hx⟩
          rw [card_erase_of_mem hwσ] at this
          omega
        omega
      by_cases ha : a ∈ σ.erase w <;> by_cases hb : b ∈ σ.erase w
      · exact absurd (insert_subset ha (singleton_subset_iff.2 hb)) h3
      · exact key a b hab rfl ha hb
      · exact key b a hab.symm (pair_comm _ _) hb ha
      · have h7 : Disjoint (σ.erase w) {a, b} := by
          rw [disjoint_insert_right, disjoint_singleton_right]
          exact ⟨ha, hb⟩
        have h8 := hPolynomial_link_insert (w := w) hK hn hab he hw h7 h4
        rw [insert_erase hwσ, Nat.sub_sub, ← hcard h7, ← hL] at h8
        have h9 := h5.1.one_add_X_mul
        have h10 := hn _ h4
        rw [hcard h7] at h9 h10
        rw [h8, hcard h7]
        convert h9 using 1
        have := card_erase_add_one hwσ
        omega
    · have hσK := hold hσ hwσ
      have h3 := h1 σ hσK
      by_cases hσe : Disjoint σ {a, b} ∧ σ ∪ {a, b} ∈ K
      · have h4 : δ σ = fun j => γ σ j + if j = 0 then 0 else γ (σ ∪ {a, b}) (j - 1) :=
          funext fun j => by simp only [δ, hwσ, hσe, ite_false, and_self, ite_true]
        have h5 := h1 _ (.inr hσe.2)
        have h6 := hn _ hσe.2
        rw [hcard hσe.1] at h5 h6
        rw [h4]
        refine ⟨?_, fun j => add_nonneg (h3.2 j) ?_⟩
        · rw [hL, hPolynomial_link_of_disjoint hK hn hab he hw hσ hσK hσe.1 hσe.2]
          refine h3.1.add ?_
          have h7 := h5.1.X_mul
          rw [← Nat.sub_sub] at h7
          rwa [Nat.sub_add_cancel (by omega)] at h7
        · split_ifs
          exacts [le_rfl, h5.2 _]
      · have h4 : δ σ = γ σ := funext fun j => by simp only [δ, hwσ, hσe, ite_false]
        rw [h4, hL, hPolynomial_link_of_notMem hK hn hab he hw hwσ hσ hσK hσe]
        exact h3
  · have hσ : AugMem L σ := hτ.mono hστ
    by_cases hwτ : w ∈ τ
    · obtain ⟨-, h4⟩ := hnew hτ hwτ
      have h5 : δ τ j = γ (τ.erase w ∪ {a, b}) j := ite_eq_left hwτ
      rw [h5]
      by_cases hwσ : w ∈ σ
      · have h6 : δ σ j = γ (σ.erase w ∪ {a, b}) j := ite_eq_left hwσ
        rw [h6]
        exact h2 _ _ (union_subset_union_left (erase_subset_erase _ hστ)) (.inr h4) j
      · have h6 : σ ⊆ τ.erase w ∪ {a, b} :=
          (subset_erase.2 ⟨hστ, hwσ⟩).trans subset_union_left
        have h7 := h2 _ _ h6 (.inr h4) j
        simp only [δ, hwσ, ite_false]
        split_ifs with h8 h9
        · linarith
        · linarith [(h1 _ (.inr h8.2)).2 (j - 1)]
        · exact h7
    · have hwσ : w ∉ σ := fun h => hwτ (hστ h)
      have h3 := h2 σ τ hστ (hold hτ hwτ) j
      simp only [δ, hwσ, hwτ, ite_false]
      by_cases hτe : Disjoint τ {a, b} ∧ τ ∪ {a, b} ∈ K
      · have hσe : Disjoint σ {a, b} ∧ σ ∪ {a, b} ∈ K :=
          ⟨disjoint_of_subset_left hστ hτe.1, mem_of_subset hτe.2 (union_subset_union_left hστ)
            ((insert_nonempty _ _).mono subset_union_right)⟩
        simp only [hσe, hτe, and_self, ite_true]
        have h4 := h2 _ _ (union_subset_union_left hστ) (.inr hτe.2) (j - 1)
        split_ifs <;> linarith
      · simp only [hτe, ite_false]
        split_ifs with h8 h9
        · linarith
        · linarith [(h1 _ (.inr h8.2)).2 (j - 1)]
        · exact h3

/-! ### Crosspolytopes -/

open Classical in
/-- The faces of the boundary complex of the crosspolytope, with the empty face. -/
private noncomputable def crossFaces (n : ℕ) : Finset (Finset (Fin n × Fin 2)) :=
  univ.filter (· ∈ crossPolytopeBoundary n)

private theorem mem_crossFaces_iff {s : Finset (Fin n × Fin 2)} :
    s ∈ crossFaces n ↔ s ∈ crossPolytopeBoundary n := by
  simp only [crossFaces, mem_filter, mem_univ, true_and]

private theorem mem_crossFaces {s : Finset (Fin n × Fin 2)} :
    s ∈ crossFaces n ↔ ∀ k, (k, 0) ∉ s ∨ (k, 1) ∉ s := by
  simp only [crossFaces, mem_filter, mem_univ, true_and, crossPolytopeBoundary, Set.mem_ofPred_eq,
    Fin.exists_fin_two]

private theorem card_le_of_mem_crossFaces {s : Finset (Fin n × Fin 2)} (hs : s ∈ crossFaces n) :
    #s ≤ n := by
  refine (card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_).trans_eq (card_fin n)
  rintro ⟨k, a⟩ ha ⟨k', b⟩ hb h
  obtain rfl : k = k' := h
  by_contra hab
  have h1 := mem_crossFaces.1 hs k
  have hab' : a ≠ b := fun h => hab (h ▸ rfl)
  fin_cases a <;> fin_cases b <;> simp_all

private theorem sum_crossFaces {s : Finset (Fin n × Fin 2)} (hs : s ∈ crossFaces n) :
    ∑ t ∈ crossFaces n, linkTerm n s t = (1 + Polynomial.X) ^ (n - #s) := by
  obtain ⟨m, hm⟩ : ∃ m, n - #s = m := ⟨_, rfl⟩
  have hsn := card_le_of_mem_crossFaces hs
  induction m generalizing s with
  | zero =>
    refine (Finset.sum_eq_single_of_mem s hs fun t ht hts => ite_eq_right fun h => hts
      (eq_of_subset_of_card_le h (by have := card_le_of_mem_crossFaces ht; omega)).symm).trans ?_
    simp [hm]
  | succ m ih =>
    -- a pair of opposite vertices outside `s`
    obtain ⟨k, hk⟩ : ∃ k, k ∉ s.image Prod.fst := by
      by_contra h
      push Not at h
      have h1 : #(s.image Prod.fst) = n := by
        rw [eq_univ_of_forall h, card_fin]
      have := card_image_le (s := s) (f := Prod.fst)
      omega
    have hks : ∀ x, (k, x) ∉ s := fun x h => hk (mem_image.2 ⟨_, h, rfl⟩)
    have hins : ∀ x, ∀ t ∈ crossFaces n, (k, 0) ∉ t → (k, 1) ∉ t →
        insert (k, x) t ∈ crossFaces n := by
      intro x t ht h0 h1
      rw [mem_crossFaces] at ht ⊢
      intro l
      by_cases hl : l = k
      · subst hl
        fin_cases x <;> simp [h0, h1]
      · simpa [hl] using ht l
    have hcard : ∀ x, #(insert (k, x) s) = #s + 1 := fun x => card_insert_of_notMem (hks x)
    have hterm : ∀ t ∈ crossFaces n, linkTerm n s t =
        Polynomial.X * linkTerm n (insert (k, 0) s) t +
          Polynomial.X * linkTerm n (insert (k, 1) s) t +
            if (k, 0) ∉ t ∧ (k, 1) ∉ t then linkTerm n s t else 0 := by
      intro t ht
      have h1 := mem_crossFaces.1 ht k
      simp only [linkTerm, insert_subset_iff, hcard]
      by_cases hst : s ⊆ t
      · by_cases h2 : (k, 0) ∈ t <;> by_cases h3 : (k, 1) ∈ t
        · tauto
        · have h4 := card_le_card (insert_subset h2 hst)
          rw [hcard] at h4
          simp only [h2, h3, hst, and_true, ite_true, ite_false, not_true,
            false_and, mul_zero, add_zero]
          rw [show #t - #s = #t - (#s + 1) + 1 by omega]
          ring
        · have h4 := card_le_card (insert_subset h3 hst)
          rw [hcard] at h4
          simp only [h2, h3, hst, and_true, and_false, ite_true, ite_false, not_true,
            mul_zero, add_zero, zero_add]
          rw [show #t - #s = #t - (#s + 1) + 1 by omega]
          ring
        · simp [h2, h3, hst]
      · simp [hst]
    have hrest : ∑ t ∈ crossFaces n, (if (k, 0) ∉ t ∧ (k, 1) ∉ t then linkTerm n s t else 0) =
        (1 - Polynomial.X) * ∑ t ∈ crossFaces n, linkTerm n (insert (k, 0) s) t := by
      have hA : ∑ t ∈ crossFaces n, linkTerm n (insert (k, 0) s) t =
          ∑ t ∈ crossFaces n with (k, 0) ∈ t, linkTerm n (insert (k, 0) s) t := by
        refine (Finset.sum_filter_of_ne fun t _ h => ?_).symm
        by_contra h2
        exact h (ite_eq_right fun h3 => h2 (h3 (mem_insert_self _ _)))
      rw [← Finset.sum_filter, hA, Finset.mul_sum]
      · refine Finset.sum_nbij' (insert (k, 0)) (fun t => t.erase (k, 0)) (fun t ht => ?_)
          (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
        · obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨hins 0 t h1 h2 h3, mem_insert_self _ _⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 ht
          refine mem_filter.2 ⟨mem_crossFaces.2 fun l => ?_, notMem_erase _ _, fun h => ?_⟩
          · exact (mem_crossFaces.1 h1 l).imp (fun h h' => h (mem_of_mem_erase h'))
              fun h h' => h (mem_of_mem_erase h')
          · exact ((mem_crossFaces.1 h1 k).resolve_left fun h' => h' h2) (mem_of_mem_erase h)
        · exact erase_insert (mem_filter.1 ht).2.1
        · exact insert_erase (mem_filter.1 ht).2
        · obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
          have h4 := card_le_of_mem_crossFaces (hins 0 t h1 h2 h3)
          rw [card_insert_of_notMem h2] at h4
          simp only [linkTerm, insert_subset_insert_iff (hks 0), hcard, card_insert_of_notMem h2]
          split_ifs
          · rw [show #t + 1 - (#s + 1) = #t - #s by omega, show n - #t = n - (#t + 1) + 1 by omega]
            ring
          · ring
    have hih : ∀ x, ∑ t ∈ crossFaces n, linkTerm n (insert (k, x) s) t =
        (1 + Polynomial.X) ^ m := fun x => by
      have h1 := hins x s hs (hks 0) (hks 1)
      have h2 := card_le_of_mem_crossFaces h1
      have h3 : n - #(insert (k, x) s) = m := by
        rw [hcard]
        omega
      rw [ih h1 h3 h2, h3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, hrest,
      ← Finset.mul_sum, ← Finset.mul_sum, hih, hih, hm]
    ring

theorem IsCrossPolytopeBoundary.finite_faces (hK : IsCrossPolytopeBoundary K n) :
    K.faces.Finite := by
  obtain ⟨f, -, h⟩ := hK
  refine (Set.toFinite (Set.range fun s : Finset (Fin n × Fin 2) => s.image f)).subset ?_
  intro σ hσ
  obtain ⟨-, s, -, hs⟩ := (h σ).1 hσ
  exact ⟨s, hs⟩

theorem IsCrossPolytopeBoundary.card_le (hK : IsCrossPolytopeBoundary K n) : ∀ τ ∈ K, #τ ≤ n := by
  obtain ⟨f, -, h⟩ := hK
  intro τ hτ
  obtain ⟨-, s, hs, rfl⟩ := (h τ).1 hτ
  refine card_image_le.trans (card_le_of_mem_crossFaces ?_)
  exact mem_crossFaces_iff.2 hs

/-- The h-polynomials of the links of the faces of a crosspolytope are the powers of `1 + X`. -/
theorem IsCrossPolytopeBoundary.hPolynomial_link (hK : IsCrossPolytopeBoundary K n)
    (hσ : AugMem K σ) : (link K σ).hPolynomial (n - #σ) = (1 + Polynomial.X) ^ (n - #σ) := by
  have hfin := hK.finite_faces
  have hcard := hK.card_le
  obtain ⟨f, hf, h⟩ := hK
  have haug : ∀ τ, AugMem K τ ↔ ∃ s ∈ crossFaces n, s.image f = τ := by
    intro τ
    rw [AugMem, h]
    simp only [mem_crossFaces_iff]
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · exact ⟨∅, fun k => ⟨0, notMem_empty _⟩, image_empty _⟩
      · exact h
    · exact fun h => τ.eq_empty_or_nonempty.imp id fun hne => ⟨hne, h⟩
  obtain ⟨s, hs, rfl⟩ := (haug σ).1 hσ
  have hset : augFaceFinset hfin = (crossFaces n).image (·.image f) := by
    ext τ
    rw [mem_augFaceFinset_iff_augMem, haug, mem_image]
  rw [hPolynomial_link_eq_sum hfin hcard hσ, hset,
    Finset.sum_image fun _ _ _ _ h => image_injective hf h, card_image_of_injective _ hf,
    ← sum_crossFaces hs]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [linkTerm, image_subset_image_iff hf, card_image_of_injective _ hf]

theorem IsCrossPolytopeBoundary.hasAntitoneGammaVectors (hK : IsCrossPolytopeBoundary K n) :
    HasAntitoneGammaVectors K n := by
  refine ⟨fun _ j => if j = 0 then 1 else 0, fun σ hσ => ⟨?_, fun j => ?_⟩,
    fun _ _ _ _ _ => le_rfl⟩
  · rw [hK.hPolynomial_link hσ]
    exact IsGammaVector.one_add_X_pow _
  · dsimp only
    split_ifs <;> norm_num

/-- The octahedral sphere, a complex on the natural numbers, is the boundary complex of a
crosspolytope. -/
theorem isCrossPolytopeBoundary_octahedralSphere (n : ℕ) :
    IsCrossPolytopeBoundary (octahedralSphere n) n := by
  have hf : Function.Injective fun p : Fin n × Fin 2 => 2 * p.1.1 + p.2.1 := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have h' : 2 * i.1 + x.1 = 2 * j.1 + y.1 := h
    have hx := x.2
    have hy := y.2
    have h1 : i.1 = j.1 := by omega
    have h2 : x.1 = y.1 := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  refine ⟨_, hf, fun σ => ?_⟩
  rw [mem_octahedralSphere]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · refine ⟨univ.filter fun p => 2 * p.1.1 + p.2.1 ∈ σ, fun k => ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have h3 := h2 _ (mem_filter.1 (hcon 0)).2 _ (mem_filter.1 (hcon 1)).2
        (by simp only [Fin.val_zero, Fin.val_one]; omega)
      simp at h3
    · ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ hp, fun hx => ?_⟩
      have h3 := h1 x hx
      have h4 : 2 * (x / 2) + x % 2 = x := by omega
      exact ⟨(⟨x / 2, by omega⟩, ⟨x % 2, by omega⟩), by simpa only [h4] using hx, h4⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨⟨i, a⟩, -, rfl⟩ := mem_image.1 hx
      have h1 := i.2
      have h2 := a.2
      dsimp only
      omega
    · obtain ⟨⟨i, a⟩, ha, rfl⟩ := mem_image.1 hx
      obtain ⟨⟨j, b⟩, hb, rfl⟩ := mem_image.1 hy
      have h1 := a.2
      have h2 := b.2
      dsimp only at hxy ⊢
      obtain rfl : i = j := Fin.ext (by omega)
      have h3 := mem_crossFaces.1 (mem_crossFaces_iff.2 hs) i
      have h4 : a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
      rcases h4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (h3.elim (fun h => h ha) fun h => h hb).elim
      · exact (h3.elim (fun h => h hb) fun h => h ha).elim

/-! ### Subdivisions of crosspolytopes -/

/-- **The γ-vectors of the links in a subdivision of a crosspolytope.** Let `L` arise from the
boundary complex of the `n`-dimensional crosspolytope by successive subdivisions of edges. Then the
links of all faces of `L` have nonnegative γ-vectors, and for faces `σ ⊆ τ`, where `σ` may be empty,
the γ-vector of the link of `τ` is at most that of the link of `σ`. -/
theorem exists_isGammaVector_link_antitone {L : PreAbstractSimplicialComplex ι}
    (hK : IsCrossPolytopeBoundary K n) (hL : Relation.ReflTransGen IsEdgeSubdivision K L) :
    HasAntitoneGammaVectors L n := by
  have key : L.faces.Finite ∧ (∀ τ ∈ L, #τ ≤ n) ∧ HasAntitoneGammaVectors L n := by
    induction hL with
    | refl => exact ⟨hK.finite_faces, hK.card_le, hK.hasAntitoneGammaVectors⟩
    | tail _ h ih =>
      obtain ⟨a, b, w, hab, he, hw, rfl⟩ := h
      exact ⟨finite_faces_stellarSubdivision ih.1, card_le_of_mem_stellarSubdivision ih.2.1,
        ih.2.2.stellarSubdivision ih.1 ih.2.1 hab he hw⟩
  exact key.2.2

/-- **The link conjecture for subdivisions of crosspolytopes.** Let `L` arise from the boundary
complex of the `n`-dimensional crosspolytope by successive subdivisions of edges, and let `v` be a
vertex of `L`. Then the γ-vector `γ'` of the link of `v` and the γ-vector `γ` of `L` satisfy
`0 ≤ γ' ≤ γ`. The γ-vectors are unique by `TopComb.LinkInequalities.IsGammaVector.eq`. This is
Proposition 1.4 in M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem exists_isGammaVector_link_le {L : PreAbstractSimplicialComplex ι}
    (hK : IsCrossPolytopeBoundary K n) (hL : Relation.ReflTransGen IsEdgeSubdivision K L) {v : ι}
    (hv : {v} ∈ L) :
    ∃ γ γ' : ℕ → ℤ, IsGammaVector n (L.hPolynomial n) γ ∧
      IsGammaVector (n - 1) ((link L {v}).hPolynomial (n - 1)) γ' ∧
        ∀ j, 0 ≤ γ' j ∧ γ' j ≤ γ j := by
  obtain ⟨γ, h1, h2⟩ := exists_isGammaVector_link_antitone hK hL
  have h3 := h1 ∅ (.inl rfl)
  have h4 := h1 {v} (.inr hv)
  refine ⟨γ ∅, γ {v}, by simpa using h3.1, h4.1, fun j => ⟨h4.2 j, ?_⟩⟩
  exact h2 _ _ (empty_subset _) (.inr hv) j

end Links

end TopComb.LinkInequalities
