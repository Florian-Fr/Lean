module

public import TopComb.Polytopes.FewVertices

/-!
# The number of combinatorial types with two vertices more than the dimension

* `TopComb.Polytopes.CombinatorialTypes d n`: the combinatorial types of the polytopes of dimension
  `d` with `n` vertices, as equivalence classes of polytopes in `ℝ ^ d`.
* `TopComb.Polytopes.natCard_combinatorialTypes`: **there are `⌊d ^ 2 / 4⌋` combinatorial types of
  polytopes of dimension `d` with `d + 2` vertices.**
* `TopComb.Polytopes.ncard_simplicial_combinatorialTypes`: **`⌊d / 2⌋` of them are simplicial.**

The types correspond to the pairs of numbers `a + 2 ≤ a + b + 2` with sum at most `d + 2`, the
numbers of the positive and of the negative elements in a Gale diagram.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 6.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope Module

namespace TopComb.Polytopes

/-! ### Combinatorial types -/

/-- The polytopes of dimension `d` with `n` vertices in `ℝ ^ d`. -/
def PolytopesWithVertices (d n : ℕ) : Type :=
  {P : Set (EuclideanSpace ℝ (Fin d)) //
    IsPolytope P ∧ affineDim P = d ∧ (P.extremePoints ℝ).ncard = n}

/-- Combinatorial equivalence of polytopes: their face lattices are isomorphic. -/
instance PolytopesWithVertices.setoid (d n : ℕ) : Setoid (PolytopesWithVertices d n) where
  r P Q := Nonempty (FaceLattice P.1 ≃o FaceLattice Q.1)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- **The combinatorial types** of the polytopes of dimension `d` with `n` vertices. -/
def CombinatorialTypes (d n : ℕ) : Type := Quotient (PolytopesWithVertices.setoid d n)

/-- The combinatorial type of a polytope. -/
def PolytopesWithVertices.type {d n : ℕ} (P : PolytopesWithVertices d n) :
    CombinatorialTypes d n := Quotient.mk _ P

theorem PolytopesWithVertices.type_eq_iff {d n : ℕ} {P Q : PolytopesWithVertices d n} :
    P.type = Q.type ↔ Nonempty (FaceLattice P.1 ≃o FaceLattice Q.1) := Quotient.eq

theorem PolytopesWithVertices.type_surjective {d n : ℕ} :
    Function.Surjective (type : PolytopesWithVertices d n → _) := Quotient.mk_surjective

/-- A combinatorial type is simplicial if its polytopes are. -/
theorem PolytopesWithVertices.isSimplicial_iff_of_type_eq {d n : ℕ}
    {P Q : PolytopesWithVertices d n} (h : P.type = Q.type) :
    IsSimplicial P.1 ↔ IsSimplicial Q.1 :=
  (type_eq_iff.1 h).elim (isSimplicial_iff_of_orderIso P.2.1 Q.2.1)

/-! ### Two vertices more than the dimension -/

/-- The pairs `(a, b)` with `2 a + b + 2 ≤ d`: they stand for `a + 2` positive and `a + b + 2`
negative numbers among `d + 2` numbers. -/
def signPairs (d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (d / 2)).sigma fun a => Finset.range (d - 1 - 2 * a)

theorem mem_signPairs {d : ℕ} {t : Σ _ : ℕ, ℕ} : t ∈ signPairs d ↔ 2 * t.1 + t.2 + 2 ≤ d := by
  rw [signPairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
  omega

theorem card_signPairs (d : ℕ) : (signPairs d).card = d ^ 2 / 4 := by
  have h1 : ∀ m, ∑ a ∈ Finset.range m, (2 * m - 1 - 2 * a) = m ^ 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun a _ =>
        show 2 * (m + 1) - 1 - 2 * (a + 1) = 2 * m - 1 - 2 * a by omega, ih]
      have : 2 * (m + 1) - 1 - 2 * 0 = 2 * m + 1 := by omega
      rw [this]
      ring
  have h2 : ∀ m, ∑ a ∈ Finset.range m, (2 * m + 1 - 1 - 2 * a) = m ^ 2 + m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun a _ =>
        show 2 * (m + 1) + 1 - 1 - 2 * (a + 1) = 2 * m + 1 - 1 - 2 * a by omega, ih]
      have : 2 * (m + 1) + 1 - 1 - 2 * 0 = 2 * m + 2 := by omega
      rw [this]
      ring
  rw [signPairs, Finset.card_sigma]
  simp only [Finset.card_range]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [show 2 * m / 2 = m by omega, h1, mul_pow]
    omega
  · rw [show (2 * m + 1) / 2 = m by omega, h2,
      show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]
    omega

/-- The polytope `P` has a Gale diagram that consists of real numbers with `p` positive and `q`
negative elements. -/
def HasSignNumbers {d : ℕ} (P : PolytopesWithVertices d (d + 2)) (p q : ℕ) : Prop :=
  ∃ (x : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (g : Fin (d + 2) → ℝ), ConvexIndependent ℝ x ∧
    convexHull ℝ (range x) = P.1 ∧ IsGaleDiagram x g ∧ {i | 0 < g i}.ncard = p ∧
      {i | g i < 0}.ncard = q

section

variable {d : ℕ} {P Q : PolytopesWithVertices d (d + 2)} {p q p' q' : ℕ}

theorem HasSignNumbers.symm (h : HasSignNumbers P p q) : HasSignNumbers P q p := by
  obtain ⟨x, g, hx, hxP, hg, hp, hq⟩ := h
  refine ⟨x, (LinearEquiv.neg ℝ).toLinearMap ∘ g, hx, hxP,
    (isGaleDiagram_comp_iff (LinearEquiv.neg ℝ).injective).2 hg, ?_, ?_⟩
  · simpa using hq
  · simpa using hp

theorem HasSignNumbers.type_eq_iff (h : HasSignNumbers P p q) (h' : HasSignNumbers Q p' q') :
    P.type = Q.type ↔ (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  obtain ⟨x, g, hx, hxP, hg, rfl, rfl⟩ := h
  obtain ⟨y, h, hy, hyQ, hh, rfl, rfl⟩ := h'
  rw [PolytopesWithVertices.type_eq_iff, ← nonempty_orderIso_iff_ncard_real hg hh hx hy rfl]
  rw [hxP, hyQ]

/-- The polytope is simplicial if and only if no number in the Gale diagram is zero. -/
theorem HasSignNumbers.isSimplicial_iff (h : HasSignNumbers P p q) (hp : 2 ≤ p) :
    IsSimplicial P.1 ↔ p + q = d + 2 := by
  obtain ⟨x, g, hx, hxP, hg, rfl, rfl⟩ := h
  obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (s := {i | 0 < g i}) (by omega)
  rw [← hxP, hg.isSimplicial_iff_real hx ⟨a, ne_of_gt ha⟩]
  have hdisj : Disjoint {i | 0 < g i} {i | g i < 0} :=
    disjoint_left.2 fun i (hi : 0 < g i) (hi' : g i < 0) => lt_asymm hi hi'
  have h1 : {i | 0 < g i} ∪ {i | g i < 0} = {i | g i ≠ 0} := by
    ext i
    exact ⟨fun h => h.elim (fun h : 0 < g i => h.ne') fun h : g i < 0 => h.ne,
      fun h => (lt_or_gt_of_ne h).symm⟩
  rw [← ncard_union_eq hdisj, h1]
  constructor
  · intro h
    rw [show {i | g i ≠ 0} = univ from eq_univ_of_forall h, ncard_univ, Nat.card_fin]
  · intro h i
    have h2 : {i | g i ≠ 0} = univ :=
      eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ, Nat.card_fin, h])
    exact h2.ge (mem_univ i)

theorem exists_hasSignNumbers (P : PolytopesWithVertices d (d + 2)) :
    ∃ t ∈ signPairs d, HasSignNumbers P (t.1 + 2) (t.1 + t.2 + 2) := by
  obtain ⟨P, hP, hd, hn⟩ := P
  obtain ⟨x, g, hx, hxP, hg, hp, hq⟩ := exists_real_isGaleDiagram hP (hn.trans (by rw [hd]))
  have hle : {i | 0 < g i}.ncard + {i | g i < 0}.ncard ≤ d + 2 := by
    rw [← ncard_union_eq (disjoint_left.2 fun i (hi : 0 < g i) (hi' : g i < 0) =>
      lt_asymm hi hi')]
    refine (ncard_le_ncard (subset_univ _)).trans ?_
    rw [ncard_univ, Nat.card_fin, hd]
  have h : HasSignNumbers ⟨P, hP, hd, hn⟩ {i | 0 < g i}.ncard {i | g i < 0}.ncard := by
    have hc : d + 2 = affineDim P + 2 := by rw [hd]
    refine ⟨x ∘ finCongr hc, g ∘ finCongr hc, hx.comp_embedding (finCongr hc).toEmbedding, ?_,
      hg.comp_equiv _, ?_, ?_⟩
    · rw [(finCongr hc).surjective.range_comp, hxP]
    · exact ncard_preimage_of_injective_subset_range (s := {i | 0 < g i}) (finCongr hc).injective
        (by rw [(finCongr hc).surjective.range_eq]; exact subset_univ _)
    · exact ncard_preimage_of_injective_subset_range (s := {i | g i < 0}) (finCongr hc).injective
        (by rw [(finCongr hc).surjective.range_eq]; exact subset_univ _)
  rcases le_total {i | 0 < g i}.ncard {i | g i < 0}.ncard with h1 | h1
  · refine ⟨⟨{i | 0 < g i}.ncard - 2, {i | g i < 0}.ncard - {i | 0 < g i}.ncard⟩,
      mem_signPairs.2 (by dsimp only; omega), ?_⟩
    convert h using 1 <;> dsimp only <;> omega
  · refine ⟨⟨{i | g i < 0}.ncard - 2, {i | 0 < g i}.ncard - {i | g i < 0}.ncard⟩,
      mem_signPairs.2 (by dsimp only; omega), ?_⟩
    convert h.symm using 1 <;> dsimp only <;> omega

private theorem ncard_fin_lt {n k : ℕ} (h : k ≤ n) : {i : Fin n | i.1 < k}.ncard = k := by
  rw [ncard_eq_toFinset_card', toFinset_ofPred]
  exact Fin.card_filter_val_lt.trans (min_eq_right h)

theorem exists_polytope_hasSignNumbers {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p + q ≤ d + 2) :
    ∃ P : PolytopesWithVertices d (d + 2), HasSignNumbers P p q := by
  let g : Fin (d + 2) → ℝ := fun i => if i.1 < p then 1 else if i.1 < p + q then -1 else 0
  have h1 : {i | 0 < g i} = {i | i.1 < p} := by
    ext i
    simp only [g, mem_ofPred_eq]
    by_cases h1 : i.1 < p <;> by_cases h2 : i.1 < p + q <;> simp [h1, h2]
  have h2 : {i | g i < 0} = {i | i.1 < p + q} \ {i | i.1 < p} := by
    ext i
    simp only [g, mem_ofPred_eq, mem_sdiff]
    by_cases h1 : i.1 < p <;> by_cases h2 : i.1 < p + q <;> simp [h1, h2]
  have h3 : {i | 0 < g i}.ncard = p := by rw [h1, ncard_fin_lt (by omega)]
  have h4 : {i | g i < 0}.ncard = q := by
    have h5 : {i : Fin (d + 2) | i.1 < p} ⊆ {i | i.1 < p + q} :=
      fun i (hi : i.1 < p) => show i.1 < p + q from hi.trans_le (Nat.le_add_right p q)
    rw [h2, ncard_sdiff h5, ncard_fin_lt h, ncard_fin_lt (by omega)]
    omega
  obtain ⟨x, hx, hs, hg⟩ := exists_convexIndependent_real (Fintype.card_fin _) (hp.trans h3.ge)
    (hq.trans h4.ge)
  obtain ⟨hinj, hext⟩ := convexIndependent_iff_extremePoints.1 hx
  refine ⟨⟨convexHull ℝ (range x), isPolytope_convexHull_range x, ?_, ?_⟩,
    x, g, hx, rfl, hg, h3, h4⟩
  · rw [affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull, hs,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  · rw [hext, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

end

/-- The combinatorial types with `d + 2` vertices correspond to the pairs in `signPairs d`; the
simplicial types correspond to the pairs `(a, b)` with `2 a + b + 2 = d`. -/
theorem exists_equiv_signPairs (d : ℕ) :
    ∃ e : signPairs d ≃ CombinatorialTypes d (d + 2),
      ∀ (t : signPairs d) (P : PolytopesWithVertices d (d + 2)), e t = P.type →
        (IsSimplicial P.1 ↔ 2 * t.1.1 + t.1.2 + 2 = d) := by
  have h1 : ∀ t : signPairs d, ∃ P : PolytopesWithVertices d (d + 2),
      HasSignNumbers P (t.1.1 + 2) (t.1.1 + t.1.2 + 2) := fun t => by
    have := mem_signPairs.1 t.2
    exact exists_polytope_hasSignNumbers (by omega) (by omega) (by omega)
  choose R hR using h1
  refine ⟨Equiv.ofBijective (fun t => (R t).type) ⟨fun t t' h => ?_, fun T => ?_⟩, fun t P h => ?_⟩
  · have h2 := ((hR t).type_eq_iff (hR t')).1 h
    refine Subtype.ext (Sigma.ext (by omega) (heq_of_eq (by omega)))
  · obtain ⟨P, rfl⟩ := PolytopesWithVertices.type_surjective T
    obtain ⟨t, ht, hP⟩ := exists_hasSignNumbers P
    exact ⟨⟨t, ht⟩, ((hR ⟨t, ht⟩).type_eq_iff hP).2 (.inl ⟨rfl, rfl⟩)⟩
  · rw [← PolytopesWithVertices.isSimplicial_iff_of_type_eq (P := R t) h,
      (hR t).isSimplicial_iff (by omega)]
    omega

/-- **The number of types** (G. M. Ziegler, *Lectures on Polytopes*, p. 171): there are
`⌊d ^ 2 / 4⌋` combinatorial types of polytopes of dimension `d` with `d + 2` vertices. -/
theorem natCard_combinatorialTypes (d : ℕ) :
    Nat.card (CombinatorialTypes d (d + 2)) = d ^ 2 / 4 := by
  obtain ⟨e, -⟩ := exists_equiv_signPairs d
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_signPairs]

/-- **The number of simplicial types** (G. M. Ziegler, *Lectures on Polytopes*, p. 171): of the
combinatorial types of polytopes of dimension `d` with `d + 2` vertices `⌊d / 2⌋` are simplicial. -/
theorem ncard_simplicial_combinatorialTypes (d : ℕ) :
    {T | ∃ P : PolytopesWithVertices d (d + 2), P.type = T ∧ IsSimplicial P.1}.ncard = d / 2 := by
  obtain ⟨e, he⟩ := exists_equiv_signPairs d
  have hmem : ∀ a : Fin (d / 2), (⟨a, d - 2 - 2 * a⟩ : Σ _ : ℕ, ℕ) ∈ signPairs d := fun a =>
    mem_signPairs.2 (by have := a.2; dsimp only; omega)
  have h1 : {T | ∃ P : PolytopesWithVertices d (d + 2), P.type = T ∧ IsSimplicial P.1} =
      range fun a : Fin (d / 2) => e ⟨_, hmem a⟩ := by
    ext T
    constructor
    · rintro ⟨P, rfl, hP⟩
      obtain ⟨t, ht⟩ := e.surjective P.type
      have h2 := (he t P ht).1 hP
      refine ⟨⟨t.1.1, by omega⟩, ?_⟩
      rw [← ht]
      refine congrArg e (Subtype.ext (Sigma.ext rfl (heq_of_eq ?_)))
      dsimp only
      omega
    · rintro ⟨a, rfl⟩
      obtain ⟨P, hP⟩ := PolytopesWithVertices.type_surjective (e ⟨_, hmem a⟩)
      refine ⟨P, hP, (he _ P hP.symm).2 ?_⟩
      have := a.2
      dsimp only
      omega
  have hinj : Function.Injective fun a : Fin (d / 2) => e ⟨_, hmem a⟩ := fun a b h => by
    have h2 := congrArg (fun t : signPairs d => t.1.1) (e.injective h)
    exact Fin.ext h2
  rw [h1, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

end TopComb.Polytopes
