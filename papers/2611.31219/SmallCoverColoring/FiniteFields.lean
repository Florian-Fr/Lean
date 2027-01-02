module

public import SmallCoverColoring.MainTheorem
public import TopComb.QuasitoricManifolds.FieldBuchstaberNumbers

/-!
# Characteristic maps over finite fields

This file contains Corollary 7 and Theorem 8 of arXiv:2611.31219, and the consequences of
Corollary 7 about different fields and about the mod `p` Buchstaber invariants.

The field with `q` elements is an arbitrary finite field `F`, and `q = Nat.card F`.

## Main results

* `SmallCoverColoring.projectiveNumber`: the number `N_q(n) = (qⁿ - 1) / (q - 1)`.
* `SmallCoverColoring.corollary_7`, `SmallCoverColoring.corollary_7_max`: Corollary 7.
* `SmallCoverColoring.corollary_7_separation`: a polytope with a characteristic map over one field
  and none over a smaller field.
* `SmallCoverColoring.corollary_7_buchstaber`: the mod `p` Buchstaber invariants.
* `SmallCoverColoring.theorem_8`, `SmallCoverColoring.theorem_8_smallCover`: Theorem 8.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes TopComb.Polytope TopComb.QuasitoricManifolds
open scoped LinearAlgebra.Projectivization

namespace SmallCoverColoring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The number of points of the projective space** of dimension `n - 1` over the field with `q`
elements, `N_q(n) = (qⁿ - 1) / (q - 1)`. -/
def projectiveNumber (q n : ℕ) : ℕ := (q ^ n - 1) / (q - 1)

theorem projectiveNumber_two (n : ℕ) : projectiveNumber 2 n = 2 ^ n - 1 := by
  simp [projectiveNumber]

theorem projectiveNumber_eq_sum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    projectiveNumber q n = ∑ i ∈ Finset.range n, q ^ i :=
  (Nat.geomSum_eq hq n).symm

/-- The numbers `N_q(n)` increase with `q`. -/
theorem projectiveNumber_lt {q r n : ℕ} (hr : 2 ≤ r) (hrq : r < q) (hn : 2 ≤ n) :
    projectiveNumber r n < projectiveNumber q n := by
  rw [projectiveNumber_eq_sum hr, projectiveNumber_eq_sum (hr.trans hrq.le)]
  refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hrq.le i)
    ⟨1, Finset.mem_range.2 (by omega), by simpa using hrq⟩

/-- For `n ≥ 2` there are more than `n` points. -/
theorem lt_projectiveNumber {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) : n < projectiveNumber q n := by
  rw [projectiveNumber_eq_sum hq]
  calc n = ∑ _i ∈ Finset.range n, 1 := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => Nat.one_le_pow _ _ (by omega))
      ⟨1, Finset.mem_range.2 (by omega), by rw [pow_one]; exact hq⟩

variable {F : Type*} [Field F] [Finite F]

theorem two_le_card (F : Type*) [Field F] [Finite F] : 2 ≤ Nat.card F :=
  Finite.one_lt_card

theorem card_projectivization (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card (ℙ F (Fin n → F)) = projectiveNumber (Nat.card F) n := by
  rw [Projectivization.card'' F, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin, projectiveNumber]

/-- Representatives of the points of the projective space: a spanning set of `N_q(n)` vectors that
are pairwise linearly independent. -/
theorem exists_representatives (F : Type*) [Field F] [Finite F] (n : ℕ) :
    ∃ Y : Finset (Fin n → F), Y.card = projectiveNumber (Nat.card F) n ∧
      Submodule.span F (Y : Set (Fin n → F)) = ⊤ ∧ 0 ∉ Y ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → LinearIndependent F ![x, y] := by
  classical
  have := Fintype.ofFinite (ℙ F (Fin n → F))
  have hinj : Function.Injective fun x : ℙ F (Fin n → F) => x.rep := fun x y h => by
    rw [← x.mk_rep, ← y.mk_rep]
    congr 1
  refine ⟨Finset.univ.image fun x : ℙ F (Fin n → F) => x.rep, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      card_projectivization]
  · refine top_le_iff.1 fun x _ => ?_
    by_cases hx : x = 0
    · rw [hx]
      exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F x hx
      have h1 : x = a⁻¹ • (Projectivization.mk F x hx).rep := by rw [← ha, inv_smul_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun x => x.rep_ne_zero
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact Projectivization.linearIndependent_pair_iff_ne.2 fun h => hxy (h ▸ rfl)

/-- **Theorem 8 of arXiv:2611.31219.** Let `Q` be a simple polytope of dimension `n` with
`χ(Q) = k`, and let `F` be the field with `q` elements, where `k ≤ N_q(n)`. Then there is a simple
polytope `P` of dimension `n`, obtained from `Q` by truncations of faces of codimension at least
`3`, with a characteristic map over `F` and `χ(P) = k`. The original facets induce in `P` the same
intersection graph as in `Q`. -/
theorem theorem_8 {n k : ℕ} {Q : Set E} (hQ : IsPolytope Q) (hs : IsSimple Q)
    (hd : affineDim Q = n) (hχ : (facetIntersectionGraph Q).chromaticNumber = k)
    (hk : k ≤ projectiveNumber (Nat.card F) n) :
    ∃ P : Set E, ReflTransGen (TruncationStep 3) Q P ∧ IsPolytope P ∧ IsSimple P ∧
      affineDim P = n ∧ (∃ Λ : Set E → Fin n → F, IsNonsingularLabelling F P Λ) ∧
      (facetIntersectionGraph P).chromaticNumber = k ∧ PreservesFacetIntersections Q P := by
  obtain ⟨Y, hYc, hYs, hY0, hY2⟩ := exists_representatives F n
  obtain ⟨P, Λ, h1, h2, h3, h4, h5, h6, -, h8⟩ := exists_truncationSteps_chromaticNumber_eq hYs hY2
    hY0 le_rfl (fun _ _ _ _ h => h) hQ hs (by rw [hd, Module.finrank_fin_fun]) hχ (hYc ▸ hk)
  exact ⟨P, h1, h2, h3, h4.trans hd, ⟨Λ, h6⟩, h8, h5⟩

/-- **The case `q = 2` of Theorem 8 of arXiv:2611.31219.** Every simple polytope `Q` of dimension
`n ≥ 1` with `χ(Q) ≤ 2ⁿ - 1` has a refinement with the same chromatic number that is the orbit space
of a small cover. -/
theorem theorem_8_smallCover {n k : ℕ} (hn : 1 ≤ n) {Q : Set E} (hQ : IsPolytope Q)
    (hs : IsSimple Q) (hd : affineDim Q = n)
    (hχ : (facetIntersectionGraph Q).chromaticNumber = k) (hk : k ≤ 2 ^ n - 1) :
    ∃ P : Set E, ReflTransGen (TruncationStep 3) Q P ∧ IsPolytope P ∧ IsSimple P ∧
      affineDim P = n ∧ (∃ Λ : Set E → Fin n → ZMod 2, IsNonsingularLabelling (ZMod 2) P Λ ∧
        HasSmallCover P Λ) ∧
      (facetIntersectionGraph P).chromaticNumber = k ∧ PreservesFacetIntersections Q P := by
  obtain ⟨P, h1, h2, h3, h4, ⟨Λ, h5⟩, h6⟩ :=
    theorem_8 (F := ZMod 2) hQ hs hd hχ (by rwa [Nat.card_zmod, projectiveNumber_two])
  exact ⟨P, h1, h2, h3, h4, ⟨Λ, h5, h5.hasSmallCover hn h2 h3 h4⟩, h6⟩

omit [FiniteDimensional ℝ E] in
/-- The chromatic number of a polytope of dimension `n` with a characteristic map over the field
with `q` elements is at most `N_q(n)`. -/
theorem chromaticNumber_le_projectiveNumber {n : ℕ} {P : Set E} (hP : IsPolytope P)
    {Λ : Set E → Fin n → F} (hΛ : IsNonsingularLabelling F P Λ) :
    (facetIntersectionGraph P).chromaticNumber ≤ projectiveNumber (Nat.card F) n :=
  card_projectivization F n ▸ hΛ.chromaticNumber_le_projectivization hP

/-- The chromatic numbers of the simple polytopes of dimension `n` with a characteristic map over
the field `F`. -/
def chromaticNumbers (F : Type*) [Field F] (n : ℕ) : Set ℕ∞ :=
  {c | ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧
    (∃ Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → F, IsNonsingularLabelling F P Λ) ∧
      (facetIntersectionGraph P).chromaticNumber = c}

/-- **Corollary 7 of arXiv:2611.31219.** For every finite field with `q` elements and `n ≥ 4`, the
chromatic numbers of the simple polytopes of dimension `n` with a characteristic map over this field
are exactly the integers between `n` and `N_q(n)`. -/
theorem corollary_7 (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 4 ≤ n) :
    chromaticNumbers F n =
      {c : ℕ∞ | ∃ k : ℕ, c = k ∧ n ≤ k ∧ k ≤ projectiveNumber (Nat.card F) n} := by
  ext c
  constructor
  · rintro ⟨P, hP, hs, hd, ⟨Λ, hΛ⟩, rfl⟩
    have h1 := chromaticNumber_le_projectiveNumber hP hΛ
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
    have h2 := affineDim_le_chromaticNumber hP hs
    rw [← hk] at h1 h2
    rw [hd] at h2
    exact ⟨k, hk.symm, by exact_mod_cast h2, by exact_mod_cast h1⟩
  · rintro ⟨k, rfl, h1, h2⟩
    obtain ⟨Q, hQ, hs, hd, hχ⟩ := exists_isSimple_chromaticNumber_eq hn h1
    obtain ⟨P, -, hP, hsP, hdP, hΛ, hχP, -⟩ := theorem_8 (F := F) hQ hs hd hχ h2
    exact ⟨P, hP, hsP, hdP, hΛ, hχP⟩

/-- **Corollary 7 of arXiv:2611.31219, the maximum.** The largest chromatic number of a simple
polytope of dimension `n ≥ 4` with a characteristic map over the field with `q` elements is
`N_q(n)`. -/
theorem corollary_7_max (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest (chromaticNumbers F n) (projectiveNumber (Nat.card F) n) := by
  rw [corollary_7 F hn]
  refine ⟨⟨_, rfl, (lt_projectiveNumber (two_le_card F) (by omega)).le, le_rfl⟩, ?_⟩
  rintro _ ⟨k, rfl, -, h⟩
  exact_mod_cast h

/-- **Different fields**, after Corollary 7 of arXiv:2611.31219. For every `n ≥ 4` and finite fields
`F` and `F'` with `q > r` elements there is a simple polytope of dimension `n` with a characteristic
map over `F` and none over `F'`. -/
theorem corollary_7_separation (F F' : Type*) [Field F] [Finite F] [Field F'] [Finite F']
    (h : Nat.card F' < Nat.card F) {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧
      (∃ Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → F, IsNonsingularLabelling F P Λ) ∧
      (¬ ∃ Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → F', IsNonsingularLabelling F' P Λ) ∧
      (facetIntersectionGraph P).chromaticNumber = projectiveNumber (Nat.card F) n := by
  obtain ⟨P, hP, hs, hd, hΛ, hχ⟩ := (corollary_7_max F hn).1
  refine ⟨P, hP, hs, hd, hΛ, ?_, hχ⟩
  rintro ⟨Λ, hΛ'⟩
  have h1 := chromaticNumber_le_projectiveNumber hP hΛ'
  rw [hχ] at h1
  exact (projectiveNumber_lt (n := n) (two_le_card F') h (by omega)).not_ge (by exact_mod_cast h1)

/-- **The mod `p` Buchstaber invariants**, after Corollary 7 of arXiv:2611.31219. For primes `p > r`
and `n ≥ 4` there is a simple polytope `P` of dimension `n` with `m` facets such that the complex
`K` of its facets, the boundary complex of the dual simplicial polytope, satisfies
`s_p(K) = m - n > s_r(K)`. -/
theorem corollary_7_buchstaber {p r : ℕ} [Fact p.Prime] [Fact r.Prime] (hpr : r < p) {n : ℕ}
    (hn : 4 ≤ n) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (_ : Fintype {G // IsFacet P G}), IsPolytope P ∧
      IsSimple P ∧ affineDim P = n ∧
      fieldBuchstaberNumber (ZMod p) (facetComplex P) = Fintype.card {G // IsFacet P G} - n ∧
      fieldBuchstaberNumber (ZMod r) (facetComplex P) < Fintype.card {G // IsFacet P G} - n := by
  obtain ⟨P, hP, hs, hd, hΛ, hΛ', hχ⟩ := corollary_7_separation (ZMod p) (ZMod r)
    (by rwa [Nat.card_zmod, Nat.card_zmod]) hn
  have : Finite {G // IsFacet P G} := finite_facets hP
  let inst := Fintype.ofFinite {G // IsFacet P G}
  have h1 := (universalRank_facetComplex_eq_iff (F := ZMod p) hP hs hd (by omega)).2.2 hΛ
  obtain ⟨h2, h3⟩ := universalRank_facetComplex_eq_iff (F := ZMod r) hP hs hd (by omega)
  have h4 : universalRank (ZMod r) (facetComplex P) ≠ n := fun h => hΛ' (h3.1 h)
  -- there are more than `n` facets
  have h5 : n < Fintype.card {G // IsFacet P G} := by
    have h6 : (facetIntersectionGraph P).chromaticNumber ≤ Fintype.card {G // IsFacet P G} :=
      (facetIntersectionGraph P).colorable_of_fintype.chromaticNumber_le
    rw [hχ] at h6
    exact (lt_projectiveNumber (two_le_card (ZMod p)) (by omega)).trans_le (by exact_mod_cast h6)
  refine ⟨P, inst, hP, hs, hd, by rw [fieldBuchstaberNumber, h1], ?_⟩
  rw [fieldBuchstaberNumber]
  omega

end SmallCoverColoring
