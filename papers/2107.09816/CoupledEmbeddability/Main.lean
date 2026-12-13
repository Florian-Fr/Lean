module

public import TopComb.Coupled.TestMap
public import TopComb.Coupled.Coindex

@[expose] public section

/-!
# Coupled nonembeddability from triangulations

The results of Section 4 of arXiv:2107.09816: mixed-character zero theorems,
deleted-join test maps, nonface-coloring obstructions, and embedding-space coindex.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding TopComb.Coupled

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Lemma 4.2 of arXiv:2107.09816, with target blocks ordered as
`V₋₋`, `V₋₊`, `V₊₋`. -/
alias lemma_4_2 := TopComb.ramos_mixed

/-- The full simplex has no nonfaces, so its nonface Kneser graph needs no colors. -/
private theorem full_kneser_colorable (N : ℕ) :
    (kneserGraph (Cx.full N).nonfaces).Colorable 0 :=
  (familyColorable_two_iff (F := (Cx.full N).nonfaces)
    fun h => Finset.not_nonempty_empty h.1).mp
    ((familyColorable_zero_iff (by decide)).mpr
      (Set.eq_empty_iff_forall_notMem.mpr fun _ hs => hs.2 hs.1))

/-- Lemma 4.3 of arXiv:2107.09816: a coupled almost-embedding of two simplices gives
a zero-free map with the three indicated characters. -/
theorem lemma_4_3 {m n d : ℕ} (f : C((Cx.full m).space × (Cx.full n).space, E d))
    (hf : IsCoupledAlmostEmbedding (Cx.full m) (Cx.full n) f) :
    ∃ T : C(Sphere m × Sphere n, E d × E 1 × E 1),
      (∀ x y, T (-x, y) = (-(T (x, y)).1, -(T (x, y)).2.1, (T (x, y)).2.2)) ∧
      (∀ x y, T (x, -y) = (-(T (x, y)).1, (T (x, y)).2.1, -(T (x, y)).2.2)) ∧
      ∀ z, T z ≠ 0 := by
  obtain ⟨T, h₁, h₂, hz⟩ := exists_rectangular_testMap (Cx.full m) (Cx.full n)
    (full_kneser_colorable m) (full_kneser_colorable n) f
  refine ⟨T, h₁, h₂, ?_⟩
  intro z hzero
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, he⟩ := hz z hzero
  exact hf x₁ x₂ y₁ y₂ hx hy he

/-- Corollary 4.4 of arXiv:2107.09816. The simplex dimensions are `m+1` and `n+1`. -/
theorem corollary_4_4 {m n : ℕ} (hbits : DisjointBits m n) :
    ¬ CoupledAlmostEmbeddable (Cx.full (m+1)) (Cx.full (n+1)) (m+n) := by
  apply not_coupledAlmostEmbeddable_of_coloring _ _
    (full_kneser_colorable (m+1)) (full_kneser_colorable (n+1))
    (by omega) (by omega) (by omega)
  simpa only [Nat.zero_add, Nat.add_sub_cancel] using hbits

/-- Proposition 4.5 of arXiv:2107.09816, for a compact Hausdorff source. -/
alias proposition_4_5 := TopComb.Coupled.coindexGE_emb_of_coupled

/-- The almost-embedding form following Proposition 4.5 of arXiv:2107.09816. -/
alias proposition_4_5_almost := TopComb.Coupled.coindexGE_aemb_of_coupled

/-- Lemma 4.6 of arXiv:2107.09816, in the stronger form allowing any proper coloring. -/
theorem lemma_4_6_coloring {N c : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) :
    ∃ Ψ : C(↥(J 2 N), E (c+1)), (∀ z, Ψ (deletedJoinSwap z) = -Ψ z) ∧
      ∀ z, Ψ z = 0 → tw z.val 0 = 1/2 ∧ tw z.val 1 = 1/2 ∧
        (2 : ℝ) • z.val 0 ∈ K.space ∧ (2 : ℝ) • z.val 1 ∈ K.space :=
  exists_constraint_map K hc

/-- Lemma 4.6 of arXiv:2107.09816, with the chromatic number of the nonface graph. -/
theorem lemma_4_6 {N c : ℕ} (K : Cx N)
    (hχ : (kneserGraph K.nonfaces).chromaticNumber = c) :
    ∃ Ψ : C(↥(J 2 N), E (c+1)), (∀ z, Ψ (deletedJoinSwap z) = -Ψ z) ∧
      ∀ z, Ψ z = 0 → tw z.val 0 = 1/2 ∧ tw z.val 1 = 1/2 ∧
        (2 : ℝ) • z.val 0 ∈ K.space ∧ (2 : ℝ) • z.val 1 ∈ K.space :=
  lemma_4_6_coloring K (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ.le)

/-- Theorem 4.7 of arXiv:2107.09816 with arbitrary proper colorings. The equations for
`p` and `q` express the paper's nonnegative dimension differences. -/
theorem theorem_4_7_coloring {N M c₁ c₂ p q : ℕ} (K : Cx N) (L : Cx M)
    (hc₁ : (kneserGraph K.nonfaces).Colorable c₁)
    (hc₂ : (kneserGraph L.nonfaces).Colorable c₂)
    (hp : N = p+c₁+1) (hq : M = q+c₂+1) (hbits : DisjointBits p q) :
    ¬ CoupledAlmostEmbeddable K L (p+q) := by
  apply not_coupledAlmostEmbeddable_of_coloring K L hc₁ hc₂
    (by omega) (by omega) (by omega)
  have hp' : N-(c₁+1) = p := by omega
  have hq' : M-(c₂+1) = q := by omega
  simpa only [hp', hq'] using hbits

/-- Theorem 4.7 of arXiv:2107.09816. A complex `Cx N` has `N+1` ground-set vertices. -/
theorem theorem_4_7 {N M c₁ c₂ p q : ℕ} (K : Cx N) (L : Cx M)
    (hχ₁ : (kneserGraph K.nonfaces).chromaticNumber = c₁)
    (hχ₂ : (kneserGraph L.nonfaces).chromaticNumber = c₂)
    (hp : N = p+c₁+1) (hq : M = q+c₂+1) (hbits : DisjointBits p q) :
    ¬ CoupledAlmostEmbeddable K L (p+q) :=
  theorem_4_7_coloring K L
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ₁.le)
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ₂.le) hp hq hbits

/-- Corollary 4.8 of arXiv:2107.09816 with any proper nonface coloring. -/
theorem corollary_4_8_coloring {N c m p : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) (hp : N = p+c+1)
    (hbits : DisjointBits m p) : ¬ CoupledAlmostEmbeddableSphere K m (m+p) :=
  not_coupledAlmostEmbeddableSphere K hc hp hbits

/-- Corollary 4.8 of arXiv:2107.09816, with disjoint faces in the complex and distinct
points on the sphere. -/
theorem corollary_4_8 {N c m p : ℕ} (K : Cx N)
    (hχ : (kneserGraph K.nonfaces).chromaticNumber = c) (hp : N = p+c+1)
    (hbits : DisjointBits m p) : ¬ CoupledAlmostEmbeddableSphere K m (m+p) :=
  corollary_4_8_coloring K
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ.le) hp hbits

end CoupledEmbeddability
