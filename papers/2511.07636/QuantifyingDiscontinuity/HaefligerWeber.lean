module

public import QuantifyingDiscontinuity.Embedding
public import TopComb.HW.Statement
public import TopComb.HW.SBFinal

@[expose] public section

/-!
# Theorem 3.1 and Corollary 3.4: the simplicial Haefliger–Weber theorem

Theorem 3.1 of arXiv:2511.07636 (Haefliger, Weber; cited) for simplicial complexes, with
"linear embedding" read as PL embedding: a complex `K` of dimension `n` with `3(n+1) < 2d` PL
embeds in `ℝ^d` if and only if there is an odd map `Conf₂ |K| → S^{d-1}`. Corollary 3.4: if
there is no such embedding, every injection `|K| → ℝ^d` has `α(f) ≥ arccos(-1/d)`.

The direction from embeddings to odd maps is proved here for all `n` and `d`
(`theorem_3_1_easy`). The other direction is Weber's theorem, stated in the library as
`TopComb.HW.WeberStmt` (range `3n + 3 ≤ 2d`) and proved there as `TopComb.HW.weberStmt`, with
Step B by a single-ball argument. `theorem_3_1` and `corollary_3_4` are the results;
`theorem_3_1_of_weber` and `corollary_3_4_of_weber` show the dependence on Weber's theorem
alone.

A complex is `K : Cx N`, and `dim K ≤ n` is written `∀ τ ∈ K.faces, τ.card ≤ n + 1`.
-/

noncomputable section

open TopComb TopComb.HW
open scoped ENNReal

namespace QuantifyingDiscontinuity

/-- The direction of Theorem 3.1 of arXiv:2511.07636 from embeddings to odd maps, for complexes,
every `n` and every `d`: a PL embedding `|K| → ℝ^d` gives an odd map `Conf₂ |K| → S^{d-1}`. -/
theorem theorem_3_1_easy {N d : ℕ} (K : Cx N) (h : PLEmbeds K d) : OddSphereMap K.space d :=
  oddSphereMap_of_plEmbeds h

/-- Theorem 3.1 of arXiv:2511.07636 for simplicial complexes (PL embeddings), from Weber's
theorem `WeberStmt` as an explicit hypothesis. -/
theorem theorem_3_1_of_weber (hW : WeberStmt) {N n d : ℕ} (K : Cx N)
    (hK : ∀ τ ∈ K.faces, τ.card ≤ n + 1) (hd : 3 * (n + 1) < 2 * d) :
    PLEmbeds K d ↔ OddSphereMap K.space d :=
  plEmbeds_iff_oddSphereMap_of_weber hW K hK (by omega)

/-- Corollary 3.4 of arXiv:2511.07636 for simplicial complexes (PL embeddings), from Weber's
theorem `WeberStmt` as an explicit hypothesis, through Theorem 3.3. -/
theorem corollary_3_4_of_weber (hW : WeberStmt) {N n d : ℕ} (K : Cx N)
    (hK : ∀ τ ∈ K.faces, τ.card ≤ n + 1) (hd : 3 * (n + 1) < 2 * d) (hne : ¬ PLEmbeds K d)
    (f : K.space → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f) :
    ENNReal.ofReal (Real.arccos (-1 / (d : ℝ))) ≤ alpha f hf :=
  theorem_3_3 (fun hΦ => hne ((theorem_3_1_of_weber hW K hK hd).mpr hΦ)) f hf

/-- **Theorem 3.1** of arXiv:2511.07636 for simplicial complexes (PL embeddings): a complex of
dimension at most `n` with `3(n+1) < 2d` PL embeds in `ℝ^d` if and only if there is an odd map
`Conf₂ |K| → S^{d-1}`. -/
theorem theorem_3_1 {N n d : ℕ} (K : Cx N) (hK : ∀ τ ∈ K.faces, τ.card ≤ n + 1)
    (hd : 3 * (n + 1) < 2 * d) : PLEmbeds K d ↔ OddSphereMap K.space d :=
  theorem_3_1_of_weber weberStmt K hK hd

/-- **Corollary 3.4** of arXiv:2511.07636 for simplicial complexes (PL embeddings): if a complex
of dimension at most `n` with `3(n+1) < 2d` does not PL embed in `ℝ^d`, every injection
`|K| → ℝ^d` has `α(f) ≥ arccos(-1/d)`. -/
theorem corollary_3_4 {N n d : ℕ} (K : Cx N) (hK : ∀ τ ∈ K.faces, τ.card ≤ n + 1)
    (hd : 3 * (n + 1) < 2 * d) (hne : ¬ PLEmbeds K d)
    (f : K.space → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f) :
    ENNReal.ofReal (Real.arccos (-1 / (d : ℝ))) ≤ alpha f hf :=
  corollary_3_4_of_weber weberStmt K hK hd hne f hf

end QuantifyingDiscontinuity
