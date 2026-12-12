import TopComb.Embedding.Lower
import TopComb.Embedding.Transfer
import TopComb.Index.Joined

/-!
# Isotopies and nonsingular maps

Lemma 2.1, Lemma 3.1(a), (e), (f), and Lemma 5.1 of arXiv:2010.11996, and the remark of
Section 1 on free actions and the chirality criterion of Section 2.
-/

noncomputable section

open Topology TopComb TopComb.Examples TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Section 1 of arXiv:2010.11996: the action on `Emb_ℓ(X, ℝ^d)` is free if and only if `X`
does not embed into `ℝ^{d-ℓ}`. -/
theorem emb_action_free_iff (X : Type*) [TopologicalSpace X] {d ℓ : ℕ} (hℓ : ℓ ≤ d) :
    (∀ f : Emb X d, embFlip X d ℓ f ≠ f) ↔ ¬ ∃ g : C(X, E (d-ℓ)), IsEmbedding g := by
  rw [← embFlip_fixedPoint_iff X hℓ]
  push Not
  rfl

/-- Lemma 2.1 of arXiv:2010.11996: coindex at least one is equivalent to a path from
an embedding to its coordinate reflection in the compact-open embedding space. -/
theorem lemma_2_1 (X : Type*) [TopologicalSpace X] (d ℓ : ℕ) :
    CoindexGE (embFlip X d ℓ) 1 ↔ ∃ f, Joined f (embFlip X d ℓ f) :=
  coindexGE_one_iff (continuous_embFlip X d ℓ) (embFlip_involutive X d ℓ)

/-- Section 2 of arXiv:2010.11996: all embeddings `X → ℝ^d` are chiral, that is, none is joined
to its mirror image by a path of embeddings, exactly when `coind Emb_1(X, ℝ^d) ≤ 0`. -/
theorem embeddings_chiral_iff (X : Type*) [TopologicalSpace X] (d : ℕ) :
    (∀ f : Emb X d, ¬ Joined f (embFlip X d 1 f)) ↔ ¬ CoindexGE (embFlip X d 1) 1 := by
  rw [lemma_2_1]
  push Not
  rfl

/-- Lemma 3.1(a) of arXiv:2010.11996. -/
theorem lemma_3_1_a (k : ℕ) :
    ∃ B : E 1 →ₗ[ℝ] E k →ₗ[ℝ] E k, Nonsingular B := exists_nonsingular_scalar k

/-- Lemma 3.1(e) of arXiv:2010.11996. -/
theorem lemma_3_1_e (p q : ℕ) :
    ∃ B : E (p+1) →ₗ[ℝ] E (q+1) →ₗ[ℝ] E (p+q+1), Nonsingular B :=
  exists_nonsingular_polynomial p q

/-- Lemma 3.1(f) of arXiv:2010.11996. -/
theorem lemma_3_1_f {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ∃ B : E (p+1) →ₗ[ℝ] E (q+1) →ₗ[ℝ] E (p+q), Nonsingular B :=
  exists_nonsingular_complex hp hq

/-- Lemma 5.1 of arXiv:2010.11996. A skew-linear map is encoded as a jointly continuous
family of injective linear maps, odd in its sphere parameter. -/
theorem lemma_5_1 {X : Type*} [TopologicalSpace X] {p q d : ℕ}
    (ι : C(X, E (p+1))) (hι : IsEmbedding ι)
    (S : Sphere q → E (p+1) →ₗ[ℝ] E d)
    (hS : Continuous (fun z : Sphere q × E (p+1) => S z.1 z.2))
    (hodd : ∀ y v, S (-y) v = -S y v)
    (hns : ∀ y, Function.Injective (S y)) : CoindexGE (embFlip X d d) q :=
  coindexGE_emb_of_skewLinear ι hι S hS hodd hns

/-- The numerical lower bound in Lemma 5.1 of arXiv:2010.11996. -/
theorem lemma_5_1_bound {X : Type*} [TopologicalSpace X] {p q d : ℕ}
    (ι : C(X, E (p+1))) (hι : IsEmbedding ι) (hd : p+q+1 ≤ d) :
    CoindexGE (embFlip X d d) q := coindexGE_emb_of_dimension ι hι hd

end SpacesOfEmbeddings
