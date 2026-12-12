module

public import TopComb.Embedding.Spaces
public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# Coindex upper bounds from antipodal configurations

Hopf's theorem applied to differences of evaluations gives the upper bounds of
Corollaries 1.4 and 5.3 of arXiv:2010.11996.
-/

noncomputable section

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Antipodal configurations of distinct points obstruct an equivariant family of embeddings.
The configuration-space argument of Lemma 5.2 of arXiv:2010.11996. -/
theorem not_coindexGE_emb_of_configuration {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {p q : ℕ} (hbits : DisjointBits p q)
    (e : C(Sphere p, X)) (hne : ∀ x, e x ≠ e (-x)) :
    ¬ CoindexGE (embFlip X (p+q) (p+q)) q := by
  intro h
  obtain ⟨F, ho, he⟩ := coindexGE_emb_iff.mp h
  let G (z : Sphere p × Sphere q) : E (p+q) := F (z.2, e z.1) - F (z.2, e (-z.1))
  have hG : Continuous G :=
    (F.continuous.comp (continuous_snd.prodMk (e.continuous.comp continuous_fst))).sub
      (F.continuous.comp (continuous_snd.prodMk
        (e.continuous.comp continuous_fst.neg)))
  obtain ⟨⟨x, y⟩, hz⟩ := hopf hbits G hG
    (fun x y => by simp only [G, neg_neg]; abel)
    (fun x y => by simp only [G, ho, flipFirst_all]; abel)
  exact hne x ((he y).injective (sub_eq_zero.mp hz))

/-- A sphere of disjoint-support pairs obstructs equivariant families of almost-embeddings.
The upper-bound argument for Corollary 1.4 of arXiv:2010.11996. -/
theorem not_coindexGE_aemb_of_configuration {N p q : ℕ} (K : Cx N)
    (hbits : DisjointBits p q) (e : C(Sphere p, K.space))
    (hdisj : ∀ x, Disjoint (supp (e x).val) (supp (e (-x)).val)) :
    ¬ CoindexGE (aembFlip K (p+q) (p+q)) q := by
  intro h
  obtain ⟨F, ho, he⟩ := (coindexGE_aemb_iff K).mp h
  let G (z : Sphere p × Sphere q) : E (p+q) := F (z.2, e z.1) - F (z.2, e (-z.1))
  have hG : Continuous G :=
    (F.continuous.comp (continuous_snd.prodMk (e.continuous.comp continuous_fst))).sub
      (F.continuous.comp (continuous_snd.prodMk
        (e.continuous.comp continuous_fst.neg)))
  obtain ⟨⟨x, y⟩, hz⟩ := hopf hbits G hG
    (fun x y => by simp only [G, neg_neg]; abel)
    (fun x y => by simp only [G, ho, flipFirst_all]; abel)
  exact he y (e x) (e (-x)) (hdisj x) (sub_eq_zero.mp hz)

end TopComb.Embedding
