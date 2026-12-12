module

public import TopComb.Embedding.Spaces
public import TopComb.Embedding.Bilinear

@[expose] public section

/-!
# Lower coindex bounds from nonsingular maps

Skew-linear maps give equivariant families of embeddings by restriction to an embedded
domain. Polynomial multiplication gives the dimension bound in Lemma 5.1 of arXiv:2010.11996.
-/

noncomputable section

open Topology

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- A nonsingular skew-linear family restricts to an equivariant family of embeddings.
Lemma 5.1 of arXiv:2010.11996. -/
theorem coindexGE_emb_of_skewLinear {X : Type*} [TopologicalSpace X] {a q d : ℕ}
    (ι : C(X, E a)) (hι : IsEmbedding ι)
    (S : Sphere q → E a →ₗ[ℝ] E d)
    (hS : Continuous (fun z : Sphere q × E a => S z.1 z.2))
    (hodd : ∀ y v, S (-y) v = -S y v)
    (hns : ∀ y, Function.Injective (S y)) : CoindexGE (embFlip X d d) q := by
  let F : C(Sphere q × X, E d) :=
    ⟨fun z => S z.1 (ι z.2), hS.comp
      (continuous_fst.prodMk (ι.continuous.comp continuous_snd))⟩
  have he (y : Sphere q) : IsEmbedding (F.curry y) :=
    ((S y).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (hns y))).isEmbedding.comp hι
  refine ⟨⟨fun y => ⟨F.curry y, he y⟩, F.curry.continuous.subtype_mk _⟩, ?_⟩
  intro y
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change S (-y) (ι x) = flipFirst d d (S y (ι x))
  rw [flipFirst_all, hodd]

/-- A nonsingular bilinear map gives the coindex lower bound of Lemma 5.1 of
arXiv:2010.11996 for every space embedded in its first factor. -/
theorem coindexGE_emb_of_bilinear {X : Type*} [TopologicalSpace X] {a q d : ℕ}
    (ι : C(X, E a)) (hι : IsEmbedding ι)
    (B : E a →ₗ[ℝ] E (q+1) →ₗ[ℝ] E d) (hB : Nonsingular B) :
    CoindexGE (embFlip X d d) q := by
  apply coindexGE_emb_of_skewLinear ι hι (fun y => B.flip y.val)
  · exact (continuous_bilinear B).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  · intro y v
    exact (B v).map_neg y.val
  · intro y
    apply hB.injective_left
    intro hz
    have := y.property
    simp [hz] at this

/-- An embedding into `ℝ^{p+1}` gives coindex at least `q` whenever `p+q+1 ≤ d`.
The numerical lower bound in Lemma 5.1 of arXiv:2010.11996. -/
theorem coindexGE_emb_of_dimension {X : Type*} [TopologicalSpace X] {p q d : ℕ}
    (ι : C(X, E (p+1))) (hι : IsEmbedding ι) (hd : p+q+1 ≤ d) :
    CoindexGE (embFlip X d d) q := by
  obtain ⟨L⟩ : Nonempty (E (p+q+1) →ₗᵢ[ℝ] E d) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hd)
  let B := (polynomialBilinear p q).compr₂ L.toLinearMap
  apply coindexGE_emb_of_bilinear ι hι B
  intro x y h
  apply polynomialBilinear_nonsingular p q x y
  apply L.injective
  simpa [B] using h

/-- Postcomposing with a linear isometry `ℝ^d → ℝ^e` shows that the coindex of the space of
almost-embeddings with the antipodal action is monotone in `d`. The padding step in
Corollary 1.1 of arXiv:2010.11996. -/
theorem coindexGE_aemb_mono {N d e m : ℕ} (K : Cx N) (hde : d ≤ e)
    (h : CoindexGE (aembFlip K d d) m) : CoindexGE (aembFlip K e e) m := by
  obtain ⟨L⟩ : Nonempty (E d →ₗᵢ[ℝ] E e) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  obtain ⟨F, ho, he⟩ := (coindexGE_aemb_iff K).mp h
  refine (coindexGE_aemb_iff K).mpr
    ⟨⟨fun z => L (F z), L.continuous.comp F.continuous⟩, fun y x => ?_, fun y x z hxz hL => ?_⟩
  · change L (F (-y, x)) = flipFirst e e (L (F (y, x)))
    rw [ho, flipFirst_all, flipFirst_all, map_neg]
  · exact he y x z hxz (L.injective hL)

/-- A nonsingular bilinear map and an almost-embedding into its first factor give an
equivariant family of almost-embeddings. The lower bounds of Corollary 1.1 of
arXiv:2010.11996, by the argument of Lemma 5.1. -/
theorem coindexGE_aemb_of_bilinear {N a q d : ℕ} (K : Cx N) {ι : C(K.space, E a)}
    (hι : ι ∈ AEmb K a) (B : E a →ₗ[ℝ] E (q+1) →ₗ[ℝ] E d) (hB : Nonsingular B) :
    CoindexGE (aembFlip K d d) q := by
  refine (coindexGE_aemb_iff K).mpr ⟨⟨fun z => B (ι z.2) z.1.val,
    (continuous_bilinear B).comp ((ι.continuous.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))⟩, fun y x => ?_, fun y x z hxz heq => ?_⟩
  · change B (ι x) (-y).val = flipFirst d d (B (ι x) y.val)
    rw [flipFirst_all]
    exact (B (ι x)).map_neg y.val
  · apply hι x z hxz
    refine hB.injective_left (y := y.val) (fun hz => ?_) heq
    have := y.property
    simp [hz] at this

/-- Dropping the first barycentric coordinate embeds a complex in the affine span of
its ambient simplex. This is the coordinate model used in Corollary 1.4 of arXiv:2010.11996. -/
def simplexSpaceEmbedding {n : ℕ} (K : Cx (n+1)) : C(K.space, E (n+1)) :=
  ⟨fun x => WithLp.toLp 2 (fun i => x.val i.succ),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val)⟩

/-- The omitted barycentric coordinate is determined by the coordinate sum. -/
theorem simplexSpaceEmbedding_injective {n : ℕ} (K : Cx (n+1)) :
    Function.Injective (simplexSpaceEmbedding K) := by
  intro x y h
  have ht (i : Fin (n+1)) : x.val i.succ = y.val i.succ :=
    congrArg (fun v : E (n+1) => v i) h
  have hs : (∑ i : Fin (n+1), x.val i.succ) = ∑ i : Fin (n+1), y.val i.succ :=
    Finset.sum_congr rfl (fun i _ => ht i)
  have hx : x.val 0 + ∑ i : Fin (n+1), x.val i.succ = 1 := by
    simpa only [Fin.sum_univ_succ] using x.property.2.1
  have hy : y.val 0 + ∑ i : Fin (n+1), y.val i.succ = 1 := by
    simpa only [Fin.sum_univ_succ] using y.property.2.1
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ ht i
  linarith

/-- The affine-coordinate inclusion of a finite complex is a topological embedding. -/
theorem simplexSpaceEmbedding_isEmbedding {n : ℕ} (K : Cx (n+1)) :
    IsEmbedding (simplexSpaceEmbedding K) :=
  ((simplexSpaceEmbedding K).continuous.isClosedEmbedding
    (simplexSpaceEmbedding_injective K)).isEmbedding

end TopComb.Embedding
