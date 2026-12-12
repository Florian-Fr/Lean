module

public import TopComb.Coupled.Constructions
public import TopComb.Embedding.TestMap

@[expose] public section

/-!
# Coupled embeddings and embedding-space coindex

Proposition 4.5 and Corollary 4.8 of arXiv:2107.09816. Taking the difference at antipodal
sphere points turns a coupled embedding into an odd family of embeddings. For a finite
complex, requiring the parallelogram condition only on disjoint supports gives the analogous
family of almost-embeddings. A nonsingular bilinear map composed with an almost-embedding of
the complex and an inclusion of the sphere gives coupled almost-embeddings of the complex with
the sphere, the upper bounds of Corollary 4.9(1), (2).
-/

noncomputable section

open Topology

namespace TopComb.Coupled

open Examples TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Distinctness of antipodal points of the unit sphere. -/
theorem sphere_ne_neg {m : ℕ} (y : Sphere m) : y ≠ -y :=
  fun h => (projectiveDoubleCover m).free y h.symm

/-- The mixed version of Definition 4.1 of arXiv:2107.09816: disjoint supports in
the complex and distinct points in the sphere. -/
def IsCoupledAlmostEmbeddingSphere {N m d : ℕ} (K : Cx N)
    (f : K.space × Sphere m → E d) : Prop :=
  ∀ x₁ x₂ y₁ y₂, Disjoint (supp x₁.val) (supp x₂.val) → y₁ ≠ y₂ →
    rectangularDifference f x₁ x₂ y₁ y₂ ≠ 0

/-- Existence of a coupled almost-embedding of a complex with a sphere. -/
def CoupledAlmostEmbeddableSphere {N : ℕ} (K : Cx N) (m d : ℕ) : Prop :=
  ∃ f : C(K.space × Sphere m, E d), IsCoupledAlmostEmbeddingSphere K f

/-- A coupled embedding gives the mixed coupled almost-embedding condition. -/
theorem IsCoupledEmbedding.almostSphere {N m d : ℕ} {K : Cx N}
    {f : K.space × Sphere m → E d} (hf : IsCoupledEmbedding f) :
    IsCoupledAlmostEmbeddingSphere K f := by
  intro x₁ x₂ y₁ y₂ hx hy
  exact hf x₁ x₂ y₁ y₂ (ne_of_disjoint_supports K hx) hy

/-- A coupled embedding of a complex with a sphere gives a coupled almost-embedding. -/
theorem CoupledEmbeddable.almostSphere {N m d : ℕ} {K : Cx N}
    (h : CoupledEmbeddable K.space (Sphere m) d) : CoupledAlmostEmbeddableSphere K m d := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.almostSphere⟩

/-- Adding target coordinates preserves the mixed almost-embedding condition. -/
theorem CoupledAlmostEmbeddableSphere.mono {N m d e : ℕ} {K : Cx N}
    (h : CoupledAlmostEmbeddableSphere K m d) (hde : d ≤ e) :
    CoupledAlmostEmbeddableSphere K m e := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨A⟩ : Nonempty (E d →ₗᵢ[ℝ] E e) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  refine ⟨⟨fun z => A (f z), A.continuous.comp f.continuous⟩, ?_⟩
  intro x₁ x₂ y₁ y₂ hx hy hz
  apply hf _ _ _ _ hx hy
  apply A.injective
  simpa only [rectangularDifference, ContinuousMap.coe_mk, map_add, map_sub, map_zero] using hz

/-- Antipodal differences give a family of embeddings when the source is compact.
Proposition 4.5 of arXiv:2107.09816. -/
theorem coindexGE_emb_of_coupled {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {m d : ℕ}
    (f : C(X × Sphere m, E d)) (hf : IsCoupledEmbedding f) :
    CoindexGE (embFlip X d d) m := by
  let F : C(Sphere m × X, E d) :=
    ⟨fun z => f (z.2, z.1) - f (z.2, -z.1),
      (f.continuous.comp (continuous_snd.prodMk continuous_fst)).sub
        (f.continuous.comp (continuous_snd.prodMk continuous_fst.neg))⟩
  apply coindexGE_emb_iff.mpr
  refine ⟨F, ?_, ?_⟩
  · intro y x
    simp only [F, ContinuousMap.coe_mk, neg_neg, flipFirst_all]
    abel
  · intro y
    have hcont : Continuous (fun x : X => F (y, x)) :=
      F.continuous.comp (continuous_const.prodMk continuous_id)
    exact (hcont.isClosedEmbedding (hf.injective_sub_left (sphere_ne_neg y))).isEmbedding

/-- The almost-embedding form of Proposition 4.5 of arXiv:2107.09816. -/
theorem coindexGE_aemb_of_coupled {N m d : ℕ} (K : Cx N)
    (f : C(K.space × Sphere m, E d)) (hf : IsCoupledAlmostEmbeddingSphere K f) :
    CoindexGE (aembFlip K d d) m := by
  let F : C(Sphere m × K.space, E d) :=
    ⟨fun z => f (z.2, z.1) - f (z.2, -z.1),
      (f.continuous.comp (continuous_snd.prodMk continuous_fst)).sub
        (f.continuous.comp (continuous_snd.prodMk continuous_fst.neg))⟩
  apply (coindexGE_aemb_iff K).mpr
  refine ⟨F, ?_, ?_⟩
  · intro y x
    simp only [F, ContinuousMap.coe_mk, neg_neg, flipFirst_all]
    abel
  · intro y x₁ x₂ hx he
    apply hf x₁ x₂ y (-y) hx (sphere_ne_neg y)
    change f (x₁, y) - f (x₁, -y) = f (x₂, y) - f (x₂, -y) at he
    unfold rectangularDifference
    calc
      f (x₁, y) + f (x₂, -y) - f (x₁, -y) - f (x₂, y) =
          (f (x₁, y) - f (x₁, -y)) - (f (x₂, y) - f (x₂, -y)) := by abel
      _ = 0 := sub_eq_zero.mpr he

/-- Existence results for coupled almost-embeddings of a complex with a sphere hold for the
printed definition of axis-aligned parallelograms in arXiv:2107.09816. -/
theorem CoupledAlmostEmbeddableSphere.exists_decomposition {N m d : ℕ} {K : Cx N}
    (h : CoupledAlmostEmbeddableSphere K m d) :
    ∃ f : C(K.space × Sphere m, E d), ∀ x₁ x₂ y₁ y₂, Disjoint (supp x₁.val) (supp x₂.val) →
      y₁ ≠ y₂ → ¬ IsAxisAlignedParallelogram f x₁ x₂ y₁ y₂ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x₁ x₂ y₁ y₂ hx hy hp => hf x₁ x₂ y₁ y₂ hx hy hp.rectangularDifference_eq_zero⟩

/-- A nonsingular bilinear map `ℝ^a × ℝ^b → ℝ^d` with `m+1 ≤ b`, composed with an
almost-embedding of a complex in `ℝ^a` and the inclusion of `S^m`, is a coupled
almost-embedding. The upper bounds of Corollary 4.9(1), (2) of arXiv:2107.09816. -/
theorem coupledAlmostEmbeddableSphere_of_nonsingular {N m a b d : ℕ} {K : Cx N}
    (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d) (hB : Nonsingular B)
    (f : C(K.space, E a)) (hf : f ∈ AEmb K a) (hmb : m+1 ≤ b) :
    CoupledAlmostEmbeddableSphere K m d := by
  obtain ⟨A⟩ : Nonempty (E (m+1) →ₗᵢ[ℝ] E b) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hmb)
  let g : C(Sphere m, E b) := ⟨fun y => A y.val, A.continuous.comp continuous_subtype_val⟩
  refine ⟨bilinearComposition B f g, fun x₁ x₂ y₁ y₂ hx hy h => ?_⟩
  rw [rectangularDifference_bilinearComposition] at h
  rcases hB _ _ h with h | h
  · exact hf x₁ x₂ hx (sub_eq_zero.mp h)
  · exact hy (Subtype.ext (A.injective (sub_eq_zero.mp h)))

/-- A coloring obstruction applies to every sphere of at least the obstructed coindex.
This includes Corollary 4.8 of arXiv:2107.09816. -/
theorem not_coupledAlmostEmbeddableSphere_of_coloring {N c m k d : ℕ}
    (K : Cx N) (hc : (kneserGraph K.nonfaces).Colorable c)
    (hm : m ≤ k) (hmd : m ≤ d) (hd : m+(N+1) = d+c+2)
    (hbits : DisjointBits m (d-m)) :
    ¬ CoupledAlmostEmbeddableSphere K k d := by
  rintro ⟨f, hf⟩
  have hco := coindexGE_aemb_of_coupled K f hf
  exact aemb_coindex_obstruction_of_coloring K hc le_rfl hd hmd hbits (hco.of_le hm)

/-- The bound in Corollary 4.8 of arXiv:2107.09816, with any proper nonface coloring. -/
theorem not_coupledAlmostEmbeddableSphere {N c m p : ℕ} (K : Cx N)
    (hc : (kneserGraph K.nonfaces).Colorable c) (hp : N = p+c+1)
    (hbits : DisjointBits m p) : ¬ CoupledAlmostEmbeddableSphere K m (m+p) := by
  apply not_coupledAlmostEmbeddableSphere_of_coloring K hc le_rfl (by omega) (by omega)
  simpa only [Nat.add_sub_cancel_left] using hbits

end TopComb.Coupled
