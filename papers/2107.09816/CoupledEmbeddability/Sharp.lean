module

public import CoupledEmbeddability.Bounds
public import TopComb.Embedding.HurwitzRadon
public import TopComb.Embedding.Lower
public import TopComb.Embedding.MomentCurve

@[expose] public section

/-!
# Sharp coupled embedding dimensions

Theorem 1.9 and Corollary 4.9 of arXiv:2107.09816. Existence in a target dimension is
equivalent to the stated lower bound on that dimension. The upper bounds compose embeddings or
almost-embeddings of the factors with nonsingular bilinear maps: polynomial multiplication, and
the quaternionic and octonionic multiplications of Lemma 3.1 of arXiv:2010.11996.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding TopComb.Coupled

namespace CoupledEmbeddability

/-- The two simplex skeleta of Theorem 1.9 coupled embed in `ℝ^(2p+2q+1)`. -/
private theorem coupledEmbeddable_skeleton_skeleton (p q : ℕ) :
    CoupledEmbeddable ((Cx.full (2*p+2)).skel p).space
      ((Cx.full (2*q+2)).skel q).space (2*p+2*q+1) :=
  coupledEmbeddable_polynomial (skeletonEmbedding p) (skeletonEmbedding_injective p)
    (skeletonEmbedding q) (skeletonEmbedding_injective q)

/-- A simplex skeleton and a join of triples coupled embed in `ℝ^(2p+2q+1)`. -/
private theorem coupledEmbeddable_skeleton_threeJoin (p q : ℕ) :
    CoupledEmbeddable ((Cx.full (2*p+2)).skel p).space (threeJoin q).space (2*p+2*q+1) :=
  coupledEmbeddable_polynomial (skeletonEmbedding p) (skeletonEmbedding_injective p)
    (threeJoinEmbedding q) (threeJoinEmbedding_injective q)

/-- Two joins of triples coupled embed in `ℝ^(2p+2q+1)`. -/
private theorem coupledEmbeddable_threeJoin_threeJoin (p q : ℕ) :
    CoupledEmbeddable (threeJoin p).space (threeJoin q).space (2*p+2*q+1) :=
  coupledEmbeddable_polynomial (threeJoinEmbedding p) (threeJoinEmbedding_injective p)
    (threeJoinEmbedding q) (threeJoinEmbedding_injective q)

/-- The coupled embedding of Corollary 4.9(3): a simplex skeleton with the circle. -/
private theorem coupledEmbeddable_skeleton_circle (k : ℕ) :
    CoupledEmbeddable ((Cx.full (2*k+2)).skel k).space (Sphere 1) (2*k+2) :=
  coupledEmbeddable_with_sphere (skeletonEmbedding k) (skeletonEmbedding_injective k)

/-- The coupled embedding of Corollary 4.9(4): a join of triples with the circle. -/
private theorem coupledEmbeddable_threeJoin_circle (k : ℕ) :
    CoupledEmbeddable (threeJoin k).space (Sphere 1) (2*k+2) :=
  coupledEmbeddable_with_sphere (threeJoinEmbedding k) (threeJoinEmbedding_injective k)

/-- The upper bound of Theorem 1.9 of arXiv:2107.09816, for coupled embeddings of
arbitrary finite complexes of dimensions at most `p` and `q`. -/
alias theorem_1_9_upper := TopComb.Coupled.coupledEmbeddable_of_face_card_le

/-- Theorem 1.9 of arXiv:2107.09816 for the two simplex skeleta. -/
theorem theorem_1_9_skeleton {p q : ℕ} (hbits : DisjointBits p q) (d : ℕ) :
    CoupledAlmostEmbeddable ((Cx.full (2*p+2)).skel p)
      ((Cx.full (2*q+2)).skel q) d ↔ 2*p+2*q+1 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact theorem_1_9_skeleton_lower hbits (h.mono (by omega))
  · intro hd
    exact (coupledEmbeddable_skeleton_skeleton p q).coupledAlmostEmbeddable.mono hd

/-- Theorem 1.9 of arXiv:2107.09816 for a simplex skeleton and a join of triples. -/
theorem theorem_1_9_mixed {p q : ℕ} (hbits : DisjointBits p q) (d : ℕ) :
    CoupledAlmostEmbeddable ((Cx.full (2*p+2)).skel p) (threeJoin q) d ↔
      2*p+2*q+1 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact theorem_1_9_mixed_lower hbits (h.mono (by omega))
  · intro hd
    exact (coupledEmbeddable_skeleton_threeJoin p q).coupledAlmostEmbeddable.mono hd

/-- Theorem 1.9 of arXiv:2107.09816 for the two joins of triples. -/
theorem theorem_1_9_join {p q : ℕ} (hbits : DisjointBits p q) (d : ℕ) :
    CoupledAlmostEmbeddable (threeJoin p) (threeJoin q) d ↔ 2*p+2*q+1 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact theorem_1_9_join_lower hbits (h.mono (by omega))
  · intro hd
    exact (coupledEmbeddable_threeJoin_threeJoin p q).coupledAlmostEmbeddable.mono hd

/-- The universal minimum in Theorem 1.9 of arXiv:2107.09816, for finite complexes
of dimensions at most `p` and `q`. -/
theorem theorem_1_9 {p q : ℕ} (hbits : DisjointBits p q) (d : ℕ) :
    (∀ N M (K : Cx N) (L : Cx M),
      (∀ s ∈ K.faces, s.card ≤ p+1) → (∀ s ∈ L.faces, s.card ≤ q+1) →
        CoupledAlmostEmbeddable K L d) ↔ 2*p+2*q+1 ≤ d := by
  constructor
  · intro h
    apply (theorem_1_9_skeleton hbits d).mp
    exact h _ _ _ _ (fun _ hs => hs.2) (fun _ hs => hs.2)
  · intro hd N M K L hK hL
    exact (coupledAlmostEmbeddable_of_face_card_le K L hK hL).mono hd

/-- The universal coupled-embedding form of Theorem 1.9 of arXiv:2107.09816. -/
theorem theorem_1_9_embedding {p q : ℕ} (hbits : DisjointBits p q) (d : ℕ) :
    (∀ N M (K : Cx N) (L : Cx M),
      (∀ s ∈ K.faces, s.card ≤ p+1) → (∀ s ∈ L.faces, s.card ≤ q+1) →
        CoupledEmbeddable K.space L.space d) ↔ 2*p+2*q+1 ≤ d := by
  constructor
  · intro h
    apply (theorem_1_9 hbits d).mp
    intro N M K L hK hL
    exact (h N M K L hK hL).coupledAlmostEmbeddable
  · intro hd N M K L hK hL
    exact (coupledEmbeddable_of_face_card_le K L hK hL).mono hd

/-- Corollary 4.9(3) of arXiv:2107.09816, with the mixed almost-embedding condition. -/
theorem corollary_4_9_3 (k d : ℕ) :
    CoupledAlmostEmbeddableSphere ((Cx.full (2*k+2)).skel k) 1 d ↔ 2*k+2 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact corollary_4_9_3_lower k (h.mono (by omega))
  · intro hd
    exact (coupledEmbeddable_skeleton_circle k).almostSphere.mono hd

/-- Corollary 4.9(4) of arXiv:2107.09816, with the mixed almost-embedding condition. -/
theorem corollary_4_9_4 (k d : ℕ) :
    CoupledAlmostEmbeddableSphere (threeJoin k) 1 d ↔ 2*k+2 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact corollary_4_9_4_lower k (h.mono (by omega))
  · intro hd
    exact (coupledEmbeddable_threeJoin_circle k).almostSphere.mono hd

/-- The coupled-embedding form of Corollary 4.9(3) of arXiv:2107.09816. -/
theorem corollary_4_9_3_embedding (k d : ℕ) :
    CoupledEmbeddable ((Cx.full (2*k+2)).skel k).space (Sphere 1) d ↔ 2*k+2 ≤ d := by
  constructor
  · intro h
    exact (corollary_4_9_3 k d).mp h.almostSphere
  · exact fun hd => (coupledEmbeddable_skeleton_circle k).mono hd

/-- The coupled-embedding form of Corollary 4.9(4) of arXiv:2107.09816. -/
theorem corollary_4_9_4_embedding (k d : ℕ) :
    CoupledEmbeddable (threeJoin k).space (Sphere 1) d ↔ 2*k+2 ≤ d := by
  constructor
  · intro h
    exact (corollary_4_9_4 k d).mp h.almostSphere
  · exact fun hd => (coupledEmbeddable_threeJoin_circle k).mono hd

/-- The stretched moment curve almost-embeds the six-vertex complex in `ℝ⁴`. -/
private theorem rp2Six_momentCurve_mem : momentCurveMap rp2Six 4 ∈ AEmb rp2Six 4 :=
  momentCurveMap_mem_aemb rp2Six fun _ hσ _ hτ h => rp2Six_disjoint_card hσ hτ h

/-- The stretched moment curve almost-embeds the nine-vertex complex in `ℝ⁷`. -/
private theorem cp2Nine_momentCurve_mem : momentCurveMap cp2Nine 7 ∈ AEmb cp2Nine 7 :=
  momentCurveMap_mem_aemb cp2Nine fun _ hσ _ hτ h => cp2Nine_disjoint_card hσ hτ h

/-- An injective map of a complex is an almost-embedding. -/
private theorem mem_aemb_of_injective {N d : ℕ} {K : Cx N}
    {f : C(K.space, EuclideanSpace ℝ (Fin d))} (hf : Function.Injective f) : f ∈ AEmb K d :=
  fun _ _ hxy he => ne_of_disjoint_supports K hxy (hf he)

/-- Corollary 4.9(1) of arXiv:2107.09816 for the six-vertex complex `Σ_{ℝP²}`:
`d(Σ_{ℝP²}, S^k) = 4⌊k/4⌋ + 4`. -/
theorem corollary_4_9_1 (k d : ℕ) :
    CoupledAlmostEmbeddableSphere rp2Six k d ↔ 4*(k/4)+4 ≤ d := by
  refine ⟨corollary_4_9_1_lower, fun hd => ?_⟩
  obtain ⟨B, hB⟩ := exists_nonsingular_quaternion_multiple (k/4+1)
  exact (coupledAlmostEmbeddableSphere_of_nonsingular B hB _ rp2Six_momentCurve_mem
    (by omega)).mono (by omega)

/-- Corollary 4.9(2) of arXiv:2107.09816 for the nine-vertex complex `Σ_{ℂP²}` and sphere
dimensions divisible by eight: `d(Σ_{ℂP²}, S^{8q}) = 8q + 7`. -/
theorem corollary_4_9_2_multiple (q d : ℕ) :
    CoupledAlmostEmbeddableSphere cp2Nine (8*q) d ↔ 8*q+7 ≤ d := by
  refine ⟨corollary_4_9_2_lower_multiple, fun hd => ?_⟩
  obtain ⟨B, hB⟩ := exists_nonsingular_polynomial 6 (8*q)
  exact (coupledAlmostEmbeddableSphere_of_nonsingular B hB _ cp2Nine_momentCurve_mem
    le_rfl).mono (by omega)

/-- Corollary 4.9(2) of arXiv:2107.09816 for the nine-vertex complex `Σ_{ℂP²}` and the other
sphere dimensions: `d(Σ_{ℂP²}, S^k) = 8⌈k/8⌉`, where `k/8+1 = ⌈k/8⌉`. -/
theorem corollary_4_9_2 {k : ℕ} (hk : k%8 ≠ 0) (d : ℕ) :
    CoupledAlmostEmbeddableSphere cp2Nine k d ↔ 8*(k/8+1) ≤ d := by
  refine ⟨corollary_4_9_2_lower_nonmultiple hk, fun hd => ?_⟩
  obtain ⟨B, hB⟩ := exists_nonsingular_octonion_multiple (k/8+1)
  exact (coupledAlmostEmbeddableSphere_of_nonsingular B hB _
    (mem_aemb_of_injective (simplexSpaceEmbedding_injective cp2Nine)) (by omega)).mono hd

/-- Corollary 4.9(5) of arXiv:2107.09816 for the six-vertex complex `Σ_{ℝP²}`:
`d(Σ_{ℝP²}, Δ_{4q+2}^{(2q)}) = 4q + 4`. -/
theorem corollary_4_9_5 (q d : ℕ) :
    CoupledAlmostEmbeddable rp2Six ((Cx.full (2*(2*q)+2)).skel (2*q)) d ↔ 4*q+4 ≤ d := by
  refine ⟨corollary_4_9_5_lower, fun hd => ?_⟩
  obtain ⟨B, hB⟩ := exists_nonsingular_polynomial 3 (2*(2*q))
  exact (coupledAlmostEmbeddable_of_nonsingular B hB _ rp2Six_momentCurve_mem _
    (mem_aemb_of_injective (skeletonEmbedding_injective (2*q)))).mono (by omega)

end CoupledEmbeddability
