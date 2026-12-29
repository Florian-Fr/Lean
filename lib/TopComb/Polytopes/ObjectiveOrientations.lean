module

public import TopComb.Polytopes.BlindMani
public import TopComb.Polytopes.FrameSystems

/-!
# The k-systems and the objective orientations of a simple polytope

Let `P` be a simple polytope with the graph `TopComb.Polytopes.graph P`. An acyclic orientation of
the graph is an *AOF-orientation* if it has exactly one sink on every nonempty face. These are the
orientations that belong to the abstract objective functions of `P`. Linear functions with distinct
values on the vertices are examples, see
`TopComb.Polytopes.isObjectiveOrientation_of_linearMap`.

A `k`-system `TopComb.Polytopes.IsFrameSystem` is a family of sets of vertices that shares simple
properties with the family of the vertex sets of the faces of dimension `k`.

* `TopComb.Polytopes.IsFrameSystem.ncard_le_faceCount`, `ncard_eq_faceCount_iff`: a `k`-system has
  at most as many members as there are faces of dimension `k`, with equality only for the faces.
* `TopComb.Polytopes.faceCount_le_frameSum`, `faceCount_eq_frameSum_iff`: the number of the faces of
  dimension `k` is at most the number `frameSum O k` of an acyclic orientation `O`, with equality if
  and only if `O` has exactly one sink on every face of dimension `k`.
* `TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq`,
  `TopComb.Polytopes.IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt`: certificates for the
  question whether a `k`-system is the system of the faces.
* `TopComb.Polytopes.isObjectiveOrientation_of_twoFaces`: **an acyclic orientation with exactly one
  sink on every face of dimension two is an AOF-orientation**.
* `TopComb.Polytopes.isObjectiveOrientation_iff_exists_isFrameSystem`,
  `TopComb.Polytopes.not_isObjectiveOrientation_iff_exists_frameSum_lt`: certificates for the
  question whether an acyclic orientation is an AOF-orientation.

## References

* M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*, arXiv:math/0012204.
* G. Kalai, *A simple way to tell a simple polytope from its graph*, J. Combin. Theory Ser. A 49
  (1988), 381–383.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E} {k : ℕ}
  {O : P.extremePoints ℝ → P.extremePoints ℝ → Prop} {𝒮 : Set (Set (P.extremePoints ℝ))}

/-- The set of the vertices of `P` that belong to the face `F`. -/
def vertexSetOfFace (P F : Set E) : Set (P.extremePoints ℝ) := Subtype.val ⁻¹' F

/-- The family of the vertex sets of the faces of dimension `k`. -/
def kFaceVertexSets (P : Set E) (k : ℕ) : Set (Set (P.extremePoints ℝ)) :=
  vertexSetOfFace P '' {F | IsKFace P k F}

/-- An acyclic orientation of the graph of a polytope is an AOF-orientation if it has exactly one
sink on every nonempty face. -/
structure IsObjectiveOrientation (P : Set E) (O : P.extremePoints ℝ → P.extremePoints ℝ → Prop) :
    Prop where
  /-- The orientation is acyclic. -/
  isAcyclicOrientation : IsAcyclicOrientation (graph P) O
  /-- There is exactly one sink on every nonempty face. -/
  existsUnique_isSink : ∀ F, IsFace P F → F.Nonempty → ∃! v, IsSink O (vertexSetOfFace P F) v

/-- The number of the vertex sets is the number of the faces. -/
theorem ncard_kFaceVertexSets (hP : IsPolytope P) (k : ℕ) :
    (kFaceVertexSets P k).ncard = faceCount P k := by
  rw [kFaceVertexSets, InjOn.ncard_image, faceCount_def, ← Nat.card_coe_set_eq]
  · rfl
  · rintro F ⟨hF, -⟩ G ⟨hG, -⟩ hFG
    have h : ∀ v ∈ P.extremePoints ℝ, v ∈ F ↔ v ∈ G := fun v hv => Set.ext_iff.mp hFG ⟨v, hv⟩
    exact ((face_subset_iff hP hF hG).mpr fun v hv => (h v hv).mp).antisymm
      ((face_subset_iff hP hG hF).mpr fun v hv => (h v hv).mpr)

theorem mem_kFaceVertexSets {S : Set (P.extremePoints ℝ)} :
    S ∈ kFaceVertexSets P k ↔ ∃ F, IsKFace P k F ∧ vertexSetOfFace P F = S := Iff.rfl

variable [FiniteDimensional ℝ E]

/-- **Linear functions** with distinct values on the vertices of a polytope give AOF-orientations:
every edge is directed to the end with the larger value. -/
theorem isObjectiveOrientation_of_linearMap (hP : IsPolytope P) (g : E →ₗ[ℝ] ℝ)
    (hg : InjOn g (P.extremePoints ℝ)) :
    IsObjectiveOrientation P (orientationOfLabeling (graph P) fun v => g v) := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hl : Function.Injective fun v : P.extremePoints ℝ => g v := fun a b hab =>
    Subtype.ext (hg a.2 b.2 hab)
  have hO := isAcyclicOrientation_ofLabeling (graph P) hl
  refine ⟨hO, fun F hF hne => ?_⟩
  -- a sink on a face has the largest value on the face
  have hmax : ∀ u, IsSink (orientationOfLabeling (graph P) fun v => g v) (vertexSetOfFace P F) u →
      ∀ w ∈ vertexSetOfFace P F, g w ≤ g u := fun u hu w hw => by
    by_contra! hlt
    obtain ⟨x, hx, hux⟩ := exists_adj_lt (hP.of_isFace hF)
      ((mem_extremePoints_face hF).mpr ⟨u.2, hu.1⟩) g hw hlt
    rw [neighbors_face hP hF hu.1] at hx
    exact hu.2 ⟨x, hx.1.1⟩ hx.2 ⟨graph_adj_iff_mem_neighbors.mpr hx.1, hux⟩
  obtain ⟨v, hv, -⟩ := exists_vertex_max (hP.of_isFace hF) hne 0
  rw [mem_extremePoints_face hF] at hv
  obtain ⟨t, ht, -⟩ := hO.exists_isSink (S := vertexSetOfFace P F) (v := ⟨v, hv.1⟩) hv.2
  exact ⟨t, ht, fun u hu => hl ((hmax t ht u hu.1).antisymm (hmax u hu t ht.1))⟩

/-- In a simple polytope the number of the neighbors in a face is the dimension of the face. -/
theorem IsSimple.ncard_neighborSet_inter (hP : IsPolytope P) (hs : IsSimple P) (hF : IsFace P F)
    {v : P.extremePoints ℝ} (hv : (v : E) ∈ F) :
    ((graph P).neighborSet v ∩ vertexSetOfFace P F).ncard = affineDim F := by
  have h1 : (graph P).neighborSet v ∩ vertexSetOfFace P F =
      Subtype.val ⁻¹' (neighbors P v ∩ F) := by
    ext w
    exact and_congr_left fun _ => graph_adj_iff_mem_neighbors
  rw [h1, ncard_preimage_of_injective_subset_range Subtype.val_injective,
    hs.ncard_neighbors_face hP hF v.2 hv]
  rw [Subtype.range_coe]
  exact fun w hw => hw.1.1

/-- The faces of dimension `k` are the faces with a `k`-regular graph. -/
theorem kFaceVertexSets_eq_regularPart (hP : IsPolytope P) (hs : IsSimple P) (k : ℕ) :
    kFaceVertexSets P k = regularPart (graph P) (faceSystem P) k := by
  ext S
  constructor
  · rintro ⟨F, ⟨hF, hne, hdim⟩, rfl⟩
    have hmem : vertexSetOfFace P F ∈ faceSystem P := ⟨F, hF, hne, rfl⟩
    exact ⟨hmem, ((isSimpleFaceSystem hP hs).exists_good _ hmem).1, fun v hv =>
      (hs.ncard_neighborSet_inter hP hF hv).trans hdim⟩
  · rintro ⟨⟨F, hF, hne, rfl⟩, ⟨v, hv⟩, hreg⟩
    exact ⟨F, ⟨hF, hne, (hs.ncard_neighborSet_inter hP hF hv).symm.trans (hreg v hv)⟩, rfl⟩

/-- **The faces of dimension `k`** of a simple polytope are a `k`-system. -/
theorem isFrameSystem_kFaceVertexSets (hP : IsPolytope P) (hs : IsSimple P) (k : ℕ) :
    IsFrameSystem (graph P) k (kFaceVertexSets P k) := by
  have := hP.extremePoints_finite.fintype
  exact kFaceVertexSets_eq_regularPart hP hs k ▸ (isSimpleFaceSystem hP hs).isFrameSystem k

/-- **Inequality (1) of Theorem 1** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): a `k`-system of the graph of a simple polytope has at most as many
members as there are faces of dimension `k`. -/
theorem IsFrameSystem.ncard_le_faceCount (h𝒮 : IsFrameSystem (graph P) k 𝒮) (hP : IsPolytope P)
    (hs : IsSimple P) : 𝒮.ncard ≤ faceCount P k := by
  have := hP.extremePoints_finite.fintype
  rw [← ncard_kFaceVertexSets hP, kFaceVertexSets_eq_regularPart hP hs]
  exact (isSimpleFaceSystem hP hs).ncard_le_ncard_regularPart h𝒮

/-- **Equality in (1) of Theorem 1** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): a `k`-system has as many members as there are faces of dimension `k`
if and only if it is the system of the vertex sets of these faces. -/
theorem IsFrameSystem.ncard_eq_faceCount_iff (h𝒮 : IsFrameSystem (graph P) k 𝒮)
    (hP : IsPolytope P) (hs : IsSimple P) :
    𝒮.ncard = faceCount P k ↔ 𝒮 = kFaceVertexSets P k := by
  have := hP.extremePoints_finite.fintype
  refine ⟨fun h => ?_, fun h => h ▸ ncard_kFaceVertexSets hP k⟩
  rw [kFaceVertexSets_eq_regularPart hP hs]
  refine (isSimpleFaceSystem hP hs).eq_regularPart h𝒮 ?_
  rw [← kFaceVertexSets_eq_regularPart hP hs, ncard_kFaceVertexSets hP, h]

/-- **Inequality (2) of Theorem 1** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): the number of the faces of dimension `k` is at most the sum of the
binomial coefficients `(in-degree of v).choose k` for every acyclic orientation of the graph. -/
theorem faceCount_le_frameSum [Fintype (P.extremePoints ℝ)] (hP : IsPolytope P) (hs : IsSimple P)
    (hO : IsAcyclicOrientation (graph P) O) (k : ℕ) : faceCount P k ≤ frameSum O k := by
  rw [← ncard_kFaceVertexSets hP]
  exact (isFrameSystem_kFaceVertexSets hP hs k).ncard_le_frameSum hO

/-- **Equality in (2) of Theorem 1** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): equality holds if and only if the orientation has exactly one sink
on every face of dimension `k`. -/
theorem faceCount_eq_frameSum_iff [Fintype (P.extremePoints ℝ)] (hP : IsPolytope P)
    (hs : IsSimple P) (hO : IsAcyclicOrientation (graph P) O) (k : ℕ) :
    faceCount P k = frameSum O k ↔ ∀ F, IsKFace P k F → ∃! v, IsSink O (vertexSetOfFace P F) v := by
  rw [← ncard_kFaceVertexSets hP, (isFrameSystem_kFaceVertexSets hP hs k).ncard_eq_frameSum_iff hO]
  exact forall_mem_image

/-- **AOF-orientations exist**: the graph of a simple polytope has an acyclic orientation with
exactly one sink on every nonempty face. -/
theorem exists_isObjectiveOrientation (hP : IsPolytope P) (hs : IsSimple P) :
    ∃ O, IsObjectiveOrientation P O := by
  have := hP.extremePoints_finite.fintype
  obtain ⟨O, hO, hsink⟩ := (isSimpleFaceSystem hP hs).exists_unique_sinks
  exact ⟨O, hO, fun F hF hne => hsink _ ⟨F, hF, hne, rfl⟩⟩

/-- For an AOF-orientation the number of the faces of dimension `k` is `frameSum O k`. -/
theorem IsObjectiveOrientation.faceCount_eq_frameSum [Fintype (P.extremePoints ℝ)]
    (hO : IsObjectiveOrientation P O) (hP : IsPolytope P) (hs : IsSimple P) (k : ℕ) :
    faceCount P k = frameSum O k :=
  (faceCount_eq_frameSum_iff hP hs hO.isAcyclicOrientation k).mpr fun F hF =>
    hO.existsUnique_isSink F hF.1 hF.2.1

/-- **Corollary 2** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*,
arXiv:math/0012204): a `k`-system of the graph of a simple polytope is the system of the faces of
dimension `k` if and only if it has the maximal number of members among all `k`-systems. -/
theorem IsFrameSystem.eq_kFaceVertexSets_iff_forall_ncard_le
    (h𝒮 : IsFrameSystem (graph P) k 𝒮) (hP : IsPolytope P) (hs : IsSimple P) :
    𝒮 = kFaceVertexSets P k ↔ ∀ 𝒯, IsFrameSystem (graph P) k 𝒯 → 𝒯.ncard ≤ 𝒮.ncard := by
  constructor
  · rintro rfl 𝒯 h𝒯
    exact (h𝒯.ncard_le_faceCount hP hs).trans (ncard_kFaceVertexSets hP k).ge
  · intro h
    refine (h𝒮.ncard_eq_faceCount_iff hP hs).mp ((h𝒮.ncard_le_faceCount hP hs).antisymm ?_)
    exact (ncard_kFaceVertexSets hP k).ge.trans (h _ (isFrameSystem_kFaceVertexSets hP hs k))

/-- **Corollary 3, the first case** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): a `k`-system is the system of the faces of dimension `k` if and only
if there is an acyclic orientation `O` of the graph such that `frameSum O k` is the number of the
members. -/
theorem IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq [Fintype (P.extremePoints ℝ)]
    (h𝒮 : IsFrameSystem (graph P) k 𝒮) (hP : IsPolytope P) (hs : IsSimple P) :
    𝒮 = kFaceVertexSets P k ↔ ∃ O, IsAcyclicOrientation (graph P) O ∧ frameSum O k = 𝒮.ncard := by
  constructor
  · intro h
    obtain ⟨O, hO⟩ := exists_isObjectiveOrientation hP hs
    refine ⟨O, hO.isAcyclicOrientation, ?_⟩
    rw [← hO.faceCount_eq_frameSum hP hs, (h𝒮.ncard_eq_faceCount_iff hP hs).mpr h]
  · rintro ⟨O, hO, h⟩
    exact (h𝒮.ncard_eq_faceCount_iff hP hs).mp ((h𝒮.ncard_le_faceCount hP hs).antisymm
      ((faceCount_le_frameSum hP hs hO k).trans h.le))

/-- **Corollary 3, the second case** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): a `k`-system is different from the system of the faces of dimension
`k` if and only if there is a `k`-system with more members. -/
theorem IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt
    (h𝒮 : IsFrameSystem (graph P) k 𝒮) (hP : IsPolytope P) (hs : IsSimple P) :
    𝒮 ≠ kFaceVertexSets P k ↔ ∃ 𝒯, IsFrameSystem (graph P) k 𝒯 ∧ 𝒮.ncard < 𝒯.ncard := by
  rw [Ne, h𝒮.eq_kFaceVertexSets_iff_forall_ncard_le hP hs]
  push Not
  rfl

/-! ### Faces of dimension two -/

/-- **Two sinks on a face**: if an acyclic orientation of the graph of a simple polytope has two
sinks on a face `H` of dimension at least `k`, where `2 ≤ k`, then it has two sinks on a face of
dimension `k` that is contained in `H`. -/
theorem exists_isKFace_two_sinks (hP : IsPolytope P) (hs : IsSimple P)
    (hO : IsAcyclicOrientation (graph P) O) {H : Set E} (hH : IsFace P H) (hk : 2 ≤ k)
    (hkH : k ≤ affineDim H) {t₁ t₂ : P.extremePoints ℝ} (ht₁ : IsSink O (vertexSetOfFace P H) t₁)
    (ht₂ : IsSink O (vertexSetOfFace P H) t₂) (ht : t₁ ≠ t₂) :
    ∃ F, IsKFace P k F ∧ F ⊆ H ∧ ∃ s₁ s₂, IsSink O (vertexSetOfFace P F) s₁ ∧
      IsSink O (vertexSetOfFace P F) s₂ ∧ s₁ ≠ s₂ := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  obtain ⟨_, ⟨F, hF, rfl⟩, hFH, h⟩ := hO.exists_two_sinks
    (𝒮 := vertexSetOfFace P '' {F | IsKFace P k F ∧ F ⊆ H})
    (fun v w => reachable_of_isFace hP hH (fun _ h => h) v.2 w.2)
    (fun a ha b hb c hc hab hac hbc => by
      -- `a` and `k` of its neighbors in `H`, among them `b` and `c`, span a face
      obtain ⟨T, hbcT, hTH, hTk⟩ := exists_subsuperset_card_eq
        (s := {(b : E), (c : E)}) (t := neighbors P a ∩ H) (n := k)
        (insert_subset ⟨graph_adj_iff_mem_neighbors.mp hab, hb⟩
          (singleton_subset_iff.mpr ⟨graph_adj_iff_mem_neighbors.mp hac, hc⟩))
        (by rwa [ncard_pair (Subtype.coe_injective.ne hbc)])
        (by rwa [hs.ncard_neighbors_face hP hH a.2 ha])
      obtain ⟨F, hF, haF, hFT⟩ := hs.exists_face hP a.2 (hTH.trans inter_subset_left)
      have hFH : F ⊆ H := face_subset_of_neighbors hP hF hH a.2 haF ha
        (hFT ▸ hTH.trans inter_subset_right)
      have hdim : affineDim F = k := by rw [← hs.ncard_neighbors_face hP hF a.2 haF, hFT, hTk]
      have hTF : T ⊆ F := hFT ▸ inter_subset_right
      exact ⟨_, ⟨F, ⟨⟨hF, ⟨a, haF⟩, hdim⟩, hFH⟩, rfl⟩, fun v hv => hFH hv, haF,
        hTF (hbcT (mem_insert _ _)), hTF (hbcT (mem_insert_of_mem _ rfl))⟩) ht₁ ht₂ ht
  exact ⟨F, hF.1, hF.2, h⟩

/-- **Lemma 6** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*,
arXiv:math/0012204): let `P` be a simple polytope of dimension `d` and `2 ≤ k ≤ d`. If an acyclic
orientation of the graph has more than one global sink, then it has more than one sink on a face of
dimension `k`. -/
theorem exists_isKFace_two_sinks_of_two_sinks (hP : IsPolytope P) (hs : IsSimple P)
    (hO : IsAcyclicOrientation (graph P) O) (hk : 2 ≤ k) (hkP : k ≤ affineDim P)
    {t₁ t₂ : P.extremePoints ℝ} (ht₁ : ∀ w, ¬O t₁ w) (ht₂ : ∀ w, ¬O t₂ w) (ht : t₁ ≠ t₂) :
    ∃ F, IsKFace P k F ∧ ∃ s₁ s₂, IsSink O (vertexSetOfFace P F) s₁ ∧
      IsSink O (vertexSetOfFace P F) s₂ ∧ s₁ ≠ s₂ := by
  obtain ⟨F, hF, -, h⟩ := exists_isKFace_two_sinks hP hs hO (isFace_self P) hk hkP
    (t₁ := t₁) (t₂ := t₂) ⟨t₁.2.1, fun w _ => ht₁ w⟩ ⟨t₂.2.1, fun w _ => ht₂ w⟩ ht
  exact ⟨F, hF, h⟩

/-- **Theorem 5** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*,
arXiv:math/0012204): an acyclic orientation of the graph of a simple polytope with exactly one sink
on every face of dimension two is an AOF-orientation. -/
theorem isObjectiveOrientation_of_twoFaces (hP : IsPolytope P) (hs : IsSimple P)
    (hO : IsAcyclicOrientation (graph P) O)
    (h : ∀ F, IsKFace P 2 F → ∃! v, IsSink O (vertexSetOfFace P F) v) :
    IsObjectiveOrientation P O := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine ⟨hO, fun H hH hne => ?_⟩
  obtain ⟨v, hv⟩ := ((isSimpleFaceSystem hP hs).exists_good _ ⟨H, hH, hne, rfl⟩).1
  obtain ⟨t, ht, -⟩ := hO.exists_isSink hv
  refine ⟨t, ht, fun u hu => ?_⟩
  by_contra hut
  -- a face with two sinks has dimension at least two
  obtain ⟨_, ⟨F, hF, rfl⟩, -, s₁, s₂, hs₁, hs₂, hne'⟩ := hO.exists_two_sinks
    (𝒮 := vertexSetOfFace P '' {F | IsKFace P 2 F})
    (fun v w => reachable_of_isFace hP hH (fun _ h => h) v.2 w.2)
    (fun a ha b hb c hc hab hac hbc => by
      have hT : {(b : E), (c : E)} ⊆ neighbors P a := insert_subset
        (graph_adj_iff_mem_neighbors.mp hab)
        (singleton_subset_iff.mpr (graph_adj_iff_mem_neighbors.mp hac))
      obtain ⟨F, hF, haF, hFT⟩ := hs.exists_face hP a.2 hT
      have hTF : {(b : E), (c : E)} ⊆ F := hFT ▸ inter_subset_right
      have hFH : F ⊆ H := face_subset_of_neighbors hP hF hH a.2 haF ha
        (hFT ▸ insert_subset hb (singleton_subset_iff.mpr hc))
      have hdim : affineDim F = 2 := by
        rw [← hs.ncard_neighbors_face hP hF a.2 haF, hFT, ncard_pair (Subtype.coe_injective.ne hbc)]
      exact ⟨_, ⟨F, ⟨hF, ⟨a, haF⟩, hdim⟩, rfl⟩, fun v hv => hFH hv, haF,
        hTF (mem_insert _ _), hTF (mem_insert_of_mem _ rfl)⟩) hu ht hut
  exact hne' ((h F hF).unique hs₁ hs₂)

/-- An acyclic orientation is an AOF-orientation if and only if `frameSum O 2` is the number of the
faces of dimension two. -/
theorem isObjectiveOrientation_iff_faceCount_two [Fintype (P.extremePoints ℝ)] (hP : IsPolytope P)
    (hs : IsSimple P) (hO : IsAcyclicOrientation (graph P) O) :
    IsObjectiveOrientation P O ↔ faceCount P 2 = frameSum O 2 :=
  ⟨fun h => h.faceCount_eq_frameSum hP hs 2, fun h => isObjectiveOrientation_of_twoFaces hP hs hO
    ((faceCount_eq_frameSum_iff hP hs hO 2).mp h)⟩

/-- **AOF-orientations as minimizers** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a
simple polytope*, arXiv:math/0012204, Section 2): the AOF-orientations are the acyclic orientations
with the least number `frameSum O 2`. -/
theorem isObjectiveOrientation_iff_forall_frameSum_two_le [Fintype (P.extremePoints ℝ)]
    (hP : IsPolytope P) (hs : IsSimple P) (hO : IsAcyclicOrientation (graph P) O) :
    IsObjectiveOrientation P O ↔
      ∀ O', IsAcyclicOrientation (graph P) O' → frameSum O 2 ≤ frameSum O' 2 := by
  rw [isObjectiveOrientation_iff_faceCount_two hP hs hO]
  constructor
  · exact fun h O' hO' => h ▸ faceCount_le_frameSum hP hs hO' 2
  · intro h
    obtain ⟨O', hO'⟩ := exists_isObjectiveOrientation hP hs
    exact (faceCount_le_frameSum hP hs hO 2).antisymm
      ((h O' hO'.isAcyclicOrientation).trans (hO'.faceCount_eq_frameSum hP hs 2).ge)

/-- **Corollary 4, the first case** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): an acyclic orientation `O` of the graph of a simple polytope is an
AOF-orientation if and only if there is a `2`-system with `frameSum O 2` members. -/
theorem isObjectiveOrientation_iff_exists_isFrameSystem [Fintype (P.extremePoints ℝ)]
    (hP : IsPolytope P) (hs : IsSimple P) (hO : IsAcyclicOrientation (graph P) O) :
    IsObjectiveOrientation P O ↔
      ∃ 𝒮, IsFrameSystem (graph P) 2 𝒮 ∧ 𝒮.ncard = frameSum O 2 := by
  rw [isObjectiveOrientation_iff_faceCount_two hP hs hO]
  constructor
  · exact fun h => ⟨_, isFrameSystem_kFaceVertexSets hP hs 2, (ncard_kFaceVertexSets hP 2).trans h⟩
  · rintro ⟨𝒮, h𝒮, h⟩
    exact (faceCount_le_frameSum hP hs hO 2).antisymm (h ▸ h𝒮.ncard_le_faceCount hP hs)

/-- **Corollary 4, the second case** (M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple
polytope*, arXiv:math/0012204): an acyclic orientation `O` is not an AOF-orientation if and only if
there is an acyclic orientation `O'` such that `frameSum O' 2` is less than `frameSum O 2`. -/
theorem not_isObjectiveOrientation_iff_exists_frameSum_lt [Fintype (P.extremePoints ℝ)]
    (hP : IsPolytope P) (hs : IsSimple P) (hO : IsAcyclicOrientation (graph P) O) :
    ¬IsObjectiveOrientation P O ↔
      ∃ O', IsAcyclicOrientation (graph P) O' ∧ frameSum O' 2 < frameSum O 2 := by
  rw [isObjectiveOrientation_iff_forall_frameSum_two_le hP hs hO]
  push Not
  rfl

end TopComb.Polytopes
