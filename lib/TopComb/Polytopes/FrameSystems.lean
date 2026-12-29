module

public import Mathlib.Data.Nat.Choose.Sum
public import TopComb.Polytopes.AcyclicOrientations
public import TopComb.Polytopes.SimpleFaceSystem

/-!
# The k-systems of a graph

A `k`-frame of a graph `G` consists of a vertex `v` and `k` neighbors of `v`. A `k`-system is a
family of nonempty sets of vertices such that the induced subgraphs are `k`-regular and every
`k`-frame is contained in exactly one member. For a simple polytope the vertex sets of the faces of
dimension `k` are a `k`-system of its graph.

For an acyclic orientation `O` let `frameSum O k` be the sum of the binomial coefficients
`(in-degree of v).choose k`. This is the number of the `k`-frames such that all edges are directed
to `v`.

* `TopComb.Polytopes.IsFrameSystem.ncard_le_frameSum`, `ncard_eq_frameSum_iff`: a `k`-system has at
  most `frameSum O k` members, with equality if and only if `O` has exactly one sink on every
  member.
* `TopComb.Polytopes.IsSimpleFaceSystem.ncard_le_ncard_regularPart`,
  `TopComb.Polytopes.IsSimpleFaceSystem.eq_regularPart`: **among the `k`-systems of the graph of a
  simple polytope the system of the faces of dimension `k` is the only one with the maximal number
  of members**. The statements are formulated for families of sets of vertices with the properties
  in `TopComb.Polytopes.IsSimpleFaceSystem`.

## References

* M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*, arXiv:math/0012204.
* G. Kalai, *A simple way to tell a simple polytope from its graph*, J. Combin. Theory Ser. A 49
  (1988), 381–383.
-/

@[expose] public section

open Set

namespace TopComb.Polytopes

variable {V : Type*} {G : SimpleGraph V} {O : V → V → Prop} {𝒮 𝓕 : Set (Set V)} {k : ℕ}

/-- A `k`-system of a graph: a family of nonempty sets of vertices with `k`-regular induced
subgraphs such that every vertex `v` and every set `T` of `k` neighbors of `v` are contained in
exactly one member. -/
structure IsFrameSystem (G : SimpleGraph V) (k : ℕ) (𝒮 : Set (Set V)) : Prop where
  /-- The members are nonempty. -/
  nonempty : ∀ S ∈ 𝒮, S.Nonempty
  /-- The induced subgraphs are `k`-regular. -/
  regular : ∀ S ∈ 𝒮, ∀ v ∈ S, (G.neighborSet v ∩ S).ncard = k
  /-- Every frame is contained in exactly one member. -/
  existsUnique : ∀ v, ∀ T ⊆ G.neighborSet v, T.ncard = k → ∃! S, S ∈ 𝒮 ∧ insert v T ⊆ S

/-- The number of the vertices of in-degree `i`. -/
noncomputable def indegreeCount (O : V → V → Prop) (i : ℕ) : ℕ :=
  {v | (inNeighbors O v).ncard = i}.ncard

/-- The sum of the binomial coefficients `(in-degree of v).choose k` over all vertices `v`. -/
noncomputable def frameSum [Fintype V] (O : V → V → Prop) (k : ℕ) : ℕ :=
  ∑ v, (inNeighbors O v).ncard.choose k

/-- The sum in terms of the numbers of the vertices of given in-degrees. -/
theorem frameSum_eq_sum_indegreeCount [Fintype V] {d : ℕ}
    (hd : ∀ v, (inNeighbors O v).ncard ≤ d) (k : ℕ) :
    frameSum O k = ∑ i ∈ Finset.range (d + 1), indegreeCount O i * i.choose k := by
  classical
  rw [frameSum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (d + 1)) (g := fun v => (inNeighbors O v).ncard)
    fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hd v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2], Finset.sum_const,
    smul_eq_mul, indegreeCount, ← ncard_coe_finset]
  congr 2
  ext v
  simp

/-- Kalai's sum of the numbers `2 ^ (in-degree of v)` is the sum of the numbers `frameSum O k`. -/
theorem sum_frameSum [Fintype V] {d : ℕ} (hd : ∀ v, (inNeighbors O v).ncard ≤ d) :
    ∑ k ∈ Finset.range (d + 1), frameSum O k = ∑ v, 2 ^ (inNeighbors O v).ncard := by
  simp only [frameSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Nat.sum_range_choose]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hd v))) fun i _ hi => ?_).symm
  exact Nat.choose_eq_zero_of_lt (by simpa using hi)

namespace IsFrameSystem

variable [Fintype V]

/-- The pairs of a member of the system and a sink on it are counted by `frameSum O k`. -/
theorem ncard_sinks (h : IsFrameSystem G k 𝒮) (hO : IsAcyclicOrientation G O) :
    {p : Set V × V | p.1 ∈ 𝒮 ∧ IsSink O p.1 p.2}.ncard = frameSum O k := by
  classical
  have hsum : frameSum O k = (Finset.univ.sigma fun v : V =>
      (inNeighbors O v).toFinset.powersetCard k).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powersetCard, ncard_eq_toFinset_card']
  have hset : ∀ (v : V) (T : Finset V), (⟨v, T⟩ : (_ : V) × Finset V) ∈
      (Finset.univ.sigma fun v : V => (inNeighbors O v).toFinset.powersetCard k) ↔
        (T : Set V) ⊆ inNeighbors O v ∧ (T : Set V).ncard = k := fun v T => by
    rw [Finset.mem_sigma, Finset.mem_powersetCard, subset_toFinset, ncard_coe_finset]
    simp
  rw [hsum, ← ncard_coe_finset]
  refine ncard_congr (fun p _ => ⟨p.2, (G.neighborSet p.2 ∩ p.1).toFinset⟩) ?_ ?_ ?_
  · rintro ⟨S, v⟩ ⟨hS, hv⟩
    rw [Finset.mem_coe, hset, coe_toFinset]
    exact ⟨hO.neighborSet_inter_subset hv, h.regular S hS v hv.1⟩
  · rintro ⟨S, v⟩ ⟨S', v'⟩ ⟨hS, hv⟩ ⟨hS', hv'⟩ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    rw [heq_eq_eq, toFinset_inj] at heq
    refine Prod.ext ((h.existsUnique v _ inter_subset_left (h.regular S hS v hv.1)).unique
      ⟨hS, insert_subset hv.1 inter_subset_right⟩
      ⟨hS', insert_subset hv'.1 (heq.trans_subset inter_subset_right)⟩) rfl
  · rintro ⟨v, T⟩ hT
    rw [Finset.mem_coe, hset] at hT
    obtain ⟨S, ⟨hS, hvT⟩, -⟩ := h.existsUnique v T (hT.1.trans (hO.inNeighbors_subset v)) hT.2
    have hTS : (T : Set V) = G.neighborSet v ∩ S := by
      refine eq_of_subset_of_ncard_le (subset_inter (hT.1.trans (hO.inNeighbors_subset v))
        ((subset_insert _ _).trans hvT)) ?_ (toFinite _)
      rw [h.regular S hS v (hvT (mem_insert _ _)), hT.2]
    refine ⟨(S, v), ⟨hS, hvT (mem_insert _ _), fun w hw hvw => ?_⟩, ?_⟩
    · have : w ∈ (T : Set V) := hTS ▸ ⟨(hO.adj_iff v w).mpr (.inl hvw), hw⟩
      exact hO.asymm hvw (hT.1 this)
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      rw [← Finset.coe_inj, coe_toFinset, hTS]

private theorem image_sinks (h : IsFrameSystem G k 𝒮) (hO : IsAcyclicOrientation G O) :
    Prod.fst '' {p : Set V × V | p.1 ∈ 𝒮 ∧ IsSink O p.1 p.2} = 𝒮 := by
  ext S
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hS
    obtain ⟨v, hv⟩ := h.nonempty S hS
    obtain ⟨t, ht, -⟩ := hO.exists_isSink hv
    exact ⟨(S, t), ⟨hS, ht⟩, rfl⟩

/-- **The number of the members of a `k`-system** is at most `frameSum O k` for every acyclic
orientation `O`. -/
theorem ncard_le_frameSum (h : IsFrameSystem G k 𝒮) (hO : IsAcyclicOrientation G O) :
    𝒮.ncard ≤ frameSum O k := by
  conv_lhs => rw [← image_sinks h hO]
  rw [← h.ncard_sinks hO]
  exact ncard_image_le (toFinite _)

/-- **Equality** holds if and only if the orientation has exactly one sink on every member. -/
theorem ncard_eq_frameSum_iff (h : IsFrameSystem G k 𝒮) (hO : IsAcyclicOrientation G O) :
    𝒮.ncard = frameSum O k ↔ ∀ S ∈ 𝒮, ∃! v, IsSink O S v := by
  have key : 𝒮.ncard = frameSum O k ↔
      InjOn Prod.fst {p : Set V × V | p.1 ∈ 𝒮 ∧ IsSink O p.1 p.2} := by
    rw [← h.ncard_sinks hO, ← ncard_image_iff (toFinite _), image_sinks h hO]
  rw [key]
  constructor
  · intro hinj S hS
    obtain ⟨v, hv⟩ := h.nonempty S hS
    obtain ⟨t, ht, -⟩ := hO.exists_isSink hv
    exact ⟨t, ht, fun u hu => congrArg Prod.snd
      (hinj (x₁ := (S, u)) ⟨hS, hu⟩ (x₂ := (S, t)) ⟨hS, ht⟩ rfl)⟩
  · rintro huniq ⟨S, u⟩ ⟨hS, hu⟩ ⟨S', v⟩ ⟨-, hv⟩ (rfl : S = S')
    exact Prod.ext rfl ((huniq S hS).unique hu hv)

end IsFrameSystem

/-! ### The faces of dimension `k` -/

/-- The nonempty members of a family that induce `k`-regular subgraphs. For the faces of a simple
polytope these are the faces of dimension `k`. -/
def regularPart (G : SimpleGraph V) (𝓕 : Set (Set V)) (k : ℕ) : Set (Set V) :=
  {F ∈ 𝓕 | F.Nonempty ∧ ∀ v ∈ F, (G.neighborSet v ∩ F).ncard = k}

namespace IsSimpleFaceSystem

variable [Fintype V]

/-- The faces of dimension `k` are a `k`-system. -/
theorem isFrameSystem (h : IsSimpleFaceSystem G 𝓕) (k : ℕ) :
    IsFrameSystem G k (regularPart G 𝓕 k) := by
  refine ⟨fun S hS => hS.2.1, fun S hS => hS.2.2, fun v T hT hTk => ?_⟩
  obtain ⟨F, ⟨hF, hv, hFT⟩, huniq⟩ := h.existsUnique v T hT
  refine ⟨F, ⟨⟨hF, ⟨v, hv⟩, fun w hw => ?_⟩, insert_subset hv (hFT ▸ inter_subset_right)⟩, ?_⟩
  · rw [h.regular F hF w hw v hv, hFT, hTk]
  · rintro F' ⟨⟨hF', -, hreg⟩, hsub⟩
    have hv' := hsub (mem_insert _ _)
    refine huniq F' ⟨hF', hv', (eq_of_subset_of_ncard_le
      (subset_inter hT ((subset_insert _ _).trans hsub)) ?_ (toFinite _)).symm⟩
    rw [hreg v hv', hTk]

/-- For every face `F` there is an acyclic orientation with exactly one sink on every face and
without edges that are directed into `F`. -/
theorem exists_orientation (h : IsSimpleFaceSystem G 𝓕) {F : Set V} (hF : F ∈ 𝓕) :
    ∃ O : V → V → Prop, IsAcyclicOrientation G O ∧ (∀ S ∈ 𝓕, ∃! v, IsSink O S v) ∧
      ∀ v ∈ F, ∀ w ∉ F, ¬O w v := by
  obtain ⟨-, l, hl, hg, hini⟩ := h.exists_good F hF
  have hO := isAcyclicOrientation_ofLabeling G hl
  refine ⟨_, hO, fun S hS => ?_, fun v hv w hw hwv => (hini v hv w hw).asymm hwv.2⟩
  obtain ⟨v, hv⟩ := (h.exists_good S hS).1
  obtain ⟨t, ht, -⟩ := hO.exists_isSink hv
  have hmax : ∀ u, IsSink (orientationOfLabeling G l) S u → ∀ w ∈ S, l w ≤ l u := fun u hu =>
    hg S hS u hu.1 fun w hw huw => (hO.neighborSet_inter_subset hu ⟨huw, hw⟩).2
  exact ⟨t, ht, fun u hu => hl ((hmax t ht u hu.1).antisymm (hmax u hu t ht.1))⟩

/-- There is an acyclic orientation with exactly one sink on every face. -/
theorem exists_unique_sinks (h : IsSimpleFaceSystem G 𝓕) :
    ∃ O : V → V → Prop, IsAcyclicOrientation G O ∧ ∀ S ∈ 𝓕, ∃! v, IsSink O S v := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact ⟨fun _ _ => False, ⟨hV.elim, hV.elim⟩, fun S hS => hV.elim (h.exists_good S hS).1.some⟩
  · obtain ⟨F, ⟨hF, -⟩, -⟩ := h.existsUnique v ∅ (empty_subset _)
    obtain ⟨O, hO, hsink, -⟩ := h.exists_orientation hF
    exact ⟨O, hO, hsink⟩

/-- **The maximal number of members**: every `k`-system has at most as many members as there are
faces of dimension `k`. -/
theorem ncard_le_ncard_regularPart (h : IsSimpleFaceSystem G 𝓕) (h𝒮 : IsFrameSystem G k 𝒮) :
    𝒮.ncard ≤ (regularPart G 𝓕 k).ncard := by
  obtain ⟨O, hO, hsink⟩ := h.exists_unique_sinks
  rw [((h.isFrameSystem k).ncard_eq_frameSum_iff hO).mpr fun S hS => hsink S hS.1]
  exact h𝒮.ncard_le_frameSum hO

/-- **Uniqueness of the maximal `k`-system**: a `k`-system with as many members as there are faces
of dimension `k` consists of these faces. -/
theorem eq_regularPart (h : IsSimpleFaceSystem G 𝓕) (h𝒮 : IsFrameSystem G k 𝒮)
    (hcard : (regularPart G 𝓕 k).ncard ≤ 𝒮.ncard) : 𝒮 = regularPart G 𝓕 k := by
  refine (eq_of_subset_of_ncard_le (fun W hW => ?_) (h.ncard_le_ncard_regularPart h𝒮)
    (toFinite _)).symm
  obtain ⟨O, hO, hsink, hini⟩ := h.exists_orientation hW.1
  have hsink' := (h𝒮.ncard_eq_frameSum_iff hO).mp ((h𝒮.ncard_le_frameSum hO).antisymm
    ((((h.isFrameSystem k).ncard_eq_frameSum_iff hO).mpr fun S hS => hsink S hS.1) ▸ hcard))
  obtain ⟨t, ht, -⟩ := hsink W hW.1
  obtain ⟨S, ⟨hS, hTS⟩, -⟩ := h𝒮.existsUnique t (G.neighborSet t ∩ W) inter_subset_left
    (hW.2.2 t ht.1)
  have htS : t ∈ S := hTS (mem_insert _ _)
  have hnbr : G.neighborSet t ∩ S = G.neighborSet t ∩ W :=
    (eq_of_subset_of_ncard_le (subset_inter inter_subset_left ((subset_insert _ _).trans hTS))
      (by rw [h𝒮.regular S hS t htS, hW.2.2 t ht.1]) (toFinite _)).symm
  -- `t` is the sink on `S`
  have htsink : IsSink O S t := ⟨htS, fun w hw htw =>
    ht.2 w (hnbr.subset ⟨(hO.adj_iff t w).mpr (.inl htw), hw⟩).2 htw⟩
  -- from every vertex of `S` a directed path leads to `t`, so `S` is contained in `W`
  have hSW : S ⊆ W := fun v hv => by
    obtain ⟨s, hs, hvs⟩ := hO.exists_isSink hv
    obtain rfl := (hsink' S hS).unique hs htsink
    induction hvs using Relation.ReflTransGen.head_induction_on with
    | refl => exact ht.1
    | head hab _ ih =>
      by_contra ha
      exact hini _ (ih hab.2) _ ha hab.1
  -- both graphs are regular of degree `k` and `W` is connected
  have hnbr' : ∀ v ∈ S, G.neighborSet v ∩ S = G.neighborSet v ∩ W := fun v hv =>
    eq_of_subset_of_ncard_le (inter_subset_inter_right _ hSW)
      (by rw [h𝒮.regular S hS v hv, hW.2.2 v (hSW hv)]) (toFinite _)
  have : S = W := by
    refine hSW.antisymm fun w hw => ?_
    obtain ⟨p⟩ := h.preconnected W hW.1 ⟨t, ht.1⟩ ⟨w, hw⟩
    have key : ∀ (a b : W), (G.induce W).Walk a b → a.1 ∈ S → b.1 ∈ S := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih =>
        exact fun ha => ih ((hnbr' _ ha).symm.subset ⟨hab, Subtype.property _⟩).2
    exact key _ _ p htS
  exact this ▸ hS

end IsSimpleFaceSystem

end TopComb.Polytopes
