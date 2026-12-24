module

public import Mathlib.Topology.MetricSpace.Closeds

/-!
# The Hausdorff metric on nonempty closed subsets

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.3, p. 248. For a bounded
metric space `E`, let `r(A, B) = sup {d(x, B) | x ∈ A}` and `h(A, B) = max (r(A, B), r(B, A))`.
Then `h` is Mathlib's `Metric.hausdorffDist`. It vanishes on `A`, `B` exactly when `A` and `B`
have the same closure, so it is a metric on the set `F(E)` of nonempty closed subsets
(`NonemptyCloseds E`), which is complete if `E` is complete and compact if `E` is compact.

* `hausdorffDist_eq_max_sSup`: `h` in terms of the numbers `r(A, B)`;
* `NonemptyCloseds.tendsto_iff_forall_exists_dist_lt`: convergence `X_i → X` (display (3.1));
* `NonemptyCloseds.eq_iInter_closure_iUnion`: if `X_n → X`, then `X` is the intersection of the
  closures of the sets `⋃_p X_{n+p}`;
* `NonemptyCloseds.ofNonemptyCompacts`: for compact `E`, an isometry of the space of nonempty
  compact subsets onto `F(E)`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TopologicalSpace Metric

namespace TopComb

/-- **The Hausdorff distance** `h(A, B) = max (r(A, B), r(B, A))` with
`r(A, B) = sup {d(x, B) | x ∈ A}` (tom Dieck, *Transformation Groups*, Section IV.3 (p. 248)), for
nonempty subsets of a bounded metric space. -/
theorem hausdorffDist_eq_max_sSup {E : Type*} [PseudoMetricSpace E] [BoundedSpace E] {A B : Set E}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    hausdorffDist A B =
      max (sSup ((fun x => infDist x B) '' A)) (sSup ((fun x => infDist x A) '' B)) := by
  have hfin : ∀ {A B : Set E}, A.Nonempty → B.Nonempty → hausdorffEDist A B ≠ ⊤ :=
    fun hA hB => hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB
      (Bornology.IsBounded.all _) (Bornology.IsBounded.all _)
  have hle : ∀ {A B : Set E}, A.Nonempty → B.Nonempty →
      ∀ y ∈ (fun x => infDist x B) '' A, y ≤ hausdorffDist A B := by
    rintro A B hA hB _ ⟨x, hx, rfl⟩
    exact infDist_le_hausdorffDist_of_mem hx (hfin hA hB)
  refine le_antisymm (hausdorffDist_le_of_infDist ?_ (fun x hx => ?_) fun x hx => ?_)
    (max_le (csSup_le (hA.image _) (hle hA hB)) (csSup_le (hB.image _) fun y hy => ?_))
  · obtain ⟨x, hx⟩ := hA
    exact (infDist_nonneg.trans (le_csSup ⟨_, hle ⟨x, hx⟩ hB⟩ (mem_image_of_mem _ hx))).trans
      (le_max_left _ _)
  · exact (le_csSup ⟨_, hle hA hB⟩ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · exact (le_csSup ⟨_, hle hB hA⟩ (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [hausdorffDist_comm]
    exact hle hB hA y hy

/-- **The set `F(E)`** of nonempty closed subsets of `E` (tom Dieck, *Transformation Groups*,
Section IV.3 (p. 248)). For a bounded metric space `E` it carries the Hausdorff metric. -/
def NonemptyCloseds (E : Type*) [TopologicalSpace E] : Type _ :=
  {A : Closeds E // (A : Set E).Nonempty}

namespace NonemptyCloseds

section Basic

variable {E : Type*} [TopologicalSpace E]

instance : SetLike (NonemptyCloseds E) E where
  coe A := (A.1 : Set E)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

theorem isClosed (A : NonemptyCloseds E) : IsClosed (A : Set E) := A.1.isClosed

theorem nonempty (A : NonemptyCloseds E) : (A : Set E).Nonempty := A.2

/-- A nonempty compact subset of a Hausdorff space as a nonempty closed subset. -/
def ofNonemptyCompacts [T2Space E] (K : NonemptyCompacts E) : NonemptyCloseds E :=
  ⟨⟨K, K.isCompact.isClosed⟩, K.nonempty⟩

@[simp]
theorem coe_ofNonemptyCompacts [T2Space E] (K : NonemptyCompacts E) :
    (ofNonemptyCompacts K : Set E) = K :=
  rfl

/-- In a compact Hausdorff space the nonempty closed subsets are the nonempty compact subsets. -/
theorem bijective_ofNonemptyCompacts [T2Space E] [CompactSpace E] :
    Function.Bijective (ofNonemptyCompacts (E := E)) :=
  ⟨fun _ _ h => SetLike.coe_injective (congrArg (fun A : NonemptyCloseds E => (A : Set E)) h),
    fun A => ⟨⟨⟨A, A.isClosed.isCompact⟩, A.nonempty⟩, rfl⟩⟩

end Basic

variable {E : Type*} [MetricSpace E] [BoundedSpace E]

instance instEMetricSpace : EMetricSpace (NonemptyCloseds E) :=
  inferInstanceAs (EMetricSpace {A : Closeds E // (A : Set E).Nonempty})

omit [BoundedSpace E] in
theorem edist_eq (A B : NonemptyCloseds E) : edist A B = hausdorffEDist (A : Set E) B := rfl

/-- **The Hausdorff metric** on the nonempty closed subsets of a bounded metric space (tom Dieck,
*Transformation Groups*, Section IV.3 (p. 248)). -/
instance : MetricSpace (NonemptyCloseds E) :=
  EMetricSpace.toMetricSpace fun A B => by
    rw [edist_eq]
    exact hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      (Bornology.IsBounded.all _) (Bornology.IsBounded.all _)

theorem dist_eq (A B : NonemptyCloseds E) : dist A B = hausdorffDist (A : Set E) B := rfl

omit [BoundedSpace E] in
/-- `F(E)` as a subspace of the space of all closed subsets, which is an open and closed subset:
the empty set has infinite distance from the nonempty closed subsets. -/
theorem isClosedEmbedding_val :
    IsClosedEmbedding (Subtype.val : NonemptyCloseds E → Closeds E) := by
  refine ⟨(Isometry.isEmbedding fun _ _ => rfl :
    IsEmbedding (Subtype.val : NonemptyCloseds E → Closeds E)), ?_⟩
  rw [← isOpen_compl_iff, EMetric.isOpen_iff]
  intro A hA
  refine ⟨1, one_pos, fun B hB => ?_⟩
  rintro ⟨B, rfl⟩
  have hA' : (A : Set E) = ∅ := by
    by_contra h
    exact hA ⟨⟨A, nonempty_iff_ne_empty.2 h⟩, rfl⟩
  have : edist B.1 A = ⊤ := by
    rw [Closeds.edist_eq, hA']
    exact hausdorffEDist_empty B.2
  rw [Metric.mem_eball, this] at hB
  exact absurd hB (by simp)

/-- **If `E` is complete, then `F(E)` is complete.** -/
instance [CompleteSpace E] : CompleteSpace (NonemptyCloseds E) :=
  have h : IsUniformInducing (Subtype.val : NonemptyCloseds E → Closeds E) :=
    Isometry.isUniformInducing fun _ _ => rfl
  h.completeSpace isClosedEmbedding_val.isClosed_range.isComplete

/-- **If `E` is compact, then `F(E)` is compact.** -/
instance [CompactSpace E] : CompactSpace (NonemptyCloseds E) :=
  isClosedEmbedding_val.compactSpace

omit [BoundedSpace E] in
/-- The nonempty compact subsets with the Hausdorff metric are isometrically embedded in `F(E)`;
for compact `E` this is an isometry onto `F(E)` (`bijective_ofNonemptyCompacts`). -/
theorem isometry_ofNonemptyCompacts : Isometry (ofNonemptyCompacts (E := E)) := fun _ _ => rfl

/-- **Convergence in `F(E)`** (tom Dieck, *Transformation Groups*, display IV.(3.1) (p. 248)):
`X i → A` exactly when for every `ε > 0` and all large `i`, every `x ∈ X i` has a `y ∈ A` with
`d(x, y) < ε`, and every `x ∈ A` has a `y ∈ X i` with `d(x, y) < ε`. -/
theorem tendsto_iff_forall_exists_dist_lt {ι : Type*} {l : Filter ι} {X : ι → NonemptyCloseds E}
    {A : NonemptyCloseds E} :
    Tendsto X l (𝓝 A) ↔ ∀ ε > 0, ∀ᶠ i in l,
      (∀ x ∈ X i, ∃ y ∈ A, dist x y < ε) ∧ ∀ x ∈ A, ∃ y ∈ X i, dist x y < ε := by
  have hfin : ∀ i, hausdorffEDist (X i : Set E) A ≠ ⊤ := fun i =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded (X i).nonempty A.nonempty
      (Bornology.IsBounded.all _) (Bornology.IsBounded.all _)
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with i hi
    rw [dist_eq] at hi
    refine ⟨fun x hx => exists_dist_lt_of_hausdorffDist_lt hx hi (hfin i), fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hi (hfin i)
    exact ⟨y, hy, by rwa [dist_comm]⟩
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with i hi
    rw [dist_eq]
    refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le (fun x hx => ?_)
      fun x hx => ?_) (half_lt_self hε)
    · exact (hi.1 x hx).imp fun y hy => ⟨hy.1, hy.2.le⟩
    · exact (hi.2 x hx).imp fun y hy => ⟨hy.1, hy.2.le⟩

/-- **The limit as an intersection** (tom Dieck, *Transformation Groups*, Section IV.3 (p. 248)):
if `X n → A` in `F(E)`, then `A` is the intersection of the closures of the sets
`⋃_p X (n + p)`. -/
theorem eq_iInter_closure_iUnion {X : ℕ → NonemptyCloseds E} {A : NonemptyCloseds E}
    (h : Tendsto X atTop (𝓝 A)) :
    (A : Set E) = ⋂ n, closure (⋃ p, (X (n + p) : Set E)) := by
  rw [tendsto_iff_forall_exists_dist_lt] at h
  refine Subset.antisymm (fun x hx => mem_iInter.2 fun n => ?_) fun x hx => ?_
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h ε hε)
    obtain ⟨y, hy, hxy⟩ := (hm (n + m) (Nat.le_add_left _ _)).2 x hx
    exact ⟨y, mem_iUnion.2 ⟨m, hy⟩, hxy⟩
  · rw [← A.isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hx m) (ε / 2) (half_pos hε)
    obtain ⟨p, hp⟩ := mem_iUnion.1 hy
    obtain ⟨z, hz, hyz⟩ := (hm (m + p) (Nat.le_add_right _ _)).1 y hp
    exact ⟨z, hz, (dist_triangle x y z).trans_lt (by linarith)⟩

end NonemptyCloseds

end TopComb
