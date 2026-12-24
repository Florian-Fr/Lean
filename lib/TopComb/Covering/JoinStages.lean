module

public import TopComb.SerreCollapse.OneSkeleton
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinConnectivity

/-!
# The universal space of a discrete group as an increasing union of finite joins

The universal space `EΓ` of a discrete group `Γ` is the realization `TauCeti.universalGSpace Γ` of
the join of countably many copies of `Γ`, with the weak topology and the diagonal action. This file
describes it as the union of the sequence

`Γ ⊂ Γ * Γ ⊂ Γ * Γ * Γ ⊂ ⋯`

of the joins of the first `n + 1` copies.

* `TopComb.joinStage Γ n`: the points whose coordinates vanish outside the first `n + 1` copies;
* `TopComb.joinStageHomeomorph`: this subspace is the join of `n + 1` copies of `Γ`;
* `TopComb.isClosed_joinStage`, `TopComb.joinStage_mono`, `TopComb.iUnion_joinStage`,
  `TopComb.isClosed_iff_joinStage`, `TopComb.continuous_iff_joinStage`: the subspaces are closed,
  they increase, and `EΓ` is their union with the colimit topology;
* `TopComb.isConnBelow_joinStage`: the homotopy groups of the join of `n + 1` copies vanish in
  dimensions less than `n`.
-/

@[expose] public section

open Set Topology TauCeti AbstractSimplicialComplex

namespace TopComb

universe u

variable (Γ : Type u) [Group Γ]

/-- The **join of the first `n + 1` copies** of the group `Γ` inside of the universal space: the
points whose coordinates vanish on all copies of `Γ` with an index greater than `n`. It is invariant
under the action of `Γ`. -/
def joinStage (n : ℕ) : SubMulAction Γ (universalGSpace Γ) where
  carrier := {x | ∀ v ∈ x.1.support, v.1 ≤ n}
  smul_mem' g x hx v hv := by
    refine hx ⟨v.1, g⁻¹ * v.2⟩ ?_
    rw [Finsupp.mem_support_iff] at hv ⊢
    rwa [universalGSpace_smul_apply] at hv

variable {Γ}

/-- A point belongs to the join of the first `n + 1` copies if and only if its coordinates vanish on
the other copies. -/
theorem mem_joinStage_iff {n : ℕ} {x : universalGSpace Γ} :
    x ∈ joinStage Γ n ↔ ∀ v ∈ x.1.support, v.1 ≤ n := Iff.rfl

variable (Γ) in
/-- The joins of the first copies of `Γ` form an increasing sequence. -/
theorem joinStage_mono : Monotone fun n ↦ (joinStage Γ n : Set (universalGSpace Γ)) :=
  fun _ _ h _ hx v hv ↦ (hx v hv).trans h

/-- Each point of the universal space belongs to the join of finitely many copies of `Γ`. -/
theorem exists_mem_joinStage (x : universalGSpace Γ) : ∃ n, x ∈ joinStage Γ n :=
  ⟨x.1.support.sup Sigma.fst, fun _ hv ↦ Finset.le_sup (f := Sigma.fst) hv⟩

variable (Γ) in
/-- The universal space is the union of the joins of finitely many copies of `Γ`. -/
theorem iUnion_joinStage : ⋃ n, (joinStage Γ n : Set (universalGSpace Γ)) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 (exists_mem_joinStage x)

/-- The inclusion of the vertices of the join of `n + 1` copies into the vertices of the countable
join. -/
def joinStageVertex (Γ : Type u) (n : ℕ) : (Σ _ : Fin (n + 1), Γ) ↪ Σ _ : ℕ, Γ where
  toFun v := ⟨v.1, v.2⟩
  inj' v w h := by
    obtain ⟨i, g⟩ := v
    obtain ⟨j, g'⟩ := w
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := Fin.ext h₁
    exact congrArg _ (eq_of_heq h₂)

omit [Group Γ] in
/-- The faces of the countable join with vertices in the first `n + 1` copies are the images of the
faces of the join of `n + 1` copies. -/
theorem mem_map_joinStageVertex_iff [DecidableEq (Σ _ : ℕ, Γ)] {n : ℕ} {σ : Finset (Σ _ : ℕ, Γ)} :
    σ ∈ (indexedJoin fun _ : Fin (n + 1) ↦ Γ).toPreAbstractSimplicialComplex.map
      (joinStageVertex Γ n) ↔ σ ∈ indexedJoin (fun _ : ℕ ↦ Γ) ∧ ∀ v ∈ σ, v.1 ≤ n := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hne, hinj⟩ := mem_indexedJoin_iff.1 hτ
    refine ⟨mem_indexedJoin_iff.2 ⟨hne.image _, ?_⟩, ?_⟩
    · intro v hv w hw hvw
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      exact congrArg _ (hinj hv' hw' (Fin.ext hvw))
    · intro v hv
      obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hv
      exact Nat.lt_succ_iff.1 v'.1.2
  · rintro ⟨hσ, hle⟩
    obtain ⟨hne, hinj⟩ := mem_indexedJoin_iff.1 hσ
    have himg : (σ.preimage (joinStageVertex Γ n) (joinStageVertex Γ n).injective.injOn).image
        (joinStageVertex Γ n) = σ := by
      classical
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem fun v hv ↦
        ⟨⟨⟨v.1, Nat.lt_succ_iff.2 (hle v hv)⟩, v.2⟩, rfl⟩
    refine ⟨_, mem_indexedJoin_iff.2 ⟨?_, ?_⟩, himg⟩
    · rw [← Finset.image_nonempty (f := joinStageVertex Γ n), himg]
      exact hne
    · intro v hv w hw hvw
      rw [Finset.mem_coe, Finset.mem_preimage] at hv hw
      exact (joinStageVertex Γ n).injective (hinj hv hw (congrArg Fin.val hvw))

/-- The points of the join of the first `n + 1` copies are the points whose support is the image of
a face of the join of `n + 1` copies. -/
theorem support_mem_map_joinStageVertex_iff [DecidableEq (Σ _ : ℕ, Γ)] {n : ℕ}
    (x : universalGSpace Γ) :
    x.1.support ∈ (indexedJoin fun _ : Fin (n + 1) ↦ Γ).toPreAbstractSimplicialComplex.map
      (joinStageVertex Γ n) ↔ x ∈ joinStage Γ n :=
  mem_map_joinStageVertex_iff.trans (and_iff_right (support_mem _ x))

/-- **The join of `n + 1` copies.** The subspace of the universal space given by the first `n + 1`
copies of `Γ` is homeomorphic to the realization of the join of `n + 1` copies of `Γ`. -/
noncomputable def joinStageHomeomorph (Γ : Type u) [Group Γ] (n : ℕ) :
    (indexedJoin fun _ : Fin (n + 1) ↦ Γ).Realization ≃ₜ joinStage Γ n :=
  letI := Classical.decEq (Σ _ : ℕ, Γ)
  (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (L := indexedJoin fun _ : ℕ ↦ Γ) _ (joinStageVertex Γ n) rfl rfl
    fun _ h ↦ (mem_map_joinStageVertex_iff (n := n).1 h).1).trans
  (Homeomorph.setCongr (s := {x : universalGSpace Γ | x.1.support ∈
      (indexedJoin fun _ : Fin (n + 1) ↦ Γ).toPreAbstractSimplicialComplex.map
        (joinStageVertex Γ n)}) (t := (joinStage Γ n : Set (universalGSpace Γ))) (Set.ext fun x ↦
    support_mem_map_joinStageVertex_iff x))

/-- The homeomorphism from the join of `n + 1` copies relabels the coordinates. -/
theorem joinStageHomeomorph_val {n : ℕ} (x : (indexedJoin fun _ : Fin (n + 1) ↦ Γ).Realization) :
    (joinStageHomeomorph Γ n x).1.1 = Finsupp.mapDomain (joinStageVertex Γ n) x.1 := by
  let := Classical.decEq (Σ _ : ℕ, Γ)
  exact PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val
    (L := indexedJoin fun _ : ℕ ↦ Γ) _ (joinStageVertex Γ n) rfl rfl
    (fun _ h ↦ (mem_map_joinStageVertex_iff (n := n).1 h).1) x

variable (Γ) in
/-- The join of the first `n + 1` copies is closed in the universal space. -/
theorem isClosed_joinStage (n : ℕ) : IsClosed (joinStage Γ n : Set (universalGSpace Γ)) := by
  let := Classical.decEq (Σ _ : ℕ, Γ)
  have h := isClosed_setOf_support_mem (L := indexedJoin fun _ : ℕ ↦ Γ)
    (P := (indexedJoin fun _ : Fin (n + 1) ↦ Γ).toPreAbstractSimplicialComplex.map
      (joinStageVertex Γ n)) fun _ h ↦ (mem_map_joinStageVertex_iff (n := n).1 h).1
  exact (congrArg IsClosed (Set.ext fun x ↦ support_mem_map_joinStageVertex_iff x)).mp h

/-- **Colimit topology.** A subset of the universal space is closed if and only if its intersections
with the joins of finitely many copies of `Γ` are closed. -/
theorem isClosed_iff_joinStage {S : Set (universalGSpace Γ)} :
    IsClosed S ↔ ∀ n, IsClosed (S ∩ joinStage Γ n) := by
  refine ⟨fun h n ↦ h.inter (isClosed_joinStage Γ n), fun h ↦ ?_⟩
  refine isClosed_of_faceInclusion (L := indexedJoin fun _ : ℕ ↦ Γ) le_rfl
    (fun x _ ↦ support_mem _ x) fun σ hσ ↦ ?_
  let n := σ.sup Sigma.fst
  refine (congrArg IsClosed (Set.ext fun x ↦ ?_)).mp
    ((h n).preimage (continuous_faceInclusion (indexedJoin fun _ : ℕ ↦ Γ) ⟨σ, hσ⟩))
  refine and_iff_left fun v hv ↦ Finset.le_sup (f := Sigma.fst) ?_
  rw [faceInclusion_val] at hv
  exact StandardSimplex.support_subset x hv

/-- **Colimit topology.** A map from the universal space is continuous if and only if its
restrictions to the joins of finitely many copies of `Γ` are continuous. -/
theorem continuous_iff_joinStage {Z : Type*} [TopologicalSpace Z] {f : universalGSpace Γ → Z} :
    Continuous f ↔ ∀ n, ContinuousOn f (joinStage Γ n) := by
  refine ⟨fun h n ↦ h.continuousOn, fun h ↦ continuous_iff_isClosed.2 fun S hS ↦
    isClosed_iff_joinStage.2 fun n ↦ ?_⟩
  rw [inter_comm]
  exact (h n).preimage_isClosed_of_isClosed (isClosed_joinStage Γ n) hS

variable (Γ) in
/-- **Connectivity of the finite joins.** The join of `n + 1` copies of `Γ` is not empty and its
homotopy groups in dimensions less than `n` vanish, for all base points. -/
theorem isConnBelow_joinStage (n : ℕ) : TopologicalSpace.IsConnBelow n (joinStage Γ n) :=
  (TopologicalSpace.IsConnBelow.homeomorph_iff (joinStageHomeomorph Γ n) n).1
    (TopologicalSpace.isConnBelow_indexedJoin_realization_succ fun _ ↦ Γ)

end TopComb
