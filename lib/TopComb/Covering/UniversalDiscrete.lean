module

public import TopComb.BorelGeneralGroups.DiscreteComparison
public import TopComb.Covering.JoinStages
public import TopComb.Covering.PrincipalCharts
public import TopComb.GCW.Colimit
public import TopComb.GCW.Discrete
public import TopComb.GCW.FreeExtension
public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups

/-!
# Equivariant maps to the universal space of a discrete group

Let `Γ` be a discrete group and let `EΓ` be the join of countably many copies of `Γ` with the weak
topology (`TauCeti.universalGSpace Γ`).

* `TopComb.equivariantHomotopic_universalGSpace`: any two equivariant maps from a space with an
  action of `Γ` to `EΓ` are equivariantly homotopic;
* `TopComb.RelGCWComplex.exists_map_universalGSpace`: a free `Γ`-CW complex `X` has an equivariant
  map to `EΓ` which maps the `n`-skeleton to the join of the first `n + 1` copies of `Γ`, for all
  `n`;
* `TopComb.isUniversalPrincipal_universalGSpace`: the space `EΓ` is universal, and
  `TopComb.nonempty_equivariantHomotopyEquiv_of_contractible`: two contractible spaces with a
  numerable principal action of `Γ`, for example free `Γ`-CW complexes, are equivariantly homotopy
  equivalent.
-/

@[expose] public section

open Set Topology MulAction TauCeti

namespace TopComb

universe u v

/-! ### Maps from free complexes -/

namespace RelGCWComplex

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] {X : Type u}
  [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X]

/-- **Equivariant maps from a free complex to the universal space.** Let `X` be a `Γ`-CW complex on
which the discrete group `Γ` acts freely. There is an equivariant map `w : X → EΓ` which, for each
`n`, maps the `n`-skeleton of `X` to the join of the first `n + 1` copies of `Γ`. -/
theorem exists_map_universalGSpace (K : GCWComplex Γ (univ : Set X)) (hfree : IsFreeAction Γ X) :
    ∃ w : EquivariantMap Γ X (universalGSpace Γ),
      ∀ n, ∀ x ∈ K.skeletonLT (n + 1), w x ∈ joinStage Γ n := by
  classical
  have hstab : ∀ x : X, stabilizer Γ x = ⊥ := fun x ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hfree.eq_one_of_smul_eq hg
  have hsmul : ∀ n, ContinuousSMul Γ (joinStage Γ n) := fun n ↦
    ⟨continuous_prod_of_discrete_left.2 fun g ↦
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have hconn : ∀ n, ∀ k < n, ∀ y : joinStage Γ n, Subsingleton (HomotopyGroup (Fin k) _ y) :=
    fun n k hk y ↦ (isConnBelow_joinStage Γ n).2 y k hk
  -- the equivariant maps on the skeleta
  let P (n : ℕ) (L : X → joinStage Γ n) : Prop := ContinuousOn L (K.skeletonLT (n + 1)) ∧
    ∀ (g : Γ), ∀ x ∈ K.skeletonLT (n + 1), L (g • x) = g • L x
  let up (n : ℕ) (y : joinStage Γ n) : joinStage Γ (n + 1) :=
    ⟨y.1, joinStage_mono Γ n.le_succ y.2⟩
  have hup : ∀ n, Continuous (up n) := fun n ↦ continuous_subtype_val.subtype_mk _
  have h₀ : ∃ L, P 0 L := by
    have := (isConnBelow_joinStage Γ 0).1
    obtain ⟨L, hLc, hLG, -⟩ := K.exists_extend_skeletonLT_of_free (Y := joinStage Γ 0) (m := 0)
      (fun x _ _ ↦ hstab x) (hconn 0) (fun _ ↦ Classical.arbitrary _) (continuousOn_empty _)
      fun _ _ h ↦ h.elim
    exact ⟨L, hLc, hLG⟩
  have hs : ∀ n (L : {L // P n L}), ∃ L' : {L' // P (n + 1) L'},
      ∀ x ∈ K.skeletonLT (n + 1), L'.1 x = up n (L.1 x) := by
    rintro n ⟨L, hLc, hLG⟩
    have := (isConnBelow_joinStage Γ (n + 1)).1
    obtain ⟨L', hLc', hLG', hL'⟩ := (K.relSkeletonLT (n + 1)).exists_extend_skeletonLT_of_free
      (Y := joinStage Γ (n + 1)) (m := n + 1) (fun x _ _ ↦ hstab x) (hconn (n + 1))
      (fun x ↦ up n (L x)) ((hup n).comp_continuousOn hLc) fun g x hx ↦ by
        rw [hLG g x hx]
        rfl
    have hsk : (K.relSkeletonLT (n + 1)).skeletonLT (n + 1 + 1) = K.skeletonLT (n + 1 + 1) :=
      congrArg K.skeletonLT (max_eq_left (Nat.le_succ _))
    rw [hsk] at hLc' hLG'
    exact ⟨⟨L', hLc', hLG'⟩, hL'⟩
  choose next hnext using hs
  let L (n : ℕ) : {L // P n L} := Nat.rec ⟨_, h₀.choose_spec⟩ (fun n L ↦ next n L) n
  have hL : ∀ n, ∀ x ∈ K.skeletonLT (n + 1), ((L (n + 1)).1 x).1 = ((L n).1 x).1 :=
    fun n x hx ↦ congrArg Subtype.val (hnext n (L n) x hx)
  have hLm : ∀ n m, n ≤ m → ∀ x ∈ K.skeletonLT (n + 1), ((L m).1 x).1 = ((L n).1 x).1 := by
    intro n m hnm x hx
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      exact (hL m x (K.skeletonLT_mono (Nat.succ_le_succ hnm) hx)).trans ih
  have hex : ∀ x : X, ∃ n, x ∈ K.skeletonLT (n + 1) := fun x ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset (mem_univ x))
    exact ⟨n, K.skeletonLT_mono n.le_succ hn⟩
  let w (x : X) : universalGSpace Γ := ((L (Nat.find (hex x))).1 x).1
  have hw : ∀ n, ∀ x ∈ K.skeletonLT (n + 1), w x = ((L n).1 x).1 := fun n x hx ↦
    (hLm _ _ (Nat.find_min' (hex x) hx) x (Nat.find_spec (hex x))).symm
  refine ⟨⟨⟨w, ?_⟩, fun g x ↦ ?_⟩, fun n x hx ↦ ?_⟩
  · refine continuousOn_univ.1 (K.continuousOn_of_skeletonLT fun n ↦ ?_)
    exact ((continuous_subtype_val.comp_continuousOn (L n).2.1).congr (hw n)).mono
      (K.skeletonLT_mono n.le_succ)
  · obtain ⟨n, hn⟩ := hex x
    change w (g • x) = g • w x
    rw [hw n x hn, hw n _ (K.smul_mem_skeletonLT g hn), (L n).2.2 g x hn]
    rfl
  · change w x ∈ joinStage Γ n
    rw [hw n x hx]
    exact ((L n).1 x).2

/-- Let `X` be a free `Γ`-CW complex without cells of dimension greater than `d`. Then there is an
equivariant map from `X` to `EΓ` with values in the join of the first `d + 1` copies of `Γ`. -/
theorem exists_map_joinStage (K : GCWComplex Γ (univ : Set X)) (hfree : IsFreeAction Γ X) {d : ℕ}
    (hd : K.skeletonLT (d + 1) = univ) :
    ∃ w : EquivariantMap Γ X (universalGSpace Γ), ∀ x, w x ∈ joinStage Γ d := by
  obtain ⟨w, hw⟩ := K.exists_map_universalGSpace hfree
  exact ⟨w, fun x ↦ hw d x (hd.symm.subset (mem_univ x))⟩

end RelGCWComplex

/-! ### Homotopies of maps to the universal space -/

section Universal

open MilnorJoin

variable {Γ : Type} [Group Γ]

/-- The group acts continuously on the universal space, for the discrete topology on the group. -/
instance continuousSMul_universalGSpace [TopologicalSpace Γ] [DiscreteTopology Γ] :
    ContinuousSMul Γ (universalGSpace Γ) :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_const_smul g⟩

variable (Γ) in
/-- The universal space of a discrete group is a numerable principal space. -/
theorem isNumerablePrincipal_universalGSpace [TopologicalSpace Γ] [DiscreteTopology Γ] :
    IsNumerablePrincipal Γ (universalGSpace Γ) :=
  ⟨JoinBorel.weakJoinMap.toContinuousMap, JoinBorel.weakJoinMap.map_smul⟩

variable (Γ) in
/-- The join of countably many copies of a discrete group `Γ` with the weak topology is a universal
principal `Γ`-space. -/
theorem isUniversalPrincipal_universalGSpace [TopologicalSpace Γ] [DiscreteTopology Γ] :
    IsUniversalPrincipal Γ (universalGSpace Γ) :=
  isUniversalPrincipal_iff.2 ⟨isNumerablePrincipal_universalGSpace Γ, inferInstance⟩

/-- A space with an action of the discrete group `Γ` is a numerable principal space if and only if
it has an equivariant map to the universal space. -/
theorem isNumerablePrincipal_iff_nonempty_map [TopologicalSpace Γ] [DiscreteTopology Γ] {X : Type*}
    [TopologicalSpace X] [MulAction Γ X] :
    IsNumerablePrincipal Γ X ↔ Nonempty (EquivariantMap Γ X (universalGSpace Γ)) :=
  ⟨fun h ↦ (nonempty_map_and_homotopic_of_contractible inferInstance h).1,
    fun ⟨f⟩ ↦ (isNumerablePrincipal_universalGSpace Γ).comap f.toContinuousMap f.map_smul⟩

/-- **Uniqueness up to homotopy.** Any two equivariant maps from a space `X` with an action of the
group `Γ` to the join `EΓ` of countably many copies of `Γ`, with the weak topology, are
equivariantly homotopic. There is no condition on `X`. -/
theorem equivariantHomotopic_universalGSpace {X : Type*} [TopologicalSpace X] [MulAction Γ X]
    (f g : EquivariantMap Γ X (universalGSpace Γ)) : EquivariantHomotopic f g := by
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  exact (nonempty_map_and_homotopic_of_contractible inferInstance
    (isNumerablePrincipal_iff_nonempty_map.2 ⟨f⟩)).2 f g

/-- The maps of the orbit spaces which are induced by two equivariant maps to the universal space
are homotopic. -/
theorem homotopic_orbitMap_universalGSpace {X : Type*} [TopologicalSpace X] [MulAction Γ X]
    (f g : EquivariantMap Γ X (universalGSpace Γ)) : f.orbitMap.Homotopic g.orbitMap :=
  (equivariantHomotopic_universalGSpace f g).map fun F ↦ F.orbitHomotopy

/-! ### Uniqueness of the universal space -/

variable [TopologicalSpace Γ] [DiscreteTopology Γ] {E₁ E₂ : Type*} [TopologicalSpace E₁]
  [TopologicalSpace E₂] [MulAction Γ E₁] [MulAction Γ E₂]

/-- **Uniqueness of the universal space.** Two contractible spaces with numerable principal actions
of the discrete group `Γ` are equivariantly homotopy equivalent. -/
theorem nonempty_equivariantHomotopyEquiv_of_contractible [ContinuousSMul Γ E₁]
    [ContinuousSMul Γ E₂] [ContractibleSpace E₁] [ContractibleSpace E₂]
    (h₁ : IsNumerablePrincipal Γ E₁) (h₂ : IsNumerablePrincipal Γ E₂) :
    Nonempty (EquivariantHomotopyEquiv Γ E₁ E₂) :=
  (isUniversalPrincipal_iff.2 ⟨h₁, ‹_›⟩).nonempty_equiv (isUniversalPrincipal_iff.2 ⟨h₂, ‹_›⟩)

/-- A free `Γ`-CW complex is a numerable principal space. -/
theorem RelGCWComplex.isNumerablePrincipal_of_free [ContinuousSMul Γ E₁]
    (K : GCWComplex Γ (univ : Set E₁)) (hfree : IsFreeAction Γ E₁) : IsNumerablePrincipal Γ E₁ :=
  isNumerablePrincipal_iff_nonempty_map.2 ⟨(K.exists_map_universalGSpace hfree).choose⟩

end Universal

end TopComb
