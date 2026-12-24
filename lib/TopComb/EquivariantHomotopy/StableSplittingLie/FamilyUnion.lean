module

public import TopComb.EquivariantHomotopy.LocalizationLie.AllSubgroups
public import TopComb.EquivariantHomotopy.StableSplittingLie.FamilyInduction
public import TopComb.TransformationGroups.SubgroupSpace.Classes

/-!
# The splitting theorem for the family of all closed subgroups

Let `G` be a compact Lie group with a complete set `H_j`, `j ∈ J`, of representatives of the
conjugacy classes of closed subgroups.

* `TopComb.FamilySplits.iUnion`: the union of an increasing sequence of families which split splits.
  For the proof let `E` be a classifying space of the union and `E_n` one for the family `𝔉_n`.
  Since the sources are compact, the groups for `E` are the direct limits of the groups for `E_n`.
* `TopComb.familySplits_isClosed`: the family of all closed subgroups splits. The set of the
  conjugacy classes is countable, hence there is a maximal family which splits; by the descending
  chain condition for closed subgroups and the case of adjacent families it consists of all closed
  subgroups.

Compare the proof of Theorem II.(7.7) of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 153-155.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold DirectSum

namespace TopComb

universe u v w

/-! ### Conjugate subgroups and representatives -/

section Representatives

/-- The conjugation with `1` does not change a subgroup. -/
theorem conjPreimage_one {G : Type*} [Group G] (H : Subgroup G) : conjPreimage 1 H = H := by
  ext x
  simp

/-- Two conjugations in succession are the conjugation with the product. -/
theorem conjPreimage_conjPreimage {G : Type*} [Group G] (a g : G) (H : Subgroup G) :
    conjPreimage a (conjPreimage g H) = conjPreimage (g * a) H := by
  ext x
  simp [mul_assoc]

/-- The conjugation of subgroups preserves strict inclusions. -/
theorem conjPreimage_strictMono {G : Type*} [Group G] (g : G) :
    StrictMono (conjPreimage g : Subgroup G → Subgroup G) := by
  have h : ∀ K L : Subgroup G, K ≤ L → conjPreimage g K ≤ conjPreimage g L := fun K L h x hx ↦
    mem_conjPreimage.2 (h (mem_conjPreimage.1 hx))
  refine fun K L hKL ↦ lt_of_le_not_ge (h K L hKL.le) fun h1 ↦ hKL.not_ge ?_
  have h3 := fun K : Subgroup G ↦ (conjPreimage_conjPreimage g⁻¹ g K).trans
    ((congrArg (conjPreimage · K) (mul_inv_cancel g)).trans (conjPreimage_one K))
  intro x hx
  have h4 : x ∈ conjPreimage g⁻¹ (conjPreimage g L) := by rwa [h3]
  have h5 : x ∈ conjPreimage g⁻¹ (conjPreimage g K) :=
    mem_conjPreimage.2 (h1 (mem_conjPreimage.1 h4))
  rwa [h3] at h5

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A union of open families of subgroups is an open family. -/
theorem isOpenSubgroupFamily_sUnion {c : Set (Set (Subgroup G))}
    (h : ∀ 𝔉 ∈ c, IsOpenSubgroupFamily 𝔉) : IsOpenSubgroupFamily (⋃₀ c) where
  isClosed := fun L ⟨𝔉, h𝔉, hL⟩ ↦ (h 𝔉 h𝔉).isClosed L hL
  conj := fun L ⟨𝔉, h𝔉, hL⟩ g ↦ ⟨𝔉, h𝔉, (h 𝔉 h𝔉).conj L hL g⟩
  of_le := fun L ⟨𝔉, h𝔉, hL⟩ K hKL hK ↦ ⟨𝔉, h𝔉, (h 𝔉 h𝔉).of_le L hL K hKL hK⟩

/-- **There are countably many conjugacy classes** of closed subgroups of a compact Lie group. -/
theorem IsClosedConjugacyRepresentatives.countable [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {J : Type*} {H : J → Subgroup G}
    (hH : IsClosedConjugacyRepresentatives H) : Countable J := by
  have := hG.isTopologicalGroup
  have := countable_subgroupClassSpace hG
  refine Function.Injective.countable (f := fun j ↦ SubgroupClassSpace.mk
    (SubgroupSpace.mk (H j) (hH.isClosed j))) fun j j' h ↦ ?_
  obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 h
  refine hH.eq_of_conj j j' g (((congrArg SubgroupSpace.toSubgroup hg).symm.trans
    (SubgroupSpace.toSubgroup_smul g _)).trans ?_)
  rfl

variable (G) in
/-- There is a complete set of representatives of the conjugacy classes of closed subgroups. -/
theorem IsClosedConjugacyRepresentatives.exists_representatives [IsTopologicalGroup G] :
    ∃ (J : Type u) (H : J → Subgroup G), IsClosedConjugacyRepresentatives H := by
  let r : SubgroupClassSpace G → SubgroupSpace G :=
    Function.surjInv SubgroupClassSpace.mk_surjective
  have hr : ∀ c, SubgroupClassSpace.mk (r c) = c :=
    Function.surjInv_eq SubgroupClassSpace.mk_surjective
  refine ⟨SubgroupClassSpace G, fun c ↦ (r c).toSubgroup, fun c ↦ (r c).isClosed', fun L hL ↦ ?_,
    fun c c' g h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (hr (.mk (SubgroupSpace.mk L hL))).symm
    exact ⟨_, g, (congrArg SubgroupSpace.toSubgroup hg).symm.trans
      (SubgroupSpace.toSubgroup_smul g _)⟩
  · rw [← hr c, ← hr c']
    exact SubgroupClassSpace.mk_eq_mk_iff.2 ⟨g, SubgroupSpace.toSubgroup_injective
      ((SubgroupSpace.toSubgroup_smul g _).trans h.symm)⟩

end Representatives

/-! ### Stages of classifying spaces -/

section Stage

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Let `E` be a classifying space with an exhaustion and let `p : B → E` be a `G`-map from a
Hausdorff space `B`. An element of the group for `B` with image zero in the group for `E` has image
zero in the group for a stage, for suitable maps on a stage of `B`. -/
theorem ClosedExhaustion.exists_stage_eq_zero {E B T X : Type*} [TopologicalSpace E] [T2Space E]
    [MulAction G E] (Z : ClosedExhaustion G E) [TopologicalSpace B] [MulAction G B]
    [TopologicalSpace T] [CompactSpace T] [MulAction G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}
    [TopologicalSpace X] [T2Space X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} {b : ℕ}
    (p : EquivariantMap G B E) (z : HalfSmashClasses ht₀ hx₀ b B)
    (hz : HalfSmashClasses.map ht₀ hx₀ b p z = 0) :
    ∃ (k m : ℕ) (h : k ≤ m) (y : HalfSmashClasses ht₀ hx₀ b ((Z.comap p).stage k)),
      HalfSmashClasses.map ht₀ hx₀ b ((Z.comap p).incl k) y = z ∧
        HalfSmashClasses.map ht₀ hx₀ b ((Z.step h).comp (Z.comapStage p k)) y = 0 := by
  obtain ⟨k, y, rfl⟩ := Z.exists_map_eq_comap p z
  rw [HalfSmashClasses.map_map, ← incl_comp_comapStage, ← HalfSmashClasses.map_map] at hz
  obtain ⟨m, h, hm⟩ := Z.exists_map_eq_zero _ hz
  exact ⟨k, m, h, y, rfl, by rw [← HalfSmashClasses.map_map, hm]⟩

/-- The exhaustion of the fixed point space `E^H`, as a space with an action of `NH/H`. -/
def ClosedExhaustion.fixedPoints {E : Type*} [TopologicalSpace E] [MulAction G E]
    (Z : ClosedExhaustion G E) (H : Subgroup G) :
    ClosedExhaustion (NormalizerQuotient H) (MulAction.fixedPoints H E) where
  stage n := ⟨{e | (e : E) ∈ Z.stage n}, fun w e he ↦ by
    induction w using QuotientGroup.induction_on with
    | H g => exact (Z.stage n).smul_mem (g : G) he⟩
  isClosed n := (Z.isClosed n).preimage continuous_subtype_val
  mono h _ he := Z.mono h _ he
  exists_mem_interior e := by
    obtain ⟨n, hn⟩ := Z.exists_mem_interior (e : E)
    exact ⟨n, preimage_interior_subset_interior_preimage continuous_subtype_val hn⟩

/-- The projection `EW × E^H → E^H`. -/
def prodFixedProj (H : Subgroup G) (EW E : Type*) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [TopologicalSpace E] [MulAction G E] :
    EquivariantMap (NormalizerQuotient H) (EW × MulAction.fixedPoints H E)
      (MulAction.fixedPoints H E) :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl⟩

/-- The map from the preimage of `(E_n)^H` in `EW × E^H` to `EW × (E_n)^H`. -/
def ClosedExhaustion.stageProd {E : Type*} [TopologicalSpace E] [MulAction G E]
    (Z : ClosedExhaustion G E) (H : Subgroup G) (EW : Type*) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] (n : ℕ) :
    EquivariantMap (NormalizerQuotient H) (((Z.fixedPoints H).comap (prodFixedProj H EW E)).stage n)
      (EW × MulAction.fixedPoints H (Z.stage n)) :=
  ⟨⟨fun q ↦ (q.1.1, ⟨⟨q.1.2.1, q.2⟩, fun k ↦ Subtype.ext (q.1.2.2 k)⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _)⟩, fun w q ↦ Prod.ext rfl (by
      induction w using QuotientGroup.induction_on with
      | H g => rfl)⟩

omit [TopologicalSpace G] in
/-- The map of the `n`-th stage of `EW × E^H` is the inclusion of the stage. -/
theorem ClosedExhaustion.weylProdMap_comp_stageProd {E : Type u} [TopologicalSpace E]
    [MulAction G E] (Z : ClosedExhaustion G E) (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] (n : ℕ) :
    (weylProdMap H EW (Z.incl n)).comp (Z.stageProd H EW n) =
      ((Z.fixedPoints H).comap (prodFixedProj H EW E)).incl n := rfl

end Stage

section Summands

variable {G : Type u} [Group G] [TopologicalSpace G] {J : Type w} [DecidableEq J]
  {H : J → Subgroup G} {X : Type v} [TopologicalSpace X] [MulAction G X] [T2Space X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {b : ℕ} {EW : J → Type u} [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]

/-- Let `E` be a classifying space with an exhaustion by `G`-spaces `E_n` and let `B_n` be a
sequence of `G`-spaces with `G`-maps `E_n → B_n → E` and `B_n → B_m` for `n ≤ m`. Then each element
of the sum of the summands of `E` comes from the summands of some `B_n`. -/
theorem exists_summandMapLie_eq {S : SphereSourceSystem H} {𝔉 : Set (Subgroup G)} {E : Type u}
    [TopologicalSpace E] [T2Space E] [MulAction G E] (hE : IsFamilyClassifying 𝔉 E)
    (Z : ClosedExhaustion G E) {B : ℕ → Type u} [∀ n, TopologicalSpace (B n)]
    [∀ n, MulAction G (B n)] (φ : ∀ n, EquivariantMap G (B n) E)
    (χ : ∀ n, EquivariantMap G (Z.stage n) (B n))
    (β : ∀ n m, n ≤ m → EquivariantMap G (B n) (B m))
    (a : ⨁ j, SplittingSummandLie hx₀ b EW S E j) :
    ∃ (n : ℕ) (c : ⨁ j, SplittingSummandLie hx₀ b EW S (B n) j),
      summandMapLie hx₀ b EW S (φ n) c = a := by
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, 0, map_zero _⟩
  | add a a' h h' =>
    obtain ⟨n, c, rfl⟩ := h
    obtain ⟨n', c', rfl⟩ := h'
    have h1 : ∀ k (hk : k ≤ max n n'), summandMapLie hx₀ b EW S ((φ (max n n')).comp (β k _ hk)) =
        summandMapLie hx₀ b EW S (φ k) :=
      fun k hk ↦ summandMapLie_congr (hE.equivariantHomotopic _ _)
    refine ⟨max n n', summandMapLie hx₀ b EW S (β n _ (le_max_left _ _)) c +
      summandMapLie hx₀ b EW S (β n' _ (le_max_right _ _)) c', ?_⟩
    rw [map_add, summandMapLie_summandMapLie, summandMapLie_summandMapLie, h1, h1]
  | of j z =>
    obtain ⟨n, y, rfl⟩ := (Z.fixedPoints (H j)).exists_map_eq_comap
      (prodFixedProj (H j) (EW j) E) z
    refine ⟨n, DirectSum.of _ j (HalfSmashClasses.map (S.fix' j) (fixedBase_fix (H j) hx₀) b
      ((weylProdMap (H j) (EW j) (χ n)).comp (Z.stageProd (H j) (EW j) n)) y), ?_⟩
    rw [summandMapLie_of, HalfSmashClasses.map_map]
    refine congrArg (DirectSum.of _ j) ?_
    have h1 := HalfSmashClasses.map_congr (ht₀ := S.fix' j) (hx₀ := fixedBase_fix (H j) hx₀)
      (b := b) (weylProdMap_homotopic (H j) (EW j)
        (hE.equivariantHomotopic ((φ n).comp (χ n)) (Z.incl n)))
    refine (HalfSmashClasses.map_map (weylProdMap (H j) (EW j) ((φ n).comp (χ n)))
      (Z.stageProd (H j) (EW j) n) y).symm.trans ?_
    rw [h1]
    exact HalfSmashClasses.map_map _ _ y

end Summands

section Sum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {J : Type w} [DecidableEq J]
  {H : J → Subgroup G} {A : ∀ j, NormalizerTangent I (H j)} {X : Type v} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} {b : ℕ}
  {EW : J → Type u} [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- **Unions of families.** The union of an increasing sequence of families of closed subgroups
which split splits. -/
theorem FamilySplits.iUnion {𝔉 : ℕ → Set (Subgroup G)} (h𝔉 : Monotone 𝔉)
    (hc : ∀ n, ∀ L ∈ 𝔉 n, IsClosed (L : Set G)) (h : ∀ n, FamilySplits A hx₀ b EW (𝔉 n)) :
    FamilySplits A hx₀ b EW (⋃ n, 𝔉 n) := by
  intro S E _ _ _ _ hE
  obtain ⟨Z, hZ⟩ := hE.isFamilyNumerable.exists_closedExhaustion h𝔉
  let B (n : ℕ) : Type u := FamilyClassifyingSpace (𝔉 n)
  have hB (n : ℕ) : IsFamilyClassifying (𝔉 n) (B n) :=
    isFamilyClassifying_familyClassifyingSpace (𝔉 n)
  have hBT (n : ℕ) : T2Space (B n) := t2Space_familyClassifyingSpace (hc n)
  have hφ (n : ℕ) : Nonempty (EquivariantMap G (B n) E) :=
    hE.nonempty_map ((hB n).isFamilyNumerable.mono (subset_iUnion 𝔉 n))
  have hβ (n m : ℕ) (hnm : n ≤ m) : Nonempty (EquivariantMap G (B n) (B m)) :=
    (hB m).nonempty_map ((hB n).isFamilyNumerable.mono (h𝔉 hnm))
  let φ (n : ℕ) := (hφ n).some
  let χ (n : ℕ) : EquivariantMap G (Z.stage n) (B n) := ((hB n).nonempty_map (hZ n)).some
  let β (n m : ℕ) (hnm : n ≤ m) := (hβ n m hnm).some
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨n, c, rfl⟩ := exists_summandMapLie_eq hE Z φ χ β a
    rw [← map_splittingSumLie] at ha
    -- the sum becomes zero in some stage
    obtain ⟨k, m, hkm, y, hy, hy'⟩ := Z.exists_stage_eq_zero (φ n) _ ha
    have h1 : HalfSmashClasses.map S.fix hx₀ b (β n _ (le_max_left n m))
        (splittingSumLie A hx₀ b EW S (B n) c) = 0 := by
      rw [← hy, HalfSmashClasses.map_map, HalfSmashClasses.map_congr
        ((hB (max n m)).equivariantHomotopic _ (((β m _ (le_max_right n m)).comp (χ m)).comp
          ((Z.step hkm).comp (Z.comapStage (φ n) k)))), ← HalfSmashClasses.map_map, hy', map_zero]
    rw [map_splittingSumLie] at h1
    have h2 := (injective_iff_map_eq_zero _).1 (h _ S (B (max n m)) (hB _)).1 _ h1
    rw [summandMapLie_congr (hE.equivariantHomotopic (φ n)
      ((φ (max n m)).comp (β n _ (le_max_left n m)))), ← summandMapLie_summandMapLie, h2, map_zero]
  · obtain ⟨n, y, rfl⟩ := Z.exists_map_eq z
    obtain ⟨c, hc⟩ := (h n S (B n) (hB n)).2 (HalfSmashClasses.map S.fix hx₀ b (χ n) y)
    refine ⟨summandMapLie hx₀ b EW S (φ n) c, ?_⟩
    rw [← map_splittingSumLie, hc, HalfSmashClasses.map_map]
    exact DFunLike.congr_fun (HalfSmashClasses.map_congr (hE.equivariantHomotopic _ _)) y

/-- The union of a nonempty chain of families of closed subgroups which split splits. -/
theorem FamilySplits.sUnion_chain (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosedConjugacyRepresentatives H) {c : Set (Set (Subgroup G))}
    (hc : IsChain (· ⊆ ·) c) (hf : ∀ 𝔉 ∈ c, IsOpenSubgroupFamily 𝔉)
    (h : ∀ 𝔉 ∈ c, FamilySplits A hx₀ b EW 𝔉) : FamilySplits A hx₀ b EW (⋃₀ c) := by
  have := hH.countable hG
  rcases (⋃₀ c).eq_empty_or_nonempty with h0 | ⟨L, 𝔉₀, h𝔉₀, hL⟩
  · rw [h0]
    exact familySplits_empty
  -- a sequence of members of the chain with the same union
  have hrep : ∀ 𝔉 ∈ c, ∀ L ∈ 𝔉, ∃ j, H j ∈ 𝔉 ∧ ∃ g, L = conjPreimage g (H j) := by
    intro 𝔉 h𝔉 L hL
    obtain ⟨j, g, rfl⟩ := hH.exists_eq L ((hf 𝔉 h𝔉).isClosed L hL)
    refine ⟨j, ?_, g⁻¹, map_conj_eq_conjPreimage g (H j)⟩
    have h1 := (hf 𝔉 h𝔉).conj _ hL g
    rwa [map_conj_eq_conjPreimage, conjPreimage_conjPreimage, inv_mul_cancel,
      conjPreimage_one] at h1
  obtain ⟨j₀, hj₀, -⟩ := hrep 𝔉₀ h𝔉₀ L hL
  have : Nonempty {j // ∃ 𝔉 ∈ c, H j ∈ 𝔉} := ⟨⟨j₀, 𝔉₀, h𝔉₀, hj₀⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {j // ∃ 𝔉 ∈ c, H j ∈ 𝔉}
  choose f hfc hfm using fun n ↦ (e n).2
  let 𝔊 (n : ℕ) : Set (Subgroup G) := ⋃ k ≤ n, f k
  have h𝔊 : ∀ n, 𝔊 n ∈ c := by
    intro n
    induction n with
    | zero => simpa [𝔊] using hfc 0
    | succ n ih =>
      have h1 : 𝔊 (n + 1) = 𝔊 n ∪ f (n + 1) := biUnion_le_succ f n
      rw [h1]
      rcases hc.total ih (hfc (n + 1)) with h2 | h2
      · rw [union_eq_self_of_subset_left h2]
        exact hfc _
      · rwa [union_eq_self_of_subset_right h2]
  have hmono : Monotone 𝔊 := fun n m hnm ↦ iUnion₂_subset fun k hk ↦
    subset_iUnion₂_of_subset k (hk.trans hnm) subset_rfl
  have hU : ⋃₀ c = ⋃ n, 𝔊 n := by
    refine Subset.antisymm ?_ (iUnion_subset fun n ↦ subset_sUnion_of_mem (h𝔊 n))
    rintro L ⟨𝔉, h𝔉, hL⟩
    obtain ⟨j, hj, g, rfl⟩ := hrep 𝔉 h𝔉 L hL
    obtain ⟨n, hn⟩ := he ⟨j, 𝔉, h𝔉, hj⟩
    refine mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨n, le_rfl, (hf _ (hfc n)).conj _ ?_ g⟩⟩
    have h1 := hfm n
    rwa [hn] at h1
  rw [hU]
  exact .iUnion hmono (fun n ↦ (hf _ (h𝔊 n)).isClosed) fun n ↦ h _ (h𝔊 n)

/-- **The family of all closed subgroups splits.** -/
theorem familySplits_isClosed (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) :
    FamilySplits A hx₀ b EW {L : Subgroup G | IsClosed (L : Set G)} := by
  -- a maximal family which splits
  obtain ⟨𝔐, h𝔐⟩ := zorn_subset
    {𝔉 : Set (Subgroup G) | IsOpenSubgroupFamily 𝔉 ∧ FamilySplits A hx₀ b EW 𝔉} fun c hc hchain ↦
      ⟨⋃₀ c, ⟨isOpenSubgroupFamily_sUnion fun 𝔉 h ↦ (hc h).1,
        .sUnion_chain hG hH hchain (fun 𝔉 h ↦ (hc h).1) fun 𝔉 h ↦ (hc h).2⟩,
        fun 𝔉 h ↦ subset_sUnion_of_mem h⟩
  suffices h : {L : Subgroup G | IsClosed (L : Set G)} = 𝔐 from h ▸ h𝔐.prop.2
  refine Subset.antisymm (fun L hL ↦ ?_) fun L hL ↦ h𝔐.prop.1.isClosed L hL
  by_contra hL𝔐
  -- a minimal closed subgroup which does not belong to the family
  obtain ⟨K, ⟨hK, hK𝔐⟩, hmin⟩ := (wellFounded_isClosed_lt hG).has_min
    {L : Subgroup G | IsClosed (L : Set G) ∧ L ∉ 𝔐} ⟨L, hL, hL𝔐⟩
  obtain ⟨j₀, g₀, rfl⟩ := hH.exists_eq K hK
  rw [map_conj_eq_conjPreimage] at hK hK𝔐 hmin
  have h0 : H j₀ ∉ 𝔐 := fun h ↦ hK𝔐 (h𝔐.prop.1.conj _ h _)
  have hlt : ∀ L : Subgroup G, IsClosed (L : Set G) → ∀ g, L < conjPreimage g (H j₀) → L ∈ 𝔐 := by
    intro L hL g hlt
    have h1 : conjPreimage (g⁻¹ * g₀⁻¹) L ∈ 𝔐 := by
      by_contra h2
      refine hmin _ ⟨isClosed_conjPreimage _ hL, h2⟩ ⟨isClosed_conjPreimage _ hL, ?_⟩
      have h3 := conjPreimage_strictMono (g⁻¹ * g₀⁻¹) hlt
      rwa [conjPreimage_conjPreimage, mul_inv_cancel_left] at h3
    have h2 := h𝔐.prop.1.conj _ h1 (g⁻¹ * g₀⁻¹)⁻¹
    rwa [conjPreimage_conjPreimage, mul_inv_cancel, conjPreimage_one] at h2
  let 𝔉₁ : Set (Subgroup G) := 𝔐 ∪ {L | ∃ g : G, L = conjPreimage g (H j₀)}
  have h1 : IsAdjacentClosedFamily 𝔉₁ 𝔐 (H j₀) :=
    { left :=
        { isClosed := by
            rintro L (hL | ⟨g, rfl⟩)
            · exact h𝔐.prop.1.isClosed L hL
            · exact isClosed_conjPreimage g (hH.isClosed j₀)
          conj := by
            rintro L (hL | ⟨g, rfl⟩) a
            · exact .inl (h𝔐.prop.1.conj L hL a)
            · exact .inr ⟨g * a, conjPreimage_conjPreimage _ _ _⟩
          of_le := by
            rintro L (hL | ⟨g, rfl⟩) K hKL hK
            · exact .inl (h𝔐.prop.1.of_le L hL K hKL hK)
            · rcases hKL.eq_or_lt with rfl | h2
              · exact .inr ⟨g, rfl⟩
              · exact .inl (hlt K hK g h2) }
      right := h𝔐.prop.1
      subset := subset_union_left
      mem := .inr ⟨1, (conjPreimage_one _).symm⟩
      notMem := h0
      mem_or := fun L hL ↦ hL }
  exact h0 (h𝔐.le_of_ge ⟨h1.left, .of_adjacent hG hH hEW h1 h𝔐.prop.2⟩ subset_union_left h1.mem)

end Sum

end TopComb
