module

public import TopComb.EquivariantHomotopy.Suspension.SuspensionClasses
public import TopComb.EquivariantHomotopy.Suspension.LoopMap

/-!
# Stability of the suspension maps

Let a finite group `G` act linearly on the finite dimensional real vector spaces `U` and `V`, let
`X` be a pointed `G`-complex of dimension `< N` and `Y` a pointed `G`-space. If `V` is large, in the
sense that

* `N < dim V^H` whenever `dim U^H > 0`, and
* `N + dim V^H < dim V^K` whenever `K ≤ H` and `dim U^K > dim U^H`,

then the suspension map `Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is bijective
(`TopComb.repSuspensionClasses_repSuspension_surjective_and_bijective`). This is a consequence
of the equivariant suspension theorem, given as Exercise II.2.11.3 of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 110. For each `N` there is a representation `V` which satisfies the
conditions for all `U`, a multiple of the regular representation
(`TopComb.MultipleRegular.lt_finrank`,
`TopComb.MultipleRegular.add_finrank_lt`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

universe u v w

namespace TopComb

/-! ### The smash product as a pointed space -/

/-- The smash product of two Hausdorff spaces is a Hausdorff space. -/
theorem Smash.t2Space {G S Y : Type*} [Group G] [MulAction G S] [MulAction G Y]
    [TopologicalSpace S] [TopologicalSpace Y] [T2Space S] [T2Space Y] {s₀ : S}
    {y₀ : Y} (hs₀ : ∀ g : G, g • s₀ = s₀) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    T2Space (Smash hs₀ hy₀) := by
  have hopen : ∀ {O : Set (Smash hs₀ hy₀)},
      IsOpen (Collapse.mk (wedgeSubMulAction hs₀ hy₀) ⁻¹' O) → IsOpen O := fun {O} h ↦ by
    rw [← isClosed_compl_iff, Collapse.isClosed_iff, preimage_compl]
    exact isClosed_compl_iff.2 h
  set W : Set (S × Y) := {p | p.1 = s₀ ∨ p.2 = y₀}
  have hW : IsClosed W := (isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)
  -- An open set which does not meet the wedge, and one which contains it, have open images.
  have himg : ∀ O : Set (S × Y), IsOpen O → (O ⊆ Wᶜ ∨ W ⊆ O) →
      IsOpen (Collapse.mk (wedgeSubMulAction hs₀ hy₀) '' O) := fun O hO h ↦ hopen (by
    convert hO using 1
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro p ⟨q, hq, hqp⟩
    by_cases hqW : q ∈ wedgeSubMulAction hs₀ hy₀
    · have hpW : p ∈ W := Collapse.mk_eq_pt_iff.1 (hqp.symm.trans (Collapse.mk_of_mem hqW))
      rcases h with h | h
      · exact (h hq hqW).elim
      · exact h hpW
    · exact (Collapse.mk_eq_mk_iff hqW).1 hqp ▸ hq)
  have hdisj : ∀ O O' : Set (S × Y), Disjoint O O' → O ⊆ Wᶜ →
      Disjoint (Collapse.mk (wedgeSubMulAction hs₀ hy₀) '' O)
        (Collapse.mk (wedgeSubMulAction hs₀ hy₀) '' O') := fun O O' h hOW ↦ by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact disjoint_left.1 h hp ((Collapse.mk_eq_mk_iff (hOW hp)).1 hqp.symm ▸ hq)
  -- Separation of a point from the base point.
  have hbase : ∀ p : S × Y, p ∉ W → ∃ O O' : Set (S × Y), IsOpen O ∧ IsOpen O' ∧ p ∈ O ∧ W ⊆ O' ∧
      O ⊆ Wᶜ ∧ Disjoint O O' := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := not_or.1 hp
    obtain ⟨M, N, hM, hN, hpM, hsN, hMN⟩ := t2_separation hp1
    obtain ⟨M', N', hM', hN', hpM', hyN', hMN'⟩ := t2_separation hp2
    have hsub : W ⊆ N ×ˢ univ ∪ univ ×ˢ N' := by
      rintro q (hq | hq)
      · exact .inl ⟨hq ▸ hsN, mem_univ _⟩
      · exact .inr ⟨mem_univ _, hq ▸ hyN'⟩
    have hd : Disjoint (M ×ˢ M') (N ×ˢ univ ∪ univ ×ˢ N') := by
      rw [disjoint_left]
      rintro q ⟨h1, h2⟩ (⟨h3, -⟩ | ⟨-, h3⟩)
      · exact disjoint_left.1 hMN h1 h3
      · exact disjoint_left.1 hMN' h2 h3
    exact ⟨M ×ˢ M', N ×ˢ univ ∪ univ ×ˢ N', hM.prod hM',
      (hN.prod isOpen_univ).union (isOpen_univ.prod hN'), ⟨hpM, hpM'⟩, hsub,
      fun q hq hqW ↦ disjoint_left.1 hd hq (hsub hqW), hd⟩
  have hsep : ∀ (p : S × Y) (z : Smash hs₀ hy₀), p ∉ W → Collapse.mk _ p ≠ z →
      ∃ O O' : Set (Smash hs₀ hy₀), IsOpen O ∧ IsOpen O' ∧ Collapse.mk _ p ∈ O ∧ z ∈ O' ∧
        Disjoint O O' := fun p z hp hpz ↦ by
    have hpt : (Collapse.mk _ p : Smash hs₀ hy₀) ≠ Smash.base → ∃ O O' : Set (Smash hs₀ hy₀),
        IsOpen O ∧ IsOpen O' ∧ Collapse.mk _ p ∈ O ∧ Smash.base ∈ O' ∧ Disjoint O O' := fun _ ↦ by
      obtain ⟨O, O', hO, hO', hpO, hWO', hOW, hd⟩ := hbase p hp
      exact ⟨_, _, himg O hO (.inl hOW), himg O' hO' (.inr hWO'), ⟨p, hpO, rfl⟩,
        ⟨(s₀, y₀), hWO' (.inl rfl), Smash.mk_left y₀⟩, hdisj O O' hd hOW⟩
    rcases Collapse.mk_or_pt z with ⟨q, rfl⟩ | rfl
    · by_cases hq : q ∈ W
      · rw [show Collapse.mk _ q = (Smash.base : Smash hs₀ hy₀) from Collapse.mk_of_mem hq] at hpz ⊢
        exact hpt hpz
      · have hne : p ≠ q := fun h ↦ hpz (congrArg _ h)
        obtain ⟨O, O', hO, hO', hpO, hqO', hd⟩ := t2_separation hne
        exact ⟨_, _, himg (O ∩ Wᶜ) (hO.inter hW.isOpen_compl) (.inl inter_subset_right),
          himg (O' ∩ Wᶜ) (hO'.inter hW.isOpen_compl) (.inl inter_subset_right),
          ⟨p, ⟨hpO, hp⟩, rfl⟩, ⟨q, ⟨hqO', hq⟩, rfl⟩,
          hdisj _ _ (hd.mono inter_subset_left inter_subset_left) inter_subset_right⟩
    · exact hpt hpz
  refine ⟨fun z z' hzz' ↦ ?_⟩
  by_cases hz : ∃ p, p ∉ W ∧ Collapse.mk _ p = z
  · obtain ⟨p, hp, rfl⟩ := hz
    exact hsep p z' hp hzz'
  · by_cases hz' : ∃ p, p ∉ W ∧ Collapse.mk _ p = z'
    · obtain ⟨p, hp, rfl⟩ := hz'
      obtain ⟨O, O', h1, h2, h3, h4, h5⟩ := hsep p z hp hzz'.symm
      exact ⟨O', O, h2, h1, h4, h3, h5.symm⟩
    · have hb : ∀ z : Smash hs₀ hy₀, (¬ ∃ p, p ∉ W ∧ Collapse.mk _ p = z) → z = Smash.base :=
        fun z h ↦ by
          rcases Collapse.mk_or_pt z with ⟨q, rfl⟩ | rfl
          · exact Collapse.mk_of_mem (not_not.1 fun hq ↦ h ⟨q, hq, rfl⟩)
          · rfl
      exact (hzz' ((hb z hz).trans (hb z' hz').symm)).elim

/-- The base point of an iterated suspension of a well-pointed space has the homotopy extension
property. -/
theorem IsRelSmash.hasHomotopyExtensionProperty {P : Type*} [TopologicalSpace P] {Y : Type u}
    [TopologicalSpace Y] {y₀ : Y} {Z : Type*} [TopologicalSpace Z] {B : Set P} {μ : C(P × Y, Z)}
    {z₀ : Z} {k : ℕ} (hμ : IsRelSmash B y₀ μ z₀) (hP : IsDiskPair B k)
    (hc : IsClosed ({y₀} : Set Y)) (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    HasHomotopyExtensionProperty ({z₀} : Set Z) := by
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨P', _, _, B', Z', _, μ', z₀', hμ', hP', hcZ, hZ, -, -⟩ :=
    exists_isRelSmash hc h (piVanishBelow_zero Y) k
  obtain ⟨e₁, he₁⟩ := hP
  obtain ⟨e₂, he₂⟩ := hP'
  let e : P ≃ₜ P' := e₁.trans e₂.symm
  have he : ∀ s, e s ∈ B' ↔ s ∈ B := fun s ↦ by
    rw [← he₂, ← he₁]
    change e₂ (e₂.symm (e₁ s)) ∈ _ ↔ _
    rw [e₂.apply_symm_apply]
  have hq : IsQuotientMap fun p : P × Y ↦ μ' (e p.1, p.2) :=
    hμ'.isQuotientMap.comp (e.prodCongr (Homeomorph.refl Y)).isQuotientMap
  have hfib : ∀ p q : P × Y, μ' (e p.1, p.2) = μ' (e q.1, q.2) ↔ μ p = μ q := fun p q ↦ by
    rw [hμ.map_eq_map_iff, hμ'.map_eq_map_iff]
    simp only [he, e.injective.eq_iff, Prod.ext_iff]
  let φ : Z' ≃ₜ Z := hq.homeomorphOfFibers hμ.isQuotientMap hfib
  have hz : φ z₀' = z₀ := by
    obtain ⟨⟨s, y⟩, -⟩ := hμ.isQuotientMap.surjective z₀
    rw [← hμ'.map_eq (e s, y₀) (.inr rfl), ← hμ.map_eq (s, y₀) (.inr rfl)]
    exact hq.homeomorphOfFibers_apply hμ.isQuotientMap hfib (s, y₀)
  have := hZ.image_of_isClosed φ hcZ
  rwa [image_singleton, hz] at this

/-! ### The stability theorem -/

section Stable

variable {G : Type v} [Group G]

/-- The disk lifting property of the map of fixed point sets for a subgroup of `H`, regarded as a
subgroup of `G`. -/
theorem HasDiskLifting.fixedSetMap_of_map {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [MulAction G B] [MulAction G B'] {f : C(B, B')} (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (H : Subgroup G) (J : Subgroup H) {n : ℕ}
    (h : HasDiskLifting (fixedSetMap f hfG (J.map H.subtype)) n) :
    HasDiskLifting (fixedSetMap f (fun (h : H) y ↦ hfG (h : G) y) J) n :=
  h.homeomorph_comp (Homeomorph.setCongr (fixedPoints_map H J B))
    (Homeomorph.setCongr (fixedPoints_map H J B').symm)

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [FiniteDimensional ℝ U] [ContinuousConstSMul G U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  [FiniteDimensional ℝ V] [ContinuousConstSMul G V]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [T2Space Y] [ContinuousSMul G Y]

/-- The unit `η : Σ^V Y → Ω^U Σ^U Σ^V Y` as a pointed `G`-map. -/
def repUnitSuspension (U V : Type*) [NormedAddCommGroup U] [DistribMulAction G U]
    [ContinuousConstSMul G U] [NormedAddCommGroup V] [DistribMulAction G V]
    [ContinuousConstSMul G V] :
    PointedEquivariantMap G (RepSuspension G V hy₀)
      (RepLoopSuspension G U (Smash.smul_base :
        ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base)) Smash.base
      PointedMaps.const :=
  smashUnit onePoint_smul_infty Smash.smul_base

/-- **Stability on fixed point sets.** If `V` is large with respect to `U` and `N`, then the map
`Ω^V η : Ω^V Σ^V Y → Ω^V Ω^U Σ^U Σ^V Y` is an `N`-equivalence. -/
theorem isNuEquivalence_loopMap_repUnitSuspension {N : ℕ}
    (hc : ∀ K : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, 0 < finrank ℝ (repFixed U H) → N < finrank ℝ (repFixed V H))
    (h2 : ∀ K H : Subgroup G, K ≤ H → finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K) →
      N + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)) :
    IsNuEquivalence (loopMap (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)
        Smash.smul_base PointedMaps.smul_const (repUnitSuspension hy₀ U V)).1.toContinuousMap
      (loopMap onePoint_smul_infty Smash.smul_base PointedMaps.smul_const
        (repUnitSuspension hy₀ U V)).1.map_smul fun _ ↦ (N : ℕ∞) := by
  intro H _ n hn
  have hnN : n ≤ N := Nat.cast_le.1 (hn : (n : ℕ∞) ≤ (N : ℕ∞))
  have hT : T2Space (RepSuspension G V hy₀) := Smash.t2Space _ _
  refine isNConnected_of_hasDiskLifting fun q hq ↦ ?_
  have : ContinuousConstSMul H V := ⟨fun g ↦ continuous_const_smul (g : G)⟩
  obtain ⟨K, hK⟩ := RepSphere.exists_pointedGCWComplex_onePoint H V
  refine hasDiskLifting_loopMap _ _ _ H _ K fun j c ↦ ?_
  refine HasDiskLifting.fixedSetMap_of_map (repUnitSuspension hy₀ U V).1.map_smul H _ ?_
  have hd := hK j c
  rw [repFixed_map] at hd
  generalize (K.isotropy j c).map H.subtype = J at hd
  have hne : ∀ L : Subgroup G, Nonempty (MulAction.fixedPoints L Y) := fun L ↦ ⟨fixedBase L hy₀⟩
  -- The homotopy groups of `(Σ^V Y)^L` vanish below `dim V^L`.
  have hπ : ∀ L : Subgroup G, PiVanishBelow (finrank ℝ (repFixed V L))
      (MulAction.fixedPoints L (RepSuspension G V hy₀)) := fun L ↦ by
    have := piVanishBelow_repSuspension (V := V) hy₀ L (hc L) (piVanishBelow_zero _)
    rwa [zero_add] at this
  have h3 := isNConnected_fixedSetMap_repUnit (V := U)
    (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base) J
    (n := N + finrank ℝ (repFixed V J))
    (fun L _ ↦ (isRelSmash_fixedSmash L hy₀).hasHomotopyExtensionProperty (.cube _)
      isClosed_singleton (hc L))
    (fun h0 ↦ ⟨_, hπ J, by
      have := h1 J h0
      omega⟩)
    (fun L hL hlt ↦ (hπ L).mono (h2 L J hL hlt))
  exact h3.hasDiskLifting (by omega)

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
/-- The adjunction is natural in the target. -/
theorem smashAdjClasses_pointedPostcomp {S X B B' : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace B'] [MulAction G S] [MulAction G X]
    [MulAction G B] [MulAction G B'] [ContinuousConstSMul G S] [ContinuousConstSMul G B]
    [ContinuousConstSMul G B'] [LocallyCompactSpace S] {s₀ : S} {x₀ : X} {b₀ : B} {b₀' : B'}
    (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀ : ∀ g : G, g • x₀ = x₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (hb₀' : ∀ g : G, g • b₀' = b₀') (f : PointedEquivariantMap G B B' b₀ b₀')
    (c : PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :
    smashAdjClasses hs₀ hx₀ hb₀' (pointedPostcomp f c) =
      pointedPostcomp (loopMap hs₀ hb₀ hb₀' f) (smashAdjClasses hs₀ hx₀ hb₀ c) := by
  induction c using Quotient.inductionOn with
  | h F => rfl

/-- **Stability of the suspension maps** (tom Dieck, *Transformation Groups*, Exercise II.2.11.3,
p. 110). Let `X` be a pointed `G`-complex and let `V` be large with respect to `U` and `N`. The map
`Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is surjective if `Dim X ≤ N` and bijective if
`Dim X < N`. -/
theorem repSuspensionClasses_repSuspension_surjective_and_bijective {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (K : RelGCWComplex G (univ : Set X) {x₀}) {N : ℕ}
    (hc : ∀ K : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, 0 < finrank ℝ (repFixed U H) → N < finrank ℝ (repFixed V H))
    (h2 : ∀ K H : Subgroup G, K ≤ H → finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K) →
      N + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)) :
    ((K.DimLE fun _ ↦ (N : ℕ∞)) → Function.Surjective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) ∧
      ((K.DimLT fun _ ↦ (N : ℕ∞)) → Function.Bijective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) := by
  have hT : T2Space (RepSuspension G V hy₀) := Smash.t2Space _ _
  have hν := isNuEquivalence_loopMap_repUnitSuspension (U := U) (V := V) hy₀ hc h1 h2
  -- The suspension map is composition with the unit, up to the two adjunctions.
  have h : repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base) =
      (smashAdjClasses onePoint_smul_infty Smash.smul_base Smash.smul_base).symm ∘
        (smashAdjClasses onePoint_smul_infty hx₀ PointedMaps.smul_const).symm ∘
          pointedPostcomp (loopMap onePoint_smul_infty Smash.smul_base PointedMaps.smul_const
            (repUnitSuspension hy₀ U V)) ∘
              smashAdjClasses onePoint_smul_infty hx₀ Smash.smul_base := by
    funext c
    refine (congrFun (smashClasses_eq onePoint_smul_infty Smash.smul_base Smash.smul_base) c).trans
      (congrArg (smashAdjClasses onePoint_smul_infty Smash.smul_base Smash.smul_base).symm ?_)
    refine (Equiv.eq_symm_apply _).2 ?_
    exact smashAdjClasses_pointedPostcomp _ _ _ _ (repUnitSuspension hy₀ U V) c
  rw [h]
  exact ⟨fun hK ↦ (Equiv.surjective _).comp ((Equiv.surjective _).comp
      ((K.surjective_pointedPostcomp hK _ PointedMaps.smul_const hν).comp (Equiv.surjective _))),
    fun hK ↦ (Equiv.bijective _).comp ((Equiv.bijective _).comp
      ((K.bijective_pointedPostcomp hK _ PointedMaps.smul_const hν).comp (Equiv.bijective _)))⟩

end Stable

/-! ### Large representations -/

section Regular

variable (G : Type v)

/-- The sum of `N + 1` copies of the real regular representation of `G`: the functions `f(i, h)`
of `i ∈ {0, …, N}` and `h ∈ G`, with `(g f)(i, h) = f(i, g⁻¹ h)`. -/
def MultipleRegular (N : ℕ) : Type v := Fin (N + 1) × G → ℝ

namespace MultipleRegular

variable {G} {N : ℕ}

instance [Finite G] : NormedAddCommGroup (MultipleRegular G N) :=
  letI := Fintype.ofFinite G
  inferInstanceAs (NormedAddCommGroup (Fin (N + 1) × G → ℝ))

instance [Finite G] : NormedSpace ℝ (MultipleRegular G N) :=
  letI := Fintype.ofFinite G
  inferInstanceAs (NormedSpace ℝ (Fin (N + 1) × G → ℝ))

instance [Finite G] : FiniteDimensional ℝ (MultipleRegular G N) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (N + 1) × G → ℝ))

variable [Group G] [Finite G]

instance : DistribMulAction G (MultipleRegular G N) where
  smul g f := fun p ↦ f (p.1, g⁻¹ * p.2)
  one_smul f := funext fun p ↦ congrArg f (Prod.ext rfl (by simp))
  mul_smul g h f := funext fun p ↦ congrArg f (Prod.ext rfl (by simp [mul_assoc]))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem smul_apply (g : G) (f : MultipleRegular G N) (p : Fin (N + 1) × G) :
    (g • f) p = f (p.1, g⁻¹ * p.2) := rfl

instance : SMulCommClass G ℝ (MultipleRegular G N) := ⟨fun _ _ _ ↦ rfl⟩

instance : ContinuousConstSMul G (MultipleRegular G N) :=
  ⟨fun g ↦ continuous_pi fun p ↦ continuous_apply (p.1, g⁻¹ * p.2)⟩

theorem mem_repFixed_iff {H : Subgroup G} {f : MultipleRegular G N} :
    f ∈ repFixed (MultipleRegular G N) H ↔ ∀ g ∈ H, ∀ i h, f (i, g * h) = f (i, h) := by
  constructor
  · intro hf g hg i h
    have := congrFun (hf g⁻¹ (H.inv_mem hg)) (i, h)
    rwa [smul_apply, inv_inv] at this
  · exact fun hf g hg ↦ funext fun p ↦ hf g⁻¹ (H.inv_mem hg) p.1 p.2

/-- The dimension of the fixed space of `H` is greater than `N`. -/
theorem lt_finrank (H : Subgroup G) : N < finrank ℝ (repFixed (MultipleRegular G N) H) := by
  let L : (Fin (N + 1) → ℝ) →ₗ[ℝ] repFixed (MultipleRegular G N) H :=
    { toFun := fun c ↦ ⟨fun p ↦ c p.1, mem_repFixed_iff.2 fun _ _ _ _ ↦ rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := LinearMap.finrank_le_finrank_of_injective (f := L) fun c c' hcc ↦ funext fun i ↦
    congrFun (congrArg Subtype.val hcc) (i, 1)
  rw [finrank_fin_fun] at h
  exact h

/-- The dimension of the fixed spaces grows by more than `N` for proper subgroups. -/
theorem add_finrank_lt {K H : Subgroup G} (h : K < H) :
    N + finrank ℝ (repFixed (MultipleRegular G N) H) <
      finrank ℝ (repFixed (MultipleRegular G N) K) := by
  classical
  obtain ⟨h₀, hH, hK⟩ := IsConcreteLE.exists_of_lt h
  let χ : G → ℝ := fun g ↦ if g ∈ K then 1 else 0
  have hχ : ∀ g ∈ K, ∀ g', χ (g * g') = χ g' := fun g hg g' ↦ by
    simp only [χ, K.mul_mem_cancel_left hg]
  let L : (repFixed (MultipleRegular G N) H × (Fin (N + 1) → ℝ)) →ₗ[ℝ]
      repFixed (MultipleRegular G N) K :=
    { toFun := fun q ↦ ⟨fun p ↦ q.1.1 p + q.2 p.1 * χ p.2, mem_repFixed_iff.2 fun g hg i g' ↦ by
        rw [mem_repFixed_iff.1 q.1.2 g (h.le hg) i g', hχ g hg]⟩
      map_add' := fun q q' ↦ Subtype.ext (funext fun p ↦ by
        change (q.1.1 p + q'.1.1 p) + (q.2 p.1 + q'.2 p.1) * χ p.2 =
          (q.1.1 p + q.2 p.1 * χ p.2) + (q'.1.1 p + q'.2 p.1 * χ p.2)
        ring)
      map_smul' := fun c q ↦ Subtype.ext (funext fun p ↦ by
        change c * q.1.1 p + c * q.2 p.1 * χ p.2 = c * (q.1.1 p + q.2 p.1 * χ p.2)
        ring) }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h1 : ∀ p : Fin (N + 1) × G, q.1.1 p + q.2 p.1 * χ p.2 = 0 := fun p ↦
      congrFun (congrArg Subtype.val hq) p
    have h2 : ∀ i, q.1.1 (i, 1) = 0 := fun i ↦ by
      have h3 := h1 (i, h₀)
      simp only [χ, hK, ite_false, mul_zero, add_zero] at h3
      have h4 := mem_repFixed_iff.1 q.1.2 h₀ hH i 1
      rw [mul_one] at h4
      exact h4.symm.trans h3
    have h5 : q.2 = 0 := funext fun i ↦ by
      have h3 := h1 (i, 1)
      rw [h2] at h3
      simpa [χ, K.one_mem] using h3
    refine Prod.ext (Subtype.ext (funext fun p ↦ ?_)) h5
    have h3 := h1 p
    rw [h5] at h3
    have h4 : q.1.1 p + (0 : ℝ) * χ p.2 = 0 := h3
    rw [zero_mul, add_zero] at h4
    exact h4
  have h1 := LinearMap.finrank_le_finrank_of_injective hL
  rw [finrank_prod, finrank_fin_fun] at h1
  omega

end MultipleRegular

end Regular

end TopComb
