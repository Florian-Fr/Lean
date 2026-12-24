module

public import TopComb.TransformationGroups.FamilyExercises.FiniteSubcomplex
public import TopComb.TransformationGroups.FamilyExercises.FixedPointExtension
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
public import TopComb.GCW.FreeExtension
public import TopComb.GCW.WhiteheadSets

/-!
# Contractions of `G`-complexes which are equivariant for a subgroup

* `RelGCWComplex.exists_extend_of_stabilizer`: let `(C, D)` be a relative `G`-complex and `Y` a
  `G`-space such that for each isotropy group `L` of `C ∖ D` all maps `S^{n-1} → Y^L` extend to
  `Dⁿ`. Then every `G`-map `D → Y` extends to a `G`-map `C → Y`;
* `RelGCWComplex.exists_homotopy_of_stabilizer`: under the same hypothesis for a `G`-complex `X` any
  two `G`-maps `X → Y` are `G`-homotopic;
* `CoinducedMaps H Y`: for a subgroup `H` of `G` and an `H`-space `Y` which is a `G`-space, the
  `G`-space of the continuous maps `f : G → Y` with `f (h x) = h f(x)`, with the compact-open
  topology. For compact `G` the `G`-maps `X → CoinducedMaps H Y` are the `H`-maps `X → Y`;
* `RelGCWComplex.subgroupContractible`: let `X` be a `G`-complex for a compact Lie group `G` and `H`
  a closed subgroup of `G` such that `X^H` is not empty and `X^{H ∩ G_x}` is contractible for all
  `x ∈ X`. Then the identity of `X` is `H`-homotopic to a constant map.

The last result does not use that `X` is an `H`-complex. It is the main step for the
characterization of the classifying spaces `E(𝔉)` among the `G`-complexes, T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), Section I.6, (6.18), Exercise 7, p. 50.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval

namespace TopComb

universe u v w

/-! ### Extension over the cells -/

namespace RelGCWComplex

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {C D : Set X}

/-- **Extension of `G`-maps over a relative `G`-complex.** Assume that for each isotropy group `L`
of a point of `C ∖ D` every map `S^{n-1} → Y^L` can be extended to the disk `Dⁿ`, for all `n`. Then
every `G`-map `D → Y` can be extended to a `G`-map `C → Y`. -/
theorem exists_extend_of_stabilizer (K : RelGCWComplex G C D)
    (hY : ∀ x ∈ C, x ∉ D → ∀ (n : ℕ)
      (a : C(CubeDisk.boundary n, MulAction.fixedPoints (stabilizer G x) Y)),
        ∃ a' : C(CubeDisk n, MulAction.fixedPoints (stabilizer G x) Y),
          ∀ z : CubeDisk.boundary n, a' z = a z)
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) :
    ∃ L : X → Y, ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧
      ∀ a ∈ D, L a = κ a := by
  have hdl : ∀ n (j : K.cell n), HasDiskLifting (fixedRestrict (G := G)
      (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) ((fun _ ↦ univ) n) (K.isotropy n j)) n := by
    intro n j a b _
    have hc := K.charMap_center_mem n j
    have h := hY _ (K.skeletonLT_subset _ hc.1)
      (fun h ↦ hc.2 (K.base_subset_skeletonLT n h)) n
    rw [K.stabilizer_charMap_center] at h
    obtain ⟨a', ha'⟩ := h ⟨fun z ↦ ⟨(a z).1, (a z).2.2⟩, by fun_prop⟩
    exact ⟨⟨fun z ↦ ⟨(a' z).1, mem_univ _, (a' z).2⟩, by fun_prop⟩,
      fun z ↦ Subtype.ext (by
        have h := congrArg Subtype.val (ha' z)
        exact h), b.comp ContinuousMap.snd,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨-, L, -, -, -, hLc, hLG, hLD, -, -⟩ := K.exists_extend_lift
    (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) hdl (fun _ ↦ ()) continuousOn_const (fun _ _ _ _ ↦ rfl)
    κ hκ hκG (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  exact ⟨L, hLc, hLG, hLD⟩

/-- **Uniqueness of `G`-maps up to homotopy.** Let `X` be a `G`-complex. Assume that for each
isotropy group `L` of `X` every map `S^{n-1} → Y^L` can be extended to the disk `Dⁿ`, for all `n`.
Then any two `G`-maps `X → Y` are `G`-homotopic. -/
theorem exists_homotopy_of_stabilizer (K : GCWComplex G (univ : Set X))
    (hY : ∀ (x : X) (n : ℕ) (a : C(CubeDisk.boundary n, MulAction.fixedPoints (stabilizer G x) Y)),
      ∃ a' : C(CubeDisk n, MulAction.fixedPoints (stabilizer G x) Y),
        ∀ z : CubeDisk.boundary n, a' z = a z)
    (φ ψ : GMap G X Y) : IsGHomotopic G φ.1 ψ.1 := by
  let κ : GCyl X → Y := fun p ↦ if p.1 = 0 then φ.1 p.2 else ψ.1 p.2
  have hκ : ContinuousOn κ (cylBase (C := (univ : Set X)) (D := ∅)) := by
    have hsub : cylBase (C := (univ : Set X)) (D := ∅) ⊆
        {p : GCyl X | p.1 = 0} ∪ {p : GCyl X | p.1 = 1} := by
      rintro p (⟨h | h, -⟩ | h)
      exacts [.inl h, .inr h, h.elim]
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const)
      (isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const)) hsub
    · exact (φ.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr
        fun p hp ↦ ite_eq_left hp
    · refine (ψ.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr
        fun p hp ↦ ?_
      have : p.1 ≠ 0 := by
        rw [show p.1 = 1 from hp]
        exact one_ne_zero
      exact ite_eq_right this
  obtain ⟨L, hLc, hLG, hLκ⟩ := K.cylinder.exists_extend_of_stabilizer
    (fun p _ _ ↦ by rw [GCyl.stabilizer_eq]; exact hY p.2) κ hκ fun g p _ ↦ by
      change (if p.1 = 0 then φ.1 (g • p.2) else ψ.1 (g • p.2)) = g • κ p
      simp only [κ]
      split_ifs
      exacts [φ.2 g p.2, ψ.2 g p.2]
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc.mono fun p _ ↦ mem_univ p.2
  refine ⟨⟨fun p ↦ L p, hLcont⟩, fun g t x ↦ hLG g (t, x) (mem_univ x),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · change L (0, x) = φ.1 x
    rw [hLκ (0, x) (.inl ⟨.inl rfl, mem_univ x⟩)]
    exact ite_eq_left rfl
  · change L (1, x) = ψ.1 x
    rw [hLκ (1, x) (.inl ⟨.inr rfl, mem_univ x⟩)]
    exact ite_eq_right one_ne_zero

end RelGCWComplex

/-! ### Coinduced spaces -/

section Coinduced

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- For a subgroup `H` of `G` and a `G`-space `Y`, the space of the continuous maps `f : G → Y` with
`f (h x) = h f(x)` for `h ∈ H`, with the compact-open topology. The group `G` acts by
`(g f)(x) = f (x g)`. -/
def CoinducedMaps (H : Subgroup G) (Y : Type w) [TopologicalSpace Y] [MulAction G Y] : Type _ :=
  {f : C(G, Y) // ∀ h ∈ H, ∀ x, f (h * x) = h • f x}

namespace CoinducedMaps

variable {H : Subgroup G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

instance : TopologicalSpace (CoinducedMaps H Y) := instTopologicalSpaceSubtype

variable [IsTopologicalGroup G]

instance : MulAction G (CoinducedMaps H Y) where
  smul g f := ⟨f.1.comp ⟨fun x ↦ x * g, by fun_prop⟩, fun h hh x ↦ by
    change f.1 (h * x * g) = h • f.1 (x * g)
    rw [mul_assoc, f.2 h hh]⟩
  one_smul f := Subtype.ext (ContinuousMap.ext fun x ↦ congrArg f.1 (mul_one x))
  mul_smul g g' f := Subtype.ext (ContinuousMap.ext fun x ↦ congrArg f.1 (mul_assoc x g g').symm)

theorem smul_apply (g : G) (f : CoinducedMaps H Y) (x : G) : (g • f).1 x = f.1 (x * g) := rfl

omit [IsTopologicalGroup G] in
/-- A map to `CoinducedMaps H Y` is continuous if its adjoint map is. -/
theorem continuous_of_uncurry {Z : Type*} [TopologicalSpace Z] {F : Z → CoinducedMaps H Y}
    (hF : Continuous fun p : Z × G ↦ (F p.1).1 p.2) : Continuous F :=
  (ContinuousMap.continuous_of_continuous_uncurry (fun z ↦ (F z).1) hF).subtype_mk _

omit [IsTopologicalGroup G] in
/-- The evaluation of the elements of `CoinducedMaps H Y` is continuous, for a compact group. -/
theorem continuous_eval [LocallyCompactSpace G] :
    Continuous fun p : CoinducedMaps H Y × G ↦ p.1.1 p.2 :=
  ContinuousEval.continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

instance [LocallyCompactSpace G] : ContinuousSMul G (CoinducedMaps H Y) :=
  ⟨continuous_of_uncurry (continuous_eval.comp
    (continuous_fst.snd.prodMk (continuous_snd.mul continuous_fst.fst)))⟩

end CoinducedMaps

end Coinduced

/-! ### Contractions -/

namespace RelGCWComplex

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Let `H` be a closed subgroup of the compact Lie group `G` and `X` a `G`-complex such that the
fixed point sets `X^{H ∩ G_x}` are contractible. For an isotropy group `L` of `X` every map
`S^{n-1} → (CoinducedMaps H X)^L` extends to `Dⁿ`. -/
theorem exists_extend_coinducedMaps (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [IsTopologicalGroup G] (K : GCWComplex G (univ : Set X)) {H : Subgroup G}
    (hH : IsClosed (H : Set G))
    (hX : ∀ x : X, ContractibleSpace (fixedSubMulAction (H ⊓ stabilizer G x) X)) (x₀ : X) (n : ℕ)
    (a : C(CubeDisk.boundary n, MulAction.fixedPoints (stabilizer G x₀) (CoinducedMaps H X))) :
    ∃ a' : C(CubeDisk n, MulAction.fixedPoints (stabilizer G x₀) (CoinducedMaps H X)),
      ∀ z : CubeDisk.boundary n, a' z = a z := by
  have := hG.t2Space
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hHL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : T2Space X := by
    have := K.t2Space
    exact (Homeomorph.Set.univ X).symm.isEmbedding.t2Space
  let L := stabilizer G x₀
  have hL : IsClosed (L : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have : IsClosed (L : Set G) := hL
  have : T2Space (G ⧸ L) := inferInstance
  have hB : IsGENR H (G ⧸ L) := (isGENR_of_isPretransitive hG (X := G ⧸ L)).of_monoidHom H.subtype
    continuous_subtype_val fun _ _ ↦ rfl
  -- the isotropy groups of the `H`-space `G/L`
  have hstab (g : G) : stabilizer H (g : G ⧸ L) = (H ⊓ stabilizer G (g • x₀)).subgroupOf H := by
    ext h
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff]
    change (((h : G) * g : G) : G ⧸ L) = (g : G ⧸ L) ↔ _
    rw [eq_comm, QuotientGroup.eq]
    change (g⁻¹ * (h * g)) • x₀ = x₀ ↔ _
    rw [mul_smul, inv_smul_eq_iff, mul_smul]
    exact ⟨fun h' ↦ ⟨h.2, h'⟩, fun h' ↦ h'.2⟩
  let e (g : G) : fixedSubMulAction (H ⊓ stabilizer G (g • x₀)) X ≃ₜ
      fixedSubMulAction (stabilizer H (g : G ⧸ L)) X :=
    { toFun := fun x ↦ ⟨x.1, fun h hh ↦ x.2 h (by rwa [hstab] at hh)⟩
      invFun := fun x ↦ ⟨x.1, fun h hh ↦ x.2 ⟨h, hh.1⟩ (by rw [hstab]; exact hh)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- the map `G/L × S^{n-1} → X`
  let f₀ : (G ⧸ L) × CubeDisk.boundary n → X := fun p ↦
    Quotient.liftOn' p.1 (fun g ↦ (a p.2).1.1 g) fun g g' h ↦ by
      have h' : g⁻¹ * g' ∈ L := QuotientGroup.leftRel_apply.1 h
      have h1 := congrArg (fun c : CoinducedMaps H X ↦ c.1 g) ((a p.2).2 ⟨_, h'⟩)
      change (a p.2).1.1 (g * (g⁻¹ * g')) = _ at h1
      rw [mul_inv_cancel_left] at h1
      exact h1.symm
  have hf₀ : Continuous f₀ := by
    have hq : IsQuotientMap (Prod.map (QuotientGroup.mk (s := L)) (id : CubeDisk.boundary n → _)) :=
      (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    refine hq.continuous_iff.2 ?_
    exact CoinducedMaps.continuous_eval.comp
      ((continuous_subtype_val.comp (a.continuous.comp continuous_snd)).prodMk continuous_fst)
  obtain ⟨F, hF, hFf⟩ := exists_extension_prod_cubeDisk hHL hB (Y := X)
    (fun b ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
      have := hX (g • x₀)
      exact (e g).symm.contractibleSpace)
    (fun b S hS ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
      obtain ⟨F, hSF, hF⟩ := K.exists_isENR_fixedSubMulAction hG (H ⊓ stabilizer G (g • x₀))
        (hS.image (e g).symm.continuous)
      refine ⟨e g '' F, fun y hy ↦ ⟨(e g).symm y, hSF ⟨y, hy, rfl⟩, (e g).apply_symm_apply y⟩, ?_⟩
      exact hF.of_homeomorph ((e g).image F))
    ⟨f₀, hf₀⟩ fun h b z ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
      exact (a z).1.2 h h.2 g
  have hc : Continuous fun p : CubeDisk n × G ↦ F ((p.2 : G ⧸ L), p.1) := F.continuous.comp
    ((QuotientGroup.continuous_mk.comp continuous_snd).prodMk continuous_fst)
  let A : CubeDisk n → CoinducedMaps H X := fun z ↦
    ⟨⟨fun g ↦ F ((g : G ⧸ L), z), hc.comp (Continuous.prodMk_right z)⟩,
      fun h hh g ↦ hF ⟨h, hh⟩ (g : G ⧸ L) z⟩
  have hA : Continuous A := CoinducedMaps.continuous_of_uncurry hc
  have hAL (z : CubeDisk n) : A z ∈ MulAction.fixedPoints L (CoinducedMaps H X) := fun l ↦
    Subtype.ext (ContinuousMap.ext fun g ↦
      congrArg (fun b : G ⧸ L ↦ F (b, z)) (QuotientGroup.mk_mul_of_mem g l.2))
  exact ⟨⟨fun z ↦ ⟨A z, hAL z⟩, hA.subtype_mk _⟩, fun z ↦ Subtype.ext (Subtype.ext
    (ContinuousMap.ext fun g ↦ hFf (g : G ⧸ L) z))⟩

/-- **Contractions for a subgroup.** Let `G` be a compact Lie group, `X` a `G`-complex and `H` a
closed subgroup of `G`. Assume that `X^H` is not empty and that `X^{H ∩ G_x}` is contractible for
every isotropy group `G_x` of `X`. Then the identity of `X` is `H`-homotopic to a constant map. -/
theorem subgroupContractible (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set X)) {H : Subgroup G} (hH : IsClosed (H : Set G)) {x₁ : X}
    (hx₁ : ∀ h ∈ H, h • x₁ = x₁)
    (hX : ∀ x : X, ContractibleSpace (fixedSubMulAction (H ⊓ stabilizer G x) X)) :
    SubgroupContractible H X := by
  have := hG.isTopologicalGroup
  let φ : GMap G X (CoinducedMaps H X) :=
    ⟨⟨fun x ↦ ⟨⟨fun g ↦ g • x, by fun_prop⟩, fun h _ g ↦ mul_smul h g x⟩,
      CoinducedMaps.continuous_of_uncurry (continuous_snd.smul continuous_fst)⟩,
      fun g x ↦ Subtype.ext (ContinuousMap.ext fun g' ↦ (mul_smul g' g x).symm)⟩
  let ψ : GMap G X (CoinducedMaps H X) :=
    ⟨ContinuousMap.const X ⟨ContinuousMap.const G x₁, fun h hh _ ↦ (hx₁ h hh).symm⟩,
      fun _ _ ↦ rfl⟩
  obtain ⟨F, hFG, hF0, hF1⟩ := K.exists_homotopy_of_stabilizer
    (fun x n a ↦ K.exists_extend_coinducedMaps hG hH hX x n a) φ ψ
  refine ⟨x₁, ⟨fun p ↦ (F p).1 1, CoinducedMaps.continuous_eval.comp
    (F.continuous.prodMk continuous_const)⟩, fun t h hh x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (F (t, h • x)).1 1 = h • (F (t, x)).1 1
    rw [hFG, CoinducedMaps.smul_apply, ← (F (t, x)).2 h hh, one_mul, mul_one]
  · change (F (0, x)).1 1 = x
    rw [hF0]
    exact one_smul G x
  · change (F (1, x)).1 1 = x₁
    rw [hF1]
    rfl

end RelGCWComplex

end TopComb
