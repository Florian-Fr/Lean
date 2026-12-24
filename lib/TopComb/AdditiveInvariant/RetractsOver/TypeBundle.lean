module

public import TopComb.AdditiveInvariant.RetractsOver.TypeSum
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.EulerCharacteristicBundles.Compactification

@[expose] public section

/-!
# The bundles over the orbit space of the points of one type

Let `f : Z → X` be a `G`-map from a compact `G`-ENR, for a compact Lie group `G`, and `β : G/H → X`
an object of the component category `π₀(G, X)`. Let `Z(β) ⊆ Z` be the set of the points of type
`[β]` (T. tom Dieck, *Transformation Groups*, IV, p. 233).

* `typeStratum f c`: the `G`-subspace `Z(β)`, where `c` is the class of `β`.
* `IsGENR.exists_trivialization_typeStratum`: `Z(β) → Z(β)/G` is locally trivial with fibre `G/H`;
  the local trivializations can be chosen such that `H ∈ G/H` corresponds to points of `Z(f, β)`
  (IV(1.17)(i)).
* `IsGENR.exists_trivialization_fiber`: for an object `α : G/K → X` the map
  `Z(β)^K ∩ f⁻¹(X^K_α) → Z(β)/G` is locally trivial with fibre `G/H_β^K ∩ β⁻¹(X^K_α)`, the local
  trivializations respect the action of `Aut(α)`, and they induce local trivializations of
  `(Z(β)^K ∩ f⁻¹(X^K_α))/Aut(α) → Z(β)/G` with fibre `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`
  (IV(1.17)(ii), (iii)).
* `IsGENR.eulerChar_onePoint_fiberOrbit`: the resulting product formula for Euler characteristics
  with compact support (IV, p. 234).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

/-- Two quotient maps with the same fibres have homeomorphic targets. -/
theorem exists_homeomorph_of_isQuotientMap {P S T : Type*} [TopologicalSpace P]
    [TopologicalSpace S] [TopologicalSpace T] {a : P → S} {b : P → T} (ha : IsQuotientMap a)
    (hb : IsQuotientMap b) (h : ∀ p p', a p = a p' ↔ b p = b p') :
    ∃ e : S ≃ₜ T, ∀ p, e (a p) = b p := by
  have h₁ : ∀ p, b (Function.surjInv ha.surjective (a p)) = b p := fun p =>
    (h _ _).1 (Function.surjInv_eq ha.surjective _)
  have h₂ : ∀ p, a (Function.surjInv hb.surjective (b p)) = a p := fun p =>
    (h _ _).2 (Function.surjInv_eq hb.surjective _)
  refine ⟨⟨⟨fun s => b (Function.surjInv ha.surjective s),
    fun t => a (Function.surjInv hb.surjective t), fun s => ?_, fun t => ?_⟩, ?_, ?_⟩, h₁⟩
  · obtain ⟨p, rfl⟩ := ha.surjective s
    exact (h₂ _).trans (Function.surjInv_eq ha.surjective _)
  · obtain ⟨p, rfl⟩ := hb.surjective t
    exact (h₁ _).trans (Function.surjInv_eq hb.surjective _)
  · exact ha.continuous_iff.2 (hb.continuous.congr fun p => (h₁ p).symm)
  · exact hb.continuous_iff.2 (ha.continuous.congr fun p => (h₂ p).symm)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}
  {Z : GSpaceCat.{u} G} [T2Space Z]

/-- **The `G`-subspace `Z(β)`** of the points of type `c = [β]` of a `G`-space `f : Z → X` over `X`
(tom Dieck, p. 233). -/
def typeStratum (f : Z ⟶ X) (c : ComponentClass G X) : SubMulAction G Z where
  carrier := {z | pointComponentClass f z = c}
  smul_mem' g z hz := (pointComponentClass_smul f g z).trans hz

/-- `z ∈ Z(β)` if and only if `z` has type `[β]`. -/
theorem mem_typeStratum {f : Z ⟶ X} {c : ComponentClass G X} {z : Z} :
    z ∈ typeStratum f c ↔ pointComponentClass f z = c := Iff.rfl

variable [CompactSpace G] {f : Z ⟶ X} {β : OrbitComponent G X}

/-- The `G`-subspace `Z(β)`, in proofs. -/
local notation "S₀" => typeStratum f (ComponentClass.mk β)

omit [CompactSpace G] in
/-- All orbits in `Z(β)` have type `G/H`. -/
theorem isOrbitOfType_typeStratum (z : typeStratum f (.mk β)) :
    IsOrbitOfType (orbit G z) β.sub := by
  obtain ⟨g, -, hst⟩ := exists_smul_mem_fiber z.2
  refine ⟨z, rfl, g⁻¹, ?_⟩
  have h : stabilizer G (z : Z) = stabilizer G z := by
    ext k
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [← h, ← hst, stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map]
  have h' : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext k
    change g⁻¹ * (g * k * g⁻¹) * g⁻¹⁻¹ = k
    group
  rw [h', Subgroup.map_id]

/-- **`Z(β) → Z(β)/G` is a fibre bundle with fibre `G/H`** (tom Dieck IV(1.17)(i)): over the members
of an open covering of `Z(β)/G` there are `G`-equivariant trivializations. They can be chosen such
that the points corresponding to the coset `H` lie in `Z(f, β)`. -/
theorem IsGENR.exists_trivialization_typeStratum [CompactSpace Z]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hZ : IsGENR G Z)
    (q : orbitRel.Quotient G (typeStratum f (.mk β))) :
    ∃ (A : Set (orbitRel.Quotient G (typeStratum f (.mk β))))
      (φ : (G ⧸ β.sub) × A ≃ₜ ↥(Quotient.mk (orbitRel G (typeStratum f (.mk β))) ⁻¹' A)),
      IsOpen A ∧ q ∈ A ∧ (∀ p, Quotient.mk (orbitRel G _) (φ p : typeStratum f (.mk β)) = p.2) ∧
        (∀ (g : G) (p : (G ⧸ β.sub) × A),
          (φ (g • p.1, p.2) : typeStratum f (.mk β)) = g • (φ p : typeStratum f (.mk β))) ∧
        ∀ a : A, ((φ (((1 : G) : G ⧸ β.sub), a) : typeStratum f (.mk β)) : Z) ∈ β.fiber f := by
  obtain ⟨A, φ, hA, hqA, hφπ, hφG⟩ := exists_localTrivialization_of_isSlice
    (isOrbitOfType_typeStratum (f := f) (β := β))
    (fun x => exists_isSlice_of_isFiniteDimRealLieGroup hG x) q
  -- the points `φ(g H, a)`
  have hval : ∀ (g : G) (a : A), ((φ ((g : G ⧸ β.sub), a) : S₀) : Z) =
      g • ((φ (((1 : G) : G ⧸ β.sub), a) : S₀) : Z) := fun g a => by
    have := congrArg Subtype.val (hφG g (((1 : G) : G ⧸ β.sub), a))
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at this
  have hst : ∀ a : A, stabilizer G ((φ (((1 : G) : G ⧸ β.sub), a) : S₀) : Z) = β.sub := by
    intro a
    ext g
    rw [mem_stabilizer_iff, ← hval]
    constructor
    · intro h
      have h₁ := congrArg Prod.fst (φ.injective (Subtype.ext (Subtype.ext h)))
      have h₂ : ((g : G) : G ⧸ β.sub) = ((1 : G) : G ⧸ β.sub) := h₁
      simpa using QuotientGroup.eq.1 h₂.symm
    · intro h
      have h₂ : ((g : G) : G ⧸ β.sub) = ((1 : G) : G ⧸ β.sub) :=
        (QuotientGroup.eq.2 (by simpa using h)).symm
      rw [h₂]
  -- translate the section into `Z(f, β)`
  obtain ⟨g, hg, hgst⟩ := exists_smul_mem_fiber (φ (((1 : G) : G ⧸ β.sub), ⟨q, hqA⟩) : S₀).2
  have hN : g⁻¹ ∈ Subgroup.normalizer (β.sub : Set G) := by
    refine inv_mem ((mem_normalizer_iff_forall_conj_mem β.isClosed_sub).2 fun k hk => ?_)
    rw [← hgst, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul]
    exact congrArg (g • ·) (mem_stabilizer_iff.1 ((hst ⟨q, hqA⟩).ge hk))
  let n : NormalizerQuotient β.sub := ((⟨g⁻¹, hN⟩ : Subgroup.normalizer (β.sub : Set G)) :
    NormalizerQuotient β.sub)
  have hn : ∀ k : G, n • ((k : G) : G ⧸ β.sub) = ((k * g : G) : G ⧸ β.sub) := fun k => by
    change ((k * g⁻¹⁻¹ : G) : G ⧸ β.sub) = _
    rw [inv_inv]
  let s : A → fixedSubMulAction β.sub Z := fun a =>
    ⟨g • ((φ (((1 : G) : G ⧸ β.sub), a) : S₀) : Z), smul_mem_fixedSet_of_mem_normalizer
      (inv_mem_iff.1 hN) fun k hk => mem_stabilizer_iff.1 ((hst a).ge hk)⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk ?_ _
    have h₁ : Continuous fun a : A => ((φ (((1 : G) : G ⧸ β.sub), a) : S₀) : Z) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp
        (φ.continuous.comp (continuous_const.prodMk continuous_id)))
    exact h₁.const_smul g
  -- shrink `A`
  let B : Set A := {a | (s a : Z) ∈ β.fiber f}
  have hBo : IsOpen B := ((isClopen_fiber hZ f β).isOpen.preimage hs :)
  let A' : Set (orbitRel.Quotient G S₀) := Subtype.val '' B
  have hA'A : A' ⊆ A := Subtype.coe_image_subset A B
  have hφ₁ : ∀ y : S₀, ∀ hy : Quotient.mk (orbitRel G S₀) y ∈ A,
      (φ.symm ⟨y, hy⟩).2 = ⟨Quotient.mk (orbitRel G S₀) y, hy⟩ := fun y hy => by
    refine Subtype.ext ((hφπ (φ.symm ⟨y, hy⟩)).symm.trans ?_)
    rw [φ.apply_symm_apply]
  let φ' : (G ⧸ β.sub) × A' ≃ₜ ↥(Quotient.mk (orbitRel G S₀) ⁻¹' A') :=
    { toFun := fun p => ⟨φ (n • p.1, ⟨p.2, hA'A p.2.2⟩), by
        rw [mem_preimage, hφπ]
        exact p.2.2⟩
      invFun := fun y => (n⁻¹ • (φ.symm ⟨y, hA'A y.2⟩).1, ⟨Quotient.mk _ (y : S₀), y.2⟩)
      left_inv := fun p => by
        refine Prod.ext ?_ (Subtype.ext (hφπ _))
        change n⁻¹ • (φ.symm (φ (n • p.1, ⟨p.2, hA'A p.2.2⟩))).1 = p.1
        rw [φ.symm_apply_apply, inv_smul_smul]
      right_inv := fun y => by
        refine Subtype.ext ?_
        change (φ (n • n⁻¹ • (φ.symm ⟨y, hA'A y.2⟩).1, ⟨Quotient.mk _ (y : S₀), hA'A y.2⟩) : S₀) = y
        rw [smul_inv_smul, ← hφ₁ y (hA'A y.2), Prod.mk.eta, φ.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.continuous.comp ?_)) _
        exact (continuous_fst.const_smul n).prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
      continuous_invFun := by
        have h : Continuous fun y : ↥(Quotient.mk (orbitRel G S₀) ⁻¹' A') =>
            (φ.symm ⟨y, hA'A y.2⟩).1 := continuous_fst.comp
          (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
        refine (h.const_smul n⁻¹).prodMk ?_
        exact (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨A', φ', hA.isOpenMap_subtype_val _ hBo, ⟨⟨q, hqA⟩, ?_, rfl⟩, fun p => hφπ _,
    fun k p => ?_, fun a => ?_⟩
  · exact hg
  · change (φ (n • k • p.1, _) : S₀) = k • (φ (n • p.1, _) : S₀)
    rw [← smul_comm k n p.1]
    exact hφG k (n • p.1, _)
  · obtain ⟨a, b, hb, rfl⟩ := a
    change ((φ (n • ((1 : G) : G ⧸ β.sub), b) : S₀) : Z) ∈ _
    rw [hn, one_mul, hval]
    exact hb

/-! ### The bundles for an object `α` -/

variable {α : OrbitComponent G X} {x : X} (hx : x ∈ β.component)

/-- The projection `Z(β)^K ∩ f⁻¹(X^K_α) → Z(β)/G`. -/
def typeStratumProj (α : OrbitComponent G X) (f : Z ⟶ X) (c : ComponentClass G X)
    (y : α.fiber (GSpaceCat.subIncl (typeStratum f c) ≫ f)) :
    orbitRel.Quotient G (typeStratum f c) :=
  Quotient.mk _ (y : typeStratum f c)

/-- The projection `(Z(β)^K ∩ f⁻¹(X^K_α))/Aut(α) → Z(β)/G`. -/
def typeStratumOrbitProj (α : OrbitComponent G X) (f : Z ⟶ X) (c : ComponentClass G X) :
    FiberOrbit α (GSpaceCat.subIncl (typeStratum f c) ≫ f) →
      orbitRel.Quotient G (typeStratum f c) :=
  Quotient.lift (typeStratumProj α f c) (by
    rintro _ y ⟨n, rfl⟩
    exact Quotient.sound ⟨(n : G), rfl⟩)

/-- **The bundles `Z(β)^K ∩ f⁻¹(X^K_α) → Z(β)/G`** (tom Dieck IV(1.17)(ii), (iii)): for objects
`α : G/K → X` and `β : G/H → X`, over the members `A` of an open covering of `Z(β)/G` there are
trivializations `ψ` of `Z(β)^K ∩ f⁻¹(X^K_α) → Z(β)/G` with fibre `G/H_β^K ∩ β⁻¹(X^K_α)`. They
commute with the action of `Aut(α)` and induce trivializations `ψ'` of the map
`(Z(β)^K ∩ f⁻¹(X^K_α))/Aut(α) → Z(β)/G` with fibre `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`. -/
theorem IsGENR.exists_trivialization_fiber [CompactSpace Z]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hZ : IsGENR G Z)
    (α : OrbitComponent G X) (q : orbitRel.Quotient G (typeStratum f (.mk β))) :
    ∃ (A : Set (orbitRel.Quotient G (typeStratum f (.mk β))))
      (ψ : α.fiber (cosetHom (β.component_subset hx)) × A ≃ₜ
        ↥(typeStratumProj α f (.mk β) ⁻¹' A))
      (ψ' : cosetFiber α hx × A ≃ₜ ↥(typeStratumOrbitProj α f (.mk β) ⁻¹' A)),
      IsOpen A ∧ q ∈ A ∧ (∀ p, typeStratumProj α f (.mk β) (ψ p) = p.2) ∧
        (∀ (n : α.stabilizer) (p : α.fiber (cosetHom (β.component_subset hx)) × A),
          (ψ (n • p.1, p.2) : α.fiber (GSpaceCat.subIncl (typeStratum f (.mk β)) ≫ f)) =
            n • (ψ p : α.fiber (GSpaceCat.subIncl (typeStratum f (.mk β)) ≫ f))) ∧
        (∀ p, typeStratumOrbitProj α f (.mk β) (ψ' p) = p.2) ∧
        ∀ p : α.fiber (cosetHom (β.component_subset hx)) × A,
          (ψ' (FiberOrbit.mk p.1, p.2) : FiberOrbit α _) = FiberOrbit.mk (ψ p).1 := by
  obtain ⟨A, φ, hA, hqA, hφπ, hφG, hφβ⟩ := hZ.exists_trivialization_typeStratum hG q
  have hval : ∀ (g : G) (a : A), ((φ ((g : G ⧸ β.sub), a) : S₀) : Z) =
      g • ((φ (((1 : G) : G ⧸ β.sub), a) : S₀) : Z) := fun g a => by
    have := congrArg Subtype.val (hφG g (((1 : G) : G ⧸ β.sub), a))
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at this
  -- the points `φ(g H, a)` of `Z(f, α)`
  have hmem : ∀ p : (G ⧸ β.sub) × A, (φ p : S₀) ∈ α.fiber (GSpaceCat.subIncl S₀ ≫ f) ↔
      p.1 ∈ α.fiber (cosetHom (β.component_subset hx)) := by
    rintro ⟨r, a⟩
    induction r using QuotientGroup.induction_on with | H g => ?_
    have h₁ : (φ ((g : G ⧸ β.sub), a) : S₀) ∈ fixedSet α.sub S₀ ↔
        (g : G ⧸ β.sub) ∈ fixedSet α.sub (G ⧸ β.sub) := by
      refine forall₂_congr fun k _ => ⟨fun h => ?_, fun h => ?_⟩
      · rw [← hφG k ((g : G ⧸ β.sub), a)] at h
        exact congrArg Prod.fst (φ.injective (Subtype.ext h))
      · rw [← hφG k ((g : G ⧸ β.sub), a)]
        exact congrArg (fun r => (φ (r, a) : S₀)) h
    obtain ⟨-, hz⟩ := hφβ a
    refine ⟨fun h => ⟨h₁.1 h.1, ?_⟩, fun h => ⟨h₁.2 h.1, ?_⟩⟩
    · have h₂ : (g : G ⧸ β.sub) ∈ α.fiber (cosetHom (β.component_subset hz)) := by
        refine ⟨h₁.1 h.1, ?_⟩
        have h₃ : f.toFun ((φ ((g : G ⧸ β.sub), a) : S₀) : Z) ∈ α.component := h.2
        rwa [hval, f.map_smul] at h₃
      exact (smul_mem_component_of_mem_fiber hz h₂ hx).2
    · change f.toFun ((φ ((g : G ⧸ β.sub), a) : S₀) : Z) ∈ α.component
      rw [hval, f.map_smul]
      exact (smul_mem_component_of_mem_fiber hx h hz).2
  have hsymm : ∀ (y : S₀) (hy : Quotient.mk (orbitRel G S₀) y ∈ A),
      (φ (φ.symm ⟨y, hy⟩) : S₀) = y := fun y hy => by rw [φ.apply_symm_apply]
  let ψ : α.fiber (cosetHom (β.component_subset hx)) × A ≃ₜ
      ↥(typeStratumProj α f (.mk β) ⁻¹' A) :=
    { toFun := fun p => ⟨⟨φ (p.1, p.2), (hmem _).2 p.1.2⟩, by
        change Quotient.mk _ (φ (p.1, p.2) : S₀) ∈ A
        rw [hφπ]
        exact p.2.2⟩
      invFun := fun y => (⟨(φ.symm ⟨(y.1 : S₀), y.2⟩).1, (hmem _).1
        ((congrArg (· ∈ α.fiber (GSpaceCat.subIncl S₀ ≫ f)) (hsymm (y.1 : S₀) y.2)).mpr y.1.2)⟩,
        (φ.symm ⟨(y.1 : S₀), y.2⟩).2)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact congrArg Prod.fst (φ.symm_apply_apply (p.1.1, p.2))
        · exact (congrArg Prod.snd (φ.symm_apply_apply (p.1.1, p.2)) :)
      right_inv := fun y => Subtype.ext (Subtype.ext (hsymm _ y.2))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
          (φ.continuous.comp ?_)) _) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := by
        have h : Continuous fun y : ↥(typeStratumProj α f (.mk β) ⁻¹' A) =>
            φ.symm ⟨(y.1 : S₀), y.2⟩ := φ.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h) }
  have hψπ : ∀ p, typeStratumProj α f (.mk β) (ψ p) = p.2 := fun p => hφπ (p.1.1, p.2)
  have hψG : ∀ (n : α.stabilizer) (p : α.fiber (cosetHom (β.component_subset hx)) × A),
      (ψ (n • p.1, p.2) : α.fiber (GSpaceCat.subIncl S₀ ≫ f)) =
        n • (ψ p : α.fiber (GSpaceCat.subIncl S₀ ≫ f)) := fun n p =>
    Subtype.ext (hφG (n : G) (p.1.1, p.2))
  -- the orbit spaces
  have h₁ : IsOpenQuotientMap (Prod.map
      (FiberOrbit.mk : α.fiber (cosetHom (β.component_subset hx)) → cosetFiber α hx)
      (id : A → A)) := FiberOrbit.isOpenQuotientMap_mk.prodMap .id
  have h₂ : IsOpenQuotientMap ((typeStratumOrbitProj α f (.mk β) ⁻¹' A).restrictPreimage
      (FiberOrbit.mk : α.fiber (GSpaceCat.subIncl S₀ ≫ f) → FiberOrbit α _)) :=
    FiberOrbit.isOpenQuotientMap_mk.restrictPreimage _
  obtain ⟨ψ', hψ'⟩ := exists_homeomorph_of_isQuotientMap h₁.isQuotientMap
    (h₂.comp ψ.isOpenQuotientMap).isQuotientMap (by
      rintro ⟨r, a⟩ ⟨r', a'⟩
      constructor
      · intro h
        obtain rfl : a = a' := congrArg Prod.snd h
        obtain ⟨n, hn⟩ : ∃ n : α.stabilizer, n • r' = r :=
          Quotient.exact (congrArg Prod.fst h)
        refine Subtype.ext (Quotient.sound ⟨n, ?_⟩)
        rw [← hn]
        exact (hψG n (r', a)).symm
      · intro h
        have h₃ : (FiberOrbit.mk (ψ (r, a)).1 : FiberOrbit α (GSpaceCat.subIncl S₀ ≫ f)) =
          FiberOrbit.mk (ψ (r', a')).1 := congrArg Subtype.val h
        have h₄ : (a : orbitRel.Quotient G S₀) = a' := (hψπ (r, a)).symm.trans
          ((congrArg (typeStratumOrbitProj α f (.mk β)) h₃).trans (hψπ (r', a')))
        obtain rfl : a = a' := Subtype.ext h₄
        obtain ⟨n, hn⟩ : ∃ n : α.stabilizer, n • (ψ (r', a)).1 = (ψ (r, a)).1 :=
          Quotient.exact h₃
        rw [← hψG n (r', a)] at hn
        have h₅ := congrArg Prod.fst (ψ.injective (Subtype.ext hn))
        exact Prod.ext (Quotient.sound ⟨n, h₅⟩) rfl)
  refine ⟨A, ψ, ψ', hA, hqA, hψπ, hψG, fun p => ?_, fun p => congrArg Subtype.val (hψ' p)⟩
  obtain ⟨p, rfl⟩ := h₁.surjective p
  rw [hψ']
  exact hψπ p

/-! ### Euler characteristics with compact support -/

omit [CompactSpace G] in
/-- The orbits in `Z(f, α)/Aut(α)` of the points of type `c` are the orbit space
`(Z(β)^K ∩ f⁻¹(X^K_α))/Aut(α)`. -/
theorem exists_homeomorph_fiberOrbitTypeIn (α : OrbitComponent G X) (f : Z ⟶ X)
    (c : ComponentClass G X) :
    Nonempty (FiberOrbit α (GSpaceCat.subIncl (typeStratum f c) ≫ f) ≃ₜ
      fiberOrbitTypeIn α f {c}) := by
  let e : α.fiber (GSpaceCat.subIncl (typeStratum f c) ≫ f) ≃ₜ
      ↥((FiberOrbit.mk : α.fiber f → FiberOrbit α f) ⁻¹' fiberOrbitTypeIn α f {c}) :=
    { toFun := fun y => ⟨⟨(y.1 : Z), fun k hk => congrArg Subtype.val (y.2.1 k hk), y.2.2⟩,
        mk_mem_fiberOrbitTypeIn.2 y.1.2⟩
      invFun := fun y => ⟨⟨(y.1 : Z), mk_mem_fiberOrbitTypeIn.1 y.2⟩,
        fun k hk => Subtype.ext (y.1.2.1 k hk), y.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₂ : IsOpenQuotientMap ((fiberOrbitTypeIn α f {c}).restrictPreimage
      (FiberOrbit.mk : α.fiber f → FiberOrbit α f)) :=
    FiberOrbit.isOpenQuotientMap_mk.restrictPreimage _
  obtain ⟨E, -⟩ := exists_homeomorph_of_isQuotientMap
    (FiberOrbit.isOpenQuotientMap_mk (α := α)
      (f := GSpaceCat.subIncl (typeStratum f c) ≫ f)).isQuotientMap
    (h₂.comp e.isOpenQuotientMap).isQuotientMap fun y y' => by
      rw [FiberOrbit.mk_eq_mk_iff]
      refine Iff.trans ?_ (Subtype.ext_iff.trans FiberOrbit.mk_eq_mk_iff).symm
      exact exists_congr fun n => and_congr_right fun _ => Subtype.ext_iff
  exact ⟨E⟩

omit [CompactSpace G] in
/-- **Euler characteristics with compact support as those of pairs**: if `U` is homeomorphic to
`Y ∖ A` for a closed subspace `A` of a compact Hausdorff space `Y`, then
`χ(U⁺, ∞) = χ(Y, A)`. -/
theorem eulerChar_onePoint_of_homeomorph {Y U : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [TopologicalSpace U] {A : Set Y} (hA : IsClosed A) (e : U ≃ₜ ↥Aᶜ) :
    Cech.eulerChar (OnePoint U) {OnePoint.infty} = Cech.eulerChar Y A := by
  rw [Cech.eulerChar_compactification hA]
  refine Cech.eulerChar_eq_of_homeomorph e.onePointCongr ?_
  ext q
  induction q using OnePoint.rec with
  | infty => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | coe q => exact ⟨fun h => absurd h (OnePoint.coe_ne_infty _),
      fun h => absurd h (OnePoint.coe_ne_infty _)⟩

variable [CompactSpace Z]

/-- The orbits in `Z(f, α)/Aut(α)` with types in an upward closed set of types form a closed set. -/
theorem IsGENR.isClosed_fiberOrbitTypeIn (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) {S : Set (ComponentClass G X)}
    (hS : ∀ z z' : Z, pointComponentClass f z ∈ S →
      pointComponentClass f z ≤ pointComponentClass f z' → pointComponentClass f z' ∈ S) :
    IsClosed (fiberOrbitTypeIn α f S) := by
  classical
  have hfin := hZ.finite_range_pointComponentClass hG f
  have hmem : ∀ z : Z, pointComponentClass f z ∈ hfin.toFinset.filter (· ∈ S) ↔
      pointComponentClass f z ∈ S := fun z => by
    rw [Finset.mem_filter, hfin.mem_toFinset]
    exact and_iff_right (mem_range_self z)
  have h := (hZ.eulerChar_fiberOrbitTypeIn hG f α _ (hfin.toFinset.filter (· ∈ S)) rfl
    (fun z z' hz hzz' => (hmem z').2 (hS z z' ((hmem z).1 hz) hzz')) fun c hc =>
      hfin.mem_toFinset.1 (Finset.mem_filter.1 hc).1).1
  convert h using 1
  ext q
  exact exists_congr fun y => and_congr_right fun _ => (hmem y).symm

/-- **The Euler characteristic with compact support of `(Z(β)^K ∩ f⁻¹(X^K_α))/Aut(α)`**, the
display on p. 234 of tom Dieck: with `χ_c(U) = χ(U ∪ {∞}, ∞)` for the one-point compactification,
`χ_c((Z(β)^K ∩ f⁻¹(X^K_α))/Aut(α)) = χ_c(Z(β)/G) · |G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)|`, where
`χ_c(Z(β)/G)` is expressed by `Z(f, β)/Aut(β)`. -/
theorem IsGENR.eulerChar_onePoint_fiberOrbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) (c : ComponentClass G X) :
    Cech.eulerChar (OnePoint (FiberOrbit α (GSpaceCat.subIncl (typeStratum f c) ≫ f)))
        {OnePoint.infty} = componentEulerChar c.out f * cosetFiberNumber α c := by
  obtain ⟨hE, _⟩ := hZ.isENR_fiberOrbit hG f α
  have := hE.metrizableSpace
  have hT' : IsClosed (fiberOrbitTypeIn α f (Ici c \ {c})) :=
    hZ.isClosed_fiberOrbitTypeIn hG f α fun z z' hz hzz' =>
      ⟨le_trans hz.1 hzz', fun h => hz.2 (ComponentClass.le_antisymm' (hzz'.trans (le_of_eq h))
        hz.1)⟩
  obtain ⟨hT, -, h⟩ := hZ.eulerChar_fiberOrbitTypeIn_pair hG f α (S := Ici c) (c := c)
    (fun _ hz => hz) hT'
  have : CompactSpace (fiberOrbitTypeIn α f (Ici c)) := isCompact_iff_compactSpace.1 hT.isCompact
  obtain ⟨e⟩ := exists_homeomorph_fiberOrbitTypeIn α f c
  have m₁ : ∀ q ∈ fiberOrbitTypeIn α f {c}, q ∈ fiberOrbitTypeIn α f (Ici c) := by
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨y, rfl, (hy : _ = c).ge⟩
  have m₂ : ∀ q ∈ fiberOrbitTypeIn α f {c}, q ∉ fiberOrbitTypeIn α f (Ici c \ {c}) := by
    rintro _ ⟨y, rfl, hy⟩ h
    exact (mk_mem_fiberOrbitTypeIn.1 h).2 hy
  have m₃ : ∀ q ∈ fiberOrbitTypeIn α f (Ici c), q ∉ fiberOrbitTypeIn α f (Ici c \ {c}) →
      q ∈ fiberOrbitTypeIn α f {c} := by
    rintro _ ⟨y, rfl, hy⟩ h
    exact ⟨y, rfl, by_contra fun h' => h ⟨y, rfl, hy, h'⟩⟩
  let e' : fiberOrbitTypeIn α f {c} ≃ₜ
      ↥(Subtype.val ⁻¹' fiberOrbitTypeIn α f (Ici c \ {c}) : Set (fiberOrbitTypeIn α f (Ici c)))ᶜ :=
    { toFun := fun q => ⟨⟨q, m₁ q q.2⟩, m₂ q q.2⟩
      invFun := fun q => ⟨q.1, m₃ q.1 q.1.2 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (eulerChar_onePoint_of_homeomorph (hT'.preimage continuous_subtype_val)
    (e.trans e')).trans h

/-- **The number `n(β)` of tom Dieck IV(1.16)**: `componentEulerChar β f` is the Euler
characteristic with compact support `χ_c(Z(β)/G) = χ((Z(β)/G)⁺, ∞)`. -/
theorem IsGENR.componentEulerChar_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (β : OrbitComponent G X) :
    componentEulerChar β f =
      Cech.eulerChar (OnePoint (orbitRel.Quotient G (typeStratum f (.mk β)))) {OnePoint.infty} := by
  obtain ⟨hE, _⟩ := hZ.isENR_fiberOrbit hG f β
  have := hE.metrizableSpace
  have : T2Space (orbitRel.Quotient G Z) := t2Space_orbitRel_quotient
  -- the map `Z(f, β)/Aut(β) → Z/G`
  let ρ : FiberOrbit β f → orbitRel.Quotient G Z :=
    Quotient.lift (fun z => Quotient.mk _ (z : Z)) (by
      rintro _ z ⟨n, rfl⟩
      exact Quotient.sound ⟨(n : G), rfl⟩)
  have hρ : Continuous ρ := (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
  let T : Set (orbitRel.Quotient G Z) := Quotient.mk _ '' (typeStratum f (.mk β) : Set Z)
  have hT : ∀ z : β.fiber f, ρ (.mk z) ∈ T ↔ stabilizer G (z : Z) = β.sub := by
    intro z
    rw [← pointComponentClass_eq_mk_iff z.2]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (z : Z) = w := Quotient.exact h
      rw [← hg] at hw
      exact (pointComponentClass_smul f g _).symm.trans hw
    · exact fun h => ⟨z, h, rfl⟩
  have hinj : Function.Injective (T.restrictPreimage ρ) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective a
    obtain ⟨w, rfl⟩ := FiberOrbit.mk_surjective b
    obtain ⟨g, hg⟩ : ∃ g : G, g • (w : Z) = z := Quotient.exact (congrArg Subtype.val hab)
    have hz := (hT z).1 ha
    have hw := (hT w).1 hb
    refine Subtype.ext (FiberOrbit.mk_eq_mk_iff.2 ⟨g, ?_, hg⟩)
    refine (mem_normalizer_iff_forall_conj_mem β.isClosed_sub).2 fun k hk => ?_
    rw [← hz, ← hg, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul]
    exact congrArg (g • ·) (mem_stabilizer_iff.1 (hw.ge hk))
  have hsurj : Function.Surjective (T.restrictPreimage ρ) := by
    rintro ⟨_, z, hz, rfl⟩
    obtain ⟨g, hg, -⟩ := exists_smul_mem_fiber hz
    have h : ρ (.mk ⟨g • z, hg⟩) = Quotient.mk _ z := Quotient.sound ⟨g, rfl⟩
    exact ⟨⟨.mk ⟨g • z, hg⟩, by rw [mem_preimage, h]; exact ⟨z, hz, rfl⟩⟩, Subtype.ext h⟩
  let e : ↥(ρ ⁻¹' T) ≃ₜ T := (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    hρ.restrictPreimage (hρ.isClosedMap.restrictPreimage T)
  have hc : ρ ⁻¹' T = (Quotient.mk _ '' (strictFiber β f : Set (β.fiber f)))ᶜ := by
    ext q
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective q
    refine (hT z).trans (not_not.symm.trans (not_congr ?_))
    refine (Cech.mk_mem_image_mk_iff
      (A := (strictFiber β f : Set (β.fiber f))) ?_).symm
    rintro n _ ⟨v, hv, rfl⟩
    exact (strictFiber β f).smul_mem n hv
  exact (eulerChar_onePoint_of_homeomorph (Cech.isClosed_image_mk
    (hZ.isClosed_and_isGENR_strictFiber hG β f).1 (by
      rintro n _ ⟨v, hv, rfl⟩
      exact (strictFiber β f).smul_mem n hv))
    ((orbitQuotientSubHomeomorph (typeStratum f (.mk β))).trans
      (e.symm.trans (Homeomorph.setCongr hc)))).symm

end TopComb
