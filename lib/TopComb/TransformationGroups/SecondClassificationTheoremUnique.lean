module

public import TopComb.TransformationGroups.SecondClassificationTheoremInvariant

/-!
# Equivalent `Y(ρ, (Q, f))` have sections in one `Φ₀`-orbit

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(p. 256). Let `Θ : Y(ρ, (Q₀, f₀)) ≅ Y(ρ, (Q₁, f₁))` be an equivalence over `X`.

* Over `X₁`, `Θ` is a self-equivalence of `G/H ×_N P`, induced by an automorphism `φ` of `P`
  (`TopComb.exists_bundleAut_of_equivariantHomeomorph`, Theorem V.3.2 for `S = N`).
* Over the collar, `Θ` is a `T`-equivalence `M_π ×_S Q₀ → M_π ×_S Q₁`, which Theorem V.3.3(b)
  deforms through `T`-equivalences to an `S`-equivalence `[m, q] ↦ [m, γ(q)]`. On the top
  `G/H ×_S Q₀` this is a homotopy of `G`-maps over `B` from `[a, q] ↦ [a, φ f₀(q)]` to
  `[a, q] ↦ [a, f₁ γ(q)]` (`TopComb.isEmbedding_balancedProductMapLeft`: the top is embedded).
* By Theorem V.3.2 with a parameter it comes from an `S`-equivariant homotopy of reductions from
  `φ₁ f₀` to `f₁ γ`, whose sections give a homotopy of sections of `η|B₁` from `φ₁ τ₀` to `τ₁`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification TopComb.CompactOpenHomeomorph

namespace TopComb

open MappingCylinder

/-! ### Embeddings of balanced products -/

section Embedding

attribute [local instance] balancedProductSMulLeft

variable {L A₀ A Q : Type*} [Group L] [TopologicalSpace L] [TopologicalSpace A₀]
  [TopologicalSpace A] [TopologicalSpace Q] [MulAction L A₀] [MulAction L A] [MulAction L Q]
  [ContinuousSMul L A] [ContinuousSMul L Q]

/-- **Balanced products of embeddings are embeddings**: for an equivariant embedding `i : A₀ → A`,
the map `A₀ ×_L Q → A ×_L Q`, `[a, q] ↦ [i(a), q]`, is an embedding. -/
theorem isEmbedding_balancedProductMapLeft {i : C(A₀, A)} (hi : ∀ (l : L) a, i (l • a) = l • i a)
    (he : IsEmbedding i) : IsEmbedding (balancedProductMapLeft Q hi) := by
  let Z : SubMulAction L (A × Q) :=
    { carrier := {p | p.1 ∈ range i}
      smul_mem' := fun l p ⟨a, ha⟩ => ⟨l • a, by rw [hi, ha]; rfl⟩ }
  let e : A₀ × Q → Z := fun p => ⟨(i p.1, p.2), p.1, rfl⟩
  have he_smul : ∀ (l : L) p, e (l • p) = l • e p := fun l p =>
    Subtype.ext (Prod.ext (hi l p.1) rfl)
  have hec : Continuous e := ((i.continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  let e' : Z → A₀ × Q := fun z => (he.toHomeomorph.symm ⟨(z : A × Q).1, z.2⟩, (z : A × Q).2)
  have he'c : Continuous e' :=
    (he.toHomeomorph.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
      _)).prodMk (continuous_snd.comp continuous_subtype_val)
  have hee' : ∀ z, e (e' z) = z := fun z => Subtype.ext (Prod.ext
    (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨(z : A × Q).1, z.2⟩)) rfl)
  have he'e : ∀ p, e' (e p) = p := fun p => Prod.ext
    (he.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)) rfl
  have he'_smul : ∀ (l : L) z, e' (l • z) = l • e' z := fun l z => by
    rw [← hee' z, ← he_smul, he'e, he'e]
  let θ : orbitRel.Quotient L (A₀ × Q) ≃ₜ orbitRel.Quotient L Z :=
    { toFun := orbitSpaceMap e he_smul
      invFun := orbitSpaceMap e' he'_smul
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h p => exact congrArg (Quotient.mk _) (he'e p)
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h z => exact congrArg (Quotient.mk _) (hee' z)
      continuous_toFun := continuous_orbitSpaceMap hec he_smul
      continuous_invFun := continuous_orbitSpaceMap he'c he'_smul }
  have h := (isEmbedding_orbitSpaceMap_subtype Z).comp θ.isEmbedding
  convert h using 1
  funext q
  induction q using Quotient.inductionOn with
  | h p => rfl

end Embedding

/-! ### Self-equivalences of `G/H ×_N P` -/

section Aut

attribute [local instance] balancedProductSMulLeft

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} (hH : IsClosed (H : Set G))
  {Z P : Type*} [TopologicalSpace Z] [TopologicalSpace P] [MulAction (NormalizerQuotient H) P]
  {pP : P → Z} (hP : HasEquivariantCharts (NormalizerQuotient H) pP)

theorem isHomeomorph_subgroupTopEquiv {T : Type*} [Group T] [TopologicalSpace T] :
    IsHomeomorph (Subgroup.topEquiv : (⊤ : Subgroup T) ≃* T) :=
  ⟨continuous_subtype_val, (isOpen_univ (X := T)).isOpenMap_subtype_val,
    Subgroup.topEquiv.bijective⟩

include hH hP in
/-- An equivariant map `G/H ×_N P → G/H ×_N P` over the base is `[a, p] ↦ [a, φ(p)]` for an
`N`-equivariant map `φ : P → P` over the base (Theorem V.3.2 for `S = N`). -/
theorem exists_map_of_balanced
    (μ : C(BalancedProduct (NormalizerQuotient H) (G ⧸ H) P,
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) P))
    (hμp : ∀ z, balancedProj _ (G ⧸ H) pP (μ z) = balancedProj _ (G ⧸ H) pP z)
    (hμG : ∀ (g : G) z, μ (g • z) = g • μ z) :
    ∃ φ : C(P, P), (∀ (n : NormalizerQuotient H) p, φ (n • p) = n • φ p) ∧
      (∀ p, pP (φ p) = pP p) ∧
        ∀ a p, μ (BalancedProduct.mk _ a p) = BalancedProduct.mk _ a (φ p) := by
  let e : (⊤ : Subgroup (NormalizerQuotient H)) ≃* NormalizerQuotient H := Subgroup.topEquiv
  have hT : HasEquivariantCharts (⊤ : Subgroup (NormalizerQuotient H)) pP :=
    hP.transport e isHomeomorph_subgroupTopEquiv (fun _ _ => rfl)
  let tr := balancedProductTransport (A := G ⧸ H) (X := P) e (fun _ _ => rfl) (fun _ _ => rfl)
  let μ' : C(BalancedProduct (⊤ : Subgroup (NormalizerQuotient H)) (G ⧸ H) P,
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
    ⟨fun z => μ (tr z), μ.continuous.comp tr.continuous⟩
  have htr : ∀ a p, tr (BalancedProduct.mk _ a p) = BalancedProduct.mk _ a p := fun _ _ => rfl
  obtain ⟨⟨φ, hφ⟩, hφμ⟩ := (bijective_reductionExtension hH hP hT).2 ⟨μ', fun z => by
      induction z using Quotient.inductionOn with
      | h z =>
      change balancedProj _ (G ⧸ H) pP (μ (tr (BalancedProduct.mk _ z.1 z.2))) = _
      rw [htr, hμp, hP.proj_balancedProj_mk, hT.proj_balancedProj_mk], fun g z => by
      induction z using Quotient.inductionOn with
      | h z =>
      change μ (tr (BalancedProduct.mk _ (g • z.1) z.2)) =
        g • μ (tr (BalancedProduct.mk _ z.1 z.2))
      rw [htr, htr, ← hμG]
      rfl⟩
  have hval := congrArg Subtype.val hφμ
  refine ⟨φ, fun n p => hφ.map_smul ⟨n, Subgroup.mem_top n⟩ p, hφ.proj_apply, fun a p => ?_⟩
  have := DFunLike.congr_fun hval (BalancedProduct.mk _ a p)
  exact this.symm

include hH hP in
/-- **Self-equivalences of `G/H ×_N P` come from automorphisms of `P`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 255, by Theorem V.3.2). -/
theorem exists_bundleAut_of_equivariantHomeomorph
    (μ : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P ≃ₜ
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)
    (hμp : ∀ z, balancedProj _ (G ⧸ H) pP (μ z) = balancedProj _ (G ⧸ H) pP z)
    (hμG : ∀ (g : G) z, μ (g • z) = g • μ z) :
    ∃ φ : bundleAutGroup (NormalizerQuotient H) pP,
      ∀ a p, μ (BalancedProduct.mk _ a p) = BalancedProduct.mk _ a ((φ : P ≃ₜ P) p) := by
  obtain ⟨φ, hφs, hφp, hφμ⟩ := exists_map_of_balanced hH hP ⟨μ, μ.continuous⟩ hμp hμG
  obtain ⟨ψ, hψs, hψp, hψμ⟩ := exists_map_of_balanced hH hP
    ⟨μ.symm, μ.symm.continuous⟩
    (fun z => by
      change balancedProj _ _ pP (μ.symm z) = _
      rw [← hμp (μ.symm z), Homeomorph.apply_symm_apply]) (fun g z => by
      change μ.symm (g • z) = g • μ.symm z
      rw [Homeomorph.symm_apply_eq, hμG, Homeomorph.apply_symm_apply])
  have hψφ : ∀ p, ψ (φ p) = p := fun p => associatedFixedMap_injective (G := G) (H := H) (by
    change BalancedProduct.mk _ _ (ψ (φ p)) = BalancedProduct.mk _ _ p
    rw [← hψμ, ← hφμ]
    exact μ.symm_apply_apply _)
  have hφψ : ∀ p, φ (ψ p) = p := fun p => associatedFixedMap_injective (G := G) (H := H) (by
    change BalancedProduct.mk _ _ (φ (ψ p)) = BalancedProduct.mk _ _ p
    rw [← hφμ, ← hψμ]
    exact μ.apply_symm_apply _)
  let φh : P ≃ₜ P := ⟨⟨φ, ψ, hψφ, hφψ⟩, φ.continuous, ψ.continuous⟩
  exact ⟨⟨φh, hφs, hφp⟩, hφμ⟩

end Aut

/-! ### Deforming an equivalence of tubes -/

section TubeRange

attribute [local instance] balancedProductSMulLeft smulCommClass_range_straighteningHom

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) {B : Type u} [TopologicalSpace B]

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

variable {X X' : Type u} [TopologicalSpace X] [MulAction (straighteningHom hHK).range X]
  [TopologicalSpace X'] [MulAction (straighteningHom hHK).range X'] {pX : X → B} {pX' : X' → B}
  {hX : HasEquivariantCharts (straighteningHom hHK).range pX}
  {hX' : HasEquivariantCharts (straighteningHom hHK).range pX'}

omit [CompactSpace G] in
theorem height_straighteningGroup_smul (t : straighteningGroup hHK) (m : Mπ) :
    height π₀ (t • m) = height π₀ m :=
  (mem_equivariantHomeomorphOver.1 (t : equivariantHomeomorphOver G (height π₀)).2).2 m

omit [CompactSpace G] in
theorem straighteningGroup_smul_smul (t : straighteningGroup hHK) (g : G) (m : Mπ) :
    t • (g • m) = g • (t • m) :=
  (mem_equivariantHomeomorphOver.1 (t : equivariantHomeomorphOver G (height π₀)).2).1 g m

omit [CompactSpace G] in
include hX in
theorem height_eq_of_mk_eq {m m' : Mπ} {x x' : X}
    (h : BalancedProduct.mk (straighteningHom hHK).range m x =
      BalancedProduct.mk (straighteningHom hHK).range m' x') :
    height π₀ m = height π₀ m' ∧ pX x = pX x' := by
  obtain ⟨k, hk⟩ := Quotient.exact h.symm
  have h1 : k • m = m' := congrArg Prod.fst hk
  have h2 : k • x = x' := congrArg Prod.snd hk
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact (height_straighteningGroup_smul hHK _ m).symm
  · rw [← h2, hX.proj_smul]

include hX hX' in
/-- **An equivalence of tubes is homotopic to an `S`-equivalence** (Theorem V.3.3(b), as in the
uniqueness part of the Tube Theorem V.4.2). An equivariant homeomorphism
`φ : M_π ×_S X → M_π ×_S X'` over `I × B` is a `T`-equivalence, and it is homotopic through
`T`-equivalences to `[m, x] ↦ [m, γ(x)]` for an `S`-equivariant map `γ : X → X'` over `B`. -/
theorem exists_homotopy_tube_range (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) [T2Space B] [ParacompactSpace B]
    (φ : BalancedProduct (straighteningHom hHK).range Mπ X ≃ₜ
      BalancedProduct (straighteningHom hHK).range Mπ X')
    (hφG : ∀ (g : G) m x, φ (BalancedProduct.mk _ (g • m) x) = g • φ (BalancedProduct.mk _ m x))
    (hφh : ∀ m x m' x', φ (BalancedProduct.mk _ m x) = BalancedProduct.mk _ m' x' →
      height π₀ m' = height π₀ m ∧ pX' x' = pX x) :
    ∃ Φ : I → {φ : C(BalancedProduct (straighteningHom hHK).range Mπ X,
        BalancedProduct (straighteningHom hHK).range Mπ X') //
          ∀ z, balancedProj _ Mπ pX' (φ z) = balancedProj _ Mπ pX z},
      Continuous (fun w : BalancedProduct (straighteningHom hHK).range Mπ X × I => (Φ w.2).1 w.1) ∧
      (∀ z, (Φ 0).1 z = φ z) ∧
      (∀ u x, ∃ (t : straighteningGroup hHK) (x' : X'), pX' x' = pX x ∧
        ∀ m, (Φ u).1 (BalancedProduct.mk _ m x) = BalancedProduct.mk _ (t • m) x') ∧
      ∃ γ : C(X, X'), (∀ (s : (straighteningHom hHK).range) x, γ (s • x) = s • γ x) ∧
        (∀ x, pX' (γ x) = pX x) ∧
        ∀ m x, (Φ 1).1 (BalancedProduct.mk _ m x) = BalancedProduct.mk _ m (γ x) := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  have := t2Space_straighteningGroup hHK hH hK
  have hψh : ∀ m x' m' x, φ.symm (BalancedProduct.mk _ m x') = BalancedProduct.mk _ m' x →
      height π₀ m' = height π₀ m ∧ pX x = pX' x' := fun m x' m' x h => by
    have h' : φ (BalancedProduct.mk _ m' x) = BalancedProduct.mk _ m x' := by
      rw [← h, Homeomorph.apply_symm_apply]
    obtain ⟨h1, h2⟩ := hφh m' x m x' h'
    exact ⟨h1.symm, h2.symm⟩
  have hover : ∀ (ψ : BalancedProduct (straighteningHom hHK).range Mπ X ≃ₜ
      BalancedProduct (straighteningHom hHK).range Mπ X'),
      (∀ m x m' x', ψ (BalancedProduct.mk _ m x) = BalancedProduct.mk _ m' x' →
        height π₀ m' = height π₀ m ∧ pX' x' = pX x) →
      ∀ z, balancedProj _ Mπ pX' (ψ z) = balancedProj _ Mπ pX z := fun ψ hψ z => by
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨⟨m', x'⟩, hz'⟩ := Quotient.exists_rep (ψ (Quotient.mk _ z))
    change balancedProj _ Mπ pX' (ψ (BalancedProduct.mk _ z.1 z.2)) =
      balancedProj _ Mπ pX (BalancedProduct.mk _ z.1 z.2)
    have hz : ψ (BalancedProduct.mk _ z.1 z.2) = BalancedProduct.mk _ m' x' := hz'.symm
    rw [hz, hX'.proj_balancedProj_mk, hX.proj_balancedProj_mk]
    exact (hψ _ _ _ _ hz).2
  have hover' : ∀ z, balancedProj _ Mπ pX (φ.symm z) = balancedProj _ Mπ pX' z := fun z => by
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨⟨m', x'⟩, hz'⟩ := Quotient.exists_rep (φ.symm (Quotient.mk _ z))
    change balancedProj _ Mπ pX (φ.symm (BalancedProduct.mk _ z.1 z.2)) =
      balancedProj _ Mπ pX' (BalancedProduct.mk _ z.1 z.2)
    have hz : φ.symm (BalancedProduct.mk _ z.1 z.2) = BalancedProduct.mk _ m' x' := hz'.symm
    rw [hz, hX'.proj_balancedProj_mk, hX.proj_balancedProj_mk]
    exact (hψh _ _ _ _ hz).2
  let φr : {φ : C(BalancedProduct (straighteningHom hHK).range Mπ X,
      BalancedProduct (straighteningHom hHK).range Mπ X') //
        ∀ z, balancedProj _ Mπ pX' (φ z) = balancedProj _ Mπ pX z} :=
    ⟨⟨φ, φ.continuous⟩, hover φ hφh⟩
  have hφr : ∀ z, φr.1 z = φ z := fun _ => rfl
  let ψr : {φ : C(BalancedProduct (straighteningHom hHK).range Mπ X',
      BalancedProduct (straighteningHom hHK).range Mπ X) //
        ∀ z, balancedProj _ Mπ pX (φ z) = balancedProj _ Mπ pX' z} :=
    ⟨⟨φ.symm, φ.symm.continuous⟩, hover'⟩
  have hψr : ∀ z, ψr.1 z = φ.symm z := fun _ => rfl
  clear_value φr ψr
  have hφ : IsGroupEquivalence hX hX' ⊤ φr := by
    intro δ
    obtain ⟨Φ, hΦdef⟩ : ∃ Φ : C(Mπ, Mπ), (familyOfMap hX hX' φr δ).toMap = Φ := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : C(Mπ, Mπ),
      (familyOfMap hX' hX ψr (FiberProd.swap hX hX' δ)).toMap = Ψ := ⟨_, rfl⟩
    have hΦ : ∀ a, BalancedProduct.mk _ (Φ a) δ.snd = φ (BalancedProduct.mk _ a δ.fst) :=
      fun a => by
        rw [← hΦdef, ← hφr]
        exact mk_familyOfMap hX hX' φr δ a
    have hΨ : ∀ a, BalancedProduct.mk _ (Ψ a) δ.fst = φ.symm (BalancedProduct.mk _ a δ.snd) :=
      fun a => by
        rw [← hΨdef, ← hψr]
        exact mk_familyOfMap hX' hX ψr _ a
    have hΨΦ : ∀ a, Ψ (Φ a) = a := fun a => hX.eq_of_mk_eq (show
        BalancedProduct.mk (straighteningHom hHK).range (Ψ (Φ a)) δ.fst =
          BalancedProduct.mk _ a δ.fst by
      rw [hΨ, hΦ, Homeomorph.symm_apply_apply])
    have hΦΨ : ∀ a, Φ (Ψ a) = a := fun a => hX'.eq_of_mk_eq (show
        BalancedProduct.mk (straighteningHom hHK).range (Φ (Ψ a)) δ.snd =
          BalancedProduct.mk _ a δ.snd by
      rw [hΦ, hΨ, Homeomorph.apply_symm_apply])
    have hGΦ : ∀ (g : G) a, Φ (g • a) = g • Φ a := fun g a => hX'.eq_of_mk_eq (x := δ.snd) (by
      rw [hΦ, hφG, ← hΦ]
      rfl)
    have hhΦ : ∀ a, height π₀ (Φ a) = height π₀ a := fun a => (hφh _ _ _ _ (hΦ a).symm).1
    let t₀ : Mπ ≃ₜ Mπ :=
      { toFun := Φ
        invFun := Ψ
        left_inv := hΨΦ
        right_inv := hΦΨ
        continuous_toFun := Φ.continuous
        continuous_invFun := Ψ.continuous }
    exact ⟨⟨t₀, mem_equivariantHomeomorphOver.2 ⟨hGΦ, hhΦ⟩⟩, Subgroup.mem_top _,
      fun a => DFunLike.congr_fun hΦdef a⟩
  have hS := exists_homotopyEquiv_range_straighteningHom hHK hG hH hK
  obtain ⟨eqv, heqv⟩ := hS
  have hT := isEmbedding_actionMap_homeomorphSubgroup (straighteningGroup hHK)
  have hΦt := exists_homotopy_isGroupEquivalence hX hX' hT eqv heqv φr hφ
  obtain ⟨Φt, hc, h0, hall, h1⟩ := hΦt
  have hγ1 := (isGroupEquivalence_iff_exists_equivariantMap hX hX' hT (Φt 1)).1 h1
  obtain ⟨γ, hγS, hγp, hγ⟩ := hγ1
  refine ⟨Φt, hc, ?_, ?_, γ, hγS, hγp, hγ⟩
  · intro z
    have h0z := congrArg (fun ψ => ψ.1 z) h0
    exact h0z.trans (hφr z)
  · intro u x
    have hux := hall u (FiberProd.ofFst hX hX' x)
    obtain ⟨t, -, ht⟩ := hux
    refine ⟨t, (FiberProd.ofFst hX hX' x).snd, (FiberProd.ofFst hX hX' x).proj_eq.symm,
      fun m => ?_⟩
    have hm := mk_familyOfMap hX hX' (Φt u) (FiberProd.ofFst hX hX' x) m
    have e1 : (familyOfMap hX hX' (Φt u) (FiberProd.ofFst hX hX' x)).toMap m = t • m := ht m
    have e2 := congrArg (fun a => BalancedProduct.mk (straighteningHom hHK).range a
      (FiberProd.ofFst hX hX' x).snd) e1
    exact e2.symm.trans hm |>.symm

end TubeRange

/-! ### Deforming an equivalence of tubes over `S = [N(H) ∩ N(K)]/H` -/

section TubeS

attribute [local instance] balancedProductSMulLeft smulCommClass_range_straighteningHom

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) {B : Type u} [TopologicalSpace B]

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

variable {Q₀ Q₁ : Type u} [TopologicalSpace Q₀] [TopologicalSpace Q₁]
  [MulAction (normalizerInfQuotient hHK) Q₀] [MulAction (normalizerInfQuotient hHK) Q₁]
  {pQ₀ : Q₀ → B} {pQ₁ : Q₁ → B}

/-- **An equivalence of tubes is homotopic to an `S`-equivalence** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem V.3.3(b), as in the uniqueness part of Theorem V.4.2). An
equivariant homeomorphism `φ : M_π ×_S Q₀ → M_π ×_S Q₁` over `I × B` is homotopic, through
equivariant maps `Φ_u` over `I × B`, to `[m, q] ↦ [m, γ(q)]` for an `S`-equivariant map
`γ : Q₀ → Q₁` over `B`. -/
theorem exists_homotopy_tube (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) [T2Space B] [ParacompactSpace B]
    (hQ₀ : HasEquivariantCharts (normalizerInfQuotient hHK) pQ₀)
    (hQ₁ : HasEquivariantCharts (normalizerInfQuotient hHK) pQ₁)
    (φ : BalancedProduct (normalizerInfQuotient hHK) Mπ Q₀ ≃ₜ
      BalancedProduct (normalizerInfQuotient hHK) Mπ Q₁)
    (hφG : ∀ (g : G) z, φ (g • z) = g • φ z)
    (hφh : ∀ m q m' q', φ (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m' q' →
      height π₀ m' = height π₀ m ∧ pQ₁ q' = pQ₀ q) :
    ∃ (Φ : C(BalancedProduct (normalizerInfQuotient hHK) Mπ Q₀ × I,
        BalancedProduct (normalizerInfQuotient hHK) Mπ Q₁)) (γ : C(Q₀, Q₁)),
      (∀ z, Φ (z, 0) = φ z) ∧ (∀ (s : normalizerInfQuotient hHK) q, γ (s • q) = s • γ q) ∧
      (∀ q, pQ₁ (γ q) = pQ₀ q) ∧
      (∀ m q, Φ (BalancedProduct.mk _ m q, 1) = BalancedProduct.mk _ m (γ q)) ∧
      (∀ (g : G) z u, Φ (g • z, u) = g • Φ (z, u)) ∧
      ∀ m q u, ∃ m' q', Φ (BalancedProduct.mk _ m q, u) = BalancedProduct.mk _ m' q' ∧
        height π₀ m' = height π₀ m ∧ pQ₁ q' = pQ₀ q := by
  let e := normalizerInfQuotientEquiv hHK
  let _ : MulAction (straighteningHom hHK).range Q₀ := MulAction.compHom Q₀ e.symm.toMonoidHom
  let _ : MulAction (straighteningHom hHK).range Q₁ := MulAction.compHom Q₁ e.symm.toMonoidHom
  have he' := isHomeomorph_normalizerInfQuotientEquiv_symm hHK hG hH hK
  have hR₀ : HasEquivariantCharts (straighteningHom hHK).range pQ₀ :=
    hQ₀.transport e.symm he' (fun _ _ => rfl)
  have hR₁ : HasEquivariantCharts (straighteningHom hHK).range pQ₁ :=
    hQ₁.transport e.symm he' (fun _ _ => rfl)
  have hA : ∀ (k : normalizerInfQuotient hHK) (m : Mπ), e k • m = k • m := fun _ _ => rfl
  have hX₀ : ∀ (k : normalizerInfQuotient hHK) (q : Q₀), e k • q = k • q := fun k q => by
    change e.symm (e k) • q = k • q
    rw [MulEquiv.symm_apply_apply]
  have hX₁ : ∀ (k : normalizerInfQuotient hHK) (q : Q₁), e k • q = k • q := fun k q => by
    change e.symm (e k) • q = k • q
    rw [MulEquiv.symm_apply_apply]
  let tr₀ := balancedProductTransport e hA hX₀
  let tr₁ := balancedProductTransport e hA hX₁
  have htr₀ : ∀ m q, tr₀ (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m q := fun _ _ => rfl
  have htr₁ : ∀ m q, tr₁.symm (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m q :=
    fun _ _ => rfl
  have htrG : ∀ (g : G) w, tr₁ (g • w) = g • tr₁ w := fun g w => by
    induction w using Quotient.inductionOn with
    | h w => rfl
  let φr := tr₀.symm.trans (φ.trans tr₁)
  have hφr' : ∀ w, φr w = tr₁ (φ (tr₀.symm w)) := fun _ => rfl
  have hφr : ∀ m q, φr (BalancedProduct.mk _ m q) = tr₁ (φ (BalancedProduct.mk _ m q)) :=
    fun _ _ => rfl
  clear_value φr tr₀ tr₁
  have hφG' : ∀ (g : G) m x, φr (BalancedProduct.mk _ (g • m) x) =
      g • φr (BalancedProduct.mk _ m x) := fun g m x => by
    rw [hφr, hφr, ← htrG, ← hφG]
    rfl
  have hφh' : ∀ m x m' x', φr (BalancedProduct.mk _ m x) = BalancedProduct.mk _ m' x' →
      height π₀ m' = height π₀ m ∧ pQ₁ x' = pQ₀ x := fun m x m' x' h => by
    rw [hφr, ← Homeomorph.eq_symm_apply, htr₁] at h
    exact hφh _ _ _ _ h
  have hΦr := exists_homotopy_tube_range hHK (hX := hR₀) (hX' := hR₁) hG hH hK φr hφG' hφh'
  obtain ⟨Φr, hc, h0, htop, γ, hγ, hγp, h1⟩ := hΦr
  refine ⟨⟨fun w => tr₁.symm ((Φr w.2).1 (tr₀ w.1)), tr₁.symm.continuous.comp
    (hc.comp ((tr₀.continuous.comp continuous_fst).prodMk continuous_snd))⟩, γ, fun z => ?_,
    fun s q => ?_, hγp, fun m q => ?_, fun g z u => ?_, fun m q u => ?_⟩
  · change tr₁.symm ((Φr 0).1 (tr₀ z)) = φ z
    rw [h0, hφr', Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  · rw [← hX₀, hγ, hX₁]
  · change tr₁.symm ((Φr 1).1 (tr₀ (BalancedProduct.mk _ m q))) = _
    rw [htr₀, h1, htr₁]
  · induction z using Quotient.inductionOn with
    | h z =>
    have hz := htop u z.2
    obtain ⟨t, q', -, ht⟩ := hz
    change tr₁.symm ((Φr u).1 (tr₀ (BalancedProduct.mk _ (g • z.1) z.2))) =
      g • tr₁.symm ((Φr u).1 (tr₀ (BalancedProduct.mk _ z.1 z.2)))
    have a1 := htr₀ (g • z.1) z.2
    have a2 := htr₀ z.1 z.2
    have a3 := ht (g • z.1)
    have a4 := ht z.1
    have a5 := htr₁ (t • z.1) q'
    have a6 := htr₁ (g • t • z.1) q'
    have a7 := straighteningGroup_smul_smul hHK t g z.1
    calc tr₁.symm ((Φr u).1 (tr₀ (BalancedProduct.mk _ (g • z.1) z.2)))
        = tr₁.symm ((Φr u).1 (BalancedProduct.mk _ (g • z.1) z.2)) := congrArg _ (congrArg _ a1)
      _ = tr₁.symm (BalancedProduct.mk _ (t • g • z.1) q') := congrArg _ a3
      _ = tr₁.symm (BalancedProduct.mk _ (g • t • z.1) q') := by rw [a7]
      _ = BalancedProduct.mk _ (g • t • z.1) q' := a6
      _ = g • BalancedProduct.mk _ (t • z.1) q' := rfl
      _ = g • tr₁.symm (BalancedProduct.mk _ (t • z.1) q') := congrArg (g • ·) a5.symm
      _ = g • tr₁.symm ((Φr u).1 (BalancedProduct.mk _ z.1 z.2)) :=
        congrArg (fun w => g • tr₁.symm w) a4.symm
      _ = g • tr₁.symm ((Φr u).1 (tr₀ (BalancedProduct.mk _ z.1 z.2))) :=
        congrArg (fun w => g • tr₁.symm ((Φr u).1 w)) a2.symm
  · have hq := htop u q
    obtain ⟨t, q', hq', ht⟩ := hq
    refine ⟨t • m, q', ?_, height_straighteningGroup_smul hHK t m, hq'⟩
    change tr₁.symm ((Φr u).1 (tr₀ (BalancedProduct.mk _ m q))) = _
    exact (congrArg (fun w => tr₁.symm ((Φr u).1 w)) (htr₀ m q)).trans
      ((congrArg tr₁.symm (ht m)).trans (htr₁ _ _))

end TubeS

/-! ### The regular part of an equivalence -/

section Regular

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} {hHK : H ≤ K}
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  {hP : HasEquivariantCharts (NormalizerQuotient H) pP}
  {hG : TopologicalGroup.IsFiniteDimRealLieGroup G}
  {hH : IsClosed (H : Set G)} {hK : IsClosed (K : Set G)}
  {hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K}
  {hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H}
  {Q₀ : Type u} [TopologicalSpace Q₀] [MulAction (normalizerInfQuotient hHK) Q₀] {pQ₀ : Q₀ → B}
  {f₀ : Q₀ → regularTop c hP}
  {hf₀ : IsReduction (normalizerInfQuotient hHK) pQ₀ (regularTopProj c hP) f₀}
  {Q₁ : Type u} [TopologicalSpace Q₁] [MulAction (normalizerInfQuotient hHK) Q₁] {pQ₁ : Q₁ → B}
  {f₁ : Q₁ → regularTop c hP}
  {hf₁ : IsReduction (normalizerInfQuotient hHK) pQ₁ (regularTopProj c hP) f₁}

/-- The inclusion `E → Y(ρ, (Q, f))` of the regular part. -/
abbrev secondClassInl {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q]
    {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) :
    C(BalancedProduct (NormalizerQuotient H) (G ⧸ H) P, secondClassSpace hHK c hP hf hτH) :=
  CylinderAttach.inlMap _ _

theorem mem_range_secondClassInl {Q : Type u} [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (w : secondClassSpace hHK c hP hf hτH) :
    w ∈ range (secondClassInl (hτH := hτH) hf) ↔
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w ∈ c.regular :=
  mem_range_inlMap_iff (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH) w

variable (hG hH hK hτK) in
/-- **The regular part of an equivalence** `Θ : Y(ρ, (Q₀, f₀)) ≅ Y(ρ, (Q₁, f₁))` over `X` is
`[a, p] ↦ [a, φ(p)]` for an automorphism `φ` of `P` (Bredon, *Introduction to Compact
Transformation Groups*, p. 255). -/
theorem exists_bundleAut_inl [T2Space P]
    (Θ : EquivariantHomeomorph G (secondClassSpace hHK c hP hf₀ hτH)
      (secondClassSpace hHK c hP hf₁ hτH))
    (hΘ : ∀ w, (secondClassSpaceOver hHK c hP hf₁ hG hH hK hτK hτH).proj (Θ w) =
      (secondClassSpaceOver hHK c hP hf₀ hG hH hK hτK hτH).proj w) :
    ∃ φ : bundleAutGroup (NormalizerQuotient H) pP, ∀ e,
      Θ (secondClassInl hf₀ e) = secondClassInl hf₁ (regularAutMap c φ e) := by
  have hpr : ∀ {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q]
      {pQ : Q → B} {f : Q → regularTop c hP}
      (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) e,
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (secondClassInl hf e) =
        (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)).proj e := fun _ _ => rfl
  have hemb : ∀ {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q]
      {pQ : Q → B} {f : Q → regularTop c hP}
      (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f),
      IsEmbedding (secondClassInl (hτH := hτH) hf) := fun _ =>
    CylinderAttach.isClosedEmbedding_inlMap.isEmbedding
  have hm : ∀ e, Θ (secondClassInl hf₀ e) ∈ range (secondClassInl (hτH := hτH) hf₁) := fun e =>
    (mem_range_secondClassInl hf₁ _).2 (by rw [hΘ, hpr]; exact Subtype.mem _)
  have hm' : ∀ e, Θ.symm (secondClassInl hf₁ e) ∈ range (secondClassInl (hτH := hτH) hf₀) :=
    fun e => (mem_range_secondClassInl hf₀ _).2 (by
      rw [← hΘ, EquivariantHomeomorph.apply_symm_apply, hpr]; exact Subtype.mem _)
  let ι₀ := (hemb hf₀).toHomeomorph
  let ι₁ := (hemb hf₁).toHomeomorph
  let μ : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P ≃ₜ
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) P :=
    { toFun := fun e => ι₁.symm ⟨_, hm e⟩
      invFun := fun e => ι₀.symm ⟨_, hm' e⟩
      left_inv := fun e => by
        apply ι₀.injective
        apply Subtype.ext
        change secondClassInl hf₀ (ι₀.symm ⟨_, hm' _⟩) = secondClassInl hf₀ e
        have h1 : secondClassInl hf₀ (ι₀.symm ⟨_, hm' (ι₁.symm ⟨_, hm e⟩)⟩) =
            Θ.symm (secondClassInl hf₁ (ι₁.symm ⟨_, hm e⟩)) :=
          congrArg Subtype.val (ι₀.apply_symm_apply ⟨_, hm' _⟩)
        have h2 : secondClassInl hf₁ (ι₁.symm ⟨_, hm e⟩) = Θ (secondClassInl hf₀ e) :=
          congrArg Subtype.val (ι₁.apply_symm_apply ⟨_, hm e⟩)
        rw [h1, h2, EquivariantHomeomorph.symm_apply_apply]
      right_inv := fun e => by
        apply ι₁.injective
        apply Subtype.ext
        change secondClassInl hf₁ (ι₁.symm ⟨_, hm _⟩) = secondClassInl hf₁ e
        have h1 : secondClassInl hf₁ (ι₁.symm ⟨_, hm (ι₀.symm ⟨_, hm' e⟩)⟩) =
            Θ (secondClassInl hf₀ (ι₀.symm ⟨_, hm' e⟩)) :=
          congrArg Subtype.val (ι₁.apply_symm_apply ⟨_, hm _⟩)
        have h2 : secondClassInl hf₀ (ι₀.symm ⟨_, hm' e⟩) = Θ.symm (secondClassInl hf₁ e) :=
          congrArg Subtype.val (ι₀.apply_symm_apply ⟨_, hm' e⟩)
        rw [h1, h2, EquivariantHomeomorph.apply_symm_apply]
      continuous_toFun := ι₁.symm.continuous.comp ((Θ.continuous.comp
        (secondClassInl hf₀).continuous).subtype_mk _)
      continuous_invFun := ι₀.symm.continuous.comp ((Θ.symm.continuous.comp
        (secondClassInl hf₁).continuous).subtype_mk _) }
  have hμ : ∀ e, secondClassInl hf₁ (μ e) = Θ (secondClassInl hf₀ e) := fun e =>
    congrArg Subtype.val (ι₁.apply_symm_apply ⟨_, hm e⟩)
  have hμG : ∀ (g : G) e, μ (g • e) = g • μ e := fun g e => (hemb hf₁).injective (by
    rw [hμ, ← CylinderAttach.smul_inlMap, Θ.map_smul, ← hμ]
    rfl)
  have hμp : ∀ e, balancedProj _ (G ⧸ H) pP (μ e) = balancedProj _ (G ⧸ H) pP e := fun e => by
    have h := hΘ (secondClassInl hf₀ e)
    rw [← hμ, hpr, hpr] at h
    exact Subtype.ext h
  obtain ⟨φ, hφ⟩ := exists_bundleAut_of_equivariantHomeomorph hH hP μ hμp hμG
  refine ⟨φ, fun e => ?_⟩
  rw [← hμ]
  congr 1
  induction e using Quotient.inductionOn with
  | h e => exact hφ e.1 e.2

variable (hG hH hK hτK) in
theorem secondClassTube_topIncl {Q : Type u} [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (w : BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q) :
    (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (secondClassTopIncl hHK Q w) :
        secondClassSpace hHK c hP hf hτH) =
      secondClassInl hf (secondClassTopHomeomorph hHK c hP hf hτH w :
        BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) := by
  induction w using Quotient.inductionOn with
  | h w =>
  change ((secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
    (secondClassTopIncl hHK Q (BalancedProduct.mk _ w.1 w.2)) :
      secondClassSpace hHK c hP hf hτH)) = _
  rw [secondClassTopIncl_mk, coe_secondClassTubeHomeomorph_mkCyl, ← incl_apply]
  exact CylinderAttach.cylMap_incl (i := topIncl c _)
    (ψ := (secondClassPsi hHK c hP hf hτH).toContinuousMap)
    (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ w.1 w.2))

variable (hG hH hK hτK) in
/-- **The part over the collar of an equivalence** `Θ : Y(ρ, (Q₀, f₀)) ≅ Y(ρ, (Q₁, f₁))` over
`X`: an equivariant homeomorphism `M_π ×_S Q₀ ≅ M_π ×_S Q₁` over `I × B`. -/
theorem exists_tubeMap
    (Θ : EquivariantHomeomorph G (secondClassSpace hHK c hP hf₀ hτH)
      (secondClassSpace hHK c hP hf₁ hτH))
    (hΘ : ∀ w, (secondClassSpaceOver hHK c hP hf₁ hG hH hK hτK hτH).proj (Θ w) =
      (secondClassSpaceOver hHK c hP hf₀ hG hH hK hτK hτH).proj w) :
    ∃ φ : BalancedProduct (normalizerInfQuotient hHK)
        (MappingCylinder (cosetProjection hHK).toContinuousMap) Q₀ ≃ₜ
        BalancedProduct (normalizerInfQuotient hHK)
          (MappingCylinder (cosetProjection hHK).toContinuousMap) Q₁,
      (∀ z, (secondClassTubeHomeomorph hHK c hP hf₁ hτH hG hH hK hτK (φ z) :
          secondClassSpace hHK c hP hf₁ hτH) =
        Θ (secondClassTubeHomeomorph hHK c hP hf₀ hτH hG hH hK hτK z)) ∧
      (∀ (g : G) z, φ (g • z) = g • φ z) ∧
      ∀ m q m' q', φ (BalancedProduct.mk _ m q) = BalancedProduct.mk _ m' q' →
        height (cosetProjection hHK).toContinuousMap m' =
          height (cosetProjection hHK).toContinuousMap m ∧ pQ₁ q' = pQ₀ q := by
  let T₀ := secondClassTubeHomeomorph hHK c hP hf₀ hτH hG hH hK hτK
  let T₁ := secondClassTubeHomeomorph hHK c hP hf₁ hτH hG hH hK hτK
  let Θt := Θ.toHomeomorph.subtype (p := fun w =>
      w ∈ (secondClassSpaceOver hHK c hP hf₀ hG hH hK hτK hτH).proj ⁻¹' range c.onI)
    (q := fun w =>
      w ∈ (secondClassSpaceOver hHK c hP hf₁ hG hH hK hτK hτH).proj ⁻¹' range c.onI)
    fun w => by
      change _ ∈ range c.onI ↔ _ ∈ range c.onI
      rw [← hΘ w]
      rfl
  let φ := T₀.trans (Θt.trans T₁.symm)
  have hφ : ∀ z, (T₁ (φ z) : secondClassSpace hHK c hP hf₁ hτH) = Θ (T₀ z) := fun z => by
    change (T₁ (T₁.symm (Θt (T₀ z))) : secondClassSpace hHK c hP hf₁ hτH) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  refine ⟨φ, hφ, fun g z => T₁.injective (Subtype.ext ?_), fun m q m' q' h => ?_⟩
  · rw [hφ, secondClassTubeHomeomorph_smul, secondClassTubeHomeomorph_smul, hφ]
    exact Θ.map_smul' g _
  · have h1 := proj_secondClassTubeHomeomorph hHK c hP hG hH hK hτK hτH hf₁ m' q'
    rw [← h, hφ, hΘ, proj_secondClassTubeHomeomorph] at h1
    have h2 := c.isClosedEmbedding_onI.injective h1
    simp only [Prod.mk.injEq] at h2
    refine ⟨?_, h2.1.symm⟩
    have h3 := congrArg σ h2.2
    simp only [symm_symm] at h3
    exact h3.symm

variable (hG hH hK hτK) in
/-- **Equivalent spaces have sections in one `Φ₀`-orbit** (Bredon, *Introduction to Compact
Transformation Groups*, p. 258). If `Y(ρ, (Q₀, f₀)) ≈ Y(ρ, (Q₁, f₁))` over `X`, there is an
automorphism `φ` of `P` over `X₁` with `φ₁ τ₀` homotopic through sections to `τ₁`, `τᵢ` the section
of `η|B₁` of the reduction `fᵢ`. The equivalence is `[a, p] ↦ [a, φ(p)]` on `E(ρ)`, and over the
collar it is homotopic through equivariant maps over `I × B` to `[m, q] ↦ [m, γ(q)]`
(Theorem V.3.3(b)); restricted to the top `G/H ×_S Q₀` this homotopy is, by Theorem V.3.2 with a
parameter, an `S`-equivariant homotopy of reductions from `φ₁ f₀` to `f₁ γ`. -/
theorem exists_bundleAut_sectionHomotopic [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X)
    (h : (secondClassSpaceOver hHK c hP hf₀ hG hH hK hτK hτH).Equivalent
      (secondClassSpaceOver hHK c hP hf₁ hG hH hK hτK hτH)) :
    ∃ φ : bundleAutGroup (NormalizerQuotient H) pP,
      sectionSetoid (normalizerInfQuotient hHK) (regularTopProj c hP)
        ((sectionAction (normalizerInfQuotient hHK)
          (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP φ)
            (regularSection hf₀)) (regularSection hf₁) := by
  have : T2Space B := c.isClosedEmbedding_bottom.isEmbedding.t2Space
  have : ParacompactSpace (univ : Set X) := hX univ isOpen_univ
  have : ParacompactSpace X := (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace
  have : ParacompactSpace B := c.isClosedEmbedding_bottom.paracompactSpace
  have hR := hasEquivariantCharts_regularTop c hP
  obtain ⟨Θ, hΘ⟩ := h
  have hφP := exists_bundleAut_inl hG hH hK hτK Θ hΘ
  obtain ⟨φP, hφPe⟩ := hφP
  have ht := exists_tubeMap hG hH hK hτK Θ hΘ
  obtain ⟨φt, hφtT, hφtG, hφth⟩ := ht
  have hΦ := exists_homotopy_tube hHK hG hH hK hf₀.hasEquivariantCharts
    hf₁.hasEquivariantCharts φt hφtG hφth
  obtain ⟨Φ, γ, hΦ0, hγS, hγp, hΦ1, hΦG, hΦh⟩ := hΦ
  -- the top `G/H ×_S Q` of the tube
  have := continuousSMul_normalizerInfQuotient_cylinder hHK hH hK hG
  have := hf₁.hasEquivariantCharts.continuousSMul
  have hemb₁ : IsEmbedding (secondClassTopIncl hHK Q₁) :=
    isEmbedding_balancedProductMapLeft _ isClosedEmbedding_incl.isEmbedding
  have hιG : ∀ {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q]
      (g : G) w, secondClassTopIncl hHK Q (g • w) = g • secondClassTopIncl hHK Q w := by
      intro Q _ _ g w
      induction w using Quotient.inductionOn with
      | h w =>
      change secondClassTopIncl hHK Q (BalancedProduct.mk _ (g • w.1) w.2) =
        g • secondClassTopIncl hHK Q (BalancedProduct.mk _ w.1 w.2)
      rw [secondClassTopIncl_mk, secondClassTopIncl_mk, ← TopComb.MappingCylinder.smul_mkCyl]
      rfl
  have hstep : ∀ (a : G ⧸ H) q u, ∃ a' q',
      Φ (secondClassTopIncl hHK Q₀ (BalancedProduct.mk _ a q), u) =
        secondClassTopIncl hHK Q₁ (BalancedProduct.mk _ a' q') ∧ pQ₁ q' = pQ₀ q := by
    intro a q u
    have h1 := hΦh (mkCyl (cosetProjection hHK).toContinuousMap (0, a)) q u
    obtain ⟨m', q', hm', hh, hp⟩ := h1
    rw [MappingCylinder.height_mkCyl] at hh
    obtain ⟨a', rfl⟩ := mem_range_incl_of_height_eq_zero hh
    refine ⟨a', q', ?_, hp⟩
    rw [secondClassTopIncl_mk, secondClassTopIncl_mk, hm', incl_apply]
  have hmem : ∀ (z : BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q₀) u,
      Φ (secondClassTopIncl hHK Q₀ z, u) ∈ range (secondClassTopIncl hHK Q₁) := fun z u => by
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a', q', h1, -⟩ := hstep z.1 z.2 u
    exact ⟨_, h1.symm⟩
  let e₁ := hemb₁.toHomeomorph
  let Γ : C(BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q₀ × I,
      BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q₁) :=
    ⟨fun w => e₁.symm ⟨_, hmem w.1 w.2⟩, e₁.symm.continuous.comp ((Φ.continuous.comp
      (((secondClassTopIncl hHK Q₀).continuous.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _)⟩
  have hΓ : ∀ w, secondClassTopIncl hHK Q₁ (Γ w) = Φ (secondClassTopIncl hHK Q₀ w.1, w.2) :=
    fun w => congrArg Subtype.val (e₁.apply_symm_apply ⟨_, hmem w.1 w.2⟩)
  clear_value Γ
  have hΓmk : ∀ (a : G ⧸ H) q u, ∃ a' q',
      Γ (BalancedProduct.mk _ a q, u) = BalancedProduct.mk _ a' q' ∧ pQ₁ q' = pQ₀ q := by
    intro a q u
    obtain ⟨a', q', h1, hp⟩ := hstep a q u
    exact ⟨a', q', hemb₁.injective ((hΓ _).trans h1), hp⟩
  have hΓG : ∀ (g : G) z u, Γ (g • z, u) = g • Γ (z, u) := fun g z u => hemb₁.injective (by
    rw [hΓ, hιG, hΦG, hιG, hΓ])
  -- the homotopy `F_t : G/H ×_S Q₀ → G/H ×_N P|B₁`
  let R₁ := secondClassReductionHomeomorph hHK c hP hf₁
  have hR₁G : ∀ (g : G) w, R₁ (g • w) = g • R₁ w := fun g w => by
    induction w using Quotient.inductionOn with
    | h w => rfl
  let F : C(BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q₀ × I,
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) (regularTop c hP)) :=
    ⟨fun w => R₁ (Γ w), R₁.continuous.comp Γ.continuous⟩
  have hFp : ∀ z t, balancedProj _ (G ⧸ H) (regularTopProj c hP) (F (z, t)) =
      balancedProj _ (G ⧸ H) pQ₀ z := fun z t => by
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a', q', h1, hp⟩ := hΓmk z.1 z.2 t
    change balancedProj _ (G ⧸ H) (regularTopProj c hP)
      (R₁ (Γ (BalancedProduct.mk _ z.1 z.2, t))) = balancedProj _ (G ⧸ H) pQ₀
        (BalancedProduct.mk _ z.1 z.2)
    rw [h1, secondClassReductionHomeomorph_mk, hR.proj_balancedProj_mk,
      hf₀.hasEquivariantCharts.proj_balancedProj_mk, hf₁.proj_apply, hp]
  have hFG : ∀ (g : G) z t, F (g • z, t) = g • F (z, t) := fun g z t => by
    change R₁ (Γ (g • z, t)) = g • R₁ (Γ (z, t))
    rw [hΓG, hR₁G]
  have hU := exists_unique_reductionHomotopy hH hf₀.hasEquivariantCharts hR F hFp hFG
  obtain ⟨fH, ⟨hfS, hfp, hfF⟩, -⟩ := hU
  -- the ends of the homotopy
  have hF0 : ∀ q, fH (q, 0) = (regularTopAut c hP φP : regularTop c hP ≃ₜ regularTop c hP)
      (f₀ q) := fun q => by
    apply Subtype.ext
    apply associatedFixedMap_injective (G := G) (H := H) (E := P)
    simp only [associatedFixedMap]
    have h1 := hφtT (secondClassTopIncl hHK Q₀ (BalancedProduct.mk _ ((1 : G) : G ⧸ H) q))
    rw [← hΦ0, ← hΓ (BalancedProduct.mk _ ((1 : G) : G ⧸ H) q, 0),
      secondClassTube_topIncl, secondClassTube_topIncl, hφPe] at h1
    have h2 := CylinderAttach.injective_inlMap h1
    have h3 : (secondClassTopHomeomorph hHK c hP hf₁ hτH
        (Γ (BalancedProduct.mk _ ((1 : G) : G ⧸ H) q, 0)) :
        BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) =
          BalancedProduct.mk _ ((1 : G) : G ⧸ H) ((fH (q, 0) : regularTop c hP) : P) := by
      change (regularTopHomeomorph c hP _ (F (BalancedProduct.mk _ ((1 : G) : G ⧸ H) q, 0)) :
        BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) = _
      rw [hfF]
      rfl
    rw [← h3, h2]
    rfl
  have hF1 : ∀ q, fH (q, 1) = f₁ (γ q) := fun q => by
    apply associatedFixedMap_injective (G := G) (H := H) (E := regularTop c hP)
    simp only [associatedFixedMap]
    have h1 : Γ (BalancedProduct.mk _ ((1 : G) : G ⧸ H) q, 1) =
        BalancedProduct.mk _ ((1 : G) : G ⧸ H) (γ q) := hemb₁.injective (by
      rw [hΓ, secondClassTopIncl_mk, secondClassTopIncl_mk, hΦ1])
    rw [← hfF]
    change R₁ (Γ (BalancedProduct.mk _ ((1 : G) : G ⧸ H) q, 1)) = _
    rw [h1, secondClassReductionHomeomorph_mk]
  -- the homotopy of sections
  have hHs := exists_homotopy_reductionSection hf₀.hasEquivariantCharts fH hfS
  obtain ⟨Hs, hHs⟩ := hHs
  refine ⟨φP, ⟨⟨⟨⟨fun p => Hs (p.2, p.1), Hs.continuous.comp
    (continuous_snd.prodMk continuous_fst)⟩, fun b => ?_, fun b => ?_⟩, fun t b => ?_⟩⟩⟩
  · obtain ⟨q, rfl⟩ := hf₀.hasEquivariantCharts.surjective b
    change Hs (pQ₀ q, 0) = _
    rw [hHs, hF0, coe_sectionAction_smul]
    change _ = etaMap _ _ (hf₀.reductionSection (pQ₀ q))
    rw [IsReduction.reductionSection_apply, etaMap_mk]
  · obtain ⟨q, rfl⟩ := hf₀.hasEquivariantCharts.surjective b
    change Hs (pQ₀ q, 1) = hf₁.reductionSection (pQ₀ q)
    rw [hHs, hF1, ← hγp q, IsReduction.reductionSection_apply]
  · obtain ⟨q, rfl⟩ := hf₀.hasEquivariantCharts.surjective b
    change balancedProj _ _ (regularTopProj c hP) (Hs (pQ₀ q, t)) = pQ₀ q
    rw [hHs, hR.proj_balancedProj_mk, hfp]

end Regular

/-! ### Theorem V.6.1 -/

section Classification

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

/-- **Injectivity in Theorem V.6.1** (Bredon, *Introduction to Compact Transformation Groups*,
p. 258): `Y(ρ, [τ]*) ≈ Y(ρ, [τ']*)` implies `[τ]* = [τ']*`. -/
theorem injective_secondClassMap [CompactSpace G] [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X) :
    Injective (secondClassMap hHK c hP hG hH hK hτK hτH hX) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  induction x using Quotient.inductionOn with
  | h s₀ =>
  induction y using Quotient.inductionOn with
  | h s₁ =>
  have h : (properSpaceSetoid hHK c hP hτH).r (sectionSpace hHK c hP hG hH hK hτK hτH s₀)
      (sectionSpace hHK c hP hG hH hK hτK hτH s₁) := Quotient.exact hxy
  have hsec := exists_localSection_normalizerInfQuotient hHK hH hK hG
  have hR := hasEquivariantCharts_regularTop c hP
  have hf₀ := isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK s₀
  have hf₁ := isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK s₁
  have e₀ : regularSection hf₀ = s₀ :=
    Subtype.ext (reductionSection_sectionSubMulAction hR hsec s₀.1 s₀.2)
  have e₁ : regularSection hf₁ = s₁ :=
    Subtype.ext (reductionSection_sectionSubMulAction hR hsec s₁.1 s₁.2)
  have hφ := exists_bundleAut_sectionHomotopic hG hH hK hτK hX h
  obtain ⟨φ, hφ⟩ := hφ
  rw [e₀, e₁] at hφ
  refine (Quotient.sound (s := @MulAction.orbitRel _ _ _ (regularAutSectionAction hHK c hP))
    ?_).symm
  exact ⟨φ, Quotient.sound hφ⟩

/-- **`π₀Γ(η|B₁)/Φ₀ → {proper G-spaces over X}/≈` is a bijection** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem V.6.1 (p. 257)). -/
theorem bijective_secondClassMap [CompactSpace G] [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X) :
    Bijective (secondClassMap hHK c hP hG hH hK hτK hτH hX) :=
  ⟨injective_secondClassMap hHK c hP hG hH hK hτK hτH hX,
    surjective_secondClassMap hX⟩

/-- **Theorem V.6.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 257). Let `G` be
a compact Lie group, `H ⊆ K` closed subgroups, `N = N(H)/H` and `S` the image of `N(H) ∩ N(K)`
in `N`. Let `X` be a Hausdorff, hereditarily paracompact space with a collar `c : B × [0, 2] → X`
of the boundary `B`, `X₁ = X - c(B × [0, 1))`, `B₁ = c(B × 1)`, and let `P → X₁` be a principal
`N`-bundle (the regular bundle `ρ`). The proper `G`-spaces over `X` with orbit types `G/K` over
`B` and `G/H` elsewhere and regular bundle `ρ`, up to equivalence over `X`, correspond bijectively
to `π₀Γ(η|B₁)/Φ₀`, `η|B₁ = (N ⧸ S) ×_N P|B₁`, `Φ₀` the automorphisms of `P` over `X₁`. The
correspondence sends the class of the section of an `S`-reduction `(Q, f)` of `P|B₁` to
`Y(ρ, (Q, f))`. The base `B` need not be connected. -/
theorem secondClassification [CompactSpace G] [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X) :
    ∃ Ψ : SecondClassInvariants hHK c hP ≃ ProperSpaceClasses hHK c hP hτH,
      ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
        {pQ : Q → B} {f : Q → regularTop c hP}
        (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f),
        Ψ (Quotient.mk _ (Quotient.mk _ (regularSection hf))) =
          Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf) :=
  ⟨Equiv.ofBijective _ (bijective_secondClassMap hHK c hP hG hH hK hτK hτH hX),
    fun hf => secondClassMap_regularSection hX hf⟩

end Classification

end TopComb
