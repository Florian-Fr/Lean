import SphericalRips.RipsModelDeg5Main

/-!
# The degree of `A → M₅` from the subspace `M⁰₅` and the pentagonal attachment

For an embedding `ι : T' → T` of spaces with an action of the rotations `K ≅ SO(2)` about the
pole, `M⁰ = SO(3) ×_K T'` is identified with its image in `M = SO(3) ×_K T`
(`SphericalRips.ModelDeg5.bunRangeHomeo`). If the orbit map `K ⧸ C₃ → T'` of a point fixed by
`C₃` is an isomorphism on `H_{≤ 3}`, then so is `A → M⁰`, by comparison of the two bundles over
`S²` (`SphericalRips.ModelDeg5.isIso_hs_bunMap`); in particular `H₂(M⁰) = H₂(A) = 0`. This is the
manuscript's `M⁰₅ ≃ A` (proof of Theorem `thm:marked`).

With the attachment `M = M⁰ ∪ SO(3) ×_{C₅} P°₅` this gives the degree `n ≡ 2 (mod 4)` of the
triangle map `A → M₅` on `H₃` (`SphericalRips.ModelDeg5.hdeg_five`) and the homology of the model
`W₅` (`SphericalRips.ModelDeg5.Wpmodels_five_of_circAttach`, Proposition `prop:Wpmodels`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti Topology

namespace SphericalRips.ModelDeg5

open SphericalRips.AttHom
open SphericalRips.ModelHom hiding Rz

variable {T T' : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]
  [TopologicalSpace T'] [MulAction K T'] [ContinuousSMul K T']

/-- **Comparison of associated bundles.** A `K`-map `f : T' → T` inducing isomorphisms on `H_q`
for `q ≤ k` induces an isomorphism `H_k(SO(3) ×_K T') ≅ H_k(SO(3) ×_K T)`. -/
theorem isIso_hs_bunMap [Nonempty T] [Nonempty T'] (f : C(T', T))
    (hf : ∀ (k : K) t, f (k • t) = k • f t) (k : ℕ)
    (hiso : ∀ q ≤ k, IsIso (hs (TopCat.ofHom f) q)) :
    IsIso (hs (TopCat.ofHom (Bun.map f hf)) k) := by
  have sq : CommSq (TopCat.ofHom (Bun.map f hf)) (Bun.projHom (T := T')) (Bun.projHom (T := T))
      (𝟙 _) := ⟨TopCat.ext fun x ↦ Bun.proj_map f hf x⟩
  refine TauCeti.TopCat.isIso_singularHomologyMap_of_commSq Bun.serreFibration Bun.serreFibration
    ℤ sq ContinuousMap.IsWeakHomotopyEquivalence.id k fun b q hq ↦ ?_
  let HF := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
    (ModuleCat.of ℤ ℤ)
  let i' := TopCat.isoOfHomeo (X := TopCat.of T') (Y := (Bun.projHom (T := T')).fiber b)
    (Bun.fibreOver b)
  let i := TopCat.isoOfHomeo (X := TopCat.of T)
    (Y := (Bun.projHom (T := T)).fiber ((𝟙 (TopCat.of S2) : TopCat.of S2 ⟶ _) b))
    (Bun.fibreOver b)
  have e : i'.hom ≫ sq.fiberMap b = TopCat.ofHom f ≫ i.hom := TopCat.ext fun t ↦ rfl
  have h1 : IsIso (HF.map (TopCat.ofHom f)) := hiso q hq
  have h2 : IsIso (HF.map (i'.hom ≫ sq.fiberMap b)) := by
    rw [e, Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at h2
  exact IsIso.of_isIso_comp_left (HF.map i'.hom) _

variable (ι : C(T', T)) (hι : ∀ (k : K) t, ι (k • t) = k • ι t)

/-- An injective `K`-map induces an injective map of associated bundles. -/
theorem bunMap_injective (hinj : Function.Injective ι) : Function.Injective (Bun.map ι hι) := by
  intro x y hxy
  induction x using Bun.ind with | h g t => ?_
  induction y using Bun.ind with | h g' t' => ?_
  rw [Bun.map_mk, Bun.map_mk, Bun.mk_eq_mk_iff] at hxy
  obtain ⟨k, h1, h2⟩ := hxy
  exact Bun.mk_eq_mk_iff.2 ⟨k, h1, hinj (by rw [hι, h2])⟩

/-- An embedding `T' → T` of `K`-spaces induces a map of associated bundles which is open onto its
image. -/
theorem isOpenMap_bunRange (hemb : IsEmbedding ι) :
    IsOpenMap (Set.rangeFactorization (Bun.map ι hι)) := by
  intro U hU
  have hV : IsOpen ((Bun.q (T := T')) ⁻¹' U) := hU.preimage Bun.continuous_q
  have hemb2 : IsEmbedding (Prod.map (id : SO3 → SO3) ι) := IsEmbedding.id.prodMap hemb
  obtain ⟨W, hW, hWV⟩ := hemb2.isInducing.isOpen_iff.1 hV
  refine isOpen_induced_iff.2 ⟨Bun.q '' W, Bun.isOpenMap_q W hW, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨w, hwW, rfl⟩
    obtain ⟨u, hu⟩ := hx
    induction u using Bun.ind with | h g t' => ?_
    rw [Bun.map_mk, Bun.q_eq_mk] at hu
    obtain ⟨k, h1, h2⟩ := Bun.mk_eq_mk_iff.1 hu.symm
    have hmem : (((g * ((k : SO3))⁻¹, k • t') : SO3 × T') : BunTot T') ∈ Bun.q ⁻¹' U := by
      rw [← hWV]
      change ((g * ((k : SO3))⁻¹, ι (k • t')) : SO3 × T) ∈ W
      rw [hι, h2, h1]
      exact hwW
    refine ⟨_, hmem, Subtype.ext ?_⟩
    change Bun.mk (g * ((k : SO3))⁻¹) (ι (k • t')) = Bun.q w
    rw [hι, h2, h1, Bun.q_eq_mk]
  · rintro ⟨u, huU, hux⟩
    induction u using Bun.ind with | h g t' => ?_
    have hx' : Bun.mk g (ι t') = x := congrArg Subtype.val hux
    refine ⟨((g, ι t') : SO3 × T), ?_, hx'⟩
    have hmem : (((g, t') : SO3 × T') : BunTot T') ∈ Bun.q ⁻¹' U := huU
    rw [← hWV] at hmem
    exact hmem

/-- An embedding `T' → T` of `K`-spaces identifies `SO(3) ×_K T'` with its image in
`SO(3) ×_K T`. -/
def bunRangeHomeo (hemb : IsEmbedding ι) : Bun T' ≃ₜ Set.range (Bun.map ι hι) :=
  (Equiv.ofInjective _ (bunMap_injective ι hι hemb.injective)).toHomeomorphOfContinuousOpen
    ((Bun.map ι hι).continuous.subtype_mk _) (isOpenMap_bunRange ι hι hemb)

theorem coe_bunRangeHomeo (hemb : IsEmbedding ι) (x : Bun T') :
    (bunRangeHomeo ι hι hemb x : Bun T) = Bun.map ι hι x := rfl

variable {ι hι}

/-- The triangle map of `ι t₀'` factors through the triangle map of `t₀'`. -/
theorem triangleMap_factor {t₀' : T'} (h₀' : ∀ c ∈ C3, c • t₀' = t₀') {t₀ : T}
    (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (ht : ι t₀' = t₀) (a : Amark) :
    triangleMap t₀ h₀ a = Bun.map ι hι (triangleMap t₀' h₀' a) := by
  subst ht
  induction a using Bun.ind with | h g c => ?_
  induction c using QuotientGroup.induction_on with | H k => ?_
  change Bun.mk g (k • ι t₀') = Bun.mk g (ι (k • t₀'))
  rw [hι]

/-- **The degree of the triangle map `A → M₅` on `H₃` (Proposition `prop:Wpmodels`, `p = 5`).**
Let `T` have the integral homology of `S³` and let `ι : T' → T` be an embedding of `K`-spaces
such that the orbit map `K ⧸ C₃ → T'` of a point `t₀'` fixed by `C₃` induces isomorphisms on
`H_q` for `q ≤ 3` (in the manuscript `T' = C^{(5)}_N(u₅)`, which contains the circle of regular
triangle laws as a homotopy equivalence, Proposition `prop:circle`). Suppose that
`M = SO(3) ×_K T` is obtained from the image of `M⁰ = SO(3) ×_K T'` by attaching the disk bundle
`SO(3) ×_H (P, ∂P)` of a two-dimensional disk `P` and a finite subgroup `H ⊆ SO(3)` of odd order
`d` (in the manuscript `H = C₅` and `P = P°₅`). Then the triangle map `A → M` of `t₀ = ι t₀'` is
multiplication by an integer `n` with `n ∣ 2d` and `n ≡ 2 (mod 4)` on `H₃(A) ≅ ℤ`, with respect to
a generator of `H₃(M) ≅ ℤ` (the manuscript has `n = ±10`). -/
theorem hdeg_five (hT3 : HasSphereHomology T 3) (hemb : IsEmbedding ι) {t₀' : T'}
    (h₀' : ∀ c ∈ C3, c • t₀' = t₀')
    (horb : ∀ q ≤ 3, IsIso (hs (TopCat.ofHom (orbitC3 t₀' h₀')) q))
    {t₀ : T} (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (ht : ι t₀' = t₀)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun T)}
    (hA : IsAttachment (attSphere H ρ hρ) (Set.range (Bun.map ι hι)) Φ) :
    ∃ gM : HS (TopCat.of (Bun T)) 3, (∀ y, ∃ c : ℤ, c • gM = y) ∧
      ∃ n : ℤ, n ∣ 2 * Nat.card H ∧ n % 4 = 2 ∧
        (hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA = n • gM := by
  have : Nonempty T' := ⟨t₀'⟩
  have : Nonempty (K ⧸ C3) := ⟨QuotientGroup.mk 1⟩
  have hQ : ∀ a, triangleMap t₀ h₀ a ∈ Set.range (Bun.map ι hι) := fun a ↦
    ⟨_, (triangleMap_factor h₀' h₀ ht a).symm⟩
  let e := bunRangeHomeo ι hι hemb
  -- the triangle map into the image of `M⁰` is the triangle map of `t₀'` followed by `e`
  have hfac : triangleMapTo t₀ h₀ _ hQ =
      (⟨e, e.continuous⟩ : C(Bun T', Set.range (Bun.map ι hι))).comp (triangleMap t₀' h₀') := by
    ext a
    exact triangleMap_factor h₀' h₀ ht a
  -- `A → M⁰` is an isomorphism on `H₂` and `H₃` (comparison of the bundles over `S²`)
  have hA' (k : ℕ) (hk : k ≤ 3) : IsIso (hs (TopCat.ofHom (triangleMap t₀' h₀')) k) :=
    isIso_hs_bunMap (orbitC3 t₀' h₀') (orbitC3_smul t₀' h₀') k
      fun q hq ↦ horb q (hq.trans hk)
  have he (k : ℕ) : IsIso (hs (TopCat.ofHom (⟨e, e.continuous⟩ :
      C(Bun T', Set.range (Bun.map ι hι)))) k) :=
    inferInstanceAs (IsIso (hsIso e k).hom)
  refine hdeg_of_attach hT3 hQ ?_ ?_ hF hμ H hodd ρ hρ hA
  · rw [hfac, ← hs_comp]
    have := hA' 3 le_rfl
    have := he 3
    infer_instance
  · have := hA' 2 (by norm_num)
    have := he 2
    exact isZero_A_two.of_iso ((asIso (hs (TopCat.ofHom (triangleMap t₀' h₀')) 2)) ≪≫
      asIso (hs (TopCat.ofHom (⟨e, e.continuous⟩ :
        C(Bun T', Set.range (Bun.map ι hι)))) 2)).symm

/-- **Proposition `prop:Wpmodels` for `p = 5`, with the degree of the triangle map proved**: under
the hypotheses of `SphericalRips.ModelDeg5.hdeg_five`, the model `W = M ∪^h_A Q₃` has
`H₃(W) ≅ ℤ ⊕ ℤ/2`, `H₄(W) = 0`, `H₅(W) ≅ ℤ` and `H_k(W) = 0` for `k ≥ 6`. -/
theorem Wpmodels_five_of_circAttach (hT3 : HasSphereHomology T 3) (hemb : IsEmbedding ι) {t₀' : T'}
    (h₀' : ∀ c ∈ C3, c • t₀' = t₀')
    (horb : ∀ q ≤ 3, IsIso (hs (TopCat.ofHom (orbitC3 t₀' h₀')) q))
    {t₀ : T} (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (ht : ι t₀' = t₀)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun T)}
    (hA : IsAttachment (attSphere H ρ hρ) (Set.range (Bun.map ι hι)) Φ) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ℤ × ZMod 2) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ ModelHom.Rz) ∧
      ∀ k, 6 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) := by
  obtain ⟨gM, hgM, n, -, hn, hdeg⟩ := hdeg_five hT3 hemb h₀' horb h₀ ht hF hμ H hodd ρ hρ hA
  exact Wpmodels_five t₀ h₀ hT3 hgM hn hdeg

end SphericalRips.ModelDeg5
