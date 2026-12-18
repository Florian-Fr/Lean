module

public import TopComb.TransformationGroups.AssociatedBundle
public import TopComb.TransformationGroups.SliceTheorem

/-!
# Free actions of compact Lie groups as principal bundles

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter II, Sections 1 and 5, connecting bundles with structure group and actions of compact Lie
groups.

* `hasEquivariantCharts_of_lieGroup`: a free action of a compact Lie group `K` on a completely
  regular Hausdorff space `X` makes `X → X / K` a principal `K`-bundle whose action of Corollary
  II.1.2 is the given one (the theorem of Gleason, the remark on p. 72 of the book): the slice at
  a point with trivial isotropy group is a local cross section.
* `isStructureBundle_balanced_of_lieGroup`: for such an action and a `K`-space `F`, the twisted
  product `F ×_K X → X / K` is a bundle with fiber `F` and structure group `K`; with
  `BundleChart.sectionEquiv`, sections over subsets of the domains of its charts are maps into
  `F`.
* `isStructureBundle_orbitMap_of_lieGroup`: for one orbit type `G/H`, the equivariant charts make
  the orbit map a bundle with fiber `G/H` and structure group `N(H)/H` (Theorem II.5.8, first
  part); `IsStructureBundle.isOrbitOfType_cosetMulAction` and
  `IsStructureBundle.cosetOrbitHomeomorph`: every such bundle comes from an action
  (Theorem II.5.8, converse).
* `exists_localSection_of_lieGroup`: for a closed subgroup `N` of a compact Lie group `G`, the
  projection `G → G/N` has local cross sections; `isPrincipalBundle_cosetCharts`: it is then a
  principal `N`-bundle, and `isStructureBundle_twistedCharts`: `G ×_N A → G/N` is the associated
  bundle with fiber `A` (Theorem II.5.9, second sentence).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

open scoped ContDiff

namespace TopComb

/-- The homeomorphism `K ≅ K ⧸ ⊥`. -/
def quotientBotHomeomorph (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] :
    K ≃ₜ K ⧸ (⊥ : Subgroup K) :=
  (Equiv.ofBijective (QuotientGroup.mk : K → K ⧸ (⊥ : Subgroup K))
    ⟨fun a b hab => by
      rw [QuotientGroup.eq, Subgroup.mem_bot] at hab
      exact (inv_mul_eq_one.mp hab),
      QuotientGroup.mk_surjective⟩).toHomeomorphOfContinuousOpen
    QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe

theorem quotientBotHomeomorph_apply {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (k : K) : quotientBotHomeomorph K k = (k : K ⧸ (⊥ : Subgroup K)) :=
  rfl

/-- The projection `F ×_K X → X / K` sends `[f, x]` to the orbit of `x`. -/
theorem balancedProj_orbitRel_mk {K F X : Type*} [Group K] [MulAction K F] [MulAction K X]
    (f : F) (x : X) :
    balancedProj K F (Quotient.mk (orbitRel K X)) (BalancedProduct.mk K f x) =
      Quotient.mk (orbitRel K X) x :=
  balancedProj_mk (fun g x => Quotient.sound (mem_orbit x g)) f x

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K] [CompactSpace K]
  {X : Type*} [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] [CompletelyRegularSpace X]
  [T2Space X]

include I

/-- **Free actions of compact Lie groups are principal bundles** (Bredon, *Introduction to Compact
Transformation Groups*, the remark after Corollary II.1.2 (p. 72), a theorem of Gleason). For a
free action of a compact Lie group `K` on a completely regular Hausdorff space `X`, the orbit map
`X → X / K` has equivariant charts `K × U ≅ π⁻¹(U)`, `φ(g k, u) = g φ(k, u)`: it is a principal
`K`-bundle whose action of Corollary II.1.2 is the given action. -/
theorem hasEquivariantCharts_of_lieGroup (hfree : ∀ (g : K) (x : X), g • x = x → g = 1) :
    HasEquivariantCharts K (Quotient.mk (orbitRel K X)) := by
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have hX : ∀ x : X, IsOrbitOfType (orbit K x) ⊥ := fun x => ⟨x, rfl, 1, by
    rw [Subgroup.map_bot]
    ext g
    rw [mem_stabilizer_iff, Subgroup.mem_bot]
    exact ⟨hfree g x, fun h => h ▸ one_smul K x⟩⟩
  refine ⟨continuous_quotient_mk', fun q => ?_⟩
  obtain ⟨A, φ, hA, hq, hproj, hequiv⟩ := exists_localTrivialization_of_lieGroup I hX q
  refine ⟨⟨A, hA, ((quotientBotHomeomorph K).prodCongr (Homeomorph.refl A)).trans φ,
    fun z => hproj _⟩, fun g k u => ?_, hq⟩
  show (φ (((g * k : K) : K ⧸ (⊥ : Subgroup K)), u) : X) = g • (φ ((k : K ⧸ ⊥), u) : X)
  rw [← hequiv]
  rfl

/-- **Associated bundles of free actions** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem II.2.4 (p. 74) with the remark on p. 72). For a free action of a compact Lie group
`K` on a completely regular Hausdorff space `X` and a `K`-space `F`, the projection
`F ×_K X → X / K`, `[f, x] ↦ K(x)`, is a bundle with fiber `F` and structure group `K` (acting on
the right by `f k = k⁻¹ f`): every orbit lies in the domain `U` of a chart
`F × U ≅ π⁻¹(U)` over `U`, and the restrictions of charts to open subsets are charts. -/
theorem isStructureBundle_balanced_of_lieGroup (F : Type*) [TopologicalSpace F] [MulAction K F]
    [ContinuousSMul K F] (hfree : ∀ (g : K) (x : X), g • x = x → g = 1) :
    IsStructureBundle (fun (f : F) (k : K) => k⁻¹ • f)
      (balancedProj K F (Quotient.mk (orbitRel K X))) (HasEquivariantCharts.balancedCharts F) := by
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  exact (hasEquivariantCharts_of_lieGroup I hfree).isStructureBundle_balanced

section OneOrbitType

variable {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompletelyRegularSpace X] [T2Space X] {H : Subgroup G}

variable (G X H) in
omit [CompactSpace G] [ContinuousSMul G X] [CompletelyRegularSpace X] [T2Space X] in
/-- The `G`-equivariant charts `(G/H) × U ≅ π⁻¹(U)` of the orbit map `π : X → X / G`. -/
def orbitCharts : Set (BundleChart (G ⧸ H) (Quotient.mk (orbitRel G X))) :=
  {φ | ∀ (g : G) (q : G ⧸ H) (u : φ.base), φ (g • q, u) = g • φ (q, u)}

/-- **One orbit type, in bundle form** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.5.8, first part (p. 88)). If a compact Lie group `G` acts on a completely regular
Hausdorff space `X` with all orbits of type `G/H`, then the equivariant charts make the orbit map
`X → X / G` a bundle with fiber `G/H` and structure group `N(H)/H`, acting on `G/H` by right
translation. -/
theorem isStructureBundle_orbitMap_of_lieGroup (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) => rightTranslate k q)
      (Quotient.mk (orbitRel G X)) (orbitCharts G X H) where
  continuous_proj := continuous_quotient_mk'
  exists_mem q := by
    obtain ⟨A, φ, hA, hq, hproj, hequiv⟩ := exists_localTrivialization_of_lieGroup I hX q
    exact ⟨⟨A, hA, φ, hproj⟩, fun g q u => hequiv g (q, u), hq⟩
  restrict_mem φ hφ V hV hVU := fun g q u => hφ g q _
  exists_transition φ hφ ψ hψ hb := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    obtain ⟨θ, hθ⟩ := exists_transition_of_isOrbitOfType hX ψ.toHomeomorph φ.toHomeomorph
      ψ.proj_toHomeomorph (fun g z => hψ g z.1 z.2) φ.proj_toHomeomorph
      (fun g z => hφ g z.1 z.2)
    exact ⟨θ.comp ⟨fun u => ⟨u, u.2, hb.ge u.2⟩, continuous_subtype_val.subtype_mk _⟩,
      fun f u => hθ f ⟨u, u.2, hb.ge u.2⟩⟩

/-- **Local cross sections of `G → G/N`** (Bredon, *Introduction to Compact Transformation
Groups*, Lemma II.5.1 (p. 84) for a closed subgroup, which is an isotropy group of an orthogonal
representation). For a closed subgroup `N` of a compact Lie group `G`, every point of `G/N` has
an open neighborhood `U` with a map `σ : U → G` such that `σ(u) N = u`. -/
theorem exists_localSection_of_lieGroup (N : Subgroup G) (hN : IsClosed (N : Set G))
    (q₀ : G ⧸ N) : ∃ U : Set (G ⧸ N), IsOpen U ∧ q₀ ∈ U ∧
      ∃ σ : U → G, Continuous σ ∧ ∀ u, (σ u : G ⧸ N) = u := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨m, ρ, v, hρ, hstab⟩ := exists_orthogonalHom_stabilizer_eq_of_lieGroup I N hN
  let _ := orthogonalMulAction ρ
  have hNv : N = stabilizer G v := by
    ext g
    exact (Set.ext_iff.mp hstab g).symm
  subst hNv
  obtain ⟨U, hU, h1, σ, hσ, hσq, -⟩ := exists_localCrossSection_isOpenEmbedding I ρ hρ v
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  have hmem : ∀ u : ↥((g₀⁻¹ • ·) ⁻¹' U : Set (G ⧸ stabilizer G v)), g₀⁻¹ • (u : G ⧸ _) ∈ U :=
    fun u => u.2
  refine ⟨(g₀⁻¹ • ·) ⁻¹' U, hU.preimage (continuous_const_smul _), ?_,
    fun u => g₀ * σ ⟨g₀⁻¹ • (u : G ⧸ _), hmem u⟩, ?_, fun u => ?_⟩
  · show g₀⁻¹ • ((g₀ : G) : G ⧸ stabilizer G v) ∈ U
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]
  · exact continuous_const.mul (hσ.comp (((continuous_const_smul _).comp
      continuous_subtype_val).subtype_mk _))
  · show ((g₀ * σ ⟨g₀⁻¹ • (u : G ⧸ stabilizer G v), hmem u⟩ : G) : G ⧸ stabilizer G v) =
      (u : G ⧸ stabilizer G v)
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hσq, smul_inv_smul]

end OneOrbitType

end Lie

/-! ### Bundles with fiber `G/H` and structure group `N(H)/H` -/

section Converse

variable {G : Type*} [Group G] {H : Subgroup G}

/-- Right translation by `N(H)/H` commutes with left translation by `G` on `G/H`. -/
theorem rightTranslate_smul_comm (g : G) (q : G ⧸ H) (k : NormalizerQuotient H) :
    rightTranslate k (g • q) = g • rightTranslate k q := by
  have e : ∀ q : G ⧸ H, rightTranslate k q = k⁻¹ • q := fun q => by
    rw [smul_eq_rightTranslate, inv_inv]
  rw [e, e]
  exact (smul_comm g k⁻¹ q).symm

variable [TopologicalSpace G] {X B : Type*} [TopologicalSpace X]
  [TopologicalSpace B] {p : X → B} {Φ : Set (BundleChart (G ⧸ H) p)}
  (hΦ : IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) => rightTranslate k q) p Φ)
include hΦ

/-- The action of `G` on the total space of a bundle with fiber `G/H` and structure group
`N(H)/H`, from left translation on `G/H` (Theorem II.1.1). -/
abbrev IsStructureBundle.cosetMulAction : MulAction G X :=
  hΦ.mulAction (G := G) fun g q k => rightTranslate_smul_comm g q k

/-- The charts are equivariant for `cosetMulAction`. -/
theorem IsStructureBundle.cosetMulAction_chart {φ : BundleChart (G ⧸ H) p} (hφ : φ ∈ Φ) (g : G)
    (q : G ⧸ H) (u : φ.base) :
    letI := hΦ.cosetMulAction
    φ (g • q, u) = g • φ (q, u) :=
  (hΦ.chartSMul_chart (fun g q k => rightTranslate_smul_comm g q k) hφ g q u).symm

/-- **Bundles with fiber `G/H` come from actions** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.5.8, converse (p. 88)). For a bundle with fiber `G/H` and
structure group `N(H)/H`, all orbits of the action of Theorem II.1.1 have type `G/H`. -/
theorem IsStructureBundle.isOrbitOfType_cosetMulAction (x : X) :
    letI := hΦ.cosetMulAction
    IsOrbitOfType (orbit G x) H := by
  let _ : MulAction G X := hΦ.cosetMulAction
  obtain ⟨φ, hφ, hx⟩ := hΦ.exists_mem (p x)
  obtain ⟨z, rfl⟩ := φ.exists_apply_eq x hx
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective z.1
  refine ⟨φ z, rfl, g₀, ?_⟩
  have hst : stabilizer G z.1 = H.map (MulAut.conj g₀).toMonoidHom := by
    rw [← hg₀, show ((g₀ : G) : G ⧸ H) = g₀ • ((1 : G) : G ⧸ H) by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one],
      stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  rw [← hst]
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Prod.mk.eta (p := z),
    ← hΦ.cosetMulAction_chart hφ]
  exact ⟨fun h => congrArg Prod.fst (φ.apply_injective h), fun h => by simp only [h]⟩

/-- For a bundle with fiber `G/H` and structure group `N(H)/H`, the projection induces a
homeomorphism `X / G ≅ B` for the action of Theorem II.1.1 (Theorem II.5.8, converse). -/
def IsStructureBundle.cosetOrbitHomeomorph :
    letI := hΦ.cosetMulAction
    orbitRel.Quotient G X ≃ₜ B :=
  letI := hΦ.cosetMulAction
  orbitHomeomorphOfIsQuotientMap hΦ.isOpenQuotientMap.isQuotientMap hΦ.proj_chartSMul
    fun _ _ hxy => hΦ.exists_chartSMul_eq (fun g q k => rightTranslate_smul_comm g q k)
      (fun q q' => exists_smul_eq G q q') hxy

theorem IsStructureBundle.cosetOrbitHomeomorph_mk (x : X) :
    letI := hΦ.cosetMulAction
    hΦ.cosetOrbitHomeomorph (Quotient.mk _ x) = p x :=
  rfl

end Converse

/-! ### The principal bundle `G → G/N` and the bundle `G ×_N A → G/N` -/

section Coset

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}

variable (N) in
/-- The charts `φ : N × U ≅ q⁻¹(U)` of `q : G → G/N` with `φ(m n, u) = φ(n, u) m⁻¹`: the action
of Corollary II.1.2 is `n · g = g n⁻¹`. -/
def cosetCharts : Set (BundleChart N (QuotientGroup.mk : G → G ⧸ N)) :=
  {φ | ∀ (m n : N) (u : φ.base), φ (m * n, u) = φ (n, u) * ((m⁻¹ : N) : G)}

/-- The chart `(n, u) ↦ σ(u) n⁻¹` of `G → G/N` defined by a local cross section `σ : U → G`. -/
def cosetChart (U : Set (G ⧸ N)) (hU : IsOpen U) (σ : U → G) (hσ : Continuous σ)
    (hσq : ∀ u, (σ u : G ⧸ N) = u) : BundleChart N (QuotientGroup.mk : G → G ⧸ N) where
  base := U
  isOpen_base := hU
  toHomeomorph :=
    have hmem : ∀ z : N × U, ((σ z.2 * ((z.1⁻¹ : N) : G) : G) : G ⧸ N) ∈ U := fun z => by
      rw [QuotientGroup.mk_mul_of_mem _ (z.1⁻¹).2, hσq]; exact z.2.2
    have hq : ∀ g : (QuotientGroup.mk : G → G ⧸ N) ⁻¹' U,
        (g : G)⁻¹ * σ ⟨(g : G), g.2⟩ ∈ N := fun g => by
      rw [← QuotientGroup.eq, hσq]
    have hc : Continuous fun g : (QuotientGroup.mk : G → G ⧸ N) ⁻¹' U =>
        σ ⟨((g : G) : G ⧸ N), g.2⟩ :=
      hσ.comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
    { toFun := fun z => ⟨σ z.2 * ((z.1⁻¹ : N) : G), hmem z⟩
      invFun := fun g => (⟨(g : G)⁻¹ * σ ⟨(g : G), g.2⟩, hq g⟩, ⟨(g : G), g.2⟩)
      left_inv := fun z => by
        have h2 : (⟨((σ z.2 * ((z.1⁻¹ : N) : G) : G) : G ⧸ N), hmem z⟩ : U) = z.2 := by
          apply Subtype.ext
          show ((σ z.2 * ((z.1⁻¹ : N) : G) : G) : G ⧸ N) = (z.2 : G ⧸ N)
          rw [QuotientGroup.mk_mul_of_mem _ (z.1⁻¹).2, hσq]
        ext
        · show (σ z.2 * ((z.1⁻¹ : N) : G))⁻¹ * σ ⟨_, hmem z⟩ = (z.1 : G)
          rw [h2, mul_inv_rev, inv_mul_cancel_right, InvMemClass.coe_inv, inv_inv]
        · exact congrArg Subtype.val h2
      right_inv := fun g => by
        ext
        simp only [InvMemClass.coe_inv, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      continuous_toFun := (hσ.comp continuous_snd).mul
          (continuous_subtype_val.comp (continuous_fst.inv)) |>.subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.inv.mul hc).subtype_mk _).prodMk
          ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _) }
  proj_toHomeomorph z := by
    show ((σ z.2 * ((z.1⁻¹ : N) : G) : G) : G ⧸ N) = z.2
    rw [QuotientGroup.mk_mul_of_mem _ (z.1⁻¹).2, hσq]

theorem cosetChart_mem (U : Set (G ⧸ N)) (hU : IsOpen U) (σ : U → G) (hσ : Continuous σ)
    (hσq : ∀ u, (σ u : G ⧸ N) = u) : cosetChart U hU σ hσ hσq ∈ cosetCharts N := by
  intro m n u
  show σ u * (((m * n)⁻¹ : N) : G) = σ u * ((n⁻¹ : N) : G) * ((m⁻¹ : N) : G)
  simp only [mul_inv_rev, Subgroup.coe_mul, mul_assoc]

omit [IsTopologicalGroup G] in
theorem cosetCharts_apply_one {φ : BundleChart N (QuotientGroup.mk : G → G ⧸ N)}
    (hφ : φ ∈ cosetCharts N) (n : N) (u : φ.base) : φ (n, u) = φ (1, u) * ((n⁻¹ : N) : G) := by
  simpa using hφ n 1 u

/-- If `G → G/N` has local cross sections, the charts `(n, u) ↦ σ(u) n⁻¹` make it a principal
`N`-bundle. -/
theorem isPrincipalBundle_cosetCharts (hsec : ∀ q : G ⧸ N, ∃ U : Set (G ⧸ N), IsOpen U ∧ q ∈ U ∧
      ∃ σ : U → G, Continuous σ ∧ ∀ u, (σ u : G ⧸ N) = u) :
    IsPrincipalBundle (QuotientGroup.mk : G → G ⧸ N) (cosetCharts N) where
  continuous_proj := QuotientGroup.continuous_mk
  exists_mem q := by
    obtain ⟨U, hU, hq, σ, hσ, hσq⟩ := hsec q
    exact ⟨_, cosetChart_mem U hU σ hσ hσq, hq⟩
  restrict_mem φ hφ V hV hVU := fun m n u => hφ m n _
  exists_transition φ hφ ψ hψ hb := by
    have hm : ∀ u : ψ.base, ((ψ (1, u) : G) : G ⧸ N) ∈ φ.base := fun u => by
      rw [ψ.proj_apply]; exact hb.ge u.2
    refine ⟨⟨fun u => (φ.inv _ (hm u)).1, ?_⟩, fun k u => ?_⟩
    · exact continuous_fst.comp (φ.continuous_inv.comp
        (f := fun u : ψ.base => (⟨ψ (1, u), hm u⟩ : ↥((QuotientGroup.mk : G → G ⧸ N) ⁻¹' φ.base)))
        ((ψ.continuous_apply.comp (continuous_const.prodMk continuous_id)).subtype_mk _))
    · have h2 : (φ.inv _ (hm u)).2 = inclusion hb.ge u := by
        ext; rw [φ.coe_inv_snd, ψ.proj_apply]
      show ψ (k, u) = φ (k * (φ.inv _ (hm u)).1, inclusion hb.ge u)
      rw [cosetCharts_apply_one hψ, hφ, ← h2, Prod.mk.eta, φ.apply_inv]

section Twisted

variable (A : Type*) [TopologicalSpace A] [MulAction N A]

variable (N) in
/-- The projection `G ×_N A → G/N`, `[g, a] ↦ g N`. -/
def twistedProj : TwistedProduct N A → G ⧸ N :=
  TwistedProduct.lift (fun g _ => (g : G ⧸ N)) fun g h _ => QuotientGroup.mk_mul_of_mem g h.2

omit [IsTopologicalGroup G] [TopologicalSpace A] [TopologicalSpace G] in
theorem twistedProj_mk (g : G) (a : A) :
    twistedProj N A (TwistedProduct.mk g a) = (g : G ⧸ N) :=
  TwistedProduct.lift_mk _ _ g a

theorem continuous_twistedProj : Continuous (twistedProj N A) :=
  TwistedProduct.continuous_lift (QuotientGroup.continuous_mk.comp continuous_fst)

variable [ContinuousSMul N A]

/-- The homeomorphism `A × U ≅ π⁻¹(U)`, `(a, u) ↦ [φ(e, u), a]`, for a chart `φ` of `G → G/N`
in `cosetCharts N`. -/
def twistedChartHomeomorph (φ : BundleChart N (QuotientGroup.mk : G → G ⧸ N))
    (hφ : φ ∈ cosetCharts N) : A × φ.base ≃ₜ twistedProj N A ⁻¹' φ.base := by
  have hU : IsOpen (twistedProj N A ⁻¹' φ.base) :=
    φ.isOpen_base.preimage (continuous_twistedProj A)
  have hq := (TwistedProduct.isOpenQuotientMap_mk' (H := N) (A := A)).isQuotientMap
    |>.restrictPreimage_isOpen hU
  have hmem : ∀ w : ↥(TwistedProduct.mk' ⁻¹' (twistedProj N A ⁻¹' φ.base)),
      (((w : G × A).1 : G) : G ⧸ N) ∈ φ.base := fun w => by
    have := w.2
    simp only [mem_preimage] at this
    rwa [TwistedProduct.mk', twistedProj_mk] at this
  have ha : ∀ z : A × φ.base,
      TwistedProduct.mk (φ (1, z.2)) z.1 ∈ twistedProj N A ⁻¹' φ.base := fun z => by
    rw [mem_preimage, twistedProj_mk, φ.proj_apply]; exact z.2.2
  refine homeomorphOfIsQuotientMap hq
    (a := fun z : A × φ.base => ⟨TwistedProduct.mk (φ (1, z.2)) z.1, ha z⟩)
    ((TwistedProduct.continuous_mk'.comp ((φ.continuous_apply.comp
      (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)).subtype_mk ha)
    (b := fun w => ((φ.inv _ (hmem w)).1⁻¹ • (w : G × A).2, (φ.inv _ (hmem w)).2))
    ?_ ?_ ?_ ?_
  · have hc : Continuous fun w : ↥(TwistedProduct.mk' ⁻¹' (twistedProj N A ⁻¹' φ.base)) =>
        φ.inv _ (hmem w) :=
      φ.continuous_inv.comp (f := fun w : ↥(TwistedProduct.mk' ⁻¹' (twistedProj N A ⁻¹' φ.base))
        => (⟨(w : G × A).1, hmem w⟩ : ↥((QuotientGroup.mk : G → G ⧸ N) ⁻¹' φ.base)))
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    exact ((continuous_fst.comp hc).inv.smul (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp hc)
  · rintro ⟨⟨g, a⟩, hw⟩ ⟨⟨g', a'⟩, hw'⟩ hww
    have hww' : TwistedProduct.mk g a = (TwistedProduct.mk g' a' : TwistedProduct N A) :=
      congrArg Subtype.val hww
    obtain ⟨h, rfl, rfl⟩ := TwistedProduct.mk_eq_mk_iff.mp hww'
    obtain ⟨z, rfl⟩ := φ.exists_apply_eq g (hmem ⟨⟨g, h • a'⟩, hw⟩)
    have hgz : φ z * (h : G) = φ (h⁻¹ * z.1, z.2) := by
      rw [hφ, inv_inv]
    simp only [hgz, BundleChart.inv_apply, Prod.mk.injEq, and_true]
    rw [mul_inv_rev, inv_inv, mul_smul]
  · rintro ⟨⟨g, a⟩, hw⟩
    apply Subtype.ext
    have hg := φ.apply_inv g (hmem ⟨⟨g, a⟩, hw⟩)
    show TwistedProduct.mk _ _ = TwistedProduct.mk g a
    rw [← TwistedProduct.mk_mul_smul, ← cosetCharts_apply_one hφ, Prod.mk.eta, hg]
  · rintro ⟨a, u⟩
    have hw : TwistedProduct.mk' (φ (1, u), a) ∈ twistedProj N A ⁻¹' φ.base := ha (a, u)
    refine ⟨⟨(φ (1, u), a), hw⟩, ?_, rfl⟩
    show ((φ.inv (φ (1, u)) _).1⁻¹ • a, (φ.inv (φ (1, u)) _).2) = (a, u)
    rw [φ.inv_apply, inv_one, one_smul]

theorem twistedChartHomeomorph_apply (φ : BundleChart N (QuotientGroup.mk : G → G ⧸ N))
    (hφ : φ ∈ cosetCharts N) (z : A × φ.base) :
    (twistedChartHomeomorph A φ hφ z : TwistedProduct N A) = TwistedProduct.mk (φ (1, z.2)) z.1 :=
  rfl

/-- The chart `(a, u) ↦ [φ(e, u), a]` of `G ×_N A → G/N`. -/
def twistedChart (φ : BundleChart N (QuotientGroup.mk : G → G ⧸ N)) (hφ : φ ∈ cosetCharts N) :
    BundleChart A (twistedProj N A) where
  base := φ.base
  isOpen_base := φ.isOpen_base
  toHomeomorph := twistedChartHomeomorph A φ hφ
  proj_toHomeomorph z := by
    rw [twistedChartHomeomorph_apply, twistedProj_mk, φ.proj_apply]

omit [IsTopologicalGroup G] [ContinuousSMul N A] in
variable (N) in
/-- The charts of `G ×_N A → G/N` associated with the charts `cosetCharts N` of `G → G/N`, and
their restrictions. -/
def twistedCharts : Set (BundleChart A (twistedProj N A)) :=
  {ψ | ∃ φ ∈ cosetCharts N, ∃ hb : ψ.base ⊆ φ.base,
    ∀ (a : A) (u : ψ.base), ψ (a, u) = TwistedProduct.mk (φ (1, inclusion hb u)) a}

/-- If `G → G/N` has local cross sections, then `G ×_N A → G/N` is a bundle with fiber `A` and
structure group `N` (acting on the right by `a n = n⁻¹ a`): it is the bundle associated with the
principal bundle `G → G/N`, with charts `(a, u) ↦ [φ(e, u), a]` (Theorem II.2.4 of Bredon,
*Introduction to Compact Transformation Groups*, in the notation `G ×_N A` of Section II.3). -/
theorem isStructureBundle_twistedCharts (hsec : ∀ q : G ⧸ N, ∃ U : Set (G ⧸ N), IsOpen U ∧
      q ∈ U ∧ ∃ σ : U → G, Continuous σ ∧ ∀ u, (σ u : G ⧸ N) = u) :
    IsStructureBundle (fun (a : A) (n : N) => n⁻¹ • a) (twistedProj N A) (twistedCharts N A) where
  continuous_proj := continuous_twistedProj A
  exists_mem q := by
    obtain ⟨φ, hφ, hq⟩ := (isPrincipalBundle_cosetCharts hsec).exists_mem q
    exact ⟨twistedChart A φ hφ, ⟨φ, hφ, subset_rfl, fun _ _ => rfl⟩, hq⟩
  restrict_mem := by
    rintro ψ ⟨φ, hφ, hb, hψ⟩ V hV hVU
    exact ⟨φ, hφ, hVU.trans hb, fun a u => hψ a ⟨u, hVU u.2⟩⟩
  exists_transition := by
    rintro ψ₁ ⟨φ₁, hφ₁, hb₁, hψ₁⟩ ψ₂ ⟨φ₂, hφ₂, hb₂, hψ₂⟩ hbase
    have h₁ : ψ₂.base ⊆ φ₁.base := hbase.ge.trans hb₁
    have hm : ∀ u : ψ₂.base, ((φ₂ (1, inclusion hb₂ u) : G) : G ⧸ N) ∈ φ₁.base := fun u => by
      rw [φ₂.proj_apply]; exact h₁ u.2
    refine ⟨⟨fun u => (φ₁.inv _ (hm u)).1, ?_⟩, fun a u => ?_⟩
    · exact continuous_fst.comp (φ₁.continuous_inv.comp
        (f := fun u : ψ₂.base =>
          (⟨φ₂ (1, inclusion hb₂ u), hm u⟩ : ↥((QuotientGroup.mk : G → G ⧸ N) ⁻¹' φ₁.base)))
        ((φ₂.continuous_apply.comp (continuous_const.prodMk (continuous_inclusion hb₂))).subtype_mk
          _))
    · have h2 : (φ₁.inv _ (hm u)).2 = inclusion h₁ u := by
        ext; rw [φ₁.coe_inv_snd, φ₂.proj_apply]
      have h3 : φ₂ (1, inclusion hb₂ u) =
          φ₁ (1, inclusion h₁ u) * (((φ₁.inv _ (hm u)).1⁻¹ : N) : G) := by
        rw [← h2, ← cosetCharts_apply_one hφ₁, Prod.mk.eta, φ₁.apply_inv]
      show ψ₂ (a, u) = ψ₁ (((φ₁.inv _ (hm u)).1)⁻¹ • a, inclusion hbase.ge u)
      generalize (φ₁.inv _ (hm u)).1 = k at h3 ⊢
      rw [hψ₂, hψ₁, h3, TwistedProduct.mk_mul_smul]

end Twisted

end Coset

end TopComb
