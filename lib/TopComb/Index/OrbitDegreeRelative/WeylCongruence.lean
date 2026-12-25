module

public import TopComb.EquivariantHopf.ExtensionClasses.FixedCharts
public import TopComb.Index.OrbitDegreeCompact.WeylAction
public import TopComb.Index.OrbitDegreeCorollaries.LocalDegreeCongruence
public import TopComb.Index.OrbitDegreeRelative.HomotopyExtension

/-!
# Congruences modulo the order of a Weyl group

Let a compact Lie group `Q` act orthogonally on `E` and `V`, and let `H` be a closed subgroup whose
Weyl group `W(H) = N(H) / H` in `Q` is finite. Let `F` and `F'` be `Q`-equivariant maps from `E` to
`V` which vanish only at the origin and agree on a closed invariant set `A`. Suppose that each
nonzero vector of `E^H` outside `A` has the isotropy group `H` or an isotropy group `L` with
`dim E^L < dim V^L`. Then the local degrees of the restrictions of `F` and `F'` to `E^H` are
congruent modulo the order of `W(H)`.

* `TopComb.OrbitDegree.localDegree_modEq_card_weyl`: this congruence.

The subgroup `H` is not assumed to be normal in `Q`. The maps are first compared on the orbits of
the vectors of `E^H` with larger isotropy groups, where they are `Q`-equivariantly homotopic by
`TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt_compact`. The group `W(H)` acts
freely on the remaining vectors of the unit sphere of `E^H`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace unitInterval

namespace TopComb.OrbitDegree

open EquivHopf OrbitDegreeCompact

/-- The representation on `W'` which corresponds to a representation on `W` under a linear
isometry. -/
def conjRep {Γ W W' : Type*} [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : W' ≃ₗᵢ[ℝ] W) (θ : Γ →* (W ≃ₗᵢ[ℝ] W)) :
    Γ →* (W' ≃ₗᵢ[ℝ] W') where
  toFun g := (e.trans (θ g)).trans e.symm
  map_one' := LinearIsometryEquiv.ext fun w => by
    change e.symm (θ 1 (e w)) = w
    rw [map_one]
    exact e.symm_apply_apply w
  map_mul' g h := LinearIsometryEquiv.ext fun w => by
    change e.symm (θ (g * h) (e w)) = e.symm (θ g (e (e.symm (θ h (e w)))))
    rw [e.apply_symm_apply, map_mul]
    rfl

theorem apply_conjRep {Γ W W' : Type*} [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : W' ≃ₗᵢ[ℝ] W) (θ : Γ →* (W ≃ₗᵢ[ℝ] W))
    (g : Γ) (w : W') : e (conjRep e θ g w) = θ g (e w) :=
  e.apply_symm_apply _

variable {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q]
  (hQ : TopologicalGroup.IsFiniteDimRealLieGroup Q) {E V E₁ V₁ : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {m : ℕ} [hE : Fact (finrank ℝ E₁ = m + 1 + 1)] [hV : Fact (finrank ℝ V₁ = m + 1 + 1)]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ChartedSpace X E₁]
  (o : HomologicalOrientation E₁ X (m + 1 + 1)) (hX : finrank ℝ X = m + 1 + 1)
  (oV : HomologicalOrientation V₁ V₁ (m + 1 + 1))

include hQ

/-- **Congruence of the local degrees modulo the order of the Weyl group.** Let `F` and `F'` be
equivariant maps between two orthogonal representations `E` and `V` of a compact Lie group `Q` which
vanish only at the origin and agree on a closed invariant set `A`. Let `H` be a closed subgroup with
a finite Weyl group, and let each nonzero vector of `E^H` outside `A` have the isotropy group `H` or
an isotropy group `L` with `dim E^L < dim V^L`. The local degrees of the restrictions
`E^H → V^H` of `F` and `F'` are congruent modulo `|W(H)|`. The spaces `E^H` and `V^H` are given by
linear isometries `e : E₁ ≃ E^H` and `e' : V₁ ≃ V^H`. -/
theorem localDegree_modEq_card_weyl (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V))
    (hθ : Continuous fun p : Q × E => θ p.1 p.2) (hη : Continuous fun p : Q × V => η p.1 p.2)
    {H : Subgroup Q} (hH : IsClosed (H : Set Q)) [Finite (NormalizerQuotient H)] {A : Set E}
    (hA : IsClosed A) (hAi : ∀ g, ∀ x ∈ A, θ g x ∈ A)
    (hd : ∀ x ∈ fixedVec θ H, x ≠ 0 → x ∉ A → ∀ L : Subgroup Q, (∀ g, g ∈ L ↔ θ g x = x) →
      L = H ∨ finrank ℝ (fixedVec θ L) < finrank ℝ (fixedVec η L)) {F F' : C(E, V)}
    (hF : ∀ g x, F (θ g x) = η g (F x)) (hF' : ∀ g x, F' (θ g x) = η g (F' x))
    (h : ∀ x, F x = 0 → x = 0) (h' : ∀ x, F' x = 0 → x = 0) (he : ∀ x ∈ A, F x = F' x)
    (e : E₁ ≃ₗᵢ[ℝ] fixedVec θ H) (e' : V₁ ≃ₗᵢ[ℝ] fixedVec η H) {F₁ F₁' : C(E₁, V₁)}
    (h₁ : ∀ x, (e' (F₁ x) : V) = F (e x)) (h₁' : ∀ x, (e' (F₁' x) : V) = F' (e x))
    (h₀ : F₁ 0 = 0) (h₀' : F₁' 0 = 0) :
    o.localDegree oV hX F₁ 0 ≡ o.localDegree oV hX F₁' 0
      [ZMOD (Nat.card (NormalizerQuotient H) : ℤ)] := by
  have := hQ.isTopologicalGroup
  have : FiniteFixedOrbits Q := .of_isFiniteDimRealLieGroup hQ
  let _ := sphereAction θ
  let _ := sphereAction η
  have := continuousSMul_sphereAction hθ
  have := continuousSMul_sphereAction hη
  have hz₁ {f : C(E, V)} (hf : ∀ x, f x = 0 → x = 0) {f₁ : C(E₁, V₁)}
      (hf₁ : ∀ x, (e' (f₁ x) : V) = f (e x)) (x : E₁) (hx : f₁ x = 0) : x = 0 := by
    have h₂ := hf₁ x
    rw [hx, map_zero] at h₂
    exact e.map_eq_zero_iff.mp (Subtype.ext (hf _ h₂.symm))
  have hz := hz₁ h h₁
  have hz' := hz₁ h' h₁'
  -- the unit spheres
  let S := sphere (0 : E) 1
  let S₁ := sphere (0 : E₁) 1
  let φ := unitMap F h
  let ψ := unitMap F' h'
  have hφ (g : Q) (x : S) : φ (g • x) = g • φ x :=
    Subtype.ext (unitMap_equivariant θ η hF h g x _ rfl)
  have hψ (g : Q) (x : S) : ψ (g • x) = g • ψ x :=
    Subtype.ext (unitMap_equivariant θ η hF' h' g x _ rfl)
  let j : C(S₁, S) := ⟨fun x => ⟨(e x : E), by
    rw [mem_sphere_zero_iff_norm]
    exact (e.norm_map x).trans (mem_sphere_zero_iff_norm.mp x.2)⟩, by fun_prop⟩
  have hjH (x : S₁) : j x ∈ fixedPoints H S := fun k => Subtype.ext ((e x).2 k k.2)
  have hunit {f : C(E, V)} (hf : ∀ x, f x = 0 → x = 0) {f₁ : C(E₁, V₁)}
      (hf₁ : ∀ x, (e' (f₁ x) : V) = f (e x)) (x : S₁) :
      (e' (unitMap f₁ (hz₁ hf hf₁) x) : V) = unitMap f hf (j x) := by
    have h₂ : ‖f₁ x‖ = ‖f (j x)‖ :=
      (e'.norm_map (f₁ x)).symm.trans (congrArg norm (hf₁ x))
    rw [coe_unitMap, coe_unitMap, map_smul, Submodule.coe_smul, hf₁, h₂]
    rfl
  -- the closed invariant set
  let A' : Set S := {x | (x : E) ∈ A}
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hAi' (g : Q) (x : S) (hx : x ∈ A') : g • x ∈ A' := hAi g x hx
  let P : Set S := fixedAbove H S
  have hP : IsCompact P := by
    have h₂ := (isLocallySmooth_sphereAction hQ hθ).isClosed_fixedAbove hH
    have h₃ : IsClosed (fixedPoints H S) := isClosed_fixedPoints_of_subgroup (X := S) H
    have h₄ := h₃.isClosedEmbedding_subtypeVal.isClosedMap _ h₂
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr fun x (hx : x ∈ fixedAbove H S) => hx.1]
      at h₄
    exact h₄.isCompact
  let N : Set S := A' ∪ (fun p : Q × S => p.1 • p.2) '' (univ ×ˢ P)
  have hN : IsClosed N := hA'.union ((isCompact_univ.prod hP).image continuous_smul).isClosed
  have hNi (g : Q) (x : S) (hx : x ∈ N) : g • x ∈ N := by
    refine hx.imp (hAi' g x) ?_
    rintro ⟨⟨k, y⟩, ⟨-, hy⟩, rfl⟩
    exact ⟨(g * k, y), ⟨trivial, hy⟩, mul_smul g k y⟩
  have hst (x : S) (g : Q) := mem_stabilizer_sphereAction θ x g
  obtain ⟨Θ, Θe, Θ0, Θ1⟩ := exists_equivariant_homotopy_of_finrank_lt_compact hQ θ η hθ hη hN hNi
    hA' hAi' (by
      rintro _ hx hxA
      obtain ⟨⟨k, y⟩, ⟨-, hy⟩, rfl⟩ := hx.resolve_left hxA
      change finrank ℝ (fixedVec θ (stabilizer Q (k • y))) <
        finrank ℝ (fixedVec η (stabilizer Q (k • y)))
      rw [stabilizer_smul_eq_stabilizer_map_conj, finrank_fixedVec_map_conj,
        finrank_fixedVec_map_conj]
      refine (hd y (fun g hg => congrArg Subtype.val (hy.1 ⟨g, hg⟩)) (ne_zero_of_mem_unit_sphere y)
        (fun h => hxA (hAi' k y h)) _ (hst y)).resolve_left hy.2) φ ψ hφ hψ
    fun x hx => Subtype.ext (by rw [coe_unitMap, coe_unitMap, he x hx])
  -- the action of the Weyl group
  let θ₁ := conjRep e (weylIsometry H θ)
  let η₁ := conjRep e' (weylIsometry H η)
  let _ := sphereAction θ₁
  let _ := sphereAction η₁
  have := continuousConstSMul_sphereAction θ₁
  have := continuousConstSMul_sphereAction η₁
  have hjw (n : Subgroup.normalizer (H : Set Q)) (x : S₁) :
      j ((n : NormalizerQuotient H) • x) = (n : Q) • j x := by
    refine Subtype.ext ?_
    exact congrArg (fun v : fixedVec θ H => (v : E)) (apply_conjRep e (weylIsometry H θ) n x)
  have hequiv {f : C(E, V)} (hf : ∀ x, f x = 0 → x = 0) (hfe : ∀ g x, f (θ g x) = η g (f x))
      {f₁ : C(E₁, V₁)} (hf₁ : ∀ x, (e' (f₁ x) : V) = f (e x)) (γ : NormalizerQuotient H)
      (x : S₁) : unitMap f₁ (hz₁ hf hf₁) (γ • x) = γ • unitMap f₁ (hz₁ hf hf₁) x := by
    refine Subtype.ext (unitMap_equivariant θ₁ η₁ (fun γ y => e'.injective (Subtype.ext ?_))
      (hz₁ hf hf₁) γ x _ rfl)
    induction γ using QuotientGroup.induction_on with | H n =>
    refine (hf₁ _).trans ((congrArg f (congrArg (fun v : fixedVec θ H => (v : E))
      (apply_conjRep e (weylIsometry H θ) n y))).trans ?_)
    refine Eq.trans ?_ (congrArg (fun v : fixedVec η H => (v : V))
      (apply_conjRep e' (weylIsometry H η) n (f₁ y))).symm
    change f (θ n (e y)) = η n (e' (f₁ y))
    rw [hfe, hf₁]
  let N₁ : Set S₁ := j ⁻¹' N
  have hN₁ : IsClosed N₁ := hN.preimage j.continuous
  have hNi₁ (γ : NormalizerQuotient H) (x : S₁) (hx : x ∈ N₁) : γ • x ∈ N₁ := by
    induction γ using QuotientGroup.induction_on with | H n =>
    change j _ ∈ N
    rw [hjw]
    exact hNi _ _ hx
  let jN : C(N₁ × I, N × I) := ⟨fun p => (⟨j p.1, p.1.2⟩, p.2), by fun_prop⟩
  have hfix (p : N₁ × I) : ((Θ (jN p) : sphere (0 : V) 1) : V) ∈ fixedVec η H := fun g hg => by
    have h₂ := Θe g ⟨j p.1, p.1.2⟩ p.2
    have h₃ : (⟨g • j p.1, hNi g _ p.1.2⟩ : N) = ⟨j p.1, p.1.2⟩ :=
      Subtype.ext (hjH p.1 ⟨g, hg⟩)
    rw [h₃] at h₂
    exact (congrArg Subtype.val h₂).symm
  let Θ₁ : C(N₁ × I, sphere (0 : V₁) 1) := ⟨fun p => ⟨e'.symm ⟨_, hfix p⟩, by
    rw [mem_sphere_zero_iff_norm, e'.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp (Θ (jN p)).2⟩, by fun_prop⟩
  have hΘ₁ (p : N₁ × I) : (e' (Θ₁ p) : V) = Θ (jN p) :=
    congrArg Subtype.val (e'.apply_symm_apply _)
  have hinj {v w : sphere (0 : V₁) 1} (h : (e' v : V) = e' w) : v = w :=
    Subtype.ext (e'.injective (Subtype.ext h))
  have : ConnectedSpace S₁ := BoundaryDegree.connectedSpace_sphere (m := m)
  obtain ⟨oS, oT, hdeg⟩ := exists_localDegree_eq_degree_unitMap o hX oV
  rw [hdeg F₁ h₀ hz, hdeg F₁' h₀' hz']
  refine degree_modEq_card oS finrank_euclideanSpace_fin oT _ _ (hequiv h hF h₁)
    (hequiv h' hF' h₁') hN₁ hNi₁ Θ₁ (fun γ x t => hinj ?_) (fun x => hinj ?_)
    (fun x => hinj ?_) fun x hx => ?_
  · induction γ using QuotientGroup.induction_on with | H n =>
    rw [hΘ₁]
    have h₂ : (e' ((n : NormalizerQuotient H) • Θ₁ (x, t) : sphere (0 : V₁) 1) : V) =
        η n (Θ (jN (x, t))) := by
      rw [← hΘ₁]
      exact congrArg Subtype.val (apply_conjRep e' (weylIsometry H η) n _)
    rw [h₂]
    have h₃ := congrArg Subtype.val (Θe n ⟨j x, x.2⟩ t)
    refine Eq.trans (congrArg (fun y : N => (Θ (y, t) : V)) (Subtype.ext (hjw n x))) h₃
  · rw [hΘ₁, hunit h h₁]
    exact congrArg Subtype.val (Θ0 ⟨j x, x.2⟩)
  · rw [hΘ₁, hunit h' h₁']
    exact congrArg Subtype.val (Θ1 ⟨j x, x.2⟩)
  · have h₂ : stabilizer Q (j x) = H := by
      by_contra h₃
      exact hx (Or.inr ⟨(1, j x), ⟨trivial, hjH x, h₃⟩, one_smul Q _⟩)
    refine (Subgroup.eq_bot_iff_forall _).mpr fun γ hγ => ?_
    induction γ using QuotientGroup.induction_on with | H n =>
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    have h₃ : (n : Q) ∈ stabilizer Q (j x) := (hjw n x).symm.trans (congrArg j hγ)
    exact h₂.le h₃

end TopComb.OrbitDegree
