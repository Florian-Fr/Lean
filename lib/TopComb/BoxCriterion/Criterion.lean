module

public import TopComb.BoxCriterion.SphereClasses

/-!
# Equivariant maps to the sphere of a representation with fixed vectors

Let `G` be a finite elementary abelian `p`-group and `V` an orthogonal representation of `G` of
dimension `N ≥ 2`. Let `T` be a compact `G`-space with the Čech cohomology (coefficients in `𝔽_p`)
of a point in the degrees below `N`. If the space of fixed vectors is zero, there is no equivariant
map `T → S(V)`; this is a theorem of Volovikov. In general there is no equivariant map whose fibres
over the fixed points of `S(V)` have the cohomology of a point in the degrees below `N - 1`. This is
the topological part of the proof of Theorem 3.6 of arXiv:2610.32086.

* `TopComb.BoxCriterion.false_of_acyclic_fibres`: the statement.

Let `E` be a compact free `G`-space that is highly connected. The class `Θ` of `Ȟ^{N-1}(E ×_G S(V))`
in `TopComb.BoxCriterion.exists_class_not_from_base` has an inverse image in `Ȟ^{N-1}(E ×_G T)`, and
this comes from `E/G`. Let `T₀` be the part of `T` over the sphere of the fixed vectors `V₀`. The
map `Ȟ^{N-1}(E ×_G S(V₀)) → Ȟ^{N-1}(E ×_G T₀)` is injective by the theorem of Vietoris and Begle, so
the restriction of `Θ` to `E ×_G S(V₀)` comes from `E/G`, a contradiction.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory Topology MulAction TopComb.Cech Module
open TopComb.BorelCech hiding cohomology
open TopComb.OrbitDegree (fixedVec)

namespace TopComb.BoxCriterion

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {θ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Type} [TopologicalSpace T] [MulAction G T]

/-- The part of a `G`-space over the fixed points of the sphere. -/
def overFixed (φ : C(T, RepSphere θ)) (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) :
    SubMulAction G T where
  carrier := {x | ∀ g : G, g • φ x = φ x}
  smul_mem' g x hx h := by
    change ∀ g : G, g • φ x = φ x at hx
    rw [hφ, hx g, hx h]

/-- The map of the part over the fixed points to the sphere of the fixed vectors. -/
def toFixedSphere (φ : C(T, RepSphere θ)) (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) :
    C(overFixed φ hφ, FixedSphere θ) where
  toFun x := RepSphere.mk (⟨RepSphere.val θ (φ x), fun g _ =>
    congrArg (RepSphere.val θ) (x.2 g)⟩ : fixedVec θ ⊤) (RepSphere.norm_val (φ x))
  continuous_toFun := ((RepSphere.continuous_val.comp
    (φ.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem fixedIncl_toFixedSphere (φ : C(T, RepSphere θ))
    (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) (x : overFixed φ hφ) :
    fixedIncl θ (toFixedSphere φ hφ x) = φ x := RepSphere.val_injective rfl

theorem toFixedSphere_smul (φ : C(T, RepSphere θ))
    (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) (g : G) (x : overFixed φ hφ) :
    toFixedSphere φ hφ (g • x) = g • toFixedSphere φ hφ x := by
  refine RepSphere.val_injective (Subtype.ext ?_)
  change RepSphere.val θ (φ (g • (x : T))) = RepSphere.val θ (φ x)
  rw [hφ, x.2 g]

variable [Finite G] [CompactSpace T] [T2Space T] [ContinuousConstSMul G T] [FiniteDimensional ℝ V]
  {p : ℕ} [Fact p.Prime]

omit [Finite G] [CompactSpace T] [T2Space T] [ContinuousConstSMul G T] [FiniteDimensional ℝ V] in
theorem isClosed_overFixed (φ : C(T, RepSphere θ))
    (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) : IsClosed (overFixed φ hφ : Set T) := by
  have h : (overFixed φ hφ : Set T) = ⋂ g : G, {x | g • φ x = φ x} := by
    ext x
    exact ⟨fun h => mem_iInter.2 h, fun h => mem_iInter.1 h⟩
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (φ.continuous.const_smul g) φ.continuous

omit [Finite G] [T2Space T] [ContinuousConstSMul G T] [FiniteDimensional ℝ V] in
theorem compactSpace_overFixed (φ : C(T, RepSphere θ))
    (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) : CompactSpace (overFixed φ hφ) :=
  isCompact_iff_compactSpace.1 (isClosed_overFixed φ hφ).isCompact

omit [Finite G] [CompactSpace T] [T2Space T] [FiniteDimensional ℝ V] in
theorem continuousConstSMul_overFixed (φ : C(T, RepSphere θ))
    (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) : ContinuousConstSMul G (overFixed φ hφ) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-- **The class on the sphere bundle and equivariant maps.** Let `G` be a finite elementary abelian
`p`-group, `V` an orthogonal representation of `G` of dimension `N ≥ 2`, and `T` a compact Hausdorff
`G`-space with the Čech cohomology of a point in the degrees below `N`. If `V` has nonzero fixed
vectors, there is no equivariant map `φ : T → S(V)` such that, for the part `T₀` of `T` over the
sphere of the fixed vectors `V₀`, the map `Ȟ^{N-1}(E ×_G S(V₀)) → Ȟ^{N-1}(E ×_G T₀)` is injective,
where `E` is the join of `N` copies of `G` and one further copy. If zero is the only fixed vector,
there is no equivariant map. -/
theorem false_of_injective_borelPullback (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1) (hN : 2 ≤ finrank ℝ V) (hT : ∀ n < finrank ℝ V,
      IsIso (pointCohomologyMap T (Smith.fieldCoeff.{0, 0} (ZMod p)) n))
    (φ : C(T, RepSphere θ)) (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x)
    (hinj : 0 < finrank ℝ (fixedVec θ ⊤) → Function.Injective (borelPullback
      (E := FreeJoin G (finrank ℝ V)) (Smith.fieldCoeff.{0, 0} (ZMod p)) (toFixedSphere φ hφ)
        (toFixedSphere_smul φ hφ) (finrank ℝ V - 1))) : False := by
  have hfree : ∀ (g : G) (e : FreeJoin G (finrank ℝ V)), g • e = e → g = 1 :=
    FreeJoin.eq_one_of_smul_eq
  obtain ⟨h₁, h₂⟩ := bijective_basePullback (M := Smith.fieldCoeff.{0, 0} (ZMod p))
    (N := finrank ℝ V) hfree hT
  rcases Nat.eq_zero_or_pos (finrank ℝ (fixedVec θ ⊤)) with h0 | h0
  · obtain ⟨c, hc, hc'⟩ := exists_class_vanishing_on_unitSphere (p := p) hcomm hexp
      (FreeJoin.isENR G (finrank ℝ V)) hfree (FreeJoin.isConnBelow G _) θ fun v hv => by
        have h1 : v ∈ fixedVec θ ⊤ := fun g _ => hv g
        rw [Submodule.finrank_eq_zero.1 h0] at h1
        exact h1
    refine hc (h₂ (by omega) (Eq.trans ?_ (map_zero _).symm))
    rw [← borelPullback_basePullback φ hφ c]
    exact (congrArg _ hc').trans (map_zero _)
  · obtain ⟨t, ht⟩ := exists_class_not_from_base θ hcomm hexp (FreeJoin.isENR G (finrank ℝ V))
      hfree (FreeJoin.isConnBelow G _) h0
    obtain ⟨b, hb⟩ := (h₁ (finrank ℝ V - 1) (by omega)).2 (borelPullback _ φ hφ _ t)
    refine ht ⟨b, ?_⟩
    let ι : C(overFixed φ hφ, T) := ⟨Subtype.val, continuous_subtype_val⟩
    refine hinj h0 ?_
    rw [borelPullback_basePullback, ← borelPullback_basePullback ι (fun _ _ => rfl) b, hb]
    have e₁ := cohomologyMap_apply_comp (M := Smith.fieldCoeff.{0, 0} (ZMod p))
      (borelMap (FreeJoin G (finrank ℝ V)) ι fun _ _ => rfl).continuous
      (borelMap (FreeJoin G (finrank ℝ V)) φ hφ).continuous
      ((borelMap (FreeJoin G (finrank ℝ V)) φ hφ).comp
        (borelMap (FreeJoin G (finrank ℝ V)) ι fun _ _ => rfl)).continuous (fun _ => rfl)
      (empty_subset _) (empty_subset _) (empty_subset _) t
    have e₂ := cohomologyMap_apply_comp (M := Smith.fieldCoeff.{0, 0} (ZMod p))
      (borelMap (FreeJoin G (finrank ℝ V)) (toFixedSphere φ hφ)
        (toFixedSphere_smul φ hφ)).continuous
      (borelMap (FreeJoin G (finrank ℝ V)) (fixedIncl θ) (fixedIncl_smul θ)).continuous
      ((borelMap (FreeJoin G (finrank ℝ V)) φ hφ).comp
        (borelMap (FreeJoin G (finrank ℝ V)) ι fun _ _ => rfl)).continuous (fun y => by
          induction y using Quotient.inductionOn with | h q
          exact congrArg (Quotient.mk _) (Prod.ext rfl (fixedIncl_toFixedSphere φ hφ q.2)))
      (empty_subset _) (empty_subset _) (empty_subset _) t
    exact e₁.trans e₂.symm

omit [Finite G] [CompactSpace T] [T2Space T] [ContinuousConstSMul G T] [FiniteDimensional ℝ V] in
/-- The fibres over the sphere of the fixed vectors. -/
def fibreOverFixedHomeomorph (φ : C(T, RepSphere θ))
    (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x) (z : FixedSphere θ) :
    ↥(φ ⁻¹' {fixedIncl θ z}) ≃ₜ ↥(toFixedSphere φ hφ ⁻¹' {z}) where
  toFun := fun x => ⟨⟨x, fun g => by
      rw [show φ x = fixedIncl θ z from x.2, ← fixedIncl_smul]
      exact congrArg _ (RepSphere.val_injective rfl)⟩,
    RepSphere.val_injective (Subtype.ext (congrArg (RepSphere.val θ) x.2))⟩
  invFun := fun x => ⟨x.1, (fixedIncl_toFixedSphere φ hφ x.1).symm.trans
    (congrArg (fixedIncl θ) x.2)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- **Equivariant maps to the sphere of a representation.** Let `G` be a finite elementary abelian
`p`-group, `V` an orthogonal representation of `G` of dimension `N ≥ 2`, and `T` a compact Hausdorff
`G`-space with the Čech cohomology of a point in the degrees below `N`. There is no equivariant map
`φ : T → S(V)` such that for every fixed point `z` of `S(V)` the fibre `φ⁻¹(z)` has the Čech
cohomology of a point in the degrees below `N - 1`. (Coefficients in `𝔽_p`; the topological part of
the proof of Theorem 3.6 of arXiv:2610.32086.) -/
theorem false_of_acyclic_fibres (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hN : 2 ≤ finrank ℝ V) (hT : ∀ n < finrank ℝ V,
      IsIso (pointCohomologyMap T (Smith.fieldCoeff.{0, 0} (ZMod p)) n))
    (φ : C(T, RepSphere θ)) (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x)
    (hfib : ∀ z : RepSphere θ, (∀ g : G, g • z = z) → ∀ n < finrank ℝ V - 1,
      IsIso (pointCohomologyMap ↥(φ ⁻¹' {z}) (Smith.fieldCoeff.{0, 0} (ZMod p)) n)) : False := by
  refine false_of_injective_borelPullback hcomm hexp hN hT φ hφ fun _ => ?_
  have := compactSpace_overFixed φ hφ
  have := continuousConstSMul_overFixed φ hφ
  refine (bijective_borelPullback_of_fibres (M := Smith.fieldCoeff.{0, 0} (ZMod p))
    (N := finrank ℝ V - 1) FreeJoin.eq_one_of_smul_eq (toFixedSphere φ hφ)
    (toFixedSphere_smul φ hφ) fun z n hn => ?_).2 (by omega)
  exact isIso_pointCohomologyMap_of_homeo _ (fibreOverFixedHomeomorph φ hφ z)
    (hfib (fixedIncl θ z) (fun g => by
      rw [← fixedIncl_smul]; exact congrArg _ (RepSphere.val_injective rfl)) n hn)

end TopComb.BoxCriterion
