module

public import TopComb.BurnsideRingLie.MaximalTorusOrbits
public import TopComb.EquivariantHomotopy.SphereDegreesLie.Congruences
public import TopComb.EquivariantHomotopy.SphereDegreesLie.OrientedCancellation

/-!
# Equivariant maps of degree zero on representation spheres

Let `G` be a compact connected Lie group which is not abelian, `T` a maximal torus and `N = N(T)`.
There is a unitary representation `V` of `G` with `V^G = 0` and a `G`-map `f : S(V) → S(V)` which is
homotopic to a constant map (`TopComb.UnitaryRep.exists_equivariantMap_nullhomotopic`). This is used
for Theorem I.8.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 61.

We take a representation `V` with `V^G = 0` and a vector with isotropy group `N`; note that `N ≠ G`.
By tom Dieck's theorem on the degrees of `G`-maps between representation spheres (*Transformation
Groups*, II (5.17), (5.18)) there is a `G`-map `f` with `d(f^H) = 1 - χ((G/N)^H)` for the closed
subgroups `H` with finite Weyl group (`TopComb.UnitaryRep.exists_fixedDegree_eq_one_sub`). For
`H = T` this is `1 - χ(G/N) = 0`, and `d(f) = ± d(f^T)`.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction TauCeti.Lie
open scoped ContinuousMap Manifold ContDiff

namespace TopComb.UnitaryRep

open BurnsideRing Cech

/-! ### The congruences for self-maps -/

section Congruence

/-- For a representation `V` of a finite group the numbers `n(V - V, C)` count generators:
`∑_C n(V - V, C) z(C) = ∑_g z(⟨g⟩)`. -/
theorem finsum_degreeNumber_self {G : Type*} [Group G] [Finite G] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (z : Subgroup G → ℤ) :
    ∑ᶠ C : Subgroup G, degreeNumber ρ ρ C * z C =
      ((∑ᶠ g : G, z (Subgroup.zpowers g) : ℤ) : ℂ) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := finite_subgroup (G := G)
  let _ := Fintype.ofFinite (Subgroup G)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Int.cast_sum,
    ← Finset.sum_fiberwise Finset.univ (fun g : G => Subgroup.zpowers g)]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (z C : ℂ)) fun g hg => by
    rw [(Finset.mem_filter.1 hg).2], Finset.sum_const, nsmul_eq_mul, degreeNumber_eq,
    ExteriorCharacters.number_self]
  congr 2
  refine Finset.card_bij (fun g _ => (g : G)) (fun g hg => ?_) (fun _ _ _ _ h => Subtype.ext h)
    fun g hg => ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 g.2) ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, (Finset.mem_filter.1 hg).2]
  · have h := (Finset.mem_filter.1 hg).2
    have hgC : g ∈ C := h ▸ Subgroup.mem_zpowers g
    refine ⟨⟨g, hgC⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← Subgroup.orderOf_coe, ← Nat.card_zpowers]
    exact congrArg (fun D : Subgroup G => Nat.card D) h

end Congruence

/-! ### The degree function `1 - χ((G/N)^H)` -/

section Realization

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- The function `H ↦ 1 - χ((G/N)^H)` satisfies the congruences of tom Dieck, II (5.14), for
self-maps of representation spheres. -/
theorem satisfiesCongruence_one_sub (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {N : Subgroup G} (hN : IsClosed (N : Set G)) {H : Subgroup G} (hH : IsClosed (H : Set G))
    [hW : Finite H.WeylGroup] :
    SatisfiesCongruence ρ ρ (fun K => 1 - fixedEulerChar K (G ⧸ N)) H := by
  have := hG.t2Space
  have : IsClosed (N : Set G) := hN
  refine (satisfiesCongruence_iff (fun g K => by rw [fixedEulerChar_conj]) H).2 ?_
  let K : SubgroupSpace G := .mk H hH
  have hK : Finite (NormalizerQuotient K.toSubgroup) := hW
  have := finite_fixedSubMulAction_quotient hG K hK hN
  have h2 := finsum_fixedEulerChar_weylSpan (X := G ⧸ N) K
    (finite_t2Space_fixedOrbitSpace_quotient hG hN K.isClosed).2
  refine ⟨1 - fixedOrbitEulerChar H (G ⧸ N), ?_⟩
  rw [finsum_degreeNumber_self (weylRep ρ H) fun L => 1 - fixedEulerChar (weylPreimage H L) (G ⧸ N),
    finsum_sub_distrib (toFinite _) (toFinite _)]
  have h3 : ∑ᶠ w : H.WeylGroup, fixedEulerChar (weylPreimage H (Subgroup.zpowers w)) (G ⧸ N) =
      Nat.card H.WeylGroup * fixedOrbitEulerChar H (G ⧸ N) := by
    exact Eq.trans (finsum_congr fun w => congrArg (fun L => fixedEulerChar L (G ⧸ N))
      (K.toSubgroup_weylSpan w).symm) h2
  let _ := Fintype.ofFinite H.WeylGroup
  rw [h3, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul]
  push_cast
  ring

/-- **A `G`-map with the degrees `1 - χ((G/N)^H)`**: let `N` be a closed subgroup of the compact Lie
group `G` and let `v ≠ 0` be a vector with isotropy group `N` in a unitary representation `V` of
`G`. Then there is a `G`-map `f : S(V) → S(V)` with `d(f^H) = 1 - χ((G/N)^H)` for all closed
subgroups `H` with finite Weyl group. -/
theorem exists_fixedDegree_eq_one_sub (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) {N : Subgroup G} (hN : IsClosed (N : Set G))
    {v : V} (hv : v ≠ 0) (hvN : ∀ g, ρ g v = v ↔ g ∈ N) :
    ∃ f : EquivariantMap G (Sphere ρ) (Sphere ρ), ∀ H : Subgroup G, IsClosed (H : Set G) →
      Finite (NormalizerQuotient H) → fixedDegree f H = 1 - fixedEulerChar H (G ⧸ N) := by
  have hfix (H : Subgroup G) (g : G) :
      (g : G ⧸ N) ∈ fixedSubMulAction H (G ⧸ N) ↔ ρ g v ∈ fixed ρ H := by
    rw [mem_fixedSubMulAction]
    refine forall₂_congr fun h _ => ?_
    have h1 : h • (g : G ⧸ N) = ((h * g : G) : G ⧸ N) := rfl
    have h2 : ρ h (ρ g v) = ρ (h * g) v := by
      rw [map_mul]
      rfl
    rw [h1, h2, eq_comm, QuotientGroup.eq, ← hvN, map_mul, map_inv]
    exact (ρ g).symm_apply_eq
  refine exists_fixedDegree_eq_of_steps hG hρ hρ (fun _ _ => rfl)
    (z := fun H => 1 - fixedEulerChar H (G ⧸ N))
    (fun g H _ _ => congrArg (1 - ·) (fixedEulerChar_conj (X := G ⧸ N) g H)) (fun H _ _ h0 => ?_)
    (fun H L _ _ _ _ hHL => ?_) fun H hH hW f hf => ?_
  · have h1 : IsEmpty (fixedSubMulAction H (G ⧸ N)) := ⟨fun ⟨q, hq⟩ => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      have h2 := (hfix H g).1 hq
      rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at h2
      exact hv ((ρ g).map_eq_zero_iff.1 h2)⟩
    change 1 - eulerChar (fixedSubMulAction H (G ⧸ N)) ∅ = 1
    rw [eulerChar_of_isEmpty, sub_zero]
  · have h1 : fixedPoints H (G ⧸ N) = fixedPoints L (G ⧸ N) := by
      ext q
      induction q using QuotientGroup.induction_on with | H g => ?_
      have h2 := hfix H g
      rw [hHL, ← hfix L g, mem_fixedSubMulAction, mem_fixedSubMulAction] at h2
      exact ⟨fun h x => h2.1 (fun a ha => h ⟨a, ha⟩) x x.2,
        fun h x => h2.2 (fun a ha => h ⟨a, ha⟩) x x.2⟩
    exact congrArg (1 - ·) (fixedEulerChar_eq_of_fixedPoints_eq h1)
  · have hHc : IsClosed (H : Set G) := by
      obtain ⟨x, rfl⟩ := hH
      have := continuousSMul_sphere hρ
      have := (isGENR_sphere hρ).isENR.metrizableSpace
      exact isClosed_stabilizer_of_continuousSMul x
    have hW' : Finite H.WeylGroup := hW
    refine (satisfiesCongruence_one_sub hG hN hHc).modEq_of_weylPreimage
      (satisfiesCongruence_fixedDegree f H)
      (fun g K => congrArg (1 - ·) (fixedEulerChar_conj (X := G ⧸ N) g K)) (fixedDegree_conj f)
      fun L hL => (hf _ ?_ ?_).symm
    · have : Finite (NormalizerQuotient (SubgroupSpace.mk H hHc).toSubgroup) := hW
      exact SubgroupSpace.isClosed_weylPreimage (.mk H hHc) L
    · exact lt_of_le_of_ne (le_weylPreimage H L) (weylPreimage_ne H hL).symm

/-- **A `G`-map of degree zero**: let `T` be a maximal torus of the compact Lie group `G` and let
`v ≠ 0` be a vector with isotropy group `N(T)` in a unitary representation `V` of `G`. Then there is
a `G`-map `S(V) → S(V)` of degree `0`. -/
theorem exists_degree_eq_zero (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) {T : Subgroup G} (hT : IsMaximalTorus T)
    {v : V} (hv : v ≠ 0) (hvN : ∀ g, ρ g v = v ↔ g ∈ Subgroup.normalizer (T : Set G)) :
    ∃ f : EquivariantMap G (Sphere ρ) (Sphere ρ), degree f = 0 := by
  have := hG.t2Space
  have hTc := hT.isTorus.isClosed
  have hN := Subgroup.isClosed_normalizer hTc
  obtain ⟨f, hf⟩ := exists_fixedDegree_eq_one_sub hG hρ hN hv hvN
  refine ⟨f, ?_⟩
  have hW : Finite (NormalizerQuotient T) :=
    Nat.finite_of_card_ne_zero (relIndex_normalizer_maximalTorus_ne_zero hG hT)
  have h1 := hf T hTc hW
  rw [fixedEulerChar_quotient_eq_eulerChar hG hT.isTorus hN,
    eulerChar_quotient_normalizer_maximalTorus hG hT, sub_self] at h1
  have hρ' (v : V) : Continuous fun g => ρ g v := hρ.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε⟩ := exists_sign_of_isTorusExtension hρ' hρ' (fun _ _ => rfl)
    (IsTorusExtension.of_isTorus hG isTorus_bot.isClosed bot_le hT.isTorus) isTorus_bot.isClosed hTc
  rw [← fixedDegree_bot, hε f, h1, mul_zero]

end Realization

/-! ### Representations without invariant vectors -/

section Representations

/-- The unitary action of `G` on the orthogonal complement of `V^G`. -/
def movingRep {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : G →* ((fixed ρ ⊤)ᗮ ≃ₗᵢ[ℂ] (fixed ρ ⊤)ᗮ) :=
  have h (g : G) (v : (fixed ρ ⊤)ᗮ) : ρ g v ∈ (fixed ρ ⊤)ᗮ := fun u hu => by
    rw [← hu g trivial, (ρ g).inner_map_map]
    exact v.2 u hu
  { toFun := fun g =>
      { toFun := fun v => ⟨ρ g v, h g v⟩
        invFun := fun v => ⟨ρ g⁻¹ v, h g⁻¹ v⟩
        map_add' := fun v w => Subtype.ext (map_add (ρ g) (v : V) w)
        map_smul' := fun c v => Subtype.ext (map_smul (ρ g) c (v : V))
        left_inv := fun v => Subtype.ext (by
          change ρ g⁻¹ (ρ g v) = v
          rw [map_inv]
          exact (ρ g).symm_apply_apply _)
        right_inv := fun v => Subtype.ext (by
          change ρ g (ρ g⁻¹ v) = v
          rw [map_inv]
          exact (ρ g).apply_symm_apply _)
        norm_map' := fun v => (ρ g).norm_map v }
    map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (by
      change ρ 1 (v : V) = v
      rw [map_one]
      rfl)
    map_mul' := fun g g' => LinearIsometryEquiv.ext fun v => Subtype.ext (by
      change ρ (g * g') (v : V) = ρ g (ρ g' v)
      rw [map_mul]
      rfl) }

/-- The action on the orthogonal complement of `V^G` is the restriction of the action on `V`. -/
theorem coe_movingRep {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (v : (fixed ρ ⊤)ᗮ) :
    (movingRep ρ g v : V) = ρ g v := rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Isotropy groups of unitary representations without invariant vectors**: a closed subgroup
`N ≠ G` of a compact Lie group `G` is the isotropy group of a vector in a unitary representation `V`
of `G` with `V^G = 0`. -/
theorem exists_unitaryRep_stabilizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {N : Subgroup G} (hN : IsClosed (N : Set G)) (hNG : N ≠ ⊤) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : FiniteDimensional ℂ V) (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (v : V),
      (Continuous fun p : G × V => ρ p.1 p.2) ∧ (∀ w, (∀ g, ρ g w = w) → w = 0) ∧ v ≠ 0 ∧
        ∀ g, ρ g v = v ↔ g ∈ N := by
  have := hG.t2Space
  obtain ⟨m, ψ, v, hψ, hv⟩ := exists_orthogonalHom_stabilizer_eq hG N hN
  -- the complexification
  let A (g : G) : Matrix (Fin m) (Fin m) ℂ := (ψ g : Matrix (Fin m) (Fin m) ℝ).map Complex.ofRealHom
  have hA (g : G) : A g ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold A
    rw [← Matrix.conjTranspose_map _ (fun z => by simp), ← Matrix.map_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp (ψ g).2,
      Matrix.map_one _ (map_zero _) (map_one _)]
  let U : G →* Matrix.unitaryGroup (Fin m) ℂ :=
    { toFun := fun g => ⟨A g, hA g⟩
      map_one' := Subtype.ext (by
        change A 1 = 1
        unfold A
        rw [map_one, Submonoid.coe_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => Subtype.ext (by
        change A (g * h) = A g * A h
        unfold A
        rw [map_mul, Submonoid.coe_mul, Matrix.map_mul]) }
  let E := EuclideanSpace ℂ (Fin m)
  let ρ : G →* (E ≃ₗᵢ[ℂ] E) := Matrix.UnitaryGroup.toLinearIsometryEquiv.comp U
  have hρ (g : G) (x : E) (i : Fin m) :
      ρ g x i = ∑ j, ((ψ g : Matrix (Fin m) (Fin m) ℝ) i j : ℂ) * x j := by
    change (Matrix.UnitaryGroup.toLinearIsometryEquiv (U g) x) i = _
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  have hρc : Continuous fun p : G × E => ρ p.1 p.2 := by
    have h1 : (fun p : G × E => ρ p.1 p.2) = fun p => WithLp.toLp 2 fun i =>
        ∑ j, ((ψ p.1 : Matrix (Fin m) (Fin m) ℝ) i j : ℂ) * p.2 j :=
      funext fun p => WithLp.ofLp_injective 2 (funext fun i => hρ p.1 p.2 i)
    rw [h1]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine continuous_finsetSum _ fun j _ => (Complex.continuous_ofReal.comp ?_).mul ?_
    · exact ((continuous_subtype_val.comp hψ).matrix_elem i j).comp continuous_fst
    · exact (EuclideanSpace.proj j : E →L[ℂ] ℂ).continuous.comp continuous_snd
  let w : E := WithLp.toLp 2 fun i => (v i : ℂ)
  have hw (g : G) : ρ g w = w ↔ g ∈ N := by
    rw [← SetLike.mem_coe, ← hv, mem_ofPred_eq]
    have h1 (i : Fin m) : ρ g w i =
        (Matrix.toEuclideanLin (ψ g : Matrix (Fin m) (Fin m) ℝ) v i : ℝ) := by
      have h2 : Matrix.toEuclideanLin (ψ g : Matrix (Fin m) (Fin m) ℝ) v i =
          ∑ j, (ψ g : Matrix (Fin m) (Fin m) ℝ) i j * v j := rfl
      rw [hρ, h2, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
    constructor
    · intro h
      ext i
      exact Complex.ofReal_injective ((h1 i).symm.trans (congrArg (fun x : E => x i) h))
    · intro h
      ext i
      rw [h1, h]
  -- the component without invariant vectors
  let F := fixed ρ ⊤
  obtain ⟨a, ha, b, hb, hab⟩ := F.exists_add_mem_mem_orthogonal w
  have hbN (g : G) : ρ g b = b ↔ g ∈ N := by
    rw [← hw, hab, map_add, ha g trivial, add_right_inj]
  refine ⟨Fᗮ, inferInstance, inferInstance, inferInstance, movingRep ρ, ⟨b, hb⟩, ?_, ?_, ?_, ?_⟩
  · exact (hρc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro x hx
    have h1 : (x : E) ∈ F := fun g _ => congrArg Subtype.val (hx g)
    exact Subtype.ext (inner_self_eq_zero.1 (x.2 x h1))
  · intro h0
    refine hNG (eq_top_iff.2 fun g _ => (hbN g).1 ?_)
    rw [show b = 0 from congrArg Subtype.val h0, map_zero]
  · exact fun g => Subtype.ext_iff.trans (hbN g)

end Representations

/-! ### Equivariant maps which are homotopic to a constant -/

section Connected

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] in
/-- A maximal torus of a compact connected Lie group which is not abelian is not normal. -/
theorem normalizer_maximalTorus_ne_top [ConnectedSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hc : ¬ ∀ a b : G, a * b = b * a)
    {T : Subgroup G} (hT : IsMaximalTorus T) : Subgroup.normalizer (T : Set G) ≠ ⊤ := by
  intro h
  have := hG.t2Space
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  have hall (g : G) : g ∈ T := by
    obtain ⟨T', hT', hgT'⟩ := exists_isMaximalTorus_mem (𝓡 d) g
    obtain ⟨c, hcT⟩ := hT'.exists_map_conj_eq (𝓡 d) hT
    have h1 : c * g * c⁻¹ ∈ T := hcT ▸ ⟨g, hgT', rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 (h ▸ Subgroup.mem_top c) g).2 h1
  have hcomm := hT.isTorus.isMulCommutative
  exact hc fun a b => congrArg Subtype.val (hcomm.is_comm.comm (⟨a, hall a⟩ : T) ⟨b, hall b⟩)

/-- **An equivariant self-map of a representation sphere which is homotopic to a constant**: for a
compact connected Lie group `G` which is not abelian there are a unitary representation `V` of `G`
with `V^G = 0` and a map `h : S(V) → S(V)` with `h(g x) = g h(x)` which is homotopic to a constant
map. -/
theorem exists_equivariantMap_nullhomotopic [ConnectedSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : FiniteDimensional ℂ V) (ρ : G →* (V ≃ₗᵢ[ℂ] V))
      (h : C(sphere (0 : V) 1, sphere (0 : V) 1)),
      (Continuous fun p : G × V => ρ p.1 p.2) ∧ (∀ v, (∀ g, ρ g v = v) → v = 0) ∧
        h.Nullhomotopic ∧
        ∀ g (x y : sphere (0 : V) 1), (y : V) = ρ g x → (h y : V) = ρ g (h x) := by
  have := hG.t2Space
  obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG isClosed_univ (K := ⊤)
    isTorus_bot bot_le
  rw [isMaximalTorusOf_top_iff] at hT
  obtain ⟨V, _, _, _, ρ, v, hρ, hV, hv, hvN⟩ := exists_unitaryRep_stabilizer_eq hG
    (Subgroup.isClosed_normalizer hT.isTorus.isClosed) (normalizer_maximalTorus_ne_top hG hc hT)
  obtain ⟨f, hf⟩ := exists_degree_eq_zero hG hρ hT hv hvN
  have hnt : Nontrivial V := ⟨v, 0, hv⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, toSphereMap f, hρ, hV, ?_, ?_⟩
  · refine (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero ?_).2
      ((complexSphereDegree_eq_sphereDegree _).symm.trans hf)
    rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
    have := finrank_pos (R := ℂ) (M := V)
    omega
  · intro g x y hxy
    let x' : Sphere ρ := x
    have h1 : y = g • x' := Subtype.ext hxy
    rw [h1]
    exact congrArg Subtype.val (f.map_smul g x')

end Connected

end TopComb.UnitaryRep
