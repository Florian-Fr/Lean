module

public import TopComb.TransformationGroups.CodimensionOneSection
public import TopComb.TransformationGroups.LinearCone
public import TopComb.TransformationGroups.StrataHomogeneous
public import TopComb.Manifold.FundamentalClassModTwo
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Noncompact `G`-spaces with orbits of codimension one

Theorem IV.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 205, for a compact Lie group `G` acting locally smoothly on a noncompact, locally
compact, second countable Hausdorff space `X` with connected orbit space of codimension one.

## Main results

* `TopComb.exists_prod_homeomorph_of_forall_isPrincipalOrbit`: if every orbit is principal, of
  type `G/H`, then `X ≅ G/H × ℝ`, with `G` acting trivially on `ℝ`;
* `TopComb.exists_twistedProduct_of_not_isPrincipalOrbit`: otherwise `X ≅ G ×_K V` for the
  isotropy group `K` of a nonprincipal orbit, acting orthogonally on a euclidean space `V` and
  transitively on its unit sphere;
* `TopComb.eq_top_of_twistedProduct_homeomorph_euclideanSpace`: if moreover `G ×_K V` is
  homeomorphic to a euclidean space, then `K = G` (for `G : Type`, through mod 2 singular
  homology: `G/K` is a retract of `G ×_K V`);
* `TopComb.twistedProductTopHomeomorph`: `G ×_G V ≅ V`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function CategoryTheory Limits
open scoped NNReal Manifold ContDiff

namespace TopComb

/-! ### Twisted products over the whole group -/

section Top

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
  {A : Type*} [MulAction K A] [TopologicalSpace A] [ContinuousSMul K A]

/-- **Twisted products over the whole group.** If `K = G`, then `G ×_K A ≅ A`,
`[g, a] ↦ g a`. -/
def twistedProductTopHomeomorph (hK : ∀ g : G, g ∈ K) : TwistedProduct K A ≃ₜ A where
  toFun := TwistedProduct.lift (fun g a => (⟨g, hK g⟩ : K) • a) fun g h a => by
    change ((⟨g, hK g⟩ : K) * h) • a = (⟨g, hK g⟩ : K) • h • a
    exact mul_smul _ _ _
  invFun a := TwistedProduct.mk 1 a
  left_inv z := by
    induction z using TwistedProduct.ind with | hp g a =>
    dsimp only
    rw [TwistedProduct.lift_mk, ← TwistedProduct.mk_mul_smul, one_mul]
  right_inv a := by
    dsimp only
    rw [TwistedProduct.lift_mk]
    exact one_smul K a
  continuous_toFun := TwistedProduct.continuous_lift
    (((continuous_fst.subtype_mk fun p : G × A => hK p.1).smul continuous_snd :
      Continuous fun p : G × A => (⟨p.1, hK p.1⟩ : K) • p.2))
  continuous_invFun := TwistedProduct.continuous_mk_one

theorem twistedProductTopHomeomorph_mk (hK : ∀ g : G, g ∈ K) (g : G) (a : A) :
    twistedProductTopHomeomorph hK (TwistedProduct.mk g a) = (⟨g, hK g⟩ : K) • a :=
  TwistedProduct.lift_mk (H := K) (fun g a => (⟨g, hK g⟩ : K) • a)
    (fun g h a => mul_smul (⟨g, hK g⟩ : K) h a) g a

theorem twistedProductTopHomeomorph_smul (hK : ∀ g : G, g ∈ K) (g : G)
    (z : TwistedProduct K A) :
    twistedProductTopHomeomorph hK (g • z) =
      (⟨g, hK g⟩ : K) • twistedProductTopHomeomorph hK z := by
  induction z using TwistedProduct.ind with | hp g' a =>
  rw [TwistedProduct.smul_mk, twistedProductTopHomeomorph_mk, twistedProductTopHomeomorph_mk,
    smul_smul]
  rfl

end Top

/-! ### Retracts of euclidean spaces -/

section Retract

/-- **Homogeneous spaces that are retracts of euclidean spaces.** Let `K` be a closed subgroup of
a compact Lie group `G`. If `G/K` is a retract of `ℝⁿ`, then `K = G`: `G/K` is connected, and if
it had positive dimension `b` its mod 2 fundamental class would be a nonzero element of
`H_b(G/K; ℤ/2)`, which injects into `H_b(ℝⁿ; ℤ/2) = 0`. -/
theorem eq_top_of_retract_euclideanSpace {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {n : ℕ} (i : C(G ⧸ K, EuclideanSpace ℝ (Fin n)))
    (r : C(EuclideanSpace ℝ (Fin n), G ⧸ K)) (hri : ∀ q, r (i q) = q) : K = ⊤ := by
  have := hG.isTopologicalGroup
  have : IsClosed (K : Set G) := hK
  have : ConnectedSpace (G ⧸ K) := by
    have hr : range r = univ := eq_univ_of_forall fun q => ⟨i q, hri q⟩
    refine connectedSpace_iff_univ.2 ?_
    rw [← hr]
    exact isConnected_range r.continuous
  obtain ⟨hT2, N, cs, hlie⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 N) ∞ G := hlie
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 N) hK
  set b := Module.finrank ℝ (Subgroup.QuotientModelSpace (𝓡 N) K)
  rcases Nat.eq_zero_or_pos b with hb | hb
  · -- `G/K` is discrete and connected, hence a point
    have : DiscreteTopology (G ⧸ K) := discreteTopology_iff_isOpen_singleton.2 fun q => by
      have := isLocallyEuclideanAt_of_chartedSpace
        (E := Subgroup.QuotientModelSpace (𝓡 N) K) q
      rw [show Module.finrank ℝ _ = 0 from hb] at this
      exact this.isOpen_singleton
    have : Subsingleton (G ⧸ K) :=
      ⟨fun a b => isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b)⟩
    refine eq_top_iff.2 fun g _ => ?_
    simpa using QuotientGroup.eq.1 (Subsingleton.elim ((1 : G) : G ⧸ K) (g : G ⧸ K))
  · -- the fundamental class of `G/K` would survive in `H_b(ℝⁿ; ℤ/2) = 0`
    have hne := not_isZero_singularHomology_zmod_two (M := G ⧸ K)
      (Subgroup.QuotientModelSpace (𝓡 N) K) (n := b) rfl
    let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) b).obj zmodTwo
    have h0 : IsZero (F.obj (TopCat.of (EuclideanSpace ℝ (Fin n)))) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ _ hb.ne'
    refine absurd ((IsZero.iff_id_eq_zero (F.obj (TopCat.of (G ⧸ K)))).2 ?_) hne
    have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 (TopCat.of (G ⧸ K)) := by
      ext q
      exact hri q
    rw [← F.map_id, ← hcomp, F.map_comp, h0.eq_of_tgt (F.map (TopCat.ofHom i)) 0, zero_comp]

end Retract

/-! ### Theorem IV.8.1 -/

section Theorem

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [ConnectedSpace (orbitRel.Quotient G X)] [NoncompactSpace X]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [ConnectedSpace (orbitRel.Quotient G X)] in
/-- The orbit space is not compact. -/
private theorem not_compactSpace_orbitSpace [IsTopologicalGroup G] :
    ¬CompactSpace (orbitRel.Quotient G X) := fun h =>
  not_compactSpace_iff.2 ‹NoncompactSpace X› (compactSpace_iff_orbitRel_quotient.2 h)

omit [LocallyCompactSpace X] in
/-- The orbit space is not homeomorphic to `[0, 1]` or to the circle. -/
private theorem orbitSpace_cases_noncompact (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) :
    (∃ e : orbitRel.Quotient G X ≃ₜ Ici (0 : ℝ), ∀ x : X,
        ¬IsPrincipalOrbit G x ↔ (e (Quotient.mk _ x) : ℝ) = 0) ∨
      (Nonempty (orbitRel.Quotient G X ≃ₜ ℝ) ∧ ∀ x : X, IsPrincipalOrbit G x) := by
  have := hG.isTopologicalGroup
  rcases orbitSpace_codimOne_cases hG hX hD with ⟨e, -⟩ | ⟨⟨e⟩, -⟩ | h | h
  · have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    exact absurd e.symm.compactSpace not_compactSpace_orbitSpace
  · exact absurd e.symm.compactSpace not_compactSpace_orbitSpace
  · exact Or.inl h
  · exact Or.inr h

/-- **Theorem IV.8.1, first case** (Bredon, *Introduction to Compact Transformation Groups*,
p. 205). Let a compact Lie group `G` act locally smoothly on a noncompact, locally compact, second
countable Hausdorff space `X` with connected orbit space in which the points with a neighbourhood
homeomorphic to `ℝ` are dense. If every orbit is principal, of type `G/H`, then `X ≅ G/H × ℝ`,
with `G` acting trivially on `ℝ`. -/
theorem exists_prod_homeomorph_of_forall_isPrincipalOrbit
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hP : ∀ x : X, IsPrincipalOrbit G x) :
    ∃ Φ : (G ⧸ H) × ℝ ≃ₜ X, ∀ (g : G) (q : G ⧸ H) (t : ℝ), Φ (g • q, t) = g • Φ (q, t) := by
  have := hG.isTopologicalGroup
  obtain ⟨e⟩ : Nonempty (orbitRel.Quotient G X ≃ₜ ℝ) := by
    rcases orbitSpace_cases_noncompact hG hX hD with ⟨e, he⟩ | ⟨h, -⟩
    · obtain ⟨q, hq⟩ := e.surjective ⟨0, le_rfl⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact absurd (hP x) ((he x).2 (by rw [hq]))
    · exact h
  have hT : ∀ x : X, IsOrbitOfType (orbit G x) H := fun x => by
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hH.mk_eq (hP x))
    exact ⟨x, rfl, a, ha.symm⟩
  obtain ⟨x₀, hx₀⟩ := hH.1
  obtain ⟨σ, hσ, hσH, -⟩ := exists_section_stabilizer_eq hG hT ordConnected_univ
    (e.trans (Homeomorph.Set.univ ℝ).symm) hx₀
  set Φ₀ := (isHomeomorph_cosetSection σ hσ hσH).homeomorph
  refine ⟨((Homeomorph.refl _).prodCongr e.symm).trans Φ₀, fun g q t => ?_⟩
  exact cosetSection_smul (H := H) σ (fun q h hh => by rw [← hσH q] at hh; exact hh) g
    (q, e.symm t)

/-- The half-line `ℝ≥0` as the interval `[0, ∞)` of `ℝ`. -/
def nnrealHomeomorphIci : ℝ≥0 ≃ₜ Ici (0 : ℝ) where
  toFun s := ⟨s, s.2⟩
  invFun t := ⟨t, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := NNReal.continuous_coe.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- **Theorem IV.8.1, second case** (Bredon, *Introduction to Compact Transformation Groups*,
p. 205). In the setting of `TopComb.exists_prod_homeomorph_of_forall_isPrincipalOrbit`, if some
orbit `G(x₀)` is not principal, then `X` is equivalent to `G ×_K ℝᵐ`, `K = G_{x₀}`, where `K` acts
orthogonally on `ℝᵐ` and transitively on its unit sphere: `X/G` is a half-line with vertex
`G(x₀)`, so the orbit structure is conical, and Corollary II.8.5 applies. -/
theorem exists_twistedProduct_of_not_isPrincipalOrbit
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) {x₀ : X} (hx₀ : ¬IsPrincipalOrbit G x₀) :
    ∃ (m : ℕ) (ρ : stabilizer G x₀ →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      (∀ u w : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → ‖w‖ = 1 →
        ∃ k : stabilizer G x₀, orthogonalOp ρ k u = w) ∧
      letI := orthogonalMulAction ρ
      Nonempty (EquivariantHomeomorph G
        (TwistedProduct (stabilizer G x₀) (EuclideanSpace ℝ (Fin m))) X) := by
  have := hG.isTopologicalGroup
  -- the orbit space is a half-line with vertex `G(x₀)`
  obtain ⟨e, he⟩ : ∃ e : orbitRel.Quotient G X ≃ₜ Ici (0 : ℝ), ∀ x : X,
      ¬IsPrincipalOrbit G x ↔ (e (Quotient.mk _ x) : ℝ) = 0 := by
    rcases orbitSpace_cases_noncompact hG hX hD with h | ⟨-, hP⟩
    · exact h
    · exact absurd (hP x₀) hx₀
  have hcone : IsConical (orbitStructure G) (fun _ : PUnit.{1} => OrbitType.mk H)
      (Quotient.mk (orbitRel G X) x₀) := by
    refine ⟨OpenCone.homeomorphNNRealOfSubsingleton.trans (nnrealHomeomorphIci.trans e.symm),
      fun b => ?_, fun b s hs => ?_⟩
    · change e.symm (nnrealHomeomorphIci (OpenCone.radius (OpenCone.mk b 0))) = _
      rw [OpenCone.radius_mk, e.symm_apply_eq]
      exact Subtype.ext ((he x₀).1 hx₀).symm
    · set q := e.symm (nnrealHomeomorphIci (OpenCone.radius (OpenCone.mk b s)))
      change orbitStructure G q = _
      obtain ⟨y, hy⟩ := Quotient.exists_rep q
      have hyP : IsPrincipalOrbit G y := by
        rw [← not_not (a := IsPrincipalOrbit G y), he, hy, Homeomorph.apply_symm_apply,
          OpenCone.radius_mk]
        change ¬((s : ℝ) = 0)
        exact_mod_cast hs
      rw [← hy, orbitStructure_mk]
      exact (hH.mk_eq hyP).symm
  -- a linear slice at `x₀`
  obtain ⟨S, hSl, m, ρ, ψ, hρ, hψ⟩ := hX x₀
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x₀
  have hnt := hx₀
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ ψ hG hX hSl hρ hψ] at hnt
  push Not at hnt
  obtain ⟨k, v, hkv⟩ := hnt
  obtain ⟨f, hf, -⟩ := hSl.exists_isOpenEmbedding_orbitSpace ψ hψ
  obtain ⟨htrans, -⟩ := exists_homeomorph_euclideanHalfSpace_orthogonal ρ
    (isFiniteDimRealLieGroup_stabilizer hG x₀) hρ
    (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf) k v hkv
  -- Corollary II.8.5
  set T := subMulActionOfSMulSubset (stabilizer G x₀) S hSl.2.1.subset
  let ψ' : EuclideanSpace ℝ (Fin m) ≃ₜ T := ψ.symm
  have hψ' : ∀ (h : stabilizer G x₀) w, ψ' (h • w) = h • ψ' w := fun h w => Subtype.ext (hψ h w)
  obtain ⟨Φ⟩ := nonempty_equivariantHomeomorph_twistedProduct_of_isConical hG hcone T hSl
    (orthogonalContRep ρ) (continuous_orthogonalContRep hρ) ψ'.symm fun h s => by
      rw [ψ'.symm_apply_eq]
      change h • s = ψ' (h • ψ'.symm s)
      rw [hψ', ψ'.apply_symm_apply]
  refine ⟨m, ρ, hρ, htrans, ⟨⟨(TwistedProduct.mapHomeomorph ψ' hψ').trans Φ.toHomeomorph,
    fun g z => ?_⟩⟩⟩
  induction z using TwistedProduct.ind with | hp g' w =>
  change Φ.toHomeomorph (TwistedProduct.mapHomeomorph ψ' hψ' (g • TwistedProduct.mk g' w)) =
    g • Φ.toHomeomorph (TwistedProduct.mapHomeomorph ψ' hψ' (TwistedProduct.mk g' w))
  rw [TwistedProduct.smul_mk, TwistedProduct.mapHomeomorph_mk, TwistedProduct.mapHomeomorph_mk,
    ← TwistedProduct.smul_mk, Φ.map_smul']

end Theorem

/-! ### The euclidean case -/

section Euclidean

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {K : Subgroup G}
  {A : Type*} [MulAction K A] [TopologicalSpace A]

/-- **Twisted products homeomorphic to euclidean space** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.8.1, p. 206). Let `K` be a closed subgroup of a
compact Lie group `G` acting on a space `A` with a fixed point `a₀`. If `G ×_K A` is homeomorphic
to `ℝⁿ`, then `K = G`: `G/K ≅ G ×_K {a₀}` is a retract of `G ×_K A`. -/
theorem eq_top_of_twistedProduct_homeomorph_euclideanSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hK : IsClosed (K : Set G)) {a₀ : A}
    (ha₀ : ∀ k : K, k • a₀ = a₀) {n : ℕ} (Ψ : TwistedProduct K A ≃ₜ EuclideanSpace ℝ (Fin n)) :
    K = ⊤ := by
  have := hG.isTopologicalGroup
  let p : TwistedProduct K A → G ⧸ K :=
    TwistedProduct.lift (fun g _ => (g : G ⧸ K)) fun g h _ => QuotientGroup.mk_mul_of_mem g h.2
  have hp : Continuous p := TwistedProduct.continuous_lift
    (QuotientGroup.continuous_mk.comp continuous_fst)
  let s : G ⧸ K → TwistedProduct K A := fun q => Quotient.liftOn' q
    (fun g => TwistedProduct.mk g a₀) fun g g' hgg' => by
      have : g⁻¹ * g' ∈ K := QuotientGroup.leftRel_apply.1 hgg'
      change TwistedProduct.mk g a₀ = TwistedProduct.mk g' a₀
      rw [show g' = g * ((⟨g⁻¹ * g', this⟩ : K) : G) by simp, TwistedProduct.mk_mul_smul,
        ha₀]
  have hs : Continuous s := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (TwistedProduct.continuous_mk'.comp (continuous_id.prodMk continuous_const))
  refine eq_top_of_retract_euclideanSpace hG hK ⟨Ψ ∘ s, Ψ.continuous.comp hs⟩
    ⟨p ∘ Ψ.symm, hp.comp Ψ.symm.continuous⟩ fun q => ?_
  induction q using QuotientGroup.induction_on with | H g =>
  change p (Ψ.symm (Ψ (TwistedProduct.mk g a₀))) = g
  rw [Ψ.symm_apply_apply]
  exact TwistedProduct.lift_mk _ _ g a₀

/-- **Equivariant euclidean spaces of the form `G ×_K ℝᵐ`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.8.1, p. 205). Let `K` be a closed subgroup of a compact Lie
group `G` acting orthogonally on `ℝᵐ`. If a `G`-space `X` is equivalent to `G ×_K ℝᵐ` and
homeomorphic to some `ℝⁿ`, then `K = G` and `X` is equivalent to `ℝᵐ` with the action of `K`. -/
theorem eq_top_and_exists_homeomorph_of_euclideanSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hK : IsClosed (K : Set G)) {m : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) {X : Type*}
    [TopologicalSpace X] [MulAction G X] :
    letI := orthogonalMulAction ρ
    ∀ (_ : EquivariantHomeomorph G (TwistedProduct K (EuclideanSpace ℝ (Fin m))) X) {n : ℕ}
      (_ : X ≃ₜ EuclideanSpace ℝ (Fin n)),
      K = ⊤ ∧ ∃ Ψ : X ≃ₜ EuclideanSpace ℝ (Fin m),
        ∀ (g : G) (hg : g ∈ K) (x : X), Ψ (g • x) = orthogonalOp ρ ⟨g, hg⟩ (Ψ x) := by
  let _ := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro Φ n Ψ₀
  have hKt : K = ⊤ := eq_top_of_twistedProduct_homeomorph_euclideanSpace hG hK
    (a₀ := (0 : EuclideanSpace ℝ (Fin m)))
    (isLinearIsometricAction_orthogonalMulAction ρ).smul_zero (Φ.toHomeomorph.trans Ψ₀)
  have hK' : ∀ g : G, g ∈ K := fun g => hKt ▸ Subgroup.mem_top g
  refine ⟨hKt, Φ.toHomeomorph.symm.trans (twistedProductTopHomeomorph hK'),
    fun g hg x => ?_⟩
  have hΦ : Φ.toHomeomorph.symm (g • x) = g • Φ.toHomeomorph.symm x := by
    rw [Homeomorph.symm_apply_eq, Φ.map_smul', Homeomorph.apply_symm_apply]
  change twistedProductTopHomeomorph hK' (Φ.toHomeomorph.symm (g • x)) = _
  rw [hΦ, twistedProductTopHomeomorph_smul]
  rfl

end Euclidean

end TopComb
