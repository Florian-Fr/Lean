module

public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.WeylRepresentation
public import TopComb.EquivariantHomotopy.Stable.Independence

/-!
# Orientation behaviour of complex representation spheres

A complex linear automorphism of a finite-dimensional complex vector space `F` can be joined to the
identity in the group `GL(F)`. Hence the induced map of the one-point compactification `S^F` is
homotopic to the identity. For a complex representation `E` of a group `G` and a subgroup `K` it
follows that `WK` acts trivially on the cohomology groups of `(S^E)^K = S^{E^K}`. Therefore the
condition on the orientation behaviour in T. tom Dieck, *Transformation Groups*, II (4.10)(iv),
p. 126, is satisfied for maps between spheres of complex representations.

* `TopComb.homotopic_id_onePoint_of_complex`: complex linear automorphisms induce maps homotopic to
  the identity.
* `TopComb.homotopic_id_weylTranslation`, `TopComb.integralPullback_weylTranslation`: the action of
  `WK` on `(S^E)^K`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti Filter unitInterval

namespace TopComb

section Linear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The map of the one-point compactification induced by a complex linear automorphism is homotopic
to the identity. -/
theorem homotopic_id_onePoint_of_complex (T : F ≃ₗ[ℂ] F) (f : C(OnePoint F, OnePoint F))
    (hf : ∀ z, f z = OnePoint.map T z) : f.Homotopic (.id _) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  obtain ⟨H, h0, h1, hH⟩ := exists_equivariant_linearEquiv_homotopy (G := Unit)
    (Representation.trivial ℂ Unit F) (Representation.trivial ℂ Unit F) T (.refl ℂ F)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  choose e he _ using hH
  let E : I → F ≃ₗ[ℝ] F := fun t ↦ (e t).restrictScalars ℝ
  have hE : Continuous fun p : I × F ↦ E p.1 p.2 := H.continuous.congr fun p ↦ he p.1 p.2
  exact ⟨{
    toFun := fun p ↦ OnePoint.map (E p.1) p.2
    continuous_toFun := continuous_onePoint_family E hE
    map_zero_left := fun z ↦ by
      rw [hf]
      exact congrArg (fun g ↦ OnePoint.map g z) (funext fun x ↦ (he 0 x).symm.trans (h0 x))
    map_one_left := fun z ↦ by
      refine (congrArg (fun g ↦ OnePoint.map g z)
        (funext fun x ↦ (he 1 x).symm.trans (h1 x))).trans ?_
      exact congrFun OnePoint.map_id z }⟩

end Linear

section Representation

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction G E] [SMulCommClass G ℂ E]

variable (E) in
/-- The fixed space `E^K` of a complex representation, as a complex subspace. -/
def complexRepFixed (K : Subgroup G) : Submodule ℂ E where
  carrier := {v | ∀ g ∈ K, g • v = v}
  add_mem' hv hw g hg := (smul_add g _ _).trans (congrArg₂ (· + ·) (hv g hg) (hw g hg))
  zero_mem' g _ := smul_zero g
  smul_mem' c v hv g hg := (smul_comm g c v).trans (congrArg (c • ·) (hv g hg))

/-- An element of the normalizer of `K` acts on `E^K` by a complex linear automorphism. -/
def normalizerLinearEquiv {K : Subgroup G} (n : Subgroup.normalizer (K : Set G)) :
    complexRepFixed E K ≃ₗ[ℂ] complexRepFixed E K :=
  have h (n : Subgroup.normalizer (K : Set G)) (v : complexRepFixed E K) :
      (n : G) • (v : E) ∈ complexRepFixed E K := fun k hk ↦ by
    have h1 : (n : G)⁻¹ * k * n ∈ K := (Subgroup.mem_normalizer_iff''.1 n.2 k).1 hk
    have h2 : k • (n : G) • (v : E) = (n : G) • ((n : G)⁻¹ * k * n) • (v : E) := by
      rw [smul_smul, smul_smul]
      congr 1
      group
    rw [h2, v.2 _ h1]
  { toFun := fun v ↦ ⟨(n : G) • (v : E), h n v⟩
    invFun := fun v ↦ ⟨((n⁻¹ : Subgroup.normalizer (K : Set G)) : G) • (v : E), h n⁻¹ v⟩
    map_add' := fun _ _ ↦ Subtype.ext (smul_add (n : G) _ _)
    map_smul' := fun c _ ↦ Subtype.ext (smul_comm (n : G) c _)
    left_inv := fun v ↦ Subtype.ext (inv_smul_smul (n : G) (v : E))
    right_inv := fun v ↦ Subtype.ext (smul_inv_smul (n : G) (v : E)) }

attribute [local instance] realSMulCommClass_of_complex

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G (OnePoint E)]

/-- **The Weyl group acts on `(S^E)^K` by maps homotopic to the identity**, for a complex
representation `E`. -/
theorem homotopic_id_weylTranslation {K : Subgroup G} (w : NormalizerQuotient K) :
    (translation (MulAction.fixedPoints K (OnePoint E)) w).Homotopic (.id _) := by
  induction w using QuotientGroup.induction_on with | H n =>
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let i : complexRepFixed E K ≃ₜ repFixed E K := (Homeomorph.refl E).subtype fun _ ↦ Iff.rfl
  let e : OnePoint (complexRepFixed E K) ≃ₜ MulAction.fixedPoints K (OnePoint E) :=
    i.onePointCongr.trans (onePointFixedHomeomorph K)
  let t := translation (MulAction.fixedPoints K (OnePoint E)) (n : NormalizerQuotient K)
  have h := homotopic_id_onePoint_of_complex (normalizerLinearEquiv (E := E) n)
    ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp (t.comp ⟨e, e.continuous⟩)) fun z ↦ by
      refine e.symm_apply_eq.2 (Subtype.ext ?_)
      cases z with
      | infty => rfl
      | coe v => rfl
  have h1 := ((ContinuousMap.Homotopic.refl ⟨e, e.continuous⟩).comp h).comp
    (ContinuousMap.Homotopic.refl ⟨e.symm, e.symm.continuous⟩)
  convert h1 using 1
  · ext x
    change _ = ((e (e.symm (t (e (e.symm x)))) : MulAction.fixedPoints K (OnePoint E)) : OnePoint E)
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · ext x
    change _ = ((e (e.symm x) : MulAction.fixedPoints K (OnePoint E)) : OnePoint E)
    rw [e.apply_symm_apply]
    rfl

/-- The Weyl group `WK` acts trivially on the cohomology of `(S^E)^K`, for a complex representation
`E`. -/
theorem integralPullback_weylTranslation {K : Subgroup G} (w : NormalizerQuotient K) (n : ℕ)
    (u : integralCohomology (MulAction.fixedPoints K (OnePoint E)) n) :
    integralPullback (translation (MulAction.fixedPoints K (OnePoint E)) w) n u = u := by
  rw [integralPullback_eq_of_homotopic (homotopic_id_weylTranslation w), integralPullback_id]

end Representation

end TopComb
