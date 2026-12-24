module

public import TopComb.TransformationGroups.CircleDegrees.SumDegree
public import TopComb.TransformationGroups.CircleDegrees.TorusDegree
import TopComb.EquivariantHomotopy.TorusKernels
import TopComb.EquivariantHomotopy.UpperCounts

/-!
# Oriented homotopy equivalences between representation spheres of a torus

Let `V`, `W`, `U` be unitary representations of a torus `T`. An equivariant map
`f : S(V) → S(W)` with `d(f^H) = 1` for all subgroups `H` is an oriented homotopy equivalence. If
there is such a map `S(V ⊕ U) → S(W ⊕ U)`, then there is one `S(V) → S(W)`
(T. tom Dieck, *Transformation Groups*, II(5.19), Exercise 2, for a torus).

The proof uses that an equivariant self-map `φ` of `S(V)` satisfies `d(φ^H) = d(φ^T)` for all `H`.
The fixed point dimensions give a real equivariant isometry `V → W`, complex linear on `V^T`.
Comparing it with the given map shows that its degrees are all equal to `d(φ^T) = 1`.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

section SelfMaps

variable {r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

private theorem degree_self {ρ : (Fin r → Circle) →* (V ≃ₗᵢ[ℂ] V)}
    (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (φ : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere ρ)) :
    degree φ = fixedDegree φ ⊤ := by
  obtain ⟨b, χ, hb⟩ := exists_characterBasis hρ rfl
  obtain ⟨x, hx⟩ := exists_powerCircle_ne_one χ (character_ne_one hb)
  have hV := fixed_powerCircle_eq hb hx
  obtain ⟨c, k, hc⟩ := exists_isWeightBasis (ρ := ρ.comp (powerCircle r x))
    (fun v ↦ (hρ v).comp (continuous_powerCircle r x)) rfl
  have h := degree_mul_prod_weights rfl hc hc (pullback (powerCircle r x) φ)
  rw [degree_pullback, fixedDegree_pullback _ _ hV hV] at h
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ ↦ hc.ne_zero i) h

/-- **Self-maps of representation spheres of a torus.** For an equivariant map `φ : S(V) → S(V)` all
degrees `d(φ^H)` are equal to `d(φ^T)`. -/
theorem fixedDegree_eq_of_self {ρ : (Fin r → Circle) →* (V ≃ₗᵢ[ℂ] V)}
    (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (φ : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere ρ)) (H : Subgroup (Fin r → Circle)) :
    fixedDegree φ H = fixedDegree φ ⊤ := by
  let c : (Fin r → Circle) →* (⊤ : Subgroup (Fin r → Circle)) ⧸ H.subgroupOf ⊤ :=
    (QuotientGroup.mk' _).comp Subgroup.topEquiv.symm.toMonoidHom
  have hc : Function.Surjective c :=
    (QuotientGroup.mk'_surjective _).comp Subgroup.topEquiv.symm.surjective
  have hcont : Continuous c :=
    QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk fun _ ↦ trivial)
  have hsurj : (⊤ : Subgroup (Fin r → Circle)).map c = ⊤ := Subgroup.map_top_of_surjective _ hc
  have h := degree_self (ρ := (quotientRep ρ (le_top : H ≤ ⊤)).comp c)
    (fun v ↦ (continuous_quotientRep_apply hρ le_top v).comp hcont)
    (pullback c (quotientMap le_top φ))
  rwa [degree_pullback, degree_quotientMap, fixedDegree_pullback c _ (L := ⊤)
    (by rw [fixed_comp, hsurj]) (by rw [fixed_comp, hsurj]), fixedDegree_quotientMap,
    preimageSubgroup_top] at h

end SelfMaps

/-! ### A real isometry given by the fixed point dimensions -/

section Isometry

variable {G : Type*} [CommGroup G] [TopologicalSpace G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- A finite-dimensional continuous unitary representation of a commutative group has an
orthonormal basis of common eigenvectors. -/
theorem exists_eigenbasis (hρ : ∀ v, Continuous fun z ↦ ρ z v) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ (fixed ρ ⊤)) ⊕ Fin (finrank ℂ (moved ρ))) ℂ V)
      (χ : Fin (finrank ℂ (fixed ρ ⊤)) ⊕ Fin (finrank ℂ (moved ρ)) → G →ₜ* Circle),
      ∀ z i, ρ z (b i) = (χ i z : ℂ) • b i := by
  obtain ⟨b, χ, hb⟩ := exists_characterBasis hρ rfl
  let a := stdOrthonormalBasis ℂ (fixed ρ ⊤)
  refine ⟨(a.prod b).map (fixed ρ ⊤).orthogonalDecomposition.symm, Sum.elim (fun _ ↦ 1) χ, ?_⟩
  have h1 (j) : ((a.prod b).map (fixed ρ ⊤).orthogonalDecomposition.symm) (Sum.inl j) = a j := by
    rw [OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply]
    exact add_zero _
  have h2 (i) : ((a.prod b).map (fixed ρ ⊤).orthogonalDecomposition.symm) (Sum.inr i) = b i := by
    rw [OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply]
    exact zero_add _
  rintro z (j | i)
  · rw [h1]
    exact ((a j).2 z trivial).trans (one_smul ℂ _).symm
  · rw [h2]
    exact hb z i

/-- Two representations with equal fixed point dimensions have eigenbases whose characters agree up
to inversion. -/
theorem exists_eigenbasis_of_finrank_eq (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w)
    (h : ∀ H : Subgroup G, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ V) (c : OrthonormalBasis (Fin n) ℂ W)
      (χ ψ : Fin n → G →ₜ* Circle), (∀ z i, ρ z (b i) = (χ i z : ℂ) • b i) ∧
      (∀ z i, σ z (c i) = (ψ i z : ℂ) • c i) ∧
      ∀ i, (χ i).toMonoidHom.ker = (ψ i).toMonoidHom.ker := by
  classical
  obtain ⟨b, χ, hb⟩ := exists_eigenbasis hρ
  obtain ⟨c, ψ, hc⟩ := exists_eigenbasis hσ
  obtain ⟨e, he⟩ := exists_equiv_of_card_above_eq (fun i ↦ (χ i).toMonoidHom.ker)
    (fun j ↦ (ψ j).toMonoidHom.ker) fun H _ ↦ by
      have h1 := finrank_fixed_of_basis b.toBasis (χ := fun i z ↦ (χ i z : ℂ))
        (fun z i ↦ by rw [b.coe_toBasis]; exact hb z i) H
      have h2 := finrank_fixed_of_basis c.toBasis (χ := fun i z ↦ (ψ i z : ℂ))
        (fun z i ↦ by rw [c.coe_toBasis]; exact hc z i) H
      rw [← h H, h1] at h2
      simp only [Circle.coe_eq_one] at h2
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      exact h2
  let u := Fintype.equivFin (Fin (finrank ℂ (fixed ρ ⊤)) ⊕ Fin (finrank ℂ (moved ρ)))
  refine ⟨_, b.reindex u, c.reindex (e.symm.trans u), χ ∘ u.symm, ψ ∘ e ∘ u.symm,
    fun z i ↦ ?_, fun z i ↦ ?_, fun i ↦ he _⟩
  · rw [b.reindex_apply]
    exact hb z _
  · rw [c.reindex_apply]
    exact hc z _

omit [FiniteDimensional ℂ V] in
/-- An eigenvector basis computes the action in coordinates. -/
private theorem repr_apply_eq {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ V}
    {χ : Fin n → G →ₜ* Circle} (hb : ∀ z i, ρ z (b i) = (χ i z : ℂ) • b i) (z : G) (v : V)
    (i : Fin n) : b.repr (ρ z v) i = χ i z * b.repr v i := by
  have h : (ρ z).symm (b i) = (starRingEnd ℂ (χ i z)) • b i := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul, hb, smul_smul, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  rw [b.repr_apply_apply, b.repr_apply_apply, ← (ρ z).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply, h, inner_smul_left, Complex.conj_conj]

variable [CompactSpace G] [PreconnectedSpace G]

/-- **Equal fixed point dimensions.** Two unitary representations `V`, `W` of a compact
connected commutative group with `dim V^H = dim W^H` for all `H` are isometric by an equivariant
real linear map which is complex linear on the fixed space `V^G`. -/
theorem exists_real_isometry (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w)
    (h : ∀ H : Subgroup G, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    ∃ L : V ≃ₗᵢ[ℝ] W, (∀ g v, L (ρ g v) = σ g (L v)) ∧
      ∀ v ∈ fixed ρ ⊤, ∀ a : ℂ, L (a • v) = a • L v := by
  classical
  obtain ⟨n, b, c, χ, ψ, hb, hc, hk⟩ := exists_eigenbasis_of_finrank_eq hρ hσ h
  let s (i : Fin n) : ℂ ≃ₗᵢ[ℝ] ℂ := if ψ i = χ i then .refl ℝ ℂ else Complex.conjLIE
  have hs (i : Fin n) (g : G) (x : ℂ) : s i (χ i g * x) = ψ i g * s i x := by
    by_cases hi : ψ i = χ i
    · simp [s, hi]
    · have h1 := (TorusWeights.eq_or_inv_of_ker_eq (hk i)).resolve_left hi
      have h2 : (ψ i g : ℂ) = starRingEnd ℂ (χ i g) := by
        rw [h1, ← Circle.coe_inv_eq_conj]
        rfl
      simp [s, hi, h2]
  let S : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearIsometryEquiv.piLpCongrRight 2 s
  let L : V ≃ₗᵢ[ℝ] W := ((realIsometry b.repr).trans S).trans (realIsometry c.repr.symm)
  have hL (v : V) (i : Fin n) : c.repr (L v) i = s i (b.repr v i) :=
    congrArg (fun y : EuclideanSpace ℂ (Fin n) ↦ y i) (c.repr.apply_symm_apply (S (b.repr v)))
  refine ⟨L, fun g v ↦ c.repr.injective (PiLp.ext fun i ↦ ?_), fun v hv a ↦
    c.repr.injective (PiLp.ext fun i ↦ ?_)⟩
  · rw [hL, repr_apply_eq hb, hs, repr_apply_eq hc, hL]
  · rw [hL, map_smul, map_smul, PiLp.smul_apply, PiLp.smul_apply, hL, smul_eq_mul, smul_eq_mul]
    by_cases hi : ψ i = χ i
    · simp [s, hi]
    · have h0 : b.repr v i = 0 := by
        have h1 : ∃ g, χ i g ≠ 1 := by
          by_contra hne
          push Not at hne
          refine hi (ContinuousMonoidHom.ext fun g ↦ ?_)
          have : g ∈ (ψ i).toMonoidHom.ker := hk i ▸ hne g
          exact (show ψ i g = 1 from this).trans (hne g).symm
        obtain ⟨g, hg⟩ := h1
        have h2 := repr_apply_eq hb g v i
        rw [hv g trivial] at h2
        by_contra h0
        exact hg (Circle.coe_eq_one.1 (mul_right_cancel₀ h0 (h2.symm.trans (one_mul _).symm)))
      rw [h0, mul_zero, map_zero, mul_zero]

end Isometry

/-! ### Cancellation -/

variable {r : ℕ} {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  {ρ : (Fin r → Circle) →* (V ≃ₗᵢ[ℂ] V)} {σ : (Fin r → Circle) →* (W ≃ₗᵢ[ℂ] W)}
  {τ : (Fin r → Circle) →* (U ≃ₗᵢ[ℂ] U)}

/-- **Cancellation of a summand.** Let `V`, `W`, `U` be continuous unitary representations of a
torus. If there is an equivariant map `f : S(V ⊕ U) → S(W ⊕ U)` with `d(f^H) = 1` for all subgroups
`H`, then there is an equivariant map `g : S(V) → S(W)` with `d(g^H) = 1` for all `H`. -/
theorem exists_degree_one_of_sum (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w) (hτ : ∀ u, Continuous fun z ↦ τ z u)
    (f : EquivariantMap (Fin r → Circle) (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)))
    (hf : ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 := by
  have hdim' (H) := finrank_fixed_eq_of_fixedDegree_ne_zero (f := f) (H := H)
    (by rw [hf]; exact one_ne_zero)
  have hdim (H) : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
    have := hdim' H
    rwa [finrank_fixed_sumRep, finrank_fixed_sumRep, Nat.add_right_cancel_iff] at this
  obtain ⟨L, hL, hLC⟩ := exists_real_isometry hρ hσ hdim
  have hL' (g) (w) : L.symm (σ g w) = ρ g (L.symm w) := L.injective (by
    rw [L.apply_symm_apply, hL, L.apply_symm_apply])
  let g : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ) := ofRadial (.ofIsometry L) hL
  let g' : EquivariantMap (Fin r → Circle) (Sphere σ) (Sphere ρ) :=
    ofRadial (.ofIsometry L.symm) hL'
  let i : EquivariantMap (Fin r → Circle) (Sphere τ) (Sphere τ) :=
    ofRadial (.id U) fun _ _ ↦ rfl
  have hinv (H) : fixedDegree g H * fixedDegree g' H = 1 := by
    rw [← fixedDegree_compMap (hdim H).symm (hdim H), ← fixedDegree_id (ρ := σ) H]
    congr 1
    refine EquivariantMap.ext fun x ↦ Sphere.ext ?_
    rw [compMap_apply]
    exact L.apply_symm_apply (x : W)
  have htop : fixedDegree g ⊤ = 1 := by
    have hmem (v : fixed ρ ⊤) : L v ∈ fixed σ ⊤ := fun z hz ↦ by rw [← hL, v.2 z hz]
    have hmem' (w : fixed σ ⊤) : L.symm w ∈ fixed ρ ⊤ := fun z hz ↦ by rw [← hL', w.2 z hz]
    let J : fixed ρ ⊤ ≃ₗᵢ[ℂ] fixed σ ⊤ :=
      { toFun := fun v ↦ ⟨L v, hmem v⟩
        invFun := fun w ↦ ⟨L.symm w, hmem' w⟩
        map_add' := fun v w ↦ Subtype.ext (map_add L (v : V) w)
        map_smul' := fun a v ↦ Subtype.ext (hLC v v.2 a)
        left_inv := fun v ↦ Subtype.ext (L.symm_apply_apply v)
        right_inv := fun w ↦ Subtype.ext (L.apply_symm_apply w)
        norm_map' := fun v ↦ L.norm_map v }
    rw [fixedDegree_eq, ← RadialMap.complexDegree_ofIsometry J]
    refine congrArg RadialMap.complexDegree (RadialMap.ext fun v ↦ Subtype.ext ?_)
    exact DFunLike.congr_fun (radial_ofRadial (RadialMap.ofIsometry L) hL) (v : V)
  let φ := compMap (joinMap g' i) f
  have hsum (v : WithLp 2 (V × U)) : Continuous fun z ↦ sumRep ρ τ z v :=
    (WithLp.prod_continuous_toLp 2 V U).comp ((hρ v.fst).prodMk (hτ v.snd))
  have hφ (H) : fixedDegree φ H = fixedDegree g' H := by
    rw [fixedDegree_compMap (hdim' H) (hdim' H).symm, hf, mul_one,
      fixedDegree_joinMap (hdim H).symm rfl, fixedDegree_id, mul_one]
  refine ⟨g, fun H ↦ ?_⟩
  have h1 : fixedDegree g' H = 1 := by
    have h2 := hinv ⊤
    rw [htop, one_mul] at h2
    rw [← hφ, fixedDegree_eq_of_self hsum φ H, hφ, h2]
  rw [← hinv H, h1, mul_one]

end TopComb.UnitaryRep
