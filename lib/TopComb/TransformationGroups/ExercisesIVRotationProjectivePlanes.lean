module

public import TopComb.TransformationGroups.ExercisesIVRotationFourSphere
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TopComb.TransformationGroups.ManifoldPart
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold

/-!
# The rotation group on the four-sphere: the two projective planes

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise IV.8
(p. 222). Let `SO(3)` act locally smoothly on `S⁴` with principal orbits of dimension three. Then
the principal isotropy group is `ℤ₂ ⊕ ℤ₂`, and there are precisely two singular orbits, both
projective planes.

* `mul_self_eq_one_of_mem`: the elements of the principal isotropy group `H ⊆ O(2)` have square `1`.
  If `c ∈ H` has `c² ≠ 1`, then all isotropy groups are conjugate to subgroups of `O(2)` which
  contain `c`, and the fixed set of the half turn `g` about the axis is the disjoint union of two
  closed sets: the points `u γ(s)` with `u ∈ O(2)`, and those for which the axis of `u O(2) u⁻¹` is
  orthogonal to that of `O(2)`.
* `isKleinFour_and_singular_of_isIntCohomologySphere`: the exercise for closed orientable cohomology
  `4`-spheres;
* `nonempty_mulEquiv_and_singular_of_homeomorph_sphere`: the exercise.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module Matrix
open scoped Pointwise unitInterval Real

namespace TopComb

open RotationGroup

/-- **Four elements.** Let `H` be a subgroup of `O(2)` in which all squares are `1` and which
contains the half turn about the axis of `O(2)` and an element outside `SO(2)`. Then `H` is a
four-group. -/
theorem isKleinFour_of_le_axisSymmetries {H : Subgroup SO3} (hO : H ≤ axisSymmetries)
    (hsq : ∀ c ∈ H, c * c = 1) (hg : rotation π ∈ H) {f : SO3} (hf : f ∈ H)
    (hfN : f ∉ axisRotations) : IsKleinFour H := by
  have hgN : rotation π ∈ axisRotations := rotation_mulVec_e₃ π
  have hg1 := rotation_pi_ne_one
  have hfN1 : f ≠ 1 := fun h => hfN (h ▸ one_mem _)
  have hfgN : f * rotation π ∉ axisRotations := fun h => hfN ((mul_mem_cancel_right hgN).1 h)
  have hH : (H : Set SO3) = {1, rotation π, f, f * rotation π} := by
    ext c
    simp only [SetLike.mem_coe, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hc
      have hrot : ∀ d ∈ H, d ∈ axisRotations → d = 1 ∨ d = rotation π := fun d hd hdN =>
        or_iff_not_imp_left.2 fun h1 => eq_rotation_pi hdN (hsq d hd) h1
      by_cases hcN : c ∈ axisRotations
      · exact (hrot c hc hcN).imp id Or.inl
      · have h1 : f⁻¹ * c ∈ axisRotations := by
          rw [mem_axisRotations, mul_mulVec, inv_mulVec_eq_iff,
            (mem_axisSymmetries.1 (hO hc)).resolve_left hcN,
            (mem_axisSymmetries.1 (hO hf)).resolve_left hfN]
        rcases hrot _ (mul_mem (inv_mem hf) hc) h1 with h | h
        · exact Or.inr (Or.inr (Or.inl (inv_mul_eq_one.1 h).symm))
        · exact Or.inr (Or.inr (Or.inr (by rw [← h, mul_inv_cancel_left])))
    · rintro (rfl | rfl | rfl | rfl)
      · exact one_mem _
      · exact hg
      · exact hf
      · exact mul_mem hf hg
  have hcard : Nat.card H = 4 := by
    change (H : Set SO3).ncard = 4
    rw [hH, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
    · exact fun h => hg1 (mul_eq_left.1 h.symm)
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => hfN (h ▸ hgN), fun h => hfgN (h ▸ hgN)⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hg1.symm, hfN1.symm, fun h => hfgN (h ▸ one_mem _)⟩
  refine ⟨hcard, ?_⟩
  have h1 : Monoid.exponent H ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun c =>
    Subtype.ext (by
      rw [Subgroup.coe_pow, sq]
      exact hsq c c.2)
  refine ((Nat.dvd_prime Nat.prime_two).1 h1).resolve_left fun h2 => hg1 ?_
  have h3 := Monoid.pow_exponent_eq_one (⟨_, hg⟩ : H)
  rw [h2, pow_one] at h3
  exact congrArg Subtype.val h3

universe u

variable {X : Type u} [TopologicalSpace X] [MulAction SO3 X] [ContinuousSMul SO3 X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] {H : Subgroup SO3} {γ : C(I, X)}

/-- **The elements of `H` have square `1`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise IV.8, p. 222). -/
theorem mul_self_eq_one_of_mem (hX : IsLocallySmooth SO3 X) (hXn : Cech.IsLocallyEuclidean 4 X)
    (ho : Cech.IsOrientable ℤ 4 X) (hS : Cech.IsIntCohomologySphere X 4) (hHfin : Finite H)
    (hγ : IsOrbitPath H γ) (hO : stabilizer SO3 (γ 0) = axisSymmetries) {w : SO3}
    (hw : stabilizer SO3 (w • γ 1) = axisSymmetries) {c : SO3} (hc : c ∈ H) : c * c = 1 := by
  by_contra hcc
  have hG := isFiniteDimRealLieGroup_SO3
  obtain ⟨a, b, hab, hF⟩ := exists_two_fixedPoints hX hXn ho hS hHfin hγ
  have hHO : H ≤ axisSymmetries := hO ▸ hγ.le_stabilizer 0
  have hcN : c ∈ axisRotations := mem_axisRotations_of_sq_ne_one (hHO hc) hcc
  have hc1 : c ≠ 1 := fun h => hcc (by rw [h, one_mul])
  have hsq : ∀ u : SO3, u⁻¹ * c * u * (u⁻¹ * c * u) ≠ 1 := fun u h => hcc (by
    have h1 := congrArg (fun z => u * z * u⁻¹) h
    simpa [mul_assoc] using h1)
  -- conjugates of `c` in `O(2)`
  have hconj : ∀ u : SO3, u⁻¹ * c * u ∈ axisSymmetries → u ∈ axisSymmetries := fun u hu => by
    have h1 := mem_axisSymmetries_of_conj (g := u⁻¹) hcN hc1
      (by rw [inv_inv]; exact mem_axisRotations_of_sq_ne_one hu (hsq u))
    simpa using inv_mem h1
  -- all isotropy groups on the path lie in `O(2)`
  have hle : ∀ s, stabilizer SO3 (γ s) ≤ axisSymmetries := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hO.le
    rcases eq_or_ne s 1 with rfl | hs1
    · have h1 : w⁻¹ ∈ axisSymmetries := hconj w⁻¹ (by
        rw [← hw, ← smul_smul_eq_iff_conj_mem, inv_smul_smul]
        exact hγ.le_stabilizer 1 hc)
      intro A hA
      have h2 : w * A * w⁻¹ ∈ axisSymmetries := by
        rw [← hw, mem_stabilizer_iff, smul_smul, inv_mul_cancel_right, mul_smul,
          mem_stabilizer_iff.1 hA]
      have h3 := mul_mem (mul_mem h1 h2) (inv_mem h1)
      convert h3 using 1
      group
    · exact (hγ.stabilizer_eq s hs0 hs1).le.trans hHO
  set g := rotation π with hg
  have hgN : g ∈ axisRotations := rotation_mulVec_e₃ π
  -- the two closed sets
  set A : Set X := {y | c • y = y} ∩ {y | g • y = y} with hA
  set B : Set X := (fun p : SO3 × I => p.1 • γ p.2) ''
    ({p | (p.1.1 *ᵥ e₃) 2 = 0} ∩ {p | g • p.1 • γ p.2 = p.1 • γ p.2}) with hB
  have hAc : IsClosed A := (isClosed_eq (continuous_const_smul c) continuous_id).inter
    (isClosed_eq (continuous_const_smul g) continuous_id)
  have hBc : IsClosed B := by
    refine IsCompact.isClosed (IsCompact.image (IsClosed.isCompact (IsClosed.inter ?_ ?_))
      (by fun_prop : Continuous fun p : SO3 × I => p.1 • γ p.2))
    · exact isClosed_eq ((continuous_apply 2).comp ((continuous_mulVec e₃).comp continuous_fst))
        continuous_const
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have hheight : ∀ u ∈ axisSymmetries, (u.1 *ᵥ e₃) 2 ≠ 0 := fun u hu => by
    rcases mem_axisSymmetries.1 hu with h | h <;> rw [h] <;> simp [e₃]
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro _ ⟨hcy, -⟩ ⟨⟨u, s⟩, ⟨hu, -⟩, rfl⟩
    exact hheight u (hconj u (hle s ((smul_smul_eq_iff_conj_mem _ _ _).1 hcy))) hu
  have hzero : ∀ u : SO3, u⁻¹ * g * u ∈ axisSymmetries → u⁻¹ * g * u ∉ axisRotations →
      (u.1 *ᵥ e₃) 2 = 0 := fun u hu huN => by
    have h1 := (mem_axisSymmetries.1 hu).resolve_left huN
    rw [mul_assoc, mul_mulVec, inv_mulVec_eq_iff, mul_mulVec, mulVec_neg, hg,
      rotation_mulVec] at h1
    have h2 := congrFun h1 2
    simp only [cons_val, Pi.neg_apply] at h2
    linarith
  have hfix : ∀ y : X, g • y = y ↔ y ∈ A ∪ B := by
    intro y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨u, s, rfl⟩ := hγ.exists_smul_eq y
      have hyO := hle s ((smul_smul_eq_iff_conj_mem _ _ _).1 hy)
      by_cases hN : u⁻¹ * g * u ∈ axisRotations
      · have huO := mem_axisSymmetries_of_inv_mul_rotation_pi_mul hN
        refine Or.inl ⟨?_, hy⟩
        change c • u • γ s = u • γ s
        rw [smul_smul_eq_iff_conj_mem]
        refine hγ.le_stabilizer s ?_
        obtain ⟨θ, hθ⟩ := mem_axisRotations_iff.1 hcN
        have h1 := conj_rotation_of_mem_axisSymmetries (inv_mem huO) θ
        rw [inv_inv, rotation_neg, ← hθ] at h1
        rcases h1 with h1 | h1 <;> rw [h1]
        · exact hc
        · exact inv_mem hc
      · exact Or.inr ⟨(u, s), ⟨hzero u hyO hN, hy⟩, rfl⟩
    · rintro (⟨-, hy⟩ | ⟨p, ⟨-, hp⟩, rfl⟩)
      · exact hy
      · exact hp
  have hmemA : ∀ y : X, axisRotations ≤ stabilizer SO3 y → y ∈ A := fun y hy => ⟨hy hcN, hy hgN⟩
  have ha := hmemA a ((hF a).2 (Or.inl rfl))
  have hb := hmemA b ((hF b).2 (Or.inr rfl))
  -- a point of `B`
  obtain ⟨u, hu⟩ := exists_inv_mul_rotation_pi_mul_eq flip_mul_self
    (fun h => flip_notMem_axisRotations (h ▸ one_mem _))
  have hflipO : RotationGroup.flip ∈ axisSymmetries :=
    dihedralRotations_le_axisSymmetries 1 (flip_mem_dihedralRotations 1)
  have huB : u • γ 0 ∈ B := by
    refine ⟨(u, 0), ⟨hzero u (hu ▸ hflipO) (hu ▸ flip_notMem_axisRotations), ?_⟩, rfl⟩
    change g • u • γ 0 = u • γ 0
    rw [smul_smul_eq_iff_conj_mem, hO]
    exact hu ▸ hflipO
  rcases eq_or_eq_or_eq_of_isClosed hG hX (hS.isModCohomologySphere 2) (j := 1)
    (by rw [pow_one, sq]; exact rotation_pi_mul_self) hAc hBc hAB hfix ⟨_, ha⟩ ⟨_, huB⟩ ha.2 hb.2
    ((hfix _).2 (Or.inr huB)) with h | h | h
  · exact hab h
  · exact disjoint_left.1 hAB ha (h ▸ huB)
  · exact disjoint_left.1 hAB hb (h ▸ huB)

/-- **Exercise IV.8 for cohomology spheres** (Bredon, *Introduction to Compact Transformation
Groups*, p. 222). Let `SO(3)` act locally smoothly on a closed orientable `4`-manifold with the
integral cohomology of `S⁴`, with connected orbit space and with principal orbits of dimension
three. Then every principal isotropy group `H` is a four-group, there are precisely two singular
orbits, and they are projective planes. -/
theorem isKleinFour_and_singular_of_isIntCohomologySphere (hX : IsLocallySmooth SO3 X)
    (hXn : Cech.IsLocallyEuclidean 4 X) (ho : Cech.IsOrientable ℤ 4 X)
    (hS : Cech.IsIntCohomologySphere X 4) [ConnectedSpace (orbitRel.Quotient SO3 X)]
    (hH : IsPrincipalIsotropy SO3 X H) (hd : coveringDim (SO3 ⧸ H) = 3) :
    IsKleinFour H ∧
      {q : orbitRel.Quotient SO3 X | ∃ x, Quotient.mk _ x = q ∧ IsSingularOrbit SO3 x}.ncard = 2 ∧
      ∀ x : X, IsSingularOrbit SO3 x →
        Nonempty (orbit SO3 x ≃ₜ TauCeti.RealProjectiveSpace 2) := by
  have hG := isFiniteDimRealLieGroup_SO3
  have hHfin : Finite H := finite_of_coveringDim_quotient_eq_three hH.isClosed hd
  have : Nonempty X :=
    let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient SO3 X)); ⟨q.out⟩
  have hD : Dense {q : orbitRel.Quotient SO3 X | IsLocallyEuclideanAt q 1} :=
    dense_isLocallyEuclideanAt_orbitSpace hG hX (Cech.isLocallyEuclidean_iff.1 hXn) hH (d := 3) hd
  -- conjugates of finite groups are finite
  have hconj : ∀ (u : SO3) (x : X), Finite (stabilizer SO3 x) → Finite (stabilizer SO3 (u • x)) :=
    fun u x h => by
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      exact Set.Finite.to_subtype (Set.Finite.image _ (toFinite (stabilizer SO3 x : Set SO3)))
  -- a point fixed by `SO(2)` is not principal
  have hnp : ∃ x : X, ¬IsPrincipalOrbit SO3 x := by
    obtain ⟨⟨a, ha⟩, -⟩ := nonempty_fixedPoints_and_natCard_le_two hG hX hS (by decide)
      isTorus_axisRotations
    refine ⟨a, fun h => not_axisRotations_le_of_finite (x := a) ?_ fun A hA => ha ⟨A, hA⟩⟩
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (hH.mk_eq h)
    rw [← hg]
    exact Set.Finite.to_subtype (Set.Finite.image _ (toFinite (H : Set SO3)))
  obtain ⟨γ, hγ⟩ := exists_isOrbitPath hG hX hD hH hnp
  obtain ⟨⟨g, hg⟩, w, hw⟩ := exists_stabilizer_eq_axisSymmetries hX hD hXn ho hS hH hd hγ
  have hOinf : ¬Finite axisSymmetries := fun h =>
    not_finite_iff_infinite.2 infinite_axisRotations
      (Finite.of_injective _ (Subgroup.inclusion_injective axisRotations_le_axisSymmetries))
  -- the points on the two orbits of type `SO(3)/O(2)`
  have hends : ∀ x : X, x ∈ orbit SO3 (γ 0) ∨ x ∈ orbit SO3 (γ 1) →
      ∃ v : SO3, stabilizer SO3 (v • x) = axisSymmetries := by
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨g * u⁻¹, by change stabilizer SO3 ((g * u⁻¹) • u • γ 0) = _; simpa [mul_smul] using hg⟩
    · exact ⟨w * u⁻¹, by change stabilizer SO3 ((w * u⁻¹) • u • γ 1) = _; simpa [mul_smul] using hw⟩
  have hsing : ∀ x : X, IsSingularOrbit SO3 x ↔ x ∈ orbit SO3 (γ 0) ∨ x ∈ orbit SO3 (γ 1) := by
    intro x
    constructor
    · rintro ⟨H', -, -, hH'x⟩
      by_contra! hcon
      obtain ⟨u, s, rfl⟩ := hγ.exists_smul_eq x
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hcon.1 ⟨u, rfl⟩
      have hs1 : s ≠ 1 := by
        rintro rfl
        exact hcon.2 ⟨u, rfl⟩
      have := hconj u (γ s) (by rwa [hγ.stabilizer_eq s hs0 hs1])
      exact hH'x inferInstance
    · intro hx
      obtain ⟨H', hH', hle⟩ := hH.exists_le x
      refine ⟨H', hH', hle, fun hfi => ?_⟩
      obtain ⟨v, hv⟩ := hends x hx
      have hH'fin : Finite H' := by
        obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hH.mk_eq hH')
        rw [← ha]
        exact Set.Finite.to_subtype (Set.Finite.image _ (toFinite (H : Set SO3)))
      have h1 : Finite (H'.subgroupOf (stabilizer SO3 x)) :=
        Finite.of_injective (fun k => (⟨k.1.1, k.2⟩ : H')) fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : H' => (z : SO3)) h))
      have h2 : Finite (stabilizer SO3 x) := by
        have h3 := Subgroup.finite_quotient_of_finiteIndex (H := H'.subgroupOf (stabilizer SO3 x))
        exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup
          (s := H'.subgroupOf (stabilizer SO3 x))).symm
      exact hOinf (hv ▸ hconj v x h2)
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · -- the group `H`, after a conjugation
    have hγ' := hγ.smul g
    have hH' := hH.map_conj g
    have hd' : coveringDim (SO3 ⧸ H.map (MulAut.conj g).toMonoidHom) = 3 := by
      rwa [coveringDim_quotient_map_conj]
    have hO' : stabilizer SO3 (g • γ 0) = axisSymmetries := hg
    have hw' : stabilizer SO3 ((w * g⁻¹) • g • γ 1) = axisSymmetries := by
      rwa [smul_smul, inv_mul_cancel_right]
    obtain ⟨f, hf, hfN⟩ := exists_mem_notMem_axisRotations hX hD hH' hd' hγ' hO'
    have hfin' : Finite (H.map (MulAut.conj g).toMonoidHom) :=
      finite_of_coveringDim_quotient_eq_three hH'.isClosed hd'
    have hle : H.map (MulAut.conj g).toMonoidHom ≤ axisSymmetries := hO' ▸ hγ'.le_stabilizer 0
    have hK := isKleinFour_of_le_axisSymmetries hle
      (fun c hc => mul_self_eq_one_of_mem hX hXn ho hS hfin' hγ' hO' hw' hc)
      (rotation_pi_mem hX hD hXn ho hS hH' hd' hγ' hO') hf hfN
    let e := H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    exact ⟨(Nat.card_congr e.toEquiv).trans hK.card_four,
      (Monoid.exponent_eq_of_mulEquiv e).trans hK.exponent_two⟩
  · have h1 : {q : orbitRel.Quotient SO3 X | ∃ x, Quotient.mk _ x = q ∧ IsSingularOrbit SO3 x} =
        {Quotient.mk _ (γ 0), Quotient.mk _ (γ 1)} := by
      ext q
      constructor
      · rintro ⟨x, rfl, hx⟩
        exact ((hsing x).1 hx).imp (fun h => Quotient.sound h) fun h => Quotient.sound h
      · rintro (rfl | rfl)
        · exact ⟨_, rfl, (hsing _).2 (Or.inl (mem_orbit_self _))⟩
        · exact ⟨_, rfl, (hsing _).2 (Or.inr (mem_orbit_self _))⟩
    rw [h1, ncard_pair]
    intro h
    obtain ⟨u, hu⟩ := Quotient.exact h
    exact one_ne_zero (hγ.eq_of_smul_eq u 1 0 hu)
  · obtain ⟨v, hv⟩ := hends x ((hsing x).1 hx)
    obtain ⟨e⟩ := nonempty_quotient_axisSymmetries_homeomorph
    have e₁ := quotientStabilizerHomeomorphOrbit (G := SO3) (v • x)
    rw [hv, orbit_smul] at e₁
    exact ⟨e₁.symm.trans e⟩

/-- **Exercise IV.8** (Bredon, *Introduction to Compact Transformation Groups*, p. 222). Let `SO(3)`
act locally smoothly on `S⁴`, a space homeomorphic to the unit sphere of `ℝ⁵`, with principal orbits
of dimension three. Then every principal isotropy group is isomorphic to `ℤ₂ ⊕ ℤ₂`, there are
precisely two singular orbits, and they are projective planes. -/
theorem nonempty_mulEquiv_and_singular_of_homeomorph_sphere {S : Type} [TopologicalSpace S]
    [MulAction SO3 S] [ContinuousSMul SO3 S]
    (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) (hX : IsLocallySmooth SO3 S)
    (hH : IsPrincipalIsotropy SO3 S H) (hd : coveringDim (SO3 ⧸ H) = 3) :
    Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      {q : orbitRel.Quotient SO3 S | ∃ x, Quotient.mk _ x = q ∧ IsSingularOrbit SO3 x}.ncard = 2 ∧
      ∀ x : S, IsSingularOrbit SO3 x →
        Nonempty (orbit SO3 x ≃ₜ TauCeti.RealProjectiveSpace 2) := by
  have h1 : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (4 + 1)) ℝ).toBasis, Fintype.card_fin]
      norm_num) 0 zero_le_one)
  have : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  have : T2Space S := e.isEmbedding.t2Space
  have : CompactSpace S := e.symm.compactSpace
  have : SecondCountableTopology S := e.isEmbedding.secondCountableTopology
  have h2 : ConnectedSpace (orbitRel.Quotient SO3 S) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  have h4 : Cech.IsLocallyEuclidean 4 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
    Cech.isLocallyEuclidean_of_chartedSpace
  obtain ⟨h, h3⟩ := isKleinFour_and_singular_of_isIntCohomologySphere hX (h4.homeomorph e.symm)
    ((SigmaSpace.isOrientable_sphere 4).of_homeomorph e)
    ((Cech.isIntCohomologySphere_sphere (by norm_num) (by simp)).of_homeomorph e.symm) hH hd
  exact ⟨IsKleinFour.nonempty_mulEquiv, h3⟩

end TopComb
