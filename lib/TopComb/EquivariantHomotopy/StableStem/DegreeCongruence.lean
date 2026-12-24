module

public import TopComb.EquivariantHomotopy.StableStem.DegreeHom
public import TopComb.EquivariantHomotopy.StableStem.PermutationRep
public import TopComb.GCW.HopfTheorem.DegreeImage

/-!
# A congruence for the degrees of stable self-maps of `S⁰`

Let `G` be a finite group, `H` a subgroup of `G` and `z ∈ ω₀ᴳ`. If the degrees of `z` vanish for all
subgroups which are larger than a conjugate of `H`, then the degree of `z` for `H` is divisible by
the order of `WH = N(H)/H` (`TopComb.weylCard_dvd_stemDegree`). This follows from the equivariant
Hopf theorem (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(4.11)(iii)): on the
points with isotropy group larger than a conjugate of `H`, a representative of `z` is homotopic to
the constant map. This divisibility is the inductive step in the comparison of the degrees of stable
self-maps with the congruences of the Burnside ring (tom Dieck, p. 157).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [Finite G]

theorem mk_lt_mk_of_mem_aboveFamily {H L : Subgroup G} (h : L ∈ aboveFamily H) :
    OrbitType.mk H < OrbitType.mk L := by
  obtain ⟨g, hg⟩ := h
  have hle : OrbitType.mk H ≤ OrbitType.mk L := OrbitType.mk_le_mk_iff.2 ⟨g, by
    rw [Subgroup.pointwise_smul_def]
    exact hg.le⟩
  refine lt_of_le_of_ne hle fun he ↦ ?_
  have h1 := (OrbitType.mk_eq_mk_iff.1 he).card_eq
  have h2 := card_lt_of_lt hg
  rw [card_mapConjSubgroup] at h2
  omega

/-- **The congruence for one subgroup.** Let `V` satisfy the dimension condition and let `H` be an
isotropy group of `S^V`. If `deg f^L = 0` for all `L` which are larger than a conjugate of `H`, then
`deg f^H` is divisible by `|WH|`. -/
theorem card_dvd_sphereFixedDegree {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (hV : HasEvenGaps G V)
    {H : Subgroup G} (hH : H ∈ isotropyTypes G (OnePoint V)) (f : SphereSelfMap G V)
    (hf : ∀ L ∈ aboveFamily H, sphereFixedDegree f L = 0) :
    (Nat.card (NormalizerQuotient H) : ℤ) ∣ sphereFixedDegree f H := by
  have := continuousConstSMul_of_real (G := G) V
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨K, hK⟩ := exists_gcwComplex_onePoint G V
  obtain ⟨O, hO⟩ := exists_hopfOrientation_onePoint hV
  let c : SphereSelfMap G V := .const ∞ onePoint_smul_infty
  have h0 (L : Subgroup G) : sphereFixedDegree c L = 0 :=
    sphereFixedDegree_const (zero_lt_two.trans_le (hV.two_le_finrank L))
  have hH' := mem_hopfSupport_onePoint hV hH
  have A := hopfAssumptions_onePoint hV hK
  obtain ⟨h, hh⟩ := A.exists_isGHomotopyOn O (fun H hH ↦ by
      refine ⟨zero_lt_two.trans_le (hV.two_le_finrank H), fun x hx ↦ ?_⟩
      have h2 : H < MulAction.stabilizer G x :=
        lt_of_le_of_ne (fun g hg ↦ hx.1 ⟨g, hg⟩) (Ne.symm hx.2)
      have h3 := hV.finrank_add_two_le hH.1 h2
      have h4 : finrank ℝ (repFixed V (MulAction.stabilizer G x)) + 1 ≤
          sphereFixedDim G V H - 1 := by
        rw [sphereFixedDim]
        omega
      exact K.skeletonLT_mono h4 (hK x)) (fun H _ h1 ↦ by
        have h2 := hV.two_le_finrank H
        change finrank ℝ (repFixed V H) = 1 at h1
        omega) f.gMap c.gMap (isClosedFamily_aboveFamily (H := H)) fun L hL hL' ↦ by
          rw [hO, hO, hf L hL', h0]
  have h1 := A.degree_modEq_of_isGHomotopyOn O hH' (hV.two_le_finrank H)
    isClosedFamily_aboveFamily (fun _ ↦ mem_aboveFamily_of_lt) hh
  rw [hO, hO, h0] at h1
  exact Int.modEq_zero_iff_dvd.1 h1

/-- The point `(eH, 0)` of `ℂ^{G/H} ⊕ V` has the isotropy group `H`. -/
theorem mem_isotropyTypes_setRep_prod (H : Subgroup G) (V : Type) [NormedAddCommGroup V]
    [DistribMulAction G V] : H ∈ isotropyTypes G (OnePoint (SetRep (G ⧸ H) × V)) := by
  let p : SetRep (G ⧸ H) := SetRep.single ((1 : G) : G ⧸ H)
  have hp (g : G) : g ∈ H ↔ g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
      one_mul]
  refine ⟨((p, 0) : SetRep (G ⧸ H) × V), Subgroup.ext fun g ↦ ?_⟩
  rw [MulAction.mem_stabilizer_iff, hp]
  constructor
  · intro h
    by_contra hg
    have h1 : g • p = p := congrArg Prod.fst (OnePoint.coe_injective h)
    have h2 := SetRep.one_le_norm_single_sub hg
    rw [SetRep.single_smul, h1, sub_self, norm_zero] at h2
    linarith
  · intro hg
    refine congrArg OnePoint.some (Prod.ext ?_ (smul_zero g))
    exact (SetRep.single_smul g _).symm.trans (congrArg SetRep.single hg)

/-- **The congruence for stable maps.** If the degrees of `z ∈ ω₀ᴳ` vanish for all subgroups `L`
with `(H) < (L)`, then its degree for `H` is divisible by `|WH|`. -/
theorem weylCard_dvd_stemDegree (z : StableStem G) (H : Subgroup G)
    (hz : ∀ L : Subgroup G, OrbitType.mk H < OrbitType.mk L → stemDegree L z = 0) :
    (Nat.card H.WeylGroup : ℤ) ∣ stemDegree H z := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass z z
  let W := SetRep (G ⧸ H) × (TrivialLine G × M.Space)
  have hr : ∀ (k : G) p, LinearEquiv.refl ℂ W (k • p) = k • LinearEquiv.refl ℂ W p :=
    fun _ _ ↦ rfl
  let f' : SphereSelfMap G W :=
    sphereSmash ((LinearEquiv.refl ℂ W).restrictScalars ℝ) hr (.id G ∞) f
  have hd (L : Subgroup G) : 0 < finrank ℝ (repFixed W L) := by
    have h1 := two_le_finrank_line (G := G) (V := M.Space) L
    have h2 : finrank ℝ (repFixed W L) = _ := finrank_repFixed_prod L
    omega
  have hf (L : Subgroup G) : stemDegree L (stemClass f) = sphereFixedDegree f' L :=
    (congrArg (stemDegree L) (stemClass_id_smash (LinearEquiv.refl ℂ W) hr f)).symm.trans
      (stemDegree_stemClass (hd L) f')
  have h1 := card_dvd_sphereFixedDegree (hasEvenGaps_of_complex (hd ⊤))
    (mem_isotropyTypes_setRep_prod H (TrivialLine G × M.Space)) f' fun L hL ↦ by
      rw [← hf, hz L (mk_lt_mk_of_mem_aboveFamily hL)]
  rw [hf]
  exact h1

end TopComb
