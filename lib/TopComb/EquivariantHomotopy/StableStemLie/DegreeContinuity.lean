module

public import TopComb.BurnsideRingLie.NormalExtensions
public import TopComb.EulerCharacteristic.FreeTorusOrbits
public import TopComb.EquivariantHomotopy.StableStemLie.DegreeCongruences
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
public import TopComb.TransformationGroups.FixedSetComponents
public import TopComb.TransformationGroups.SubgroupSpace.FixedPoints

/-!
# Continuity of the degrees of stable self-maps of `S⁰` for compact Lie groups

Let `G` be a compact Lie group and let `ω₀ᴳ` be the ring of the stable self-maps of `S⁰` over the
continuous complex representations of `G`. Let `z ∈ ω₀ᴳ`.

* `TopComb.classStemDegree z`: the function `ψ(G) → ℤ`, `(H) ↦ d_H(z)`, on the space of the
  conjugacy classes of closed subgroups.
* `TopComb.isLocallyConstant_classStemDegree`: this function is locally constant. Near `(H)` every
  class contains a subgroup `K ≤ H` with the same fixed point set on a given representation sphere.
* `TopComb.stemDegreeOver_eq_of_isTorusExtension`: `d_H(z) = d_K(z)` if `H` is normal in `K` and
  `K/H` is a torus. For a prime `p` the preimages `P_k` in `K` of the subgroups of the elements of
  order dividing `pᵏ` of the torus converge to `K`. Therefore `d_H(z) ≡ d_{P_k}(z) = d_K(z) mod p`
  for large `k`; this holds for all primes `p`.

These are two of the three conditions which describe the Burnside ring `A(G)` as a ring of functions
on `ψ(G)` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.4) and IV.(5.7)).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti Filter MulAction

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

section Degree

variable {G : Type} [Group G]

/-- The degree of `f^H` depends only on the fixed point set `(S^V)^H`. -/
theorem sphereFixedDegree_eq_of_fixedPoints_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] (f : SphereSelfMap G V) {H L : Subgroup G}
    (h : fixedPoints H (OnePoint V) = fixedPoints L (OnePoint V)) :
    sphereFixedDegree f H = sphereFixedDegree f L := by
  have h1 : repFixed V H = repFixed V L := by
    refine Submodule.ext fun v ↦ ?_
    have h2 : (v : OnePoint V) ∈ fixedPoints H (OnePoint V) ↔
        (v : OnePoint V) ∈ fixedPoints L (OnePoint V) := by rw [h]
    have h3 (M : Subgroup G) : (v : OnePoint V) ∈ fixedPoints M (OnePoint V) ↔ v ∈ repFixed V M :=
      ⟨fun hv g hg ↦ OnePoint.coe_injective (hv ⟨g, hg⟩),
        fun hv g ↦ congrArg OnePoint.some (hv g g.2)⟩
    rwa [h3, h3] at h2
  rw [sphereFixedDegree, sphereFixedDegree, h1]
  exact selfMapDegree_eq_of_semiconj (Homeomorph.setCongr h) fun _ ↦ rfl

end Degree

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The degree function** `ψ(G) → ℤ`, `(H) ↦ d_H(z)`, of a stable self-map `z ∈ ω₀ᴳ`. -/
def classStemDegree (z : StableStemOver (AdmissibleReps.continuous G))
    (c : SubgroupClassSpace G) : ℤ :=
  Quotient.liftOn c (fun H ↦ stemDegreeOver (AdmissibleReps.continuous G) H.toSubgroup z)
    fun H K h ↦ by
      have h1 : OrbitType.mk H.toSubgroup = OrbitType.mk K.toSubgroup :=
        congrArg SubgroupClassSpace.toOrbitType (Quotient.sound h)
      exact DFunLike.congr_fun (stemDegreeOver_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 h1)) z

@[simp]
theorem classStemDegree_mk (z : StableStemOver (AdmissibleReps.continuous G))
    (H : SubgroupSpace G) : classStemDegree z (.mk H) =
      stemDegreeOver (AdmissibleReps.continuous G) H.toSubgroup z := rfl

variable [CompactSpace G]

/-- **Continuity of the degrees**: for a compact Lie group `G` and `z ∈ ω₀ᴳ` the function
`ψ(G) → ℤ`, `(H) ↦ d_H(z)`, is locally constant. -/
theorem isLocallyConstant_classStemDegree (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (z : StableStemOver (AdmissibleReps.continuous G)) :
    IsLocallyConstant (classStemDegree z) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro c
  induction c using SubgroupClassSpace.ind with | h H => ?_
  obtain ⟨V, hV, f, -, rfl, -⟩ := exists_common_stemClassOver z z
  have hcV : ContinuousSMul G (TrivialLine G × V) :=
    AdmissibleReps.mem_continuous_iff.1 (AdmissibleReps.line_prod_mem hV)
  have h := isGENR_onePoint G (TrivialLine G × V)
  have := h.continuousSMul
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  have hH : IsGENR H.toSubgroup (OnePoint (TrivialLine G × V)) :=
    h.of_monoidHom H.toSubgroup.subtype continuous_subtype_val fun _ _ => rfl
  filter_upwards [SubgroupClassSpace.eventually_exists_fixedPoints_eq (H.subconjugateNear hG)
    (hH.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ H.isClosed))]
  rintro _ ⟨K, -, rfl, hK⟩
  rw [classStemDegree_mk, classStemDegree_mk, stemDegreeOver_stemClassOver_line hV,
    stemDegreeOver_stemClassOver_line hV]
  exact sphereFixedDegree_eq_of_fixedPoints_eq f hK

/-- For a continuous surjective homomorphism `π` of a compact group `K` onto a torus and a prime `p`
the subgroups `P_k = {x | π(x)^(p^k) = 1}` converge to `K`. -/
theorem tendsto_comap_torsionByIn {n : ℕ} {π : G →* (Fin n → Circle)} (hπ : Continuous π)
    (hs : Function.Surjective π) {p : ℕ} (hp : p.Prime)
    (hc : ∀ k, IsClosed (((torsionByIn ⊤ (p ^ k)).comap π : Subgroup G) : Set G)) :
    Tendsto (fun k : ℕ ↦ SubgroupSpace.mk ((torsionByIn ⊤ (p ^ k)).comap π) (hc k)) atTop
      (𝓝 ⊤) := by
  rw [SubgroupSpace.tendsto_top_iff_inter_nonempty]
  intro W hW hne
  have ho : IsOpenMap π := (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hπ.isClosedMap.isQuotientMap hπ hs)).isOpenMap
  obtain ⟨_, ⟨w, hw, rfl⟩, m, hm⟩ :=
    (Cech.dense_torus_orderOf_eq_prime_pow n hp).inter_open_nonempty _ (ho W hW) (hne.image π)
  refine eventually_atTop.2 ⟨m, fun k hk ↦ ⟨w, ⟨Subgroup.mem_top _, ?_⟩, hw⟩⟩
  exact orderOf_dvd_iff_pow_eq_one.1 (hm ▸ pow_dvd_pow p hk)

/-- **Extensions by tori**: if the closed subgroup `H` is normal in the closed subgroup `K` of the
compact Lie group `G` and `K/H` is a torus, then `d_H(z) = d_K(z)` for all `z ∈ ω₀ᴳ`. -/
theorem stemDegreeOver_eq_of_isTorusExtension (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (z : StableStemOver (AdmissibleReps.continuous G)) {H K : Subgroup G}
    (hK : IsClosed (K : Set G)) (h : IsTorusExtension H K) :
    stemDegreeOver (AdmissibleReps.continuous G) H z =
      stemDegreeOver (AdmissibleReps.continuous G) K z := by
  obtain ⟨hHK, n, π, hπ, hs, hker⟩ := h
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨V, hV, f, -, hf, -⟩ := exists_common_stemClassOver z z
  have hcV : ContinuousSMul G (TrivialLine G × V) :=
    AdmissibleReps.mem_continuous_iff.1 (AdmissibleReps.line_prod_mem hV)
  have hX := isGENR_onePoint G (TrivialLine G × V)
  have := hX.continuousSMul
  have hKX : IsGENR K (OnePoint (TrivialLine G × V)) :=
    hX.of_monoidHom K.subtype continuous_subtype_val fun _ _ => rfl
  have key (p : ℕ) (hp : p.Prime) :
      stemDegreeOver (AdmissibleReps.continuous G) H z ≡
        stemDegreeOver (AdmissibleReps.continuous G) K z [ZMOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    have hT : TopologicalGroup.IsFiniteDimRealLieGroup (Fin n → Circle) :=
      isFiniteDimRealLieGroup_pi TopologicalGroup.isFiniteDimRealLieGroup_circle n
    have hfin (k : ℕ) : Finite (torsionByIn (⊤ : Subgroup (Fin n → Circle)) (p ^ k)) :=
      finite_torsionByIn hT (pow_pos hp.pos k)
    have hc (k : ℕ) : IsClosed (((torsionByIn ⊤ (p ^ k)).comap π : Subgroup K) : Set K) :=
      (Set.toFinite ((torsionByIn ⊤ (p ^ k) : Subgroup (Fin n → Circle)) :
        Set (Fin n → Circle))).isClosed.preimage hπ
    obtain ⟨k, hk⟩ := (eventually_fixedPoints_eq_fixedPoints (hKX.finite_range_orbitTypeOf
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK))
      (tendsto_comap_torsionByIn hπ hs hp hc)).exists
    let P : Subgroup K := (torsionByIn ⊤ (p ^ k)).comap π
    let φ : P →* torsionByIn (⊤ : Subgroup (Fin n → Circle)) (p ^ k) :=
      (π.comp P.subtype).codRestrict _ fun x ↦ x.2
    have hφ : Function.Surjective φ := fun t ↦ by
      obtain ⟨x, hx⟩ := hs t.1
      exact ⟨⟨x, show π x ∈ _ from hx ▸ t.2⟩, Subtype.ext hx⟩
    have h1 := stemDegreeAny_modEq_of_isPGroup (isPGroup_torsionByIn ⊤ k)
      (K.subtype.comp P.subtype) hφ (StableStemOver.toStableStem _ z)
    have h2 : φ.ker.map (K.subtype.comp P.subtype) = H := by
      ext g
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h3 : (x : K) ∈ π.ker := congrArg Subtype.val hx
        rw [hker] at h3
        exact h3
      · intro hg
        have h3 : (⟨g, hHK hg⟩ : K) ∈ π.ker := hker ▸ hg
        have h4 : π ⟨g, hHK hg⟩ = 1 := h3
        exact ⟨⟨⟨g, hHK hg⟩, show π ⟨g, hHK hg⟩ ∈ torsionByIn ⊤ (p ^ k) from
          h4 ▸ one_mem _⟩, Subtype.ext h4, rfl⟩
    have h3 : stemDegreeOver (AdmissibleReps.continuous G) (K.subtype.comp P.subtype).range z =
        stemDegreeOver (AdmissibleReps.continuous G) K z := by
      rw [← hf, stemDegreeOver_stemClassOver_line hV, stemDegreeOver_stemClassOver_line hV]
      refine sphereFixedDegree_eq_of_fixedPoints_eq f (Set.ext fun x ↦ ?_)
      have h4 : x ∈ fixedPoints P (OnePoint (TrivialLine G × V)) ↔
          x ∈ fixedPoints K (OnePoint (TrivialLine G × V)) :=
        iff_of_eq (congrArg (x ∈ ·) hk)
      refine Iff.trans ⟨fun hx y ↦ hx ⟨_, y, rfl⟩, ?_⟩ h4
      rintro hx ⟨_, y, rfl⟩
      exact hx y
    rw [h2] at h1
    exact h1.trans (congrArg (· % (p : ℤ)) h3)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes
    ((stemDegreeOver (AdmissibleReps.continuous G) K z -
      stemDegreeOver (AdmissibleReps.continuous G) H z).natAbs + 1)
  have h1 := Int.modEq_iff_dvd.1 (key p hpp)
  exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 (by rw [Int.abs_eq_natAbs]; omega))).symm

end TopComb
