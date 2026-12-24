module

public import TopComb.Cech.ProjectiveRingThom
public import TopComb.CompactLie.RankOneConnected

/-!
# Free actions of compact connected Lie groups of rank one on products

Let `K` be a nontrivial compact connected Lie group of rank at most one, so `K` is `S¹`, `S³` or
`SO(3)`. It has a Thom class over `ℚ` of degree `2` or `4`
(`TopComb.exists_thomGroup_of_lieRank_le_one`).

* `TopComb.exists_cohomology_orbit_prod_ne_zero_of_lieRank_le_one`: if `K` acts freely on compact
  connected spaces `A` and `P` with `Ȟⁱ(A; ℚ) = 0 = Ȟⁱ(P; ℚ)` for `i ≥ n`, then the orbit space of
  the diagonal action on `A × P` is not a rational cohomology `n`-sphere: `Ȟⁱ((A × P)/K; ℚ) ≠ 0`
  for some `0 < i < n`.

This is the cohomological part of Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.6.1 (pp. 196–198), where `A = G/H`, `P` is a component of `M^H`, `K` is the identity
component of `N(H)/H`, and `(A × P)/K` is `M`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Quaternion TopComb.Cech TopComb.RankOne

namespace TopComb

universe u

/-- **Thom classes in rank one.** A nontrivial compact connected Lie group of rank at most one is
isomorphic to a group `G` with a rational Thom class of degree `d ≥ 2`; here `d = 2` for the circle,
and `d = 4` for `S³` and `SO(3)`. -/
theorem exists_thomGroup_of_lieRank_le_one {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [ConnectedSpace K] [Nontrivial K]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hr : lieRank (⊤ : Subgroup K) ≤ 1) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : PathConnectedSpace G) (d : ℕ)
      (V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G) (Prod.snd ⁻¹' orbitCylBottom G G)
        (Smith.fieldCoeff.{0, u} ℚ) d), 2 ≤ d ∧ EvenThom.IsThomGroup G V ∧
          Nonempty (K ≃ₜ* G) := by
  have := hK.t2Space
  have := hK.isTopologicalGroup
  rcases classification_of_lieRank_le_one hK hr with h | ⟨⟨e⟩⟩ | ⟨ψ, hψ, hs, hker⟩
  · exact absurd h (not_subsingleton K)
  · obtain ⟨V, hV⟩ := EvenThom.exists_isThomGroup_circle.{u, 0} ℚ
    exact ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 2, V, le_rfl, hV, ⟨e⟩⟩
  · have : CompactSpace (unitary ℍ[ℝ]) := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
    have : Finite ψ.ker := by
      refine Set.Finite.subset (s := {q : unitary ℍ[ℝ] | (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1}) ?_
        fun q hq => hker q hq
      exact ((Set.toFinite {(1 : ℍ[ℝ]), -1}).preimage Subtype.val_injective.injOn)
    obtain ⟨V, hV⟩ := EvenThom.exists_isThomGroup_quotient ψ.ker
      (IsUnit.mk0 _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
      (EvenThom.isThomGroup_unitQuaternion.{u, 0} ℚ)
    have : IsClosed (ψ.ker : Set (unitary ℍ[ℝ])) := isClosed_singleton.preimage hψ
    let e : (unitary ℍ[ℝ] ⧸ ψ.ker) ≃* K := QuotientGroup.quotientKerEquivOfSurjective ψ hs
    have he : Continuous e := continuous_quot_lift _ hψ
    let e' : (unitary ℍ[ℝ] ⧸ ψ.ker) ≃ₜ* K :=
      { e with
        continuous_toFun := he
        continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }
    exact ⟨unitary ℍ[ℝ] ⧸ ψ.ker, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Quotient.instPathConnectedSpace, 4, V, by norm_num, hV, ⟨e'.symm⟩⟩

/-- **Products are not total spaces over spheres.** Let `K` be a nontrivial compact connected Lie
group of rank at most one acting freely on nonempty compact connected Hausdorff spaces `A` and `P`
with `Ȟⁱ(A; ℚ) = 0 = Ȟⁱ(P; ℚ)` for `i ≥ n`, and suppose that `Ȟⁱ(A/K; ℚ)` and `Ȟⁱ(P/K; ℚ)` vanish
for large `i`. Then `Ȟⁱ((A × P)/K; ℚ) ≠ 0` for some `0 < i < n`. -/
theorem exists_cohomology_orbit_prod_ne_zero_of_lieRank_le_one {K : Type*} [Group K]
    [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K] [Nontrivial K]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hr : lieRank (⊤ : Subgroup K) ≤ 1)
    {A P : Type u} [TopologicalSpace A] [TopologicalSpace P] [MulAction K A] [MulAction K P]
    [ContinuousSMul K A] [ContinuousSMul K P] [CompactSpace A] [CompactSpace P] [T2Space A]
    [T2Space P] [ConnectedSpace A] [ConnectedSpace P]
    (hAf : ∀ (g : K) (x : A), g • x = x → g = 1) (hPf : ∀ (g : K) (x : P), g • x = x → g = 1)
    {n : ℕ}
    (hA : ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} A ∅ (Smith.fieldCoeff.{0, u} ℚ) i))
    (hP : ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} P ∅ (Smith.fieldCoeff.{0, u} ℚ) i))
    (hA' : ∃ N, ∀ i, N ≤ i → Subsingleton
      (cohomology PUnit.{1} (orbitRel.Quotient K A) ∅ (Smith.fieldCoeff.{0, u} ℚ) i))
    (hP' : ∃ N, ∀ i, N ≤ i → Subsingleton
      (cohomology PUnit.{1} (orbitRel.Quotient K P) ∅ (Smith.fieldCoeff.{0, u} ℚ) i)) :
    ∃ i, 0 < i ∧ i < n ∧ Nontrivial (cohomology PUnit.{1} (orbitRel.Quotient K (A × P)) ∅
      (Smith.fieldCoeff.{0, u} ℚ) i) := by
  obtain ⟨G, _, _, _, _, _, _, d, V, hd, hT, ⟨e⟩⟩ :=
    exists_thomGroup_of_lieRank_le_one.{u} hK hr
  -- the actions of the group `G` with a Thom class
  let f : G →* K := e.symm.toMulEquiv.toMonoidHom
  have hf : Continuous f := e.symm.continuous
  have hfs : Function.Surjective f := e.symm.surjective
  have hf1 : ∀ g, f g = 1 → g = 1 := fun g hg => e.symm.injective (hg.trans (map_one e.symm).symm)
  let _ : MulAction G A := MulAction.compHom A f
  let _ : MulAction G P := MulAction.compHom P f
  have hsA : ∀ (g : G) (x : A), g • x = f g • x := fun _ _ => rfl
  have hsP : ∀ (g : G) (x : P), g • x = f g • x := fun _ _ => rfl
  have : ContinuousSMul G A := ⟨(hf.comp continuous_fst).smul continuous_snd⟩
  have : ContinuousSMul G P := ⟨(hf.comp continuous_fst).smul continuous_snd⟩
  have hAf' : ∀ (g : G) (x : A), g • x = x → g = 1 := fun g x h => hf1 g (hAf _ x h)
  have hPf' : ∀ (g : G) (x : P), g • x = x → g = 1 := fun g x h => hf1 g (hPf _ x h)
  -- the orbit spaces agree
  have key : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [MulAction K X],
      (∀ (g : G) (x : X), g • x = f g • x) →
        Nonempty (orbitRel.Quotient G X ≃ₜ orbitRel.Quotient K X) := by
    intro X _ _ _ h
    have hr : orbitRel G X = orbitRel K X := by
      ext x y
      rw [orbitRel_apply, orbitRel_apply]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨f g, (h g y).symm⟩
      · rintro ⟨g, rfl⟩
        obtain ⟨g, rfl⟩ := hfs g
        exact ⟨g, h g y⟩
    change Nonempty (Quotient (orbitRel G X) ≃ₜ Quotient (orbitRel K X))
    rw [hr]
    exact ⟨Homeomorph.refl _⟩
  have hiso : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (h : Y ≃ₜ Z) (i : ℕ),
      Nonempty (cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, u} ℚ) i ≃ₗ[ℚ]
        cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} ℚ) i) := fun h i =>
    ⟨(cohomologyIsoOfHomeomorph .rel _ i h (A := ∅) (B := ∅) preimage_empty).toLinearEquiv⟩
  obtain ⟨eA⟩ := key A hsA
  obtain ⟨eP⟩ := key P hsP
  obtain ⟨eX⟩ := key (A × P) fun g x => Prod.ext (hsA g x.1) (hsP g x.2)
  have htop : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
      [MulAction G X] [ContinuousSMul G X] {Z : Type u} [TopologicalSpace Z]
      (_ : orbitRel.Quotient G X ≃ₜ Z),
      (∀ (g : G) (x : X), g • x = x → g = 1) →
      (∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} ℚ) i)) →
      (∃ N, ∀ i, N ≤ i → Subsingleton (cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, u} ℚ) i)) →
      ∃ a, d ≤ a + 1 ∧ a < n ∧
        Nontrivial (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} ℚ) a) := by
    intro X _ _ _ _ _ _ Z _ h hfr h1 ⟨N, hN⟩
    have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
    obtain ⟨a, ha, hna⟩ := EvenThom.exists_degree_of_free hT hd hfr finitistic_of_compactSpace
      ⟨N, fun i hi => by
        have := hN i hi
        obtain ⟨φ⟩ := hiso h i
        exact φ.symm.injective.subsingleton⟩
    refine ⟨a, ha, ?_, hna⟩
    by_contra h2
    exact not_subsingleton_iff_nontrivial.2 hna (h1 a (not_lt.1 h2))
  obtain ⟨a, ha, han, hna⟩ := htop eA hAf' hA hA'
  obtain ⟨p, hp, hpn, hnp⟩ := htop eP hPf' hP hP'
  obtain ⟨i, h0, hi, hni⟩ := EvenThom.exists_cohomology_orbit_prod_ne_zero hT hd
    (fun g x h => hAf' g x.1 (congrArg Prod.fst h)) ha hp han hpn hna hnp
  obtain ⟨φ⟩ := hiso eX i
  exact ⟨i, h0, hi, φ.toEquiv.nontrivial⟩

end TopComb
