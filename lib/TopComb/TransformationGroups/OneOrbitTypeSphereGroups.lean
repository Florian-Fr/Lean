module

public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TopComb.TransformationGroups.FreeActionsSpheresLie
public import TopComb.TransformationGroups.OneOrbitTypeSphere

/-!
# The groups which act freely on spheres with one orbit type

* `TopComb.nonempty_continuousMulEquiv_of_lieRank_le_one`: a nontrivial compact connected Lie group
  of rank at most one is isomorphic to `S¹`, to `S³` (the unit quaternions) or to `SO(3)`.
* `TopComb.not_free_specialOrthogonalGroup`: `SO(3)` does not act freely on a mod 2 cohomology
  sphere, since it contains `ℤ₂ ⊕ ℤ₂`.
* `TopComb.isTransitive_or_free_of_connected`, with the statement of Bredon, *Introduction to
  Compact Transformation Groups*, Theorem IV.6.1 (p. 196).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Quaternion TopComb.Cech TopComb.RankOne Matrix

namespace TopComb

universe u

/-- A continuous homomorphism of a compact group onto a Hausdorff group with kernel `N` induces an
isomorphism of topological groups `Q/N ≅ G`. -/
theorem nonempty_quotient_continuousMulEquiv {Q G : Type*} [Group Q] [TopologicalSpace Q]
    [CompactSpace Q] [Group G] [TopologicalSpace G] [T2Space G] {ψ : Q →* G} (hψ : Continuous ψ)
    (hs : Function.Surjective ψ) {N : Subgroup Q} [N.Normal] (hN : ψ.ker = N) :
    Nonempty (Q ⧸ N ≃ₜ* G) := by
  subst hN
  let e : Q ⧸ ψ.ker ≃* G := QuotientGroup.quotientKerEquivOfSurjective ψ hs
  have he : Continuous e := continuous_quot_lift _ hψ
  exact ⟨{ e with
    continuous_toFun := he
    continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }⟩

/-- **Quotients of a compact group with the same kernel are isomorphic.** Let `ψ : Q → G` and
`φ : Q → S` be continuous homomorphisms of a compact group onto Hausdorff groups with the same
kernel. Then `G ≅ S`. -/
theorem nonempty_continuousMulEquiv_of_ker_eq {Q G S : Type*} [Group Q] [TopologicalSpace Q]
    [CompactSpace Q] [Group G] [TopologicalSpace G] [T2Space G] [Group S] [TopologicalSpace S]
    [T2Space S] {ψ : Q →* G} (hψ : Continuous ψ) (hψs : Function.Surjective ψ) {φ : Q →* S}
    (hφ : Continuous φ) (hφs : Function.Surjective φ) (h : ψ.ker = φ.ker) :
    Nonempty (G ≃ₜ* S) := by
  obtain ⟨e⟩ := nonempty_quotient_continuousMulEquiv hψ hψs h
  obtain ⟨e'⟩ := nonempty_quotient_continuousMulEquiv hφ hφs rfl
  exact ⟨e.symm.trans e'⟩

/-- **The double cover `S³ → SO(3)`** by unit quaternions: a continuous homomorphism onto `SO(3)`
with kernel `{1, -1}`. -/
theorem exists_unitQuaternion_hom_specialOrthogonalGroup :
    ∃ φ : unitary ℍ[ℝ] →* specialOrthogonalGroup (Fin 3) ℝ, Continuous φ ∧
      Function.Surjective φ ∧ ∀ q, φ q = 1 ↔ (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1 := by
  let e := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup
  refine ⟨TauCeti.SU2.toSO3.comp e.toMulEquiv.toMonoidHom,
    TauCeti.SU2.continuous_toSO3.comp e.continuous,
    TauCeti.SU2.toSO3_surjective.comp e.surjective, fun q => ?_⟩
  change TauCeti.SU2.toSO3 (e q) = 1 ↔ _
  rw [TauCeti.SU2.toSO3_eq_one_iff]
  have hq : ((e q : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toComplexMatrix (q : ℍ[ℝ]) :=
    (congrArg Subtype.val (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply q)).trans
      (Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply q)
  rw [hq]
  have hinj := Quaternion.toComplexMatrix_injective
  constructor
  · rintro (h | h)
    · exact Or.inl (hinj (h.trans (map_one _).symm))
    · exact Or.inr (hinj (h.trans (by rw [map_neg, map_one])))
  · rintro (h | h)
    · exact Or.inl (by rw [h, map_one])
    · exact Or.inr (by rw [h, map_neg, map_one])

/-- **Compact connected Lie groups of rank one**: a nontrivial compact connected Lie group of rank
at most one is isomorphic to the circle group `S¹`, to the group `S³` of unit quaternions or to
`SO(3)`. -/
theorem nonempty_continuousMulEquiv_of_lieRank_le_one {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hr : lieRank (⊤ : Subgroup G) ≤ 1) :
    Nonempty (G ≃ₜ* Circle) ∨ Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
      Nonempty (G ≃ₜ* specialOrthogonalGroup (Fin 3) ℝ) := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  have : CompactSpace (unitary ℍ[ℝ]) := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
  rcases classification_of_lieRank_le_one hG hr with h | h | ⟨ψ, hψ, hs, hker⟩
  · exact absurd h (not_subsingleton G)
  · exact Or.inl h
  refine Or.inr ?_
  by_cases h1 : ψ (-1) = 1
  · obtain ⟨φ, hφ, hφs, hφk⟩ := exists_unitQuaternion_hom_specialOrthogonalGroup
    refine Or.inr (nonempty_continuousMulEquiv_of_ker_eq hψ hs hφ hφs (Subgroup.ext fun q => ?_))
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hφk]
    refine ⟨hker q, ?_⟩
    rintro (h | h)
    · rw [show q = 1 from Subtype.ext h, map_one]
    · rwa [show q = -1 from Subtype.ext h]
  · refine Or.inl (nonempty_continuousMulEquiv_of_ker_eq hψ hs (φ := MonoidHom.id _)
      continuous_id Function.surjective_id (Subgroup.ext fun q => ?_))
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    refine ⟨fun h => ?_, fun h => by rw [show q = 1 from h, map_one]⟩
    rcases hker q h with h' | h'
    · exact Subtype.ext h'
    · exact absurd (by rwa [show q = -1 from Subtype.ext h'] at h) h1

/-- The diagonal entries `a, ab, b` for signs `a, b`. -/
def signVector (s : ℤˣ × ℤˣ) : Fin 3 → ℝ :=
  ![((s.1 : ℤ) : ℝ), (((s.1 * s.2 : ℤˣ) : ℤ) : ℝ), ((s.2 : ℤ) : ℝ)]

theorem signVector_mul (s t : ℤˣ × ℤˣ) (i : Fin 3) :
    signVector (s * t) i = signVector s i * signVector t i := by
  fin_cases i
  · simp [signVector]
  · simp [signVector]
    ring
  · simp [signVector]

theorem signVector_one (i : Fin 3) : signVector 1 i = 1 := by
  fin_cases i <;> simp [signVector]

theorem diagonal_signVector_mem (s : ℤˣ × ℤˣ) :
    diagonal (signVector s) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, diagonal_transpose,
    diagonal_mul_diagonal, det_diagonal, Fin.prod_univ_three]
  have hs : s * s = 1 := by revert s; decide
  constructor
  · rw [← diagonal_one]
    congr 1
    ext i
    change signVector s i * signVector s i = 1
    rw [← signVector_mul, hs, signVector_one]
  · obtain ⟨a, b⟩ := s
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [signVector]

/-- The diagonal matrices `diag(a, ab, b)` of `SO(3)` for signs `a, b`, a group `ℤ₂ ⊕ ℤ₂`. -/
def signDiagonal : (ℤˣ × ℤˣ) →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun s := ⟨diagonal (signVector s), diagonal_signVector_mem s⟩
  map_one' := Subtype.ext ((congrArg diagonal (funext signVector_one)).trans diagonal_one)
  map_mul' s t := Subtype.ext ((congrArg diagonal (funext (signVector_mul s t))).trans
    (diagonal_mul_diagonal _ _).symm)

theorem signDiagonal_injective : Function.Injective signDiagonal := by
  intro s t h
  have h : signVector s = signVector t := diagonal_injective (congrArg Subtype.val h)
  have h0 : ((s.1 : ℤ) : ℝ) = ((t.1 : ℤ) : ℝ) := congrFun h 0
  have h2 : ((s.2 : ℤ) : ℝ) = ((t.2 : ℤ) : ℝ) := congrFun h 2
  exact Prod.ext (Units.ext (by exact_mod_cast h0)) (Units.ext (by exact_mod_cast h2))

/-- **`SO(3)` does not act freely on mod 2 spheres** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.6.1 (p. 198)): it contains `ℤ₂ ⊕ ℤ₂`, which does not
act freely on a mod 2 cohomology sphere by Theorem III.8.1. -/
theorem not_free_specialOrthogonalGroup {G : Type*} [Group G] [TopologicalSpace G]
    (e : G ≃ₜ* specialOrthogonalGroup (Fin 3) ℝ) {X : Type u} [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)
    {n : ℕ} (hS : IsModCohomologySphere 2 X n) : ¬ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  intro hfree
  let f : (ℤˣ × ℤˣ) →* G := e.symm.toMulEquiv.toMonoidHom.comp signDiagonal
  have hf : Function.Injective f := e.symm.injective.comp signDiagonal_injective
  let _ : MulAction (ℤˣ × ℤˣ) X := MulAction.compHom X f
  have : ContinuousConstSMul (ℤˣ × ℤˣ) X := ⟨fun c => continuous_const_smul (f c)⟩
  have hcard : Nat.card (ℤˣ × ℤˣ) = 2 ^ 2 := by simp
  refine not_free_of_card_eq_prime_sq (p := 2) hX hcard (fun h => ?_) hS
    fun c x hx => hf ((hfree (f c) x hx).trans (map_one f).symm)
  have hsq : ∀ g : ℤˣ × ℤˣ, g ^ 2 = 1 := by decide
  obtain ⟨g, hg⟩ := h.exists_generator
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (hsq g)
  rw [h1, hcard] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by norm_num)

/-- **Theorem IV.6.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 196). Let `G` be
a nontrivial compact connected Lie group acting effectively and locally smoothly on a compact simply
connected `n`-manifold `M` which is a rational cohomology `n`-sphere, with precisely one orbit type.
Then `G` is transitive on `M`, or `G` acts freely on `M` and is isomorphic to the circle group `S¹`,
to the group `S³` of unit quaternions or to `SO(3)`. If `M` is a mod 2 cohomology `n`-sphere, then
`SO(3)` does not occur in the second case. -/
theorem isTransitive_or_free_of_connected {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M]
    (hX : IsLocallySmooth G M) (hS : IsRatCohomologySphere M n) {H : Subgroup G}
    (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) :
    (∀ x : M, orbit G x = univ) ∨
      ((∀ (g : G) (x : M), g • x = x → g = 1) ∧
        (Nonempty (G ≃ₜ* Circle) ∨ Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
          (Nonempty (G ≃ₜ* specialOrthogonalGroup (Fin 3) ℝ) ∧
            ¬ IsModCohomologySphere 2 M n))) := by
  refine (isTransitive_or_free_of_isOrbitOfType hG hX hS hH).imp_right fun ⟨hfree, hr⟩ =>
    ⟨hfree, ?_⟩
  refine (nonempty_continuousMulEquiv_of_lieRank_le_one hG hr).imp_right
    (Or.imp_right fun ⟨e⟩ => ⟨⟨e⟩, fun h2 => ?_⟩)
  exact not_free_specialOrthogonalGroup e finitistic_of_compactSpace h2 hfree

end TopComb
