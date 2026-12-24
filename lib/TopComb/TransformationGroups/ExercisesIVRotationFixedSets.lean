module

public import TopComb.TransformationGroups.ExercisesIVCodimensionOneSlice
public import TopComb.TransformationGroups.ExercisesIVConnectedFixedSets
public import TopComb.TransformationGroups.ExercisesIVRotationQuotients
public import TopComb.TransformationGroups.OneOrbitTypeSphereGroups
import TopComb.TransformationGroups.OverHigherDisksSpheres
import TauCeti.Topology.Homotopy.Covering
import Mathlib.Topology.Covering.Quotient

/-!
# Representations and fixed sets of the rotation group

Two facts which are used for Exercise IV.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 222.

* `not_transitive_of_finite`: there is no orthogonal representation of `SO(3)` which is transitive
  on the unit sphere of `ℝᵐ`, `m ≥ 3`, with finite isotropy groups. In fact the isotropy groups
  would be trivial, as the unit sphere is simply connected, and `ℤ₂ ⊕ ℤ₂` does not act freely on a
  sphere.
* `eq_or_eq_or_eq_of_isClosed`: let a compact Lie group act locally smoothly on a mod `2` cohomology
  sphere and let `k` be an element whose order is a power of `2`. If the fixed set of `k` is the
  disjoint union of two nonempty closed sets, then it has at most two points.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module Matrix
open scoped Pointwise

namespace TopComb

open RotationGroup

/-- **No stationary points** (used for Exercise IV.8 of Bredon, *Introduction to Compact
Transformation Groups*, p. 222). The group `SO(3)` has no orthogonal representation which is
transitive on the unit sphere of `ℝᵐ`, `m ≥ 3`, with finite isotropy groups. -/
theorem not_transitive_of_finite {K : Subgroup SO3} (hK : K = ⊤) {m : ℕ} (hm : 3 ≤ m)
    {ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ} (hρ : Continuous ρ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ = 1) {L : Subgroup K} [Finite L]
    (hL : ∀ k : K, orthogonalOp ρ k v = v ↔ k ∈ L)
    (htr : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 → ∃ k : K, orthogonalOp ρ k v = w) :
    False := by
  have hmem : ∀ A : SO3, A ∈ K := fun A => hK ▸ Subgroup.mem_top A
  have hKc : IsClosed (K : Set SO3) := by
    rw [hK]
    exact isClosed_univ
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : PathConnectedSpace K :=
    (show Surjective fun A : SO3 => (⟨A, hmem A⟩ : K) from fun A => ⟨A, rfl⟩).pathConnectedSpace
      (continuous_id.subtype_mk _)
  -- the isotropy group `L` is trivial, as the unit sphere is simply connected
  obtain ⟨e⟩ := nonempty_quotient_homeomorph_unit_sphere hρ hv hL htr
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let e' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1 ≃ₜ
      {w : EuclideanSpace ℝ (Fin (m' + 1)) | w ∈ (⊤ : Submodule ℝ _) ∧ ‖w‖ = 1} :=
    Homeomorph.setCongr (by ext w; simp)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1) :=
    simplyConnectedSpace_euclideanSphere (by omega)
  have : SimplyConnectedSpace (K ⧸ L) :=
    (e.trans e'.symm).toHomotopyEquiv.simplyConnectedSpace
  have hinj : Injective (QuotientGroup.mk (s := L)) :=
    (L.isQuotientCoveringMap (toFinite (L : Set K)).isDiscrete).isCoveringMap.injective
  have hL1 : ∀ k ∈ L, k = 1 := fun k hk => hinj (QuotientGroup.eq.2 (by simpa using inv_mem hk))
  -- the elements of `ℤ₂ ⊕ ℤ₂` act as `-1`
  let σ : ℤˣ × ℤˣ → K := fun s => ⟨signDiagonal s, hmem _⟩
  have hneg : ∀ s : ℤˣ × ℤˣ, s ≠ 1 → ∀ w, orthogonalOp ρ (σ s) w = -w := by
    intro s hs w
    have hss : σ s * σ s = 1 := Subtype.ext (by
      change signDiagonal s * signDiagonal s = 1
      rw [← map_mul, show s * s = 1 from Prod.ext (Int.units_mul_self _) (Int.units_mul_self _),
        map_one])
    set z := w + orthogonalOp ρ (σ s) w with hz
    have hσz : orthogonalOp ρ (σ s) z = z := by
      rw [hz, map_add, ← orthogonalOp_mul_apply, hss, orthogonalOp_one]
      exact add_comm _ _
    have hz0 : z = 0 := by
      by_contra hz0
      obtain ⟨k, hk⟩ := htr (‖z‖⁻¹ • z) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)])
      have h1 : orthogonalOp ρ (k⁻¹ * σ s * k) v = v := by
        rw [orthogonalOp_mul_apply, hk, orthogonalOp_mul_apply, map_smul, hσz, ← hk,
          ← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
        rfl
      have h2 := hL1 _ ((hL _).1 h1)
      have h3 : σ s = 1 := by
        rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h2
        exact h2
      exact hs (signDiagonal_injective ((congrArg Subtype.val h3).trans (map_one _).symm))
    exact (neg_eq_of_add_eq_zero_right (hz ▸ hz0 : w + orthogonalOp ρ (σ s) w = 0)).symm
  have h1 := hneg (-1, 1) (by decide) v
  have h2 := hneg (1, -1) (by decide) v
  have h3 := hneg (-1, -1) (by decide) v
  have h4 : σ (-1, -1) = σ (-1, 1) * σ (1, -1) := Subtype.ext (by
    change signDiagonal _ = signDiagonal _ * signDiagonal _
    rw [← map_mul]
    rfl)
  rw [h4, orthogonalOp_mul_apply, h2, map_neg, h1, neg_neg] at h3
  have hv0 : v = 0 := by
    have h5 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h3
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [hv0, norm_zero] at hv
  exact zero_ne_one hv

universe u

/-- **Disconnected fixed sets have at most two points** (used for Exercise IV.8 of Bredon,
*Introduction to Compact Transformation Groups*, p. 222). Let a compact Lie group `G` act locally
smoothly on the compact, Hausdorff, second countable space `X`, a mod `2` cohomology sphere, and let
`k ∈ G` have order a power of `2`. If the fixed set of `k` is the union of two disjoint nonempty
closed sets, then it has at most two points. -/
theorem eq_or_eq_or_eq_of_isClosed {G : Type*} {X : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {n : ℕ} (hS : Cech.IsModCohomologySphere 2 X n) {k : G} {j : ℕ}
    (hk : k ^ 2 ^ j = 1) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hfix : ∀ x : X, k • x = x ↔ x ∈ A ∪ B) (hA' : A.Nonempty) (hB' : B.Nonempty) {x y z : X}
    (hx : k • x = x) (hy : k • y = y) (hz : k • z = z) : x = y ∨ x = z ∨ y = z := by
  have := hG.t2Space
  have hfin : IsOfFinOrder k := isOfFinOrder_iff_pow_eq_one.2 ⟨2 ^ j, by positivity, hk⟩
  have hZfin : Finite (Subgroup.zpowers k) := hfin.finite_zpowers
  have hp : IsPGroup 2 (Subgroup.zpowers k) := by
    rintro ⟨_, i, rfl⟩
    refine ⟨j, Subtype.ext ?_⟩
    change (k ^ i) ^ 2 ^ j = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hk, _root_.one_zpow]
  have hmem : ∀ x : X, x ∈ fixedPoints (Subgroup.zpowers k) X ↔ k • x = x := fun x => by
    constructor
    · exact fun h => h ⟨k, Subgroup.mem_zpowers k⟩
    · rintro h ⟨g, hg⟩
      have : Subgroup.zpowers k ≤ stabilizer G x := (Subgroup.zpowers_le).2 h
      exact this hg
  have hTc : IsClosed (Subgroup.zpowers k : Set G) := (toFinite _).isClosed
  have hsph := Cech.fixed_isModCohomologySphere hp Cech.finitistic_of_compactSpace hS
  have hF : IsClosed (fixedPoints (Subgroup.zpowers k) X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := Subgroup.zpowers k) (X := X)
  have : CompactSpace (fixedPoints (Subgroup.zpowers k) X) :=
    isCompact_iff_compactSpace.1 hF.isCompact
  have h1 : IsEmpty (fixedPoints (Subgroup.zpowers k) X) ∨
      ∃ r, Cech.IsModCohomologySphere 2 (fixedPoints (Subgroup.zpowers k) X) r := by
    rcases hsph with ⟨h, -⟩ | ⟨r, -, h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, h⟩
  rcases preconnectedSpace_or_finite_fixedPoints_of_isModCohomologySphere hG hX hTc h1 with h | h
  · -- the fixed set is not connected
    have h2 : IsPreconnected (fixedPoints (Subgroup.zpowers k) X) :=
      isPreconnected_iff_preconnectedSpace.2 h
    have hsub : fixedPoints (Subgroup.zpowers k) X ⊆ A ∪ B := fun w hw =>
      (hfix w).1 ((hmem w).1 hw)
    obtain ⟨a, ha⟩ := hA'
    obtain ⟨b, hb⟩ := hB'
    obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_closed_iff.1 h2 A B hA hB hsub
      ⟨a, (hmem a).2 ((hfix a).2 (Or.inl ha)), ha⟩ ⟨b, (hmem b).2 ((hfix b).2 (Or.inr hb)), hb⟩
    exact absurd hwB (disjoint_left.1 hAB hwA)
  · obtain ⟨r, hr⟩ := h1.resolve_left (fun h => h.false ⟨x, (hmem x).2 hx⟩)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard := natCard_le_two_of_isModCohomologySphere hr
    by_contra! hcon
    have h3 : Function.Injective
        (![⟨x, (hmem x).2 hx⟩, ⟨y, (hmem y).2 hy⟩, ⟨z, (hmem z).2 hz⟩] :
          Fin 3 → fixedPoints (Subgroup.zpowers k) X) := by
      intro i j hij
      have := hcon.1
      have := hcon.2.1
      have := hcon.2.2
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]
    have := Nat.card_le_card_of_injective _ h3
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega

end TopComb
