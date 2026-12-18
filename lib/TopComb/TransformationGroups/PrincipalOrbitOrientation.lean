module

public import TopComb.TransformationGroups.PrincipalOrientation
public import TopComb.TransformationGroups.StrataEstimates
public import TopComb.TransformationGroups.StrataHomogeneous

/-!
# Orientability of principal and special exceptional orbits of locally smooth actions

Bredon, *Introduction to Compact Transformation Groups*, Proposition IV.3.11 (p. 185), for a
compact Lie group `G` acting locally smoothly on a Hausdorff, second countable space `M` that is
locally Euclidean of dimension `n` and `R`-orientable, with `M/G` connected:

* `TopComb.IsPrincipalOrbit.isOrientable_orbit`: principal orbits are `R`-orientable (`G_x` acts
  trivially on a linear slice, Theorem IV.3.2 (iii));
* `TopComb.IsSpecialExceptionalOrbit.not_isOrientable_orbit`: if `2 ≠ 0` in `R` and the principal
  orbits are connected, special exceptional orbits are not `R`-orientable. The fixed set of `G_x`
  in a linear slice `ℝᵐ` is a hyperplane `u^⊥`, so each element of `G_x` acts on `ℝᵐ` trivially
  or by the reflection in `u^⊥` (`TopComb.exists_unitReflection_of_finrank_orthogonalFixed`), and
  `e⁻¹(u)` lies on a principal orbit (Theorem IV.3.2 (i)).

Orbits of compact Lie groups are locally Euclidean
(`TopComb.exists_isLocallyEuclidean_orbit`).
-/

@[expose] public section

noncomputable section

open Set MulAction Module
open scoped RealInnerProductSpace

namespace TopComb

universe u v

/-! ### Orthogonal representations whose fixed set is a hyperplane -/

section Hyperplane

variable {L : Type*} [Group L] {m : ℕ}

/-- **Representations fixing a hyperplane act by reflections**: if the fixed vectors of an
orthogonal representation `ρ : L →* O(m)` form a hyperplane, there is a unit vector `u` such that
each `ρ(l)` is the identity or the reflection in `u^⊥`. -/
theorem exists_unitReflection_of_finrank_orthogonalFixed
    (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (hF : finrank ℝ (orthogonalFixed ρ) + 1 = m) :
    ∃ (u : EuclideanSpace ℝ (Fin m)) (hu : ‖u‖ = 1), ∀ l : L,
      (∀ v, orthogonalOp ρ l v = v) ∨ ∀ v, orthogonalOp ρ l v = unitReflection u hu v := by
  set F := orthogonalFixed ρ
  have hFc : finrank ℝ Fᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal F
    rw [finrank_euclideanSpace_fin] at this
    omega
  have : Nontrivial Fᗮ := Module.nontrivial_of_finrank_eq_succ hFc
  obtain ⟨w, hw⟩ := exists_ne (0 : Fᗮ)
  have hw' : (w : EuclideanSpace ℝ (Fin m)) ≠ 0 := fun h => hw (Subtype.ext h)
  set u := (‖(w : EuclideanSpace ℝ (Fin m))‖⁻¹ : ℝ) • (w : EuclideanSpace ℝ (Fin m))
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw'
  have huF : u ∈ Fᗮ := Fᗮ.smul_mem _ w.2
  clear_value u
  have hu0 : (⟨u, huF⟩ : Fᗮ) ≠ 0 := fun h => by
    have := congrArg (fun z : Fᗮ => ‖(z : EuclideanSpace ℝ (Fin m))‖) h
    simp [hu] at this
  have hline : ∀ y ∈ Fᗮ, ∃ c : ℝ, c • u = y := fun y hy => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hu0).1 hFc ⟨y, hy⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hdec : ∀ v, v - ⟪v, u⟫ • u ∈ F := by
    intro v
    rw [← Submodule.orthogonal_orthogonal F, Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨c, rfl⟩ := hline y hy
    rw [inner_smul_left, inner_sub_right, inner_smul_right, huu, real_inner_comm]
    simp
  refine ⟨u, hu, fun l => ?_⟩
  obtain ⟨c, hc⟩ := hline _ (orthogonalOp_mem_orthogonal ρ l huF)
  have hc1 : |c| = 1 := by
    have := congrArg norm hc
    rwa [norm_orthogonalOp_apply, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
  have hρv : ∀ v, orthogonalOp ρ l v = v - ⟪v, u⟫ • u + (⟪v, u⟫ * c) • u := by
    intro v
    have h1 := mem_orthogonalFixed.1 (hdec v) l
    calc orthogonalOp ρ l v = orthogonalOp ρ l (v - ⟪v, u⟫ • u) + ⟪v, u⟫ • orthogonalOp ρ l u := by
          rw [← map_smul, ← map_add, sub_add_cancel]
      _ = v - ⟪v, u⟫ • u + (⟪v, u⟫ * c) • u := by rw [h1, ← hc, smul_smul]
  rcases abs_eq (zero_le_one' ℝ) |>.1 hc1 with h | h
  · left
    intro v
    rw [hρv, h]
    module
  · right
    intro v
    rw [hρv, h, unitReflection_apply]
    module

end Hyperplane

/-! ### Orbits of locally smooth actions -/

section LocallySmooth

open Cech

variable {G M : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M]
  [T2Space M] [MulAction G M] [ContinuousSMul G M]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

/-- **Orbits of compact Lie groups are locally Euclidean**: every orbit `G(x) ≅ G/G_x` is locally
Euclidean of some dimension. -/
theorem exists_isLocallyEuclidean_orbit (x : M) : ∃ b, IsLocallyEuclidean b (orbit G x) := by
  have := hG.isTopologicalGroup
  obtain ⟨b, -, hb⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  exact ⟨b, (isLocallyEuclidean_iff.2 hb).homeomorph (quotientStabilizerHomeomorphOrbit x)⟩

variable [SecondCountableTopology M] (hX : IsLocallySmooth G M)
  [PreconnectedSpace (orbitRel.Quotient G M)] {R : Type v} [CommRing R] {n : ℕ}
  (hM : IsLocallyEuclidean n M) (hMo : IsOrientable R n M)
include hX hM hMo

/-- **Principal orbits are orientable** (Bredon, *Introduction to Compact Transformation Groups*,
Proposition IV.3.11, first part): for a compact Lie group `G` acting locally smoothly on a
Hausdorff, second countable, `R`-orientable space `M` that is locally Euclidean of dimension `n`,
with `M/G` connected, a principal orbit `G(x)` that is locally Euclidean of dimension `b` is
`R`-orientable. -/
theorem IsPrincipalOrbit.isOrientable_orbit {x : M} (hx : IsPrincipalOrbit G x) {b : ℕ}
    (hb : IsLocallyEuclidean b (orbit G x)) : IsOrientable R b (orbit G x) := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS, m, ρ, e, hρ, he⟩ := hX x
  have htriv := (isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS hρ he).1 hx
  refine isOrientable_orbit_of_isSlice hM hMo hS e (fun k hk s hs => ?_) hb
  have h1 : orthogonalOp ρ ⟨k, hk⟩ (e ⟨s, hs⟩) = e ⟨s, hs⟩ := htriv ⟨k, hk⟩ (e ⟨s, hs⟩)
  have h2 := he ⟨k, hk⟩ (e ⟨s, hs⟩)
  rw [h1, e.symm_apply_apply] at h2
  exact h2.symm

/-- **Special exceptional orbits are not orientable** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition IV.3.11, second part): for a compact Lie group `G` acting
locally smoothly on a Hausdorff, second countable, `R`-orientable space `M` that is locally
Euclidean of dimension `n`, with `M/G` connected, `2 ≠ 0` in `R` and connected principal orbits, a
special exceptional orbit `G(x)` that is locally Euclidean of dimension `b` is not
`R`-orientable. -/
theorem IsSpecialExceptionalOrbit.not_isOrientable_orbit (h2 : (2 : R) ≠ 0)
    (hconn : ∀ y : M, IsPrincipalOrbit G y → IsPreconnected (orbit G y)) {x : M}
    (hx : IsSpecialExceptionalOrbit G x) {b : ℕ} (hb : IsLocallyEuclidean b (orbit G x)) :
    ¬IsOrientable R b (orbit G x) := by
  have := hG.isTopologicalGroup
  obtain ⟨⟨hnp, -⟩, S, m, ρ, e, hS, hρ, he, hF⟩ := hx
  obtain ⟨u, hu, hρu⟩ := exists_unitReflection_of_finrank_orthogonalFixed ρ hF
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : stabilizer G x, ∀ v, orthogonalOp ρ k₀ v = unitReflection u hu v := by
    by_contra hcon
    push Not at hcon
    apply hnp
    refine (isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS hρ he).2 fun k v => ?_
    rcases hρu k with h | h
    · exact h v
    · obtain ⟨w, hw⟩ := hcon k
      exact absurd (h w) hw
  have hact : ∀ (k : stabilizer G x) (s : M) (hs : s ∈ S),
      (k : G) • s = e.symm (orthogonalOp ρ k (e ⟨s, hs⟩)) := by
    intro k s hs
    rw [he, e.symm_apply_apply]
  refine not_isOrientable_orbit_of_isSlice h2 hM hMo hS e hu k₀.2 (fun v => ?_)
    (fun k hk => ?_) ?_ hb
  · rw [← he k₀ v, hk₀ v]
  · rcases hρu ⟨k, hk⟩ with h | h
    · left
      intro s hs
      rw [hact ⟨k, hk⟩ s hs, h, e.symm_apply_apply]
    · right
      intro s hs
      rw [hact ⟨k, hk⟩ s hs, hact k₀ s hs, h, hk₀]
  · apply hconn
    refine (isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he u).1 ?_
    let := orthogonalMulAction ρ
    refine ⟨⟨u, rfl⟩, fun w => ⟨1, ?_⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    have hku : orthogonalOp ρ k u = u := hk
    rcases hρu k with h | h
    · have hk1 : (MulAut.conj (1 : stabilizer G x)).toMonoidHom k = k := by simp
      rw [mem_stabilizer_iff, hk1]
      exact h w
    · exfalso
      rw [h, unitReflection_self] at hku
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have := congrArg (fun z => ⟪z, u⟫) hku
      simp only [inner_neg_left, huu] at this
      norm_num at this

end LocallySmooth

/-! ### Euclidean spaces and orthogonal actions -/

section Euclidean

open Cech
open scoped OnePoint

/-- **Spaces homeomorphic to `ℝⁿ` are orientable**: the extension from the cell `X` itself to
`Ȟⁿ(X⁺, ∞; R)` is the identity. -/
theorem Cech.isOrientable_of_homeomorph_euclideanSpace {X : Type u} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {n : ℕ} (e : X ≃ₜ EuclideanSpace ℝ (Fin n))
    (R : Type v) [CommRing R] : IsOrientable R n X := by
  have : PreconnectedSpace X := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have hU : IsOpenCell n (univ : Set X) := ⟨isOpen_univ, ⟨(Homeomorph.Set.univ X).trans e⟩⟩
  refine isOrientable_of_injective_toInftyMap (isLocallyEuclidean_euclideanSpace.homeomorph e.symm)
    hU ?_
  have key : ∀ (T : Set (OnePoint X)) (h : {∞} ⊆ T), T = {∞} →
      Function.Injective (restrictMap (Smith.fieldCoeff.{v, u} R) n h).hom := by
    rintro T h rfl
    rw [restrictMap_id]
    exact fun a b hab => hab
  refine key _ _ ?_
  ext z
  induction z using OnePoint.rec with
  | infty => simp [infty_mem_onePointCompl]
  | coe y => simp [onePointCompl]

/-- **`ℝⁿ` is orientable.** -/
theorem Cech.isOrientable_euclideanSpace (R : Type v) [CommRing R] (n : ℕ) :
    IsOrientable R n (EuclideanSpace ℝ (Fin n)) :=
  isOrientable_of_homeomorph_euclideanSpace (Homeomorph.refl _) R

/-- **Principal orbits of orthogonal actions are orientable** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition IV.3.11, first part, for `M = ℝᵐ`): for a continuous
orthogonal representation `ρ : K →* O(m)` of a compact Lie group `K`, a principal orbit `K(v)` of
`K` on `ℝᵐ` that is locally Euclidean of dimension `b` is `R`-orientable. -/
theorem isOrientable_orbit_orthogonal {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) {m : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) (R : Type v) [CommRing R]
    {v : EuclideanSpace ℝ (Fin m)}
    (hv : letI := orthogonalMulAction ρ; IsPrincipalOrbit K v) {b : ℕ}
    (hb : letI := orthogonalMulAction ρ; IsLocallyEuclidean b (orbit K v)) :
    letI := orthogonalMulAction ρ
    IsOrientable R b (orbit K v) := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  exact IsPrincipalOrbit.isOrientable_orbit hK
    (isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK ρ hρ)
    isLocallyEuclidean_euclideanSpace (isOrientable_euclideanSpace R m) hv hb

end Euclidean

end TopComb
