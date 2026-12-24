module

public import TopComb.TransformationGroups.FixedPointRepresentationsTransfer

@[expose] public section

/-!
# Theorem VI.11.3: bundles over the suspension of a free sphere

Let `G` be a cyclic group of odd order `p` with the generator `χ` of the group of characters, let
`E^{(2n-1)} = S(n)` and let `E^{(2n)}` be the skeleton `CyclicSkeleton χ n` of `S(n + 1)`. For
`β : KO_G(S E^{(k-1)}) → RO(G) → R(G) = ℤ[t]/(1 - tᵖ)` and `μ(k) = 2[k/4] + 2`:

* `TopComb.one_sub_pow_dvd_suspensionBeta_sphere`: if `k = 2n` and the image of `x` in
  `KO(S E^{(k-1)})` is divisible by `p` up to a multiple of `1`, then `(1 - t)^{μ(k)}` divides
  `β(x)`;
* `TopComb.one_sub_pow_dvd_suspensionBeta_skeleton`: if `k = 2n + 1`, then `(1 - t)^{μ(k)}` divides
  `β(x)` for all `x`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.3 (p. 361).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### Translations of the suspension -/

section Homotopy

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →ₜ* Circle} {n : ℕ}
  [MulAction G (CSphere n)] [ContinuousSMul G (CSphere n)]

/-- The translations of the suspension of `S(n)` by elements of a group which acts through a
character are homotopic to the identity. -/
theorem homotopic_translation_suspension
    (hact : ∀ (g : G) (z : CSphere n), g • z = unitCharacter χ g • z) (g : G) :
    (translation g : C(Suspension (CSphere n), Suspension (CSphere n))).Homotopic (.id _) := by
  have hc : IsPathConnected (Metric.sphere (0 : ℂ) 1) := isPathConnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  have : PathConnectedSpace UnitC := isPathConnected_iff_pathConnectedSpace.1 hc
  let γ := PathConnectedSpace.somePath (unitCharacter χ g) 1
  refine ⟨⟨⟨fun p => γ p.1 • p.2, (γ.continuous.comp continuous_fst).smul continuous_snd⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · change γ 0 • z = g • z
    rw [γ.source]
    induction z using Suspension.ind with
    | h0 => rfl
    | h1 => rfl
    | h z s => exact congrArg (fun v => Suspension.mk v s) (hact g z).symm
  · change γ 1 • z = z
    rw [γ.target, one_smul]

end Homotopy

/-! ### The kernel -/

section Kernel

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The dimension of the fibre over the point `x₀`, as a homomorphism on `K_G(X)`. -/
def fiberRank {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (x₀ : X) :
    KGroup.{0, 0, 0, 0} ℂ G X →+ ℤ :=
  GrothendieckAddGroup.lift
    { toFun := Quotient.lift (fun E => (Module.finrank ℂ (E.Fiber x₀) : ℤ)) fun E F ⟨i⟩ =>
        congrArg Nat.cast (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (fiberMap i.hom x₀)
          (bijective_fiberMap_iff.2 (linearEquivAt_iso i x₀))))
      map_zero' := congrArg Nat.cast (Module.finrank_zero_of_subsingleton (R := ℂ) (M := PUnit))
      map_add' := by
        rintro ⟨E⟩ ⟨F⟩
        exact (congrArg Nat.cast (Module.finrank_prod (R := ℂ) (M := E.Fiber x₀)
          (M' := F.Fiber x₀))).trans (Nat.cast_add _ _) }

theorem fiberRank_of {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (x₀ : X)
    (E : EquivariantVectorBundle.{0, 0, 0, 0} ℂ G X) :
    fiberRank x₀ (GrothendieckAddGroup.of E.cls) = Module.finrank ℂ (E.Fiber x₀) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply _) E.cls

/-- The virtual dimension of a virtual representation which is zero in `K_G(X)`, `X` nonempty, is
zero. -/
theorem traceHom_one_eq_zero_of_pointPullback {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (x₀ : X) {a : KGroup.{0, 0, 0, 0} ℂ G PUnit}
    (h : pointPullback ℂ G X a = 0) : traceHom (1 : G) a = 0 := by
  have h1 : ∀ E : EquivariantVectorBundle.{0, 0, 0, 0} ℂ G PUnit,
      traceHom (1 : G) (GrothendieckAddGroup.of E.cls) =
        (fiberRank x₀ (pointPullback ℂ G X (GrothendieckAddGroup.of E.cls)) : ℂ) := fun E => by
    rw [pointPullback_of, fiberRank_of, traceHom_of, pointTrace, map_one]
    exact (LinearMap.trace_one ℂ _).trans (Int.cast_natCast _).symm
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨V, rfl⟩ := cls_surjective b
  obtain ⟨W, rfl⟩ := cls_surjective c
  rw [map_sub, h1, h1, ← Int.cast_sub, ← map_sub, ← map_sub, h, map_zero, Int.cast_zero]

variable [Finite G] {χ : G →ₜ* Circle}

/-- The kernel of `R(G) → K_G(E)` for the skeleton `E` of dimension `2n`, in terms of
`R(G) = ℤ[t]/(1 - tᵖ)`: the classes in this kernel are multiples of `(1 - t)^{n+1}`. -/
theorem one_sub_pow_dvd_of_pointPullback_skeleton (hχ : Injective χ) (n : ℕ)
    {a : KGroup.{0, 0, 0, 0} ℂ G PUnit} (h : pointPullback ℂ G (CyclicSkeleton χ n) a = 0) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (n + 1) ∣ (cyclicRepEquiv χ hχ).symm a := by
  rcases n with _ | k
  · let v : CDisk 0 := ⟨0, by simp⟩
    rw [zero_add, pow_one, CyclicRepRing.one_sub_gen_dvd_iff, ← Int.cast_eq_zero (α := ℂ),
      ← traceHom_one_cyclicRepEquiv χ hχ, AddEquiv.apply_symm_apply]
    exact traceHom_one_eq_zero_of_pointPullback ⟨_, ⟨(v, 1), rfl⟩⟩ h
  · refine dvd_of_pointPullback_skeleton_eq_zero hχ _ ?_
    rw [AddEquiv.apply_symm_apply, h]

/-- The complexification of an element of `RO(G)` is invariant under `t ↦ t⁻¹`. -/
theorem conj_complexGroup (hχ : Injective χ) (a : KGroup.{0, 0, 0, 0} ℝ G PUnit) :
    CyclicRepRing.conj ((cyclicRepEquiv χ hχ).symm (complexGroup G a)) =
      (cyclicRepEquiv χ hχ).symm (complexGroup G a) :=
  conj_eq_self_of_traceHom χ hχ _ fun g => by
    rw [AddEquiv.apply_symm_apply, star_traceHom_complexGroup]

/-- **Real virtual representations which are zero on the skeleton of dimension `2n`.** For a group
of odd order the complexification of an element of the kernel of `RO(G) → KO_G(E)` is divisible by
`(1 - t)^{2[n/2]+2}`. -/
theorem one_sub_pow_dvd_complexGroup (hp : Odd (Nat.card G)) (hχ : Injective χ) (n : ℕ)
    {a : KGroup.{0, 0, 0, 0} ℝ G PUnit} (h : pointPullback ℝ G (CyclicSkeleton χ n) a = 0) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * (n / 2) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (complexGroup G a) := by
  obtain ⟨_, _⟩ := lieGroup_of_injective_character χ hχ
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have h1 := one_sub_pow_dvd_of_pointPullback_skeleton hχ n
    (pointPullback_complexGroup_eq_zero (𝓡 0) h)
  rcases Nat.even_or_odd n with hn | hn
  · refine (pow_dvd_pow _ ?_).trans (CyclicRepRing.one_sub_pow_succ_dvd hp hn.add_one
      (conj_complexGroup hχ a) h1)
    obtain ⟨m, hm⟩ := hn
    omega
  · refine (pow_dvd_pow _ ?_).trans h1
    obtain ⟨m, hm⟩ := hn
    omega

end Kernel

/-! ### The theorem -/

section Suspension

variable {G : Type} [Group G] [TopologicalSpace G] [Finite G] {χ : G →ₜ* Circle}

/-- **Theorem VI.11.3 for the spheres `E^{(2n-1)}`.** Let the group `G` of odd order `p` act on
`S(n)`, `n ≥ 1`, through the injective character `χ`, and let `x ∈ KO_G(S S(n))`. If the image of
`x` in `KO(S S(n))` is the sum of an element of `p KO(S S(n))` and of a multiple of `1`, then
`(1 - t)^{μ(2n)}` divides `β(x)` in `R(G) = ℤ[t]/(1 - tᵖ)`, where `μ(2n) = 2[n/2] + 2` (G. E.
Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.3 (p. 361)). -/
theorem one_sub_pow_dvd_suspensionBeta_sphere {n : ℕ} [MulAction G (CSphere n)]
    [ContinuousSMul G (CSphere n)] (hp : Odd (Nat.card G)) (hχ : Injective χ)
    (hact : ∀ (g : G) (z : CSphere n), g • z = unitCharacter χ g • z) (hn : n ≠ 0)
    (x : KGroup.{0, 0, 0, 0} ℝ G (Suspension (CSphere n)))
    (hx : ∃ (a : TopVectorBundle.KGroup.{0, 0, 0} ℝ (Suspension (CSphere n))) (m : ℤ),
      forgetGroup ℝ G _ x =
        Nat.card G • a + m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _)) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * (n / 2) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (complexGroup G (suspensionBeta ℝ G (CSphere n) x)) := by
  obtain ⟨_, _⟩ := lieGroup_of_injective_character χ hχ
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have : Fintype G := Fintype.ofFinite G
  have : Nonempty (CSphere n) := by
    have : NeZero n := ⟨hn⟩
    exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨a, m, hm⟩ := hx
  obtain ⟨b, hb, hb'⟩ := exists_forgetGroup_eq_card_smul (G := G)
    (homotopic_translation_suspension hact) a
  have h := pointPullback_suspensionBeta_skeleton_eq_zero (𝓡 0) hχ hact hn (x - b)
    ⟨m, by rw [map_sub, hb, hm, add_sub_cancel_left]⟩
  rw [map_sub, hb', sub_zero] at h
  exact one_sub_pow_dvd_complexGroup hp hχ n h

/-- **Theorem VI.11.3 for the skeletons `E^{(2n)}`.** Let `χ` be an injective character of the group
`G` of odd order `p`. For every `x ∈ KO_G(S E)`, where `E = CyclicSkeleton χ n` is the skeleton of
dimension `2n`, `(1 - t)^{μ(2n+1)}` divides `β(x)` in `R(G) = ℤ[t]/(1 - tᵖ)`, where
`μ(2n+1) = 2[n/2] + 2` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.11.3 (p. 361)). -/
theorem one_sub_pow_dvd_suspensionBeta_skeleton (hp : Odd (Nat.card G)) (hχ : Injective χ) (n : ℕ)
    (x : KGroup.{0, 0, 0, 0} ℝ G (Suspension (CyclicSkeleton χ n))) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * (n / 2) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (complexGroup G (suspensionBeta ℝ G (CyclicSkeleton χ n) x)) := by
  obtain ⟨_, _⟩ := lieGroup_of_injective_character χ hχ
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  exact one_sub_pow_dvd_complexGroup hp hχ n (pointPullback_suspensionBeta (𝓡 0) x)

end Suspension

end TopComb
