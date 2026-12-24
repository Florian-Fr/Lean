module

public import TopComb.EquivariantHomotopy.StableSplitting.SphereDeformation
public import TopComb.EquivariantHomotopy.StableSplitting.SplittingMap

/-!
# Homotopies of fixed point maps which are constant off the normalizer

Let `H` be a subgroup of the finite group `G`, with normalizer `N` and `W = N/H`. Let `A` be the
representation of `W` on the `H`-fixed vectors of `ℂ^{G/N}`. The point `eN` of `ℂ^{G/N}` is a
`W`-fixed vector of `A`, and it is not fixed by a subgroup `J` of `G` which is not contained in `N`.
Hence a pointed `W`-homotopy `g₀ ≃ g₁ : Z₀ → Y₀`, where `Z₀` consists of the `H`-fixed points of a
`G`-space `Z`, gives after suspension with `S^A` a homotopy which is constant at the points
`a ∧ z` fixed by such a subgroup `J`, provided this is so for `g₀` and `g₁`
(`TopComb.exists_homotopy_off_normalizer`).

This is a step in the comparison of `G`-maps with the maps of the fixed point spaces in the proof of
the splitting theorem of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

section Family

variable {G S S' X X' : Type*} [Group G] [TopologicalSpace S] [MulAction G S] {s₀ : S}
  {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace S'] [MulAction G S'] {s₀' : S'}
  {hs₀' : ∀ g : G, g • s₀' = s₀'} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  (hx₀' : ∀ g : G, g • x₀' = x₀')

/-- The smash product `(t, s ∧ x) ↦ a_t(s) ∧ b_t(x)` of two families of pointed maps. -/
def smashFamily (a : C(I × S, S')) (b : C(I × X, X')) (ha : ∀ t, a (t, s₀) = s₀')
    (hb : ∀ t, b (t, x₀) = x₀') : C(I × Smash hs₀ hx₀, Smash hs₀' hx₀') where
  toFun p := smashFun hx₀ hx₀' (a.comp (.prodMk (.const _ p.1) (.id S)))
    (b.comp (.prodMk (.const _ p.1) (.id X))) (ha p.1) (hb p.1) p.2
  continuous_toFun := Smash.continuous_prod <| Collapse.continuous_mk.comp <|
    (a.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (b.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem smashFamily_mk (a : C(I × S, S')) (b : C(I × X, X')) (ha : ∀ t, a (t, s₀) = s₀')
    (hb : ∀ t, b (t, x₀) = x₀') (t : I) (s : S) (x : X) :
    smashFamily (hs₀ := hs₀) (hs₀' := hs₀') hx₀ hx₀' a b ha hb (t, Smash.mk s x) =
      Smash.mk (a (t, s)) (b (t, x)) := rfl

theorem smashFamily_base (a : C(I × S, S')) (b : C(I × X, X')) (ha : ∀ t, a (t, s₀) = s₀')
    (hb : ∀ t, b (t, x₀) = x₀') (t : I) :
    smashFamily (hs₀ := hs₀) (hs₀' := hs₀') hx₀ hx₀' a b ha hb (t, Smash.base) = Smash.base := rfl

end Family

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The deformation of the sphere of the `H`-fixed vectors of `ℂ^{G/N}`: a pointed `W`-homotopy
from the identity to a map which sends the vectors fixed by a subgroup which is not contained in `N`
to `∞`. -/
theorem exists_sphereDeformation_orbitRep {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [DistribMulAction (NormalizerQuotient H) A]
    [SMulCommClass (NormalizerQuotient H) ℂ A] {ιA : A →ₗ[ℂ] OrbitRep 𝒩}
    (hA : IsFixedRep (weylProj H) ιA) :
    ∃ F : C(I × OnePoint A, OnePoint A), (∀ x, F (0, x) = x) ∧ (∀ t, F (t, ∞) = ∞) ∧
      (∀ t (γ : NormalizerQuotient H) x, F (t, γ • x) = γ • F (t, x)) ∧
      ∀ J : Subgroup G, ¬ J ≤ 𝒩 → ∀ a : A, J ≤ MulAction.stabilizer G (ιA a) →
        F (1, (a : OnePoint A)) = ∞ := by
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : ContinuousConstSMul (NormalizerQuotient H) A := ⟨fun w ↦
    (DistribSMul.toLinearMap ℂ A w).continuous_of_finiteDimensional⟩
  have : SMulCommClass (NormalizerQuotient H) ℝ A := ⟨fun w r a ↦ by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]⟩
  obtain ⟨w₀, hw₀⟩ := hA.exists_eq (cosetPoint 𝒩) fun k _ ↦ smul_cosetPoint_of_mem _ k.2
  let ι := {o : Option (Subgroup G) // ∀ J, o = Option.some J → ¬ J ≤ 𝒩}
  let B : ι → Submodule ℝ A := fun o ↦
    { carrier := {a | o.1.elim (a = 0) fun J ↦ ∀ k ∈ J, k • ιA a = ιA a}
      add_mem' := by
        rcases o with ⟨_ | J, hJ⟩
        · intro a b ha hb
          exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
        · intro a b ha hb k hk
          rw [map_add, smul_add, ha k hk, hb k hk]
      zero_mem' := by
        rcases o with ⟨_ | J, hJ⟩
        · rfl
        · intro k _
          rw [map_zero, smul_zero]
      smul_mem' := by
        rcases o with ⟨_ | J, hJ⟩
        · intro c a ha
          exact (congrArg (c • ·) ha).trans (smul_zero c)
        · intro c a ha k hk
          have h : ιA (c • a) = (c : ℂ) • ιA a := by
            rw [← map_smul]
            exact congrArg _ (Complex.coe_smul c a).symm
          rw [h, smul_comm, ha k hk] }
  have : Nonempty ι := ⟨⟨none, fun J h ↦ by simp at h⟩⟩
  have : Finite ι := Subtype.finite
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_sphereDeformation (W := NormalizerQuotient H) B w₀
    (fun γ ↦ by
      obtain ⟨n, rfl⟩ := weylProj_surjective H γ
      refine hA.injective ?_
      rw [hA.map_smul, hw₀]
      exact smul_cosetPoint_of_mem _ n.2)
    (by
      have hne : cosetPoint 𝒩 ≠ 0 := fun h ↦ by
        have h1 := cosetPoint_one 𝒩
        rw [h] at h1
        exact zero_ne_one h1
      rintro ⟨_ | J, hJ⟩ hw
      · refine hne (hw₀.symm.trans ?_)
        have hw' : w₀ = 0 := hw
        rw [hw', map_zero]
      · refine hJ J rfl fun k hk ↦ ?_
        by_contra hk'
        have h := one_le_norm_smul_cosetPoint_sub 𝒩 hk'
        rw [← hw₀, hw k hk, sub_self, norm_zero] at h
        exact not_lt.2 h zero_lt_one)
    (by
      intro γ
      obtain ⟨n, rfl⟩ := weylProj_surjective H γ
      rintro ⟨_ | J, hJ⟩ a ha
      · refine ⟨⟨none, hJ⟩, ?_⟩
        have ha' : a = 0 := ha
        rw [ha', smul_zero]
        exact Submodule.zero_mem _
      · refine ⟨⟨Option.some (J.map (MulAut.conj (n : G)).toMonoidHom), fun J' h hle ↦
          hJ J rfl fun k hk ↦ ?_⟩, ?_⟩
        · obtain rfl := Option.some.inj h
          have h1 : (n : G) * k * (n : G)⁻¹ ∈ 𝒩 := hle ⟨k, hk, rfl⟩
          simpa [mul_assoc] using mul_mem (mul_mem (inv_mem n.2) h1) n.2
        · rintro _ ⟨k, hk, rfl⟩
          change ((n : G) * k * (n : G)⁻¹) • ιA (weylProj H n • a) = ιA (weylProj H n • a)
          rw [hA.map_smul]
          change ((n : G) * k * (n : G)⁻¹) • (n : G) • ιA a = (n : G) • ιA a
          rw [smul_smul, inv_mul_cancel_right, mul_smul, ha k hk])
  exact ⟨F, h1, h2, h3, fun J hJ a ha ↦ h4 ⟨Option.some J, fun J' h ↦ Option.some.inj h ▸ hJ⟩ a ha⟩

section Homotopy

variable {Z₀ Y₀ Z : Type*} [TopologicalSpace Z₀] [MulAction (NormalizerQuotient H) Z₀] {z₀' : Z₀}
  (hz₀' : ∀ w : NormalizerQuotient H, w • z₀' = z₀') [TopologicalSpace Y₀]
  [MulAction (NormalizerQuotient H) Y₀] {y₀' : Y₀}
  (hy₀' : ∀ w : NormalizerQuotient H, w • y₀' = y₀') [MulAction G Z] (j : Z₀ → Z)
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [DistribMulAction (NormalizerQuotient H) A] [SMulCommClass (NormalizerQuotient H) ℂ A]

/-- **Suspension with `S^A` makes a homotopy constant off the normalizer.** -/
theorem exists_homotopy_off_normalizer {ιA : A →ₗ[ℂ] OrbitRep 𝒩}
    (hA : IsFixedRep (weylProj H) ιA)
    {g₀ g₁ : PointedEquivariantMap (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'}
    (hg : PointedEquivariantHomotopic g₀ g₁)
    (hb₀ : ∀ J : Subgroup G, ¬ J ≤ 𝒩 → ∀ (a : A) (z : Z₀), J ≤ MulAction.stabilizer G (ιA a) →
      J ≤ MulAction.stabilizer G (j z) → g₀.1 z = y₀')
    (hb₁ : ∀ J : Subgroup G, ¬ J ≤ 𝒩 → ∀ (a : A) (z : Z₀), J ≤ MulAction.stabilizer G (ιA a) →
      J ≤ MulAction.stabilizer G (j z) → g₁.1 z = y₀') :
    ∃ L : C(I × RepSuspension (NormalizerQuotient H) A hz₀',
        RepSuspension (NormalizerQuotient H) A hy₀'),
      (∀ p, L (0, p) = (repSmashMap hz₀' hy₀' A g₀).1 p) ∧
      (∀ p, L (1, p) = (repSmashMap hz₀' hy₀' A g₁).1 p) ∧ (∀ t, L (t, Smash.base) = Smash.base) ∧
      (∀ t (w : NormalizerQuotient H) p, L (t, w • p) = w • L (t, p)) ∧
      ∀ (t : I) (J : Subgroup G), ¬ J ≤ 𝒩 → ∀ (a : A) (z : Z₀), J ≤ MulAction.stabilizer G (ιA a) →
        J ≤ MulAction.stabilizer G (j z) → L (t, Smash.mk (a : OnePoint A) z) = Smash.base := by
  obtain ⟨F, hF0, hFb, hFG, hF1⟩ := exists_sphereDeformation_orbitRep hA
  obtain ⟨h, hh⟩ := hg
  let P : C(RepSuspension (NormalizerQuotient H) A hz₀',
      RepSuspension (NormalizerQuotient H) A hy₀') → Prop := fun k ↦
    k Smash.base = Smash.base ∧ (∀ (w : NormalizerQuotient H) p, k (w • p) = w • k p) ∧
      ∀ J : Subgroup G, ¬ J ≤ 𝒩 → ∀ (a : A) (z : Z₀), J ≤ MulAction.stabilizer G (ιA a) →
        J ≤ MulAction.stabilizer G (j z) → k (Smash.mk (a : OnePoint A) z) = Smash.base
  have hG : ∀ (b : C(I × Z₀, Y₀)) (hb : ∀ t, b (t, z₀') = y₀') (a : C(I × OnePoint A, OnePoint A))
      (ha : ∀ t, a (t, ∞) = ∞), (∀ t (w : NormalizerQuotient H) x, a (t, w • x) = w • a (t, x)) →
      (∀ t (w : NormalizerQuotient H) z, b (t, w • z) = w • b (t, z)) →
      ∀ t (w : NormalizerQuotient H) p, smashFamily (hs₀ := onePoint_smul_infty)
        (hs₀' := onePoint_smul_infty) hz₀' hy₀' a b ha hb (t, w • p) =
          w • smashFamily hz₀' hy₀' a b ha hb (t, p) := by
    intro b hb a ha haG hbG t w p
    induction p using Smash.mk_induction with
    | h x z => exact congrArg₂ (fun x z ↦ Smash.mk x z) (haG t w x) (hbG t w z)
  have hstep : ∀ (g : PointedEquivariantMap (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'),
      (∀ J : Subgroup G, ¬ J ≤ 𝒩 → ∀ (a : A) (z : Z₀), J ≤ MulAction.stabilizer G (ιA a) →
        J ≤ MulAction.stabilizer G (j z) → g.1 z = y₀') →
      ContinuousMap.HomotopicWith (repSmashMap hz₀' hy₀' A g).1.toContinuousMap
        (smashFun hz₀' hy₀' (F.comp (.prodMk (.const _ 1) (.id _))) g.1.toContinuousMap (hFb 1) g.2)
        P := by
    intro g hgb
    refine ⟨{
      toContinuousMap := smashFamily hz₀' hy₀' F (g.1.toContinuousMap.comp .snd) hFb fun _ ↦ g.2
      map_zero_left := fun p ↦ ?_
      map_one_left := fun p ↦ rfl
      prop' := fun t ↦ ⟨rfl, hG (g.1.toContinuousMap.comp .snd) (fun _ ↦ g.2) F hFb hFG
          (fun _ w z ↦ g.1.map_smul w z) t,
        fun J hJ a z ha hz ↦ ?_⟩ }⟩
    · induction p using Smash.mk_induction with
      | h x z => exact congrArg (fun x ↦ Smash.mk x (g.1 z)) (hF0 x)
    · exact (congrArg (fun y ↦ Smash.mk (F (t, (a : OnePoint A))) y) (hgb J hJ a z ha hz)).trans
        (Smash.mk_right _)
  have hmid : ContinuousMap.HomotopicWith
      (smashFun hz₀' hy₀' (F.comp (.prodMk (.const _ 1) (.id _))) g₀.1.toContinuousMap (hFb 1) g₀.2)
      (smashFun hz₀' hy₀' (F.comp (.prodMk (.const _ 1) (.id _))) g₁.1.toContinuousMap (hFb 1) g₁.2)
      P := by
    refine ⟨{
      toContinuousMap := smashFamily hz₀' hy₀' (F.comp (.prodMk (.const _ 1) .snd))
        h.toContinuousMap (fun _ ↦ hFb 1) hh
      map_zero_left := fun p ↦ ?_
      map_one_left := fun p ↦ ?_
      prop' := fun t ↦ ⟨rfl, hG h.toContinuousMap hh (F.comp (.prodMk (.const _ 1) .snd))
          (fun _ ↦ hFb 1) (fun _ w x ↦ hFG 1 w x) (fun t w z ↦ h.map_smul t w z) t,
        fun J hJ a z ha hz ↦ ?_⟩ }⟩
    · induction p using Smash.mk_induction with
      | h x z => exact congrArg (fun y ↦ Smash.mk (F (1, x)) y) (h.apply_zero z)
    · induction p using Smash.mk_induction with
      | h x z => exact congrArg (fun y ↦ Smash.mk (F (1, x)) y) (h.apply_one z)
    · exact (congrArg (fun x ↦ Smash.mk x (h (t, z))) (hF1 J hJ a ha)).trans (Smash.mk_left _)
  obtain ⟨L⟩ := ((hstep g₀ hb₀).trans hmid).trans (hstep g₁ hb₁).symm
  exact ⟨L.toContinuousMap, L.apply_zero, L.apply_one, fun t ↦ (L.prop t).1,
    fun t ↦ (L.prop t).2.1, fun t ↦ (L.prop t).2.2⟩

end Homotopy

end TopComb
