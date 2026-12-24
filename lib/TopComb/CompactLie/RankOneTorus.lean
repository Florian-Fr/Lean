module

public import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
public import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Exponential.Generation
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import TopComb.CompactLie.RankOneRotation

/-!
# Maximal tori of compact Lie groups without a Klein four-group

Let `G` be a compact Lie group (Mathlib's `LieGroup I ∞ G`) none of whose subgroups is a Klein
four-group `ℤ₂ ⊕ ℤ₂` (`TopComb.RankOne.NoKleinFour G`), with a nonzero Lie algebra
`𝔤 = LeftInvariantDerivation I G`. A maximal torus `T ≅ (S¹)ʳ` then has rank `r = 1`: a torus
of rank `≥ 2` contains `ℤ₂ ⊕ ℤ₂`, and rank `0` would put every adjoint orbit at `0`. Its Lie
algebra is a line `ℝ e`, normalized so that `exp (s e) = 1` exactly when `s ∈ 2πℤ`
(`TopComb.RankOne.exists_generator`), and `T = {exp (s e)}`.

Since every adjoint orbit meets `Lie(T)` (TauCeti's conjugacy theorem) and the centralizer of
`e` in `𝔤` is `ℝ e`, the centralizer of every nonzero `X ∈ 𝔤` is the line `ℝ X`
(`TopComb.RankOne.exists_eq_smul_of_lie_eq_zero`).

* `TopComb.RankOne.NoKleinFour`: no two distinct commuting involutions.
* `TopComb.RankOne.IsCircleGenerator`: `e` spans `Lie(T)` with period `2π`, and `T = {exp (s e)}`.
* `TopComb.RankOne.finrank_le_one_of_noKleinFour`, `TopComb.RankOne.exists_generator`,
  `TopComb.RankOne.exists_eq_smul_of_lie_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Set TauCeti TauCeti.Lie
open scoped ContDiff Manifold Real

/-- **No Klein four-group**: two commuting elements of order dividing `2` are equal or one of them
is trivial, so `G` has no subgroup isomorphic to `ℤ₂ ⊕ ℤ₂`. -/
def NoKleinFour (G : Type*) [Group G] : Prop :=
  ∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → Commute a b → a = 1 ∨ b = 1 ∨ a = b

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

/-- **A circle generator** of a subgroup `T`: `e` spans the Lie algebra of `T`, `exp (s e) = 1`
exactly when `s ∈ 2πℤ`, and `T` is the one-parameter subgroup `{exp (s e)}`. -/
structure IsCircleGenerator (T : Subgroup G) (e : LeftInvariantDerivation I G) : Prop where
  mem_lie_iff : ∀ X, X ∈ lieSubalgebraOfSubgroup (I := I) T ↔ ∃ c : ℝ, X = c • e
  exp_eq_one_iff : ∀ s : ℝ, lieExp (s • e) = 1 ↔ ∃ n : ℤ, s = n * (2 * π)
  mem_iff : ∀ t : G, t ∈ T ↔ ∃ s : ℝ, lieExp (s • e) = t

theorem continuous_lieExp_smul (X : LeftInvariantDerivation I G) :
    Continuous fun s : ℝ => lieExp (I := I) (s • X) :=
  (contMDiff_lieExp (I := I) (G := G)).continuous.comp (continuous_id.smul continuous_const)

theorem lieExp_add_smul' (X : LeftInvariantDerivation I G) (s t : ℝ) :
    lieExp (I := I) (s • X) * lieExp (t • X) = lieExp ((s + t) • X) :=
  (lieExp_add_smul X s t).symm

theorem commute_lieExp_smul (X : LeftInvariantDerivation I G) (s t : ℝ) :
    Commute (lieExp (I := I) (s • X)) (lieExp (t • X)) := by
  rw [Commute, SemiconjBy, lieExp_add_smul', lieExp_add_smul', add_comm]

theorem lieExp_smul_pow (X : LeftInvariantDerivation I G) (s : ℝ) (n : ℕ) :
    lieExp (I := I) (s • X) ^ n = lieExp (((n : ℝ) * s) • X) := by
  rw [mul_smul, Nat.cast_smul_eq_nsmul, lieExp_nsmul]

/-- **A torus of a group without a Klein four-group has rank at most one.** -/
theorem finrank_le_one_of_noKleinFour (hK : NoKleinFour G) {T : Subgroup G} (hT : IsTorus T) :
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T) ≤ 1 := by
  obtain ⟨φ⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := I)
  set r := Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)
  by_contra h
  push Not at h
  have hcomm := hT.isMulCommutative
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set c : Circle := Circle.exp π
  have hc2 : c ^ 2 = 1 := by
    rw [← Circle.exp_natCast_mul, Nat.cast_ofNat, Circle.exp_two_pi]
  have hc1 : c ≠ 1 := Circle.exp_pi_ne_one
  let a : T := φ.symm (Pi.mulSingle i0 c)
  let b : T := φ.symm (Pi.mulSingle i1 c)
  have ha2 : a ^ 2 = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, hc2, Pi.mulSingle_one, map_one]
  have hb2 : b ^ 2 = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, hc2, Pi.mulSingle_one, map_one]
  rcases hK a b (by rw [← Subgroup.coe_pow, ha2, Subgroup.coe_one])
      (by rw [← Subgroup.coe_pow, hb2, Subgroup.coe_one])
      (by rw [Commute, SemiconjBy, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
        hcomm.is_comm.comm a b])
    with h1 | h1 | h1
  · have : a = 1 := Subtype.ext h1
    have := congrFun (φ.symm.injective (this.trans (map_one φ.symm).symm)) i0
    simp [hc1] at this
  · have : b = 1 := Subtype.ext h1
    have := congrFun (φ.symm.injective (this.trans (map_one φ.symm).symm)) i1
    simp [hc1] at this
  · have := congrFun (φ.symm.injective (Subtype.ext h1)) i0
    simp [hi, hc1] at this

variable [CompactSpace G]

/-- If the Lie algebra of a maximal torus is zero, so is `𝔤`: every adjoint orbit meets it. -/
theorem eq_zero_of_finrank_eq_zero {T : Subgroup G} (hT : IsMaximalTorus T)
    (h0 : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T) = 0)
    (X : LeftInvariantDerivation I G) : X = 0 := by
  obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup X
  have hbot : lieSubalgebraOfSubgroup (I := I) T = ⊥ := by
    rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.bot_toSubmodule]
    exact Submodule.finrank_eq_zero.mp h0
  rw [hbot, LieSubalgebra.mem_bot] at hg
  exact EquivLike.injective (Ad (I := I) g) (hg.trans (map_zero _).symm)

/-- **The circle generator of a maximal torus**: for a compact Lie group without a Klein
four-group and with nonzero Lie algebra, a maximal torus `T` is a circle `{exp (s e)}` whose
Lie algebra is `ℝ e`, with `exp (s e) = 1` exactly for `s ∈ 2πℤ`. -/
theorem exists_generator (hK : NoKleinFour G) {T : Subgroup G} (hT : IsMaximalTorus T)
    (hne : ∃ X : LeftInvariantDerivation I G, X ≠ 0) :
    ∃ e : LeftInvariantDerivation I G, IsCircleGenerator T e := by
  have hle := finrank_le_one_of_noKleinFour (I := I) hK hT.isTorus
  have h1 : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T) = 1 := by
    rcases Nat.lt_or_ge (Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)) 1 with h | h
    · obtain ⟨X, hX⟩ := hne
      exact absurd (eq_zero_of_finrank_eq_zero hT (by omega) X) hX
    · omega
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
  set e₀ : LeftInvariantDerivation I G := (v : LeftInvariantDerivation I G)
  have he₀ : ∀ X, X ∈ lieSubalgebraOfSubgroup (I := I) T ↔ ∃ c : ℝ, X = c • e₀ := by
    intro X
    constructor
    · intro hX
      obtain ⟨c, hc⟩ := hv ⟨X, hX⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    · rintro ⟨c, rfl⟩
      exact (lieSubalgebraOfSubgroup (I := I) T).smul_mem c v.2
  have hT' : ∀ t : G, t ∈ T ↔ ∃ s : ℝ, lieExp (s • e₀) = t := by
    intro t
    rw [← SetLike.mem_coe, ← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := I)]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨c, rfl⟩ := (he₀ X).mp hX
      exact ⟨c, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s • e₀, (he₀ _).mpr ⟨s, rfl⟩, rfl⟩
  -- the kernel of `s ↦ exp (s e₀)`
  let K : AddSubgroup ℝ :=
    { carrier := {s | lieExp (I := I) (s • e₀) = 1}
      zero_mem' := by simp [lieExp_zero]
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [← lieExp_add_smul', ha, hb, one_mul]
      neg_mem' := fun {a} ha => by
        simp only [mem_ofPred_eq] at ha ⊢
        rw [neg_smul, lieExp_neg, ha, inv_one] }
  have hKc : IsClosed (K : Set ℝ) :=
    isClosed_eq (continuous_lieExp_smul (I := I) e₀) continuous_const
  -- an element of order two in `T`
  obtain ⟨φ⟩ := hT.isTorus.nonempty_continuousMulEquiv_pi_circle (I := I)
  let t₀ : T := φ.symm (fun _ => Circle.exp π)
  have ht₀2 : t₀ ^ 2 = 1 := by
    rw [← map_pow]
    convert map_one φ.symm
    funext i
    rw [Pi.pow_apply, ← Circle.exp_natCast_mul, Nat.cast_ofNat, Circle.exp_two_pi, Pi.one_apply]
  have ht₀1 : t₀ ≠ 1 := by
    intro h
    have := congrFun (φ.symm.injective (h.trans (map_one φ.symm).symm)) ⟨0, by omega⟩
    exact Circle.exp_pi_ne_one this
  obtain ⟨s₁, hs₁⟩ := (hT' t₀).mp t₀.2
  have hs₁K : s₁ ∉ K := by
    intro h
    apply ht₀1
    exact Subtype.ext (hs₁.symm.trans h)
  have h2s₁K : s₁ + s₁ ∈ K := by
    change lieExp ((s₁ + s₁) • e₀) = 1
    rw [← lieExp_add_smul', hs₁, ← Subgroup.coe_mul, ← pow_two, ht₀2, Subgroup.coe_one]
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    exact hs₁K K.zero_mem
  rcases AddSubgroup.dense_or_isCyclic K with hd | hc
  · exfalso
    have : (K : Set ℝ) = univ := by rw [← hKc.closure_eq, hd.closure_eq]
    exact hs₁K (show s₁ ∈ (K : Set ℝ) by rw [this]; exact mem_univ s₁)
  obtain ⟨a, ha⟩ := hc.exists_generator
  have hKa : ∀ s : ℝ, s ∈ K ↔ ∃ n : ℤ, s = n * (a : ℝ) := by
    intro s
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := ha ⟨s, hs⟩
      exact ⟨n, by rw [← zsmul_eq_mul]; exact (congrArg Subtype.val hn).symm⟩
    · rintro ⟨n, rfl⟩
      rw [← zsmul_eq_mul]
      exact K.zsmul_mem a.2 n
  have ha0 : (a : ℝ) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (hKa _).mp h2s₁K
    rw [h0, mul_zero] at hn
    exact hs₁0 (by linarith)
  refine ⟨((a : ℝ) / (2 * π)) • e₀, ⟨fun X => ?_, fun s => ?_, fun t => ?_⟩⟩
  · rw [he₀]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c / ((a : ℝ) / (2 * π)), ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ (div_ne_zero ha0 (by positivity))]
    · rintro ⟨c, rfl⟩
      exact ⟨c * ((a : ℝ) / (2 * π)), by rw [smul_smul]⟩
  · rw [smul_smul]
    change s * ((a : ℝ) / (2 * π)) ∈ K ↔ _
    rw [hKa]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      field_simp at hn
      rw [hn]
      ring
    · rintro ⟨n, rfl⟩
      exact ⟨n, by field_simp⟩
  · rw [hT']
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s / ((a : ℝ) / (2 * π)), ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ (div_ne_zero ha0 (by positivity))]
    · rintro ⟨s, rfl⟩
      exact ⟨s * ((a : ℝ) / (2 * π)), by rw [smul_smul]⟩

/-- **Centralizers in rank one**: for a compact Lie group without a Klein four-group, a vector
bracketing to zero with a nonzero `X ∈ 𝔤` is a multiple of `X`. -/
theorem exists_eq_smul_of_lie_eq_zero {T : Subgroup G} (hT : IsMaximalTorus T)
    {e : LeftInvariantDerivation I G} (he : IsCircleGenerator T e)
    {X Z : LeftInvariantDerivation I G} (hX : X ≠ 0) (hXZ : ⁅X, Z⁆ = 0) :
    ∃ c : ℝ, Z = c • X := by
  obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup X
  obtain ⟨a, ha⟩ := (he.mem_lie_iff _).mp hg
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hX (EquivLike.injective (Ad (I := I) g) (ha.trans (map_zero _).symm))
  have hZ : Ad (I := I) g Z ∈ lieSubalgebraOfSubgroup (I := I) T := by
    refine hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun Y hY => ?_
    obtain ⟨b, rfl⟩ := (he.mem_lie_iff Y).mp hY
    have h0 : ⁅Ad (I := I) g X, Ad (I := I) g Z⁆ = 0 := by
      rw [← LieEquiv.map_lie, hXZ, map_zero]
    rw [ha, smul_lie] at h0
    have h0' : ⁅e, Ad (I := I) g Z⁆ = 0 := (smul_eq_zero.mp h0).resolve_left ha0
    rw [lie_smul, ← lie_skew, h0', neg_zero, smul_zero]
  obtain ⟨b, hb⟩ := (he.mem_lie_iff _).mp hZ
  refine ⟨b / a, EquivLike.injective (Ad (I := I) g) ?_⟩
  rw [hb, map_smul, ha, smul_smul, div_mul_cancel₀ _ ha0]

end TopComb.RankOne
