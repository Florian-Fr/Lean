module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module

/-!
# Affinely independent affine subspaces over a field

Affine subspaces `L₁, …, L_n` of a vector space over a field `𝕜` are affinely independent if the
dimension of their affine hull is as large as possible, that is,
`dim aff(⋃ Lᵢ) = ∑ (dim Lᵢ + 1) - 1` with dimensions over `𝕜`
(`RegularMaps.AffineIndependentOver`). The case `𝕜 = ℝ` is
`RegularMaps.AffineIndependentSubspaces`; the case `𝕜 = ℂ` is used for complex skew maps.

`RegularMaps.affineIndependentOver_mk'_iff`: the subspaces `pᵢ + Sᵢ` are affinely independent if and
only if `∑ aᵢ = 0` and `∑ (aᵢ pᵢ + sᵢ) = 0` with `sᵢ ∈ Sᵢ` imply that all `aᵢ` and `sᵢ` are zero.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.RegularMaps

variable {𝕜 ι W : Type*} [Field 𝕜] [Fintype ι] [AddCommGroup W] [Module 𝕜 W]

/-- **Affinely independent subspaces**: `dim aff(⋃ Lᵢ) + 1 = ∑ (dim Lᵢ + 1)`. -/
def AffineIndependentOver (𝕜 : Type*) {ι W : Type*} [Field 𝕜] [Fintype ι] [AddCommGroup W]
    [Module 𝕜 W] (L : ι → AffineSubspace 𝕜 W) : Prop :=
  finrank 𝕜 (⨆ i, L i).direction + 1 = ∑ i, (finrank 𝕜 (L i).direction + 1)

/-- The linear subspace of `𝕜 × W` spanned by `{1} × (p + S)`. -/
def coneOver (p : W) (S : Submodule 𝕜 W) : Submodule 𝕜 (𝕜 × W) :=
  S.comap (LinearMap.snd 𝕜 𝕜 W - (LinearMap.fst 𝕜 𝕜 W).smulRight p)

theorem mem_coneOver {p : W} {S : Submodule 𝕜 W} {z : 𝕜 × W} :
    z ∈ coneOver p S ↔ z.2 - z.1 • p ∈ S :=
  Iff.rfl

/-- The linear subspace spanned by `{1} × (p + S)` is isomorphic to `𝕜 × S`. -/
def coneOverEquiv (p : W) (S : Submodule 𝕜 W) : coneOver p S ≃ₗ[𝕜] 𝕜 × S where
  toFun z := (z.1.1, ⟨z.1.2 - z.1.1 • p, z.2⟩)
  invFun z := ⟨(z.1, z.1 • p + z.2), by
    rw [mem_coneOver, add_sub_cancel_left]
    exact z.2.2⟩
  map_add' z w := Prod.ext rfl (Subtype.ext (by
    change z.1.2 + w.1.2 - (z.1.1 + w.1.1) • p = (z.1.2 - z.1.1 • p) + (w.1.2 - w.1.1 • p)
    module))
  map_smul' c z := Prod.ext rfl (Subtype.ext (by
    change c • z.1.2 - (c * z.1.1) • p = c • (z.1.2 - z.1.1 • p)
    module))
  left_inv z := Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))
  right_inv z := Prod.ext rfl (Subtype.ext (add_sub_cancel_left _ _))

theorem finrank_coneOver [FiniteDimensional 𝕜 W] (p : W) (S : Submodule 𝕜 W) :
    finrank 𝕜 (coneOver p S) = finrank 𝕜 S + 1 := by
  rw [(coneOverEquiv p S).finrank_eq, finrank_prod, finrank_self, add_comm]

omit [Fintype ι] in
/-- The linear subspace of the affine hull of the subspaces `pᵢ + Sᵢ`. -/
theorem coneOver_iSup (p : ι → W) (S : ι → Submodule 𝕜 W) (j : ι) :
    coneOver (p j) (⨆ i, AffineSubspace.mk' (p i) (S i)).direction = ⨆ i, coneOver (p i) (S i) := by
  set A := ⨆ i, AffineSubspace.mk' (p i) (S i)
  have hle : ∀ i, AffineSubspace.mk' (p i) (S i) ≤ A := le_iSup _
  have hp : ∀ i, p i ∈ A := fun i => hle i (AffineSubspace.self_mem_mk' _ _)
  refine le_antisymm (fun z hz => ?_) (iSup_le fun i z hz => ?_)
  · set T := ⨆ i, coneOver (p i) (S i)
    have h1 : ∀ i, ((1 : 𝕜), p i) ∈ T := fun i =>
      le_iSup (fun i => coneOver (p i) (S i)) i (mem_coneOver.2 (by simp))
    have h2 : A ≤ AffineSubspace.mk' (p j) (T.comap (LinearMap.inr 𝕜 𝕜 W)) :=
      iSup_le fun i q hq => by
        rw [AffineSubspace.mem_mk'] at hq ⊢
        change ((0 : 𝕜), q - p j) ∈ T
        have h3 : ((1 : 𝕜), q) ∈ T := le_iSup (fun i => coneOver (p i) (S i)) i
          (mem_coneOver.2 (by simpa using hq))
        simpa using T.sub_mem h3 (h1 j)
    have h3 := AffineSubspace.direction_le h2 hz
    rw [AffineSubspace.direction_mk'] at h3
    have h4 : z = z.1 • ((1 : 𝕜), p j) + (0, z.2 - z.1 • p j) := Prod.ext (by simp) (by simp)
    rw [h4]
    exact T.add_mem (T.smul_mem _ (h1 j)) h3
  · have h1 : z.2 - z.1 • p i ∈ A.direction :=
      AffineSubspace.direction_le (hle i) (by rwa [AffineSubspace.direction_mk'])
    have h2 := A.direction.add_mem h1
      (A.direction.smul_mem z.1 (AffineSubspace.vsub_mem_direction (hp i) (hp j)))
    rw [mem_coneOver]
    convert h2 using 1
    rw [vsub_eq_sub]
    module

/-- **The criterion in coordinates.** The affine subspaces `pᵢ + Sᵢ` are affinely independent if and
only if `∑ aᵢ = 0`, `∑ (aᵢ pᵢ + sᵢ) = 0` and `sᵢ ∈ Sᵢ` imply that all `aᵢ` and `sᵢ` are zero. -/
theorem affineIndependentOver_mk'_iff [FiniteDimensional 𝕜 W] [Nonempty ι] (p : ι → W)
    (S : ι → Submodule 𝕜 W) :
    AffineIndependentOver 𝕜 (fun i => AffineSubspace.mk' (p i) (S i)) ↔
      ∀ (a : ι → 𝕜) (s : ι → W), (∀ i, s i ∈ S i) → ∑ i, a i = 0 → ∑ i, (a i • p i + s i) = 0 →
        a = 0 ∧ s = 0 := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  let T : (∀ i, coneOver (p i) (S i)) →ₗ[𝕜] 𝕜 × W :=
    ∑ i, (coneOver (p i) (S i)).subtype ∘ₗ LinearMap.proj i
  have hT : ∀ z, T z = ∑ i, (z i : 𝕜 × W) := fun z => by simp [T]
  have hr : T.range = ⨆ i, coneOver (p i) (S i) := by
    refine le_antisymm ?_ (iSup_le fun i z hz => ⟨Pi.single i ⟨z, hz⟩, ?_⟩)
    · rintro _ ⟨z, rfl⟩
      rw [hT]
      exact Submodule.sum_mem _ fun i _ => le_iSup (fun i => coneOver (p i) (S i)) i (z i).2
    · rw [hT, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; rfl)
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have hd : finrank 𝕜 (∀ i, coneOver (p i) (S i)) =
      ∑ i, (finrank 𝕜 (AffineSubspace.mk' (p i) (S i)).direction + 1) := by
    rw [finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => by rw [finrank_coneOver, AffineSubspace.direction_mk']
  have hk := T.finrank_range_add_finrank_ker
  rw [hr, ← coneOver_iSup p S j, finrank_coneOver, hd] at hk
  have h1 : AffineIndependentOver 𝕜 (fun i => AffineSubspace.mk' (p i) (S i)) ↔ T.ker = ⊥ := by
    rw [AffineIndependentOver, ← Submodule.finrank_eq_zero (R := 𝕜)]
    omega
  rw [h1, LinearMap.ker_eq_bot']
  constructor
  · intro h a s hs ha h0
    have h2 := h (fun i => ⟨(a i, a i • p i + s i), by
      rw [mem_coneOver, add_sub_cancel_left]
      exact hs i⟩) (by
        rw [hT]
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          exact ha
        · rw [Prod.snd_sum]
          exact h0)
    have h3 : ∀ i, a i = 0 ∧ a i • p i + s i = 0 := fun i =>
      Prod.ext_iff.1 (congrArg Subtype.val (congrFun h2 i))
    refine ⟨funext fun i => (h3 i).1, funext fun i => ?_⟩
    simpa [(h3 i).1] using (h3 i).2
  · intro h z hz
    rw [hT] at hz
    obtain ⟨h2, h3⟩ := h (fun i => (z i).1.1) (fun i => (z i).1.2 - (z i).1.1 • p i)
      (fun i => (z i).2) (by simpa [Prod.fst_sum] using congrArg Prod.fst hz)
      (by simpa [Prod.snd_sum] using congrArg Prod.snd hz)
    funext i
    have h4 : (z i).1.1 = 0 := congrFun h2 i
    have h5 : (z i).1.2 - (z i).1.1 • p i = 0 := congrFun h3 i
    rw [h4, zero_smul, sub_zero] at h5
    exact Subtype.ext (Prod.ext h4 h5)

end TopComb.RegularMaps
