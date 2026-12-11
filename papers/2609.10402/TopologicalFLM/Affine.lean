module

public import TopologicalFLM.Barrier

@[expose] public section

/-!
# Affine coordinates on the free part of the open probability simplex
-/

noncomputable section
open Set Finset Topology TopologicalSpace
open scoped ContDiff
namespace TopologicalFLM
open TopComb
variable {I J : Type*} [Fintype I] [Fintype J]

def zeroSum (J : Type*) [Fintype J] : Submodule ℝ (J → ℝ) where
  carrier := {p | ∑ j, p j = 0}
  zero_mem' := by simp
  add_mem' := by intro p q hp hq; simpa [sum_add_distrib] using congrArg₂ (· + ·) hp hq
  smul_mem' := by intro r p hp; simpa [← mul_sum] using congrArg (r * ·) hp

abbrev Z (J : Type*) [Fintype J] := ↥(zeroSum J)
def uniform (J : Type*) [Fintype J] : J → ℝ := fun _ => 1 / Fintype.card J
def decode (x : Z J) : J → ℝ := uniform J + (zeroSum J).subtypeL x

theorem smooth_decode : ContDiff ℝ ∞ (decode (J := J)) :=
  contDiff_const.add (zeroSum J).subtypeL.contDiff

theorem decode_inj : Function.Injective (decode (J := J)) :=
  fun _ _ h => Subtype.ext (add_left_cancel h)

section
variable [Nonempty J]

private theorem hcard : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

theorem decode_sum (x : Z J) : ∑ j, decode x j = 1 := by
  have hx : ∑ j, x.val j = 0 := x.property
  change ∑ j, (1 / (Fintype.card J : ℝ) + x.val j) = _
  simp [sum_add_distrib, hx]

def center (p : J → ℝ) : Z J := ⟨fun j => p j - (∑ k, p k) / Fintype.card J, by
  change ∑ j, (p j - (∑ k, p k) / Fintype.card J) = 0
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring⟩

theorem continuous_center : Continuous (center (J := J)) := by
  unfold center
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  fun_prop

theorem decode_center {p : J → ℝ} (h : ∑ j, p j = 1) : decode (center p) = p := by
  ext j
  change 1 / (Fintype.card J : ℝ) + (p j - (∑ k, p k) / Fintype.card J) = _
  rw [h]; ring

theorem compact_decode_preimage {K : Set (J → ℝ)} (hK : IsCompact K) (hs : K ⊆ simplex J) :
    IsCompact (decode ⁻¹' K) := by
  have he : decode ⁻¹' K = center '' K := by
    ext x
    constructor
    · exact fun hx => ⟨decode x, hx, decode_inj (decode_center (decode_sum _))⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [decode_center (hs hy).2] using hy
  rw [he]; exact hK.image continuous_center
end

namespace PairedMatrix
variable (A : PairedMatrix I J)

def T : Z J →L[ℝ] Z J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x.val ∘ A.s, (Equiv.sum_comp A.s x.val).trans x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [Fintype I] in
theorem T_inv : Function.Involutive A.T := by
  intro x
  ext j
  change x.val (A.s (A.s j)) = x.val j
  rw [A.ss j]

omit [Fintype I] in
theorem decode_T (x : Z J) : decode (A.T x) = decode x ∘ A.s := rfl

def domain : Opens (Z J) :=
  ⟨{x | (∀ j, 0 < decode x j) ∧ A.T x ≠ x}, by
    have h : IsOpen {x : Z J | ∀ j, 0 < decode x j} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
        ((continuous_apply j).comp smooth_decode.continuous)
    exact h.inter (isOpen_ne_fun A.T.continuous continuous_id)⟩

omit [Fintype I] in
theorem T_mem (x : Z J) (hx : x ∈ A.domain) : A.T x ∈ A.domain :=
  ⟨fun j => hx.1 (A.s j), fun he => hx.2 (he.symm.trans (A.T_inv x))⟩

omit [Fintype I] in
theorem decode_mem [Nonempty J] {x : Z J} (hx : x ∈ A.domain) : decode x ∈ simplex J :=
  ⟨fun j => (hx.1 j).le, decode_sum x⟩

theorem smooth_G [Nonempty I] (ρ η : ℝ) : ContDiffOn ℝ ∞ (A.G ρ η ∘ decode) A.domain := by
  intro x hx
  have hd (j : J) : ContDiff ℝ ∞ (fun y : Z J => decode y j) :=
    (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.comp smooth_decode
  have hlog (j : J) : ContDiffAt ℝ ∞ (fun y : Z J => Real.log (decode y j)) x :=
    (hd j).contDiffAt.log (hx.1 j).ne'
  have hsum (b : ℝ) : ContDiff ℝ ∞ (fun y : Z J => partitionSum b (row A.B (decode y))) := by
    unfold partitionSum weight row
    fun_prop
  have hpart (b : ℝ) := (hsum b).contDiffAt.log (partitionSum_pos b (row A.B (decode x))).ne'
  apply ContDiffAt.contDiffWithinAt
  exact ((contDiffAt_const.mul (hpart _)).add (contDiffAt_const.mul
    (ContDiffAt.sum (fun j _ => (hd j).contDiffAt.mul (hlog j))))).add
      (contDiffAt_const.mul (ContDiffAt.sum (fun j _ => hlog j)))

variable [Nontrivial I] [Nontrivial J] {ρ η b : ℝ}
theorem mem_domain_of_sublevel (hρ : 0 < ρ) (hη : 0 < η) (hb : b < -ρ) {x : Z J}
    (hx : decode x ∈ A.sublevel ρ η b) : x ∈ A.domain := by
  refine ⟨hx.1.2, fun he => ?_⟩
  have hs : decode x ∘ A.s = decode x := congrArg decode he
  exact hb.not_ge ((A.G_fixed hρ hη.le hx.1.1 hs).trans hx.2)

theorem compact_domain_sublevel (hρ : 0 < ρ) (hη : 0 < η) (hb : b < -ρ) :
    IsCompact {x : A.domain | A.G ρ η (decode x.val) ≤ b} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' {x : A.domain | A.G ρ η (decode x.val) ≤ b} = decode ⁻¹' A.sublevel ρ η b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨A.decode_mem y.property, y.property.1⟩, hy⟩
    · intro hx
      exact ⟨⟨x, A.mem_domain_of_sublevel hρ hη hb hx⟩, hx.2, rfl⟩
  rw [he]
  exact compact_decode_preimage (A.compact_sublevel _ _ _ hη) (fun _ hp => hp.1.1)

end PairedMatrix
end TopologicalFLM
