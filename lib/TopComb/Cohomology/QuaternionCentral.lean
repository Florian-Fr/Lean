module

public import TopComb.Cohomology.QuaternionRelative

/-!
# The central involution on a quaternion space

On mod-two cochains the difference and norm of the involution coincide.
The relative staircase lifts to the total space of the Borel cover, where
a norm section straightens it to a single invariant relative cocycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler

abbrev generator : Cg 2 := Multiplicative.ofAdd 1

variable {X : Type} [TopologicalSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
    (hz : ∀ x : X, generator • x = qz • x) {n : ℕ}

/-- The fixed space of the central involution, as a quaternion space. -/
def centralSet (hz : ∀ x : X, generator • x = qz • x) : SubMulAction Q X where
  carrier := MulAction.fixedPoints (Cg 2) X
  smul_mem' g x hx := by
    change ∀ t : Cg 2, t • g • x = g • x
    intro t
    rcases (show ∀ t : Cg 2, t = 1 ∨ t = generator by decide) t with rfl | rfl
    · exact one_smul _ _
    rw [hz,← mul_smul,show qz * g = g * qz from
      (show ∀ g : Q, qz * g = g * qz by decide) g,mul_smul,←hz,hx]

omit [MulAction Q X] [ContinuousConstSMul Q X] in
theorem cyclic_eq_diff (a : Bool) (x : Co X n) : cyclicOp a n x = diff x := by
  cases a with
  | true => rfl
  | false =>
    rw [cyclicOp_false,normC,sum_cg_two,diff,
      show shift (TopCat.of X) (1 : Cg 2) = 𝟙 _ from TopCat.ext fun _ => one_smul _ _,
      show pbC (𝟙 (TopCat.of X)) x = x from cochain_ext fun σ => by
        rw [val_pbC,CategoryTheory.Functor.map_id]; rfl,sub_eq_add_neg,
      show -x = x from neg_eq_of_add_eq_zero_left (twice x),add_comm]

include hz in
theorem diff_eq_step (x : Co X n) : diff x = step qz x := by
  have he : shift (TopCat.of X) generator =
      TopCat.ofHom (⟨(qz⁻¹ • ·),continuous_const_smul qz⁻¹⟩ : C(X,X)) :=
    TopCat.ext fun t => (hz t).trans (by
      change qz • t = qz⁻¹ • t
      rw [show qz⁻¹ = qz by decide])
  unfold diff step actQ
  rw [he,sub_eq_add_neg,show -x = x from neg_eq_of_add_eq_zero_left (twice x),add_comm]

variable (X)

def second : Total 2 X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd

def fixedCover : Total 2 (Fixed 2 X) ⟶ Total 2 X :=
  TopCat.ofHom ⟨fun u => (u.1,u.2.val),continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)⟩

variable {X}

include hz in
theorem diff_second (x : Co X n) : diff (pbC (second X) x) = pbC (second X) (step qz x) := by
  rw [← diff_eq_step hz, diff, diff,pbC_sub, pbC_comp, pbC_comp]
  rfl

omit [ContinuousConstSMul Q X] [ContinuousConstSMul (Cg 2) X] in
theorem fixed_second (x : Co X n) (hx : res (centralSet hz) x = 0) :
    pbC (fixedCover X) (pbC (second X) x) = 0 := by
  have h := congrArg (pbC (second (↥(centralSet hz)))) hx
  rw [res,pbC_comp,pbC_zero] at h
  rw [pbC_comp]
  exact h

omit [MulAction Q X] [ContinuousConstSMul Q X] in
private theorem relative_diff_exact (u : Cc 2 (Total 2 X) n) (hu : diff u = 0)
    (hr : pbC (fixedCover X) u = 0) :
    ∃ w : Cc 2 (Total 2 X) n, diff w = u ∧ pbC (fixedCover X) w = 0 := by
  obtain ⟨b,rfl⟩ := exists_pbC (isCovering 2 X) u hu
  let s := pbC (projE 2 X) (sC (p := 2))
  have hs : diff s = one (Total 2 X) := by
    rw [← cyclic_eq_diff false,cyclicOp_false]
    exact normC_section 2 X
  refine ⟨cupL 0 n n (zero_add _) s (pbC (quotientMap 2 X) b),?_,?_⟩
  · rw [diff_cup (isCovering 2 X),hs,cupL_one_left]
  · rw [pbC_cupL,hr,map_zero]

/-- A staircase whose terms vanish on the fixed points gives a cocycle on
the cover with the same vanishing and zero horizontal differential. -/
theorem strict_descent {x : Co X n} (h : Descent (centralSet hz) n x) :
    ∃ y : Cc 2 (Total 2 X) n, diff y = 0 ∧ pbC (fixedCover X) y = 0 ∧
      verticalBoundary n (pbC (second X) x - y) := by
  induction n with
  | zero =>
    obtain ⟨hx,hd⟩ := h
    exact ⟨_,by rw [diff_second hz,hd,pbC_zero],fixed_second hz x hx,sub_self _⟩
  | succ i ih =>
    obtain ⟨hx,v,hv,hv'⟩ := h
    obtain ⟨u,hu,hr,he⟩ := ih hv'
    obtain ⟨w,hw,hw'⟩ := relative_diff_exact u hu hr
    have hd := verticalBoundary_dC he
    rw [dC_sub,sub_eq_zero] at hd
    refine ⟨pbC (second X) x - dC w, ?_, ?_, w, by abel⟩
    · rw [diff_sub,← dC_diff,hw,← hd,← pbC_dC,hv,diff_second hz,sub_self]
    · rw [pbC_sub,fixed_second hz x hx,pbC_dC,hw',dC_zero,sub_self]

end TopComb.QuaternionAction
