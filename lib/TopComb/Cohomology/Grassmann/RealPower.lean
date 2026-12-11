module

public import TopComb.Cohomology.Grassmann.RealFlagTest
public import TopComb.Cohomology.Projective.PowerDetection
import all TopComb.Cohomology.Grassmann.RealFlagTest
import all TopComb.Cohomology.Grassmann.Isotropic
import all TopComb.Cohomology.Projective.LinearTest
import all TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.Isotropic
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Projective.LinearTest
public import TopComb.Cohomology.Singular

public section

/-!
# A degree-four class on real Grassmannians

A degree-four integral class on a real Grassmannian, detected by the
second power sum on complex flags after realification and coordinate padding.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealGrassmannPower.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Isotropic
open CategoryTheory TauCeti ContinuousMap Postnikov IntegralCup CircleSlant LineRotation PlaneMatrix LineConfigurations
attribute [local instance 1500] ModuleCat.instLinear
variable {m r t u : ℕ}

private theorem square_witness (n : ℕ) (hn : 2<n) :
    ∃ (c : IH (Unitary n) 5) (v : IH (ComplexLines n) 2) (k : ℤ),
      v≠0 ∧ k≠0 ∧ integrate (bott n) c = k • powerClass v 2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨v,hv,gen,_,_⟩ := projective_generator_data d (by omega)
  obtain ⟨c,k,hk,eq⟩ := bott_slant_power (d := 2) hn v (gen 1 (by omega)).surjective
  exact ⟨c,v,k,fun z => one_ne_zero (hv.injective (a₁ := 1) (a₂ := 0) (by simp [z])),hk,eq⟩

private theorem const_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}
    (hq : 0<q) (y : Y) (c : IH Y q) : pull (ContinuousMap.const X y) integers q c=0 := by
  have h : ContinuousMap.const X y = (ContinuousMap.const PUnit.{1} y).comp (ContinuousMap.const X PUnit.unit) := rfl
  have sub := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace
    integers ℤ integers (_root_.TopCat.of PUnit.{1}) (by omega : q≠0))
  rw [h,pull_comp,sub.elim (pull _ integers _ c) 0]
  exact map_zero _

private theorem flag_sum (h : u≤t) (c : IH (Unitary (ambient t m)) 5) (v : IH (ComplexLines (ambient t m)) 2)
    (x : IH (ComplexLines m) 2) (k a b : ℤ) (hc : integrate (bott _) c = k • powerClass v 2)
    (ha : pull (plus t m) integers 2 v = a • x) (hb : pull (minus t m) integers 2 v = b • x) :
    ∑ i : Fin (count u r), pull ((line i).comp (testFlag m r h)) integers 4 (integrate (bott _) c) =
      (k*(a^2+b^2)) • ∑ i : Fin r, powerClass (cls (· < ·) x i) 2 := by
  let X := OrthogonalLines m r
  let f := testFlag m r h
  have head (i : Fin u) : (line (i.castAdd (r+r))).comp f = ContinuousMap.const X (headLine m (i.castLE h)) :=
    ContinuousMap.ext fun p => test_head h p i
  have pos (i : Fin r) : (line ((i.castAdd r).natAdd u)).comp f = (plus t m).comp (line i) :=
    ContinuousMap.ext fun p => test_plus h p i
  have neg (i : Fin r) : (line ((i.natAdd r).natAdd u)).comp f = (minus t m).comp (line i) :=
    ContinuousMap.ext fun p => test_minus h p i
  have term (i : Fin r) (F : C(ComplexLines m,ComplexLines (ambient t m))) (l : ℤ)
      (eq : pull F integers 2 v=l • x) :
      pull (F.comp (line (N := m) (R := fun i j : Fin r => i<j) i)) integers 4 (integrate (bott _) c) =
        (k*l^2) • powerClass (cls (· < ·) x i) 2 := by
    rw [hc,pull_comp,map_zsmul,powerClass_map F v 2,eq,powerClass_zsmul,map_zsmul,map_zsmul,powerClass_map (line i) x 2,mul_smul]
    rfl
  change (∑ i : Fin (u+(r+r)), pull ((line i).comp f) integers 4 _) = _
  have hzero (i : Fin u) : pull (ContinuousMap.const X (headLine m (i.castLE h))) integers 4 (integrate (bott _) c)=0 :=
    const_pull (by decide : 0<4) _ _
  simp only [Fin.sum_univ_add,head,pos,neg,hzero,Finset.sum_const_zero,zero_add,term _ _ a ha,term _ _ b hb,mul_add]
  have combine {A : Type} [AddCommGroup A] (z : Fin r → A) (i j : ℤ) :
      (∑ l, i • z l) + (∑ l, j • z l) = (i+j) • ∑ l, z l := by
    rw [add_smul,Finset.smul_sum,Finset.smul_sum]
  exact combine (fun i => powerClass (cls (· < ·) x i) 2) _ _

/-- A single integral degree-four class has a nonzero `r*s`-th power on
`G_(u+2r)(ℝ^(t+2m))` for `m=r+2s` and `u≤t`. The power has infinite order
and survives every injective change of integral coefficients. -/
theorem real_grassmannian_flag_power {s : ℕ} (h : u≤t) (hm : 2*s+r=m) (hs : 0<s) (hr : 0<r) :
    ∃ p : IH (RGr (count u r) (ambient t m)) 4, ∀ {M : Coeff} (g : integers ⟶ M), Function.Injective g →
      ∀ l : ℤ, l≠0 → changeCoeff g _ (l • powerClass p (s*r)) ≠ 0 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  let N := ambient t (D+1)
  have hN : 2<N := by dsimp [N,ambient]; omega
  obtain ⟨x,hx,_,nil,top⟩ := projective_generator_data D (by omega)
  obtain ⟨c,v,k,hv,hk,hc⟩ := square_witness N hN
  have hp := projective_linear_connected (embedding t (D+1)) (injective_embedding t (D+1)) (by omega : 1<D+1)
  have hn := ((bar N).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 3).comp hp
  obtain ⟨a,ha,ea⟩ := projective_pull_multiple (plus t (D+1)) hp v hv x hx.surjective
  obtain ⟨b,_,eb⟩ := projective_pull_multiple (minus t (D+1)) hn v hv x hx.surjective
  obtain ⟨f,hf⟩ := real_flag_test (D+1) r h
  let p := integrate (realRotation (count u r) N) c
  have ep := (split_real_rotation c (testFlag (D+1) r h) f hf).trans (flag_sum h c v x k a b hc ea eb)
  change pull f integers 4 p = _ at ep
  have nz : k*(a^2+b^2)≠0 := mul_ne_zero hk (by nlinarith [sq_pos_of_ne_zero ha,sq_nonneg b])
  refine ⟨p, fun g hg l hl hz => ?_⟩
  have cut := congrArg (pull f _ _) hz
  rw [change_pull,map_zsmul,powerClass_map,ep,powerClass_zsmul,smul_smul,map_zero] at cut
  exact flag_power_sum_detected (e := 2) (by decide) hm x nil top g hg _ (mul_ne_zero hl (pow_ne_zero _ nz)) cut

end TopComb.Geometry.Isotropic
