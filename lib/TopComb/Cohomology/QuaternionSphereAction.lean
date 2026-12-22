module

public import TopComb.Cohomology.QuaternionCentral
public import TopComb.Cohomology.QuaternionStaircase
public import TopComb.Cohomology.BorelEulerCompact

/-!
# The quaternion divisibility theorem

The relative staircase would give an orientation of the large sphere lifted
to Borel cohomology and vanishing on the fixed sphere. This contradicts
cyclic localization. With no fixed points the last step gives a vanishing
transgression instead. Thus the difference of dimensions, including fixed
dimension minus one, is divisible by four.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler
open CyclicCohomologyRing (Coh)

variable {X : Type} [TopologicalSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
    (hz : ∀ x : X, generator • x = qz • x) {n r : ℕ}

private theorem boundary_pull {A B : TopCat.{0}} (f : A ⟶ B) {x : Cc 2 B n}
    (h : verticalBoundary n x) : verticalBoundary n (pbC f x) := by
  cases n with
  | zero =>
    change x = 0 at h
    rw [h,pbC_zero]
    rfl
  | succ n =>
    obtain ⟨u,rfl⟩ := h
    exact ⟨pbC f u,(pbC_dC f u).symm⟩

private theorem coverPull_zero {A B : TopCat.{0}} (f : A ⟶ B)
    (c : (cochains 2 B).cycles n) (h : pbC f ((cochains 2 B).iCycles n c) = 0) :
    coverPull (p := 2) f n ((cochains 2 B).homologyπ n c) = 0 := by
  have he := verticalBoundary_pullback_iff (q := f) (0 : (cochains 2 A).cycles n) c
  rw [map_zero,h,sub_zero,map_zero,eq_comm] at he
  exact he.mp (by cases n with
    | zero => rfl
    | succ i => exact ⟨0,dC_zero⟩)

omit [MulAction Q X] [ContinuousConstSMul Q X] in
private theorem fixed_borel_zero {w : Cc 2 (Base 2 X) n}
    (h : pbC (fixedCover X) (pbC (quotientMap 2 X) w) = 0) :
    pbC (TopCat.ofHom (borelMap (inclusion 2 X))) w = 0 := by
  apply injective_pbC (isCovering 2 (Fixed 2 X))
  rw [pbC_comp,pbC_zero]
  rw [pbC_comp] at h
  have e : quotientMap 2 (Fixed 2 X) ≫ TopCat.ofHom (borelMap (inclusion 2 X)) =
      fixedCover X ≫ quotientMap 2 X := by
    apply TopCat.ext
    intro x
    change borelMap (inclusion 2 X) (borelMk (Cg 2) x.1 x.2) = borelMk (Cg 2) x.1 x.2.val
    rw [borelMap_mk]
    rfl
  rwa [e]

/-- A relative staircase lifts an ordinary class to a Borel class vanishing
on the central fixed space. -/
theorem descent_lift (z : (cochains 2 (TopCat.of X)).cycles n)
    (h : Descent (centralSet hz) n ((cochains 2 (TopCat.of X)).iCycles n z)) :
    ∃ b : ReducedBorel 2 X n, reducedFiber 2 X n b = reducedClass 2 X n z ∧
      reducedBorelPull 2 (inclusion 2 X) n b = 0 := by
  let x : Co X n := (cochains 2 (TopCat.of X)).iCycles n z
  have hd : dC x = 0 := (cochains 2 (TopCat.of X)).moduleCat_d_iCycles_apply _ (n+1) z
  obtain ⟨y,hy,hr,he⟩ := strict_descent hz (x := x) h
  obtain ⟨w,rfl⟩ := exists_pbC (isCovering 2 X) y hy
  have hd' := verticalBoundary_dC he
  rw [dC_sub,←pbC_dC,←pbC_dC,hd,pbC_zero,zero_sub,neg_eq_zero] at hd'
  have hw : dC w = 0 := injective_pbC (isCovering 2 X) (hd'.trans (pbC_zero _).symm)
  let c := (cochains 2 (Base 2 X)).moduleCatCyclesMk w (n+1) (by simp) hw
  have hc : (cochains 2 (Base 2 X)).iCycles n c = w := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  refine ⟨reduceB 2 X n ((cochains 2 (Base 2 X)).homologyπ n c), ?_, ?_⟩
  · let j : TopCat.of X ⟶ Total 2 X :=
      TopCat.ofHom ⟨fun x => (universalGSpaceBasepoint (Cg 2), x),continuous_const.prodMk continuous_id⟩
    let f := TopCat.ofHom (borelFiberIncl (Cg 2) X)
    have he' := boundary_pull j he
    rw [pbC_sub,pbC_comp,pbC_comp, show j ≫ second X = 𝟙 _ from rfl,
      show pbC (𝟙 (TopCat.of X)) x = x from cochain_ext fun σ => by
        rw [val_pbC,CategoryTheory.Functor.map_id]; rfl] at he'
    apply congrArg (reduce 2 X n)
    exact ((verticalBoundary_pullback_iff (q := f) z c).mp (by rw [hc]; exact he')).symm
  · rw [reducedBorelPull_apply]
    have he' : borelPull 2 (inclusion 2 X) n ((cochains 2 (Base 2 X)).homologyπ n c) = 0 :=
      coverPull_zero (TopCat.ofHom (borelMap (inclusion 2 X))) c (by rw [hc]; exact fixed_borel_zero hr)
    rw [he',map_zero]

include hz in
/-- Tom Dieck III(4.32), reduced to a quaternion subgroup of order eight.
No calculation of the ring of the quaternion classifying space is required. -/
theorem four_dvd_gap [T2Space X] (h : SphereAction 2 X n r) : 4 ∣ n - r := by
  by_contra hgap
  obtain ⟨x,hd,hne,he⟩ := exists_descent (F := centralSet hz) h.sphere h.fixed h.le hgap
  let z := (cochains 2 (TopCat.of X)).moduleCatCyclesMk x (n+1) (by simp) hd
  have hzx : (cochains 2 (TopCat.of X)).iCycles n z = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  obtain ⟨b,hb,hzero⟩ := descent_lift hz z (by rw [hzx]; exact he)
  have hb0 : b = 0 := h.reducedRestriction_bijective.1 (hzero.trans (map_zero _).symm)
  rw [hb0,map_zero] at hb
  exact hne (hzx ▸ (negligible_iff z).mpr hb.symm)


omit [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X] in
private theorem act_constant {x : Co X 0} (h : negligible 0 x) (g : Q) : actQ g x = x := by
  obtain ⟨c,rfl⟩ := h
  unfold actQ
  exact (map_smul (pullC _ 0) c _).trans (congrArg (c • ·) (pbC_one _))

omit [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X] in
private theorem restrict_constant (s : Column) (hs : s ≠ .a) (v : Co X 0 × Co X 0)
    (hv : Both v) : restrictQ s v = 0 := by
  cases s with
  | a => contradiction
  | b => rw [restrictQ,step,act_constant hv.1,twice]
  | c => rw [restrictQ,step,step,act_constant hv.1,act_constant hv.2,twice,twice,act_zero,add_zero]
  | d => rw [restrictQ,act_constant hv.1,twice]

include hz in
private theorem zero_transgression (hX : IsSphere 2 X n) {i : ℕ} (hi : i ≤ n)
    (s : Column) (hgap : ¬ 4 ∣ s.index + (i+1)) (a : Bool)
    (v : Co X i × Co X i) (hd : Both (horizontal s v)) :
    transgresses a i (restrictQ s v) 0 := by
  induction i generalizing s a with
  | zero =>
    have hmod := s.index_next
    rw [Nat.ModEq] at hmod
    have hs : s.next ≠ .a := by
      intro he
      rw [he,Column.index] at hmod
      omega
    rw [transgresses,cyclic_eq_diff,diff_eq_step hz,←(operator_identities s v).2]
    exact restrict_constant s.next hs _ hd
  | succ i ih =>
    obtain ⟨w,hw⟩ := exists_next _ hd
    have hmod := s.index_next
    rw [Nat.ModEq] at hmod
    refine ⟨restrictQ s.next w,?_,ih (by omega) s.next (by omega) (!a) w
      (next_both hX (by omega) s hw)⟩
    rw [cyclic_eq_diff,diff_eq_step hz,vertical_restrict,hw,(operator_identities s v).2]

include hz in
/-- The empty-fixed-set case of III(4.32), for finite S-type. -/
theorem four_dvd_succ (hX : IsSphere 2 X n) {t : Coh 2 2} (ht : t ≠ 0)
    (hfin : IsFiniteSType (ZMod 2) {a | BorelClass.Powers ⟨2, t⟩ a} X) : 4 ∣ n + 1 := by
  by_contra hgap
  obtain ⟨u,hu⟩ := hX.exists_orientation
  have hne := transgression_ne_zero_of_vanishing hX hu (Nat.le_succ n)
    (vanishing_of_finiteType hX ht hfin)
  apply hne
  apply transgression_unique hX (transgression_spec hX u)
  obtain ⟨v,rfl⟩ := (constants 2 X n).mkQ_surjective u
  obtain ⟨z,rfl⟩ := (cochains 2 (TopCat.of X)).moduleCat_homologyπ_surjective n v
  let x : Co X n := (cochains 2 (TopCat.of X)).iCycles n z
  have hx : dC x = 0 := (cochains 2 (TopCat.of X)).moduleCat_d_iCycles_apply _ (n+1) z
  refine ⟨z,rfl,?_⟩
  rw [zero_smul]
  exact zero_transgression hz hX le_rfl .a (by simpa [Column.index]) true (x,0)
    ⟨negligible_step hX qi hx,negligible_step hX qj hx⟩

include hz in
/-- For a compact Hausdorff space finite S-type follows from absence of
fixed points of the central involution. -/
theorem four_dvd_succ_compact [T2Space X] [CompactSpace X]
    (hX : IsSphere 2 X n) (hF : IsEmpty (Fixed 2 X)) : 4 ∣ n+1 := by
  have : Nontrivial (Coh 2 2) := (Module.finrank_pos_iff (R := ZMod 2)).mp
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  obtain ⟨t, ht⟩ := exists_ne (0 : Coh 2 2)
  exact four_dvd_succ hz hX ht (finiteType_of_empty_fixed hF ht)

end TopComb.QuaternionAction
