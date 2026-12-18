module

public import TopComb.ProjectiveConf.Height

@[expose] public section

/-!
# Vanishing powers on ordered orthogonal line pairs

On the projective bundle of the sum of the trivial line and the tensor line, let `t` be
the tautological class, and `a` the class of the first line of the flag. Both `a` and
`t + a` come from lines in the ambient space. Indeed, for a representative `(α, X)`
with `X = β u ⊗ v` and orthogonal unit vectors `u, v` representing the two lines, use
`u` and `α u + β v`. Both classes have zero `(n + 1)`st power. Frobenius gives `t^q = 0`
for every power of two `q > n`, so the flag class has zero `(q - 1)`st power.
-/

noncomputable section
open Set Topology Metric
open scoped RealInnerProductSpace

namespace TopComb.ProjectiveConf

open Examples Height Height.DoubleCover
open TopComb.Postnikov (pull)

attribute [local instance] triTopE triTopB triAct

/-- The coordinate nonvanishing sets of a vector of sheet functions trivialize the
character class and hence kill its `(n + 1)`st power. -/
private theorem power_pull_char_zero {n : ℕ} (χ : Finset (Fin 3))
    (φ : (∀ i, TriE n i) → Vec n) (hc : Continuous φ)
    (heq : ∀ y i j, φ (DoubleCover.flip y i) j = (if i ∈ χ then -1 else 1) * φ y j)
    (hne : ∀ w y, piProj (triP n) y = triMap n w → φ y ≠ 0) :
    power (pull (triMap n) R 1 (charClass (triP_cover n) χ)) n = 0 := by
  let V (j : Fin (n + 1)) : Set (∀ i, TriB n i) := piProj (triP n) '' {y | φ y j ≠ 0}
  have ho (j) : IsOpen (V j) := isOpenMap_piProj (triP_cover n) _
    (isOpen_ne_fun ((PiLp.continuous_apply 2 _ j).comp hc) continuous_const)
  let U (j : Fin (n + 1)) : TopologicalSpace.Opens (ProjBundle n) :=
    ⟨(triMap n) ⁻¹' V j, (ho j).preimage (triMap n).continuous⟩
  refine power_zero _ n U ?_ ?_
  · intro w
    obtain ⟨y, hy⟩ := surjective_piProj (triP_cover n) (triMap n w)
    by_contra! hn
    apply hne w y hy
    ext j
    exact of_not_not fun h => hn j ⟨y, h, hy⟩
  · intro j
    have hv := res_charClass_eq_zero (triP_cover n) χ (fun y => φ y j)
      ((PiLp.continuous_apply 2 _ j).comp hc) (fun y i => heq y i j) (V j) (by
        rintro y ⟨z, hz, he⟩
        exact (eq_of_piProj_eq (triP_cover n) {y | φ y j ≠ 0} (fun _ => ())
          (fun y i h => by
            change φ (DoubleCover.flip y i) j ≠ 0
            rw [heq]
            exact mul_ne_zero (by split_ifs <;> norm_num) h)
          (fun _ _ _ => rfl) he.symm hz).1)
    let ψ : C(↥(U j), V j) := ⟨fun w => ⟨triMap n w.1, w.2⟩, by fun_prop⟩
    have hcomp : (triMap n).comp (ContinuousMap.subtypeVal (U j : Set _)) =
        (ContinuousMap.subtypeVal (V j)).comp ψ := rfl
    change pull (ContinuousMap.subtypeVal (U j : Set _)) R 1
      (pull (triMap n) R 1 (charClass (triP_cover n) χ)) = 0
    rw [← Postnikov.pull_comp, hcomp, Postnikov.pull_comp]
    change pull ψ R 1 (res (V j) _) = 0
    rw [hv, map_zero]

/-- Frobenius for the commuting actions of two degree-one classes. -/
theorem cupAction_frobenius {X : Type} [TopologicalSpace X] (a b : H X 1)
    (s : ℕ) :
    (cupAction a + cupAction b) ^ (2 ^ s) =
      cupAction a ^ (2 ^ s) + cupAction b ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul,
      ((cupAction_commute a b).pow_pow _ _).add_sq, two_eq_zero_end, zero_mul, zero_mul, add_zero]

private def point {n : ℕ} (y : ∀ i, TriE n i) : CircleBundle n := y 0

private def unitVec {n : ℕ} (k : Fin 2) (y : ∀ i, TriE n i) : Sphere n := y k.succ

private theorem unitVec_flip {n : ℕ} (k : Fin 2) (y : ∀ i, TriE n i) (i : Fin 3) :
    unitVec k (DoubleCover.flip y i) = if i = k.succ then -unitVec k y else unitVec k y := by
  split <;> rename_i h <;> unfold DoubleCover.flip unitVec
  · subst i
    rw [Function.update_self]
    exact TauCeti.Sphere.neg_one_smul (y k.succ)
  · rw [Function.update_of_ne (Ne.symm h)]

private theorem point_flip {n : ℕ} (y : ∀ i, TriE n i) (i : Fin 3) :
    point (DoubleCover.flip y i) = if i = 0 then circleNeg n (point y) else point y := by
  split <;> rename_i h <;> unfold DoubleCover.flip point
  · subst i
    rw [Function.update_self]
    exact circle_neg_one_smul (n := n) (y 0)
  · rw [Function.update_of_ne (Ne.symm h)]

private theorem unitVec_ne_zero {n : ℕ} (u : Sphere n) : (u : Vec n) ≠ 0 := by
  have hu : ‖(u : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  exact norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)

/-- The vector `α u + β v` where `β = ⟨u ⊗ v, X⟩`. -/
private def twist {n : ℕ} (y : ∀ i, TriE n i) : Vec n :=
  (point y).1.2.1 • (unitVec 0 y : Vec n) +
    ⟪tens (unitVec 0 y : Vec n) (unitVec 1 y), (point y).1.2.2⟫ • (unitVec 1 y : Vec n)

private theorem continuous_twist (n : ℕ) : Continuous (twist (n := n)) := by
  have cp : Continuous (point (n := n)) := continuous_apply 0
  have cv (k : Fin 2) : Continuous (unitVec (n := n) k) := continuous_apply _
  have cu (k : Fin 2) := continuous_subtype_val.comp (cv k)
  have ct := continuous_tens.comp ((cu 0).prodMk (cu 1))
  have ca := continuous_snd.comp (continuous_subtype_val.comp cp)
  have cb : Continuous fun y : ∀ i, TriE n i =>
      ⟪tens (unitVec 0 y : Vec n) (unitVec 1 y), (point y).1.2.2⟫ :=
    ct.inner (continuous_snd.comp ca)
  exact ((continuous_fst.comp ca).smul (cu 0)).add (cb.smul (cu 1))

private theorem twist_flip {n : ℕ} (y : ∀ i, TriE n i) (i : Fin 3) (j : Fin (n + 1)) :
    twist (DoubleCover.flip y i) j =
      (if i ∈ ({0, Fin.succ 0} : Finset (Fin 3)) then -1 else 1) * twist y j := by
  fin_cases i <;>
    simp [twist, unitVec_flip, point_flip, circleNeg, tens_neg_left, tens_neg_right,
      -neg_add_rev, ← neg_add, PiLp.neg_apply]

private theorem twist_ne_zero {n : ℕ} (w : ProjBundle n) (y : ∀ i, TriE n i)
    (hy : piProj (triP n) y = triMap n w) : twist y ≠ 0 := by
  have hw : circleQuot n (point y) = w := congrFun hy 0
  subst w
  let a := (unitVec 0 y, unitVec 1 y)
  have ha : proj₂ n a = (point y).1.1.1 :=
    Prod.ext (congrFun hy (Fin.succ 0)) (congrFun hy (Fin.succ 1))
  have huv : ⟪(a.1 : Vec n), (a.2 : Vec n)⟫ = 0 := by
    have h : cosSq n (point y).1.1.1 = 0 := (point y).1.1.2
    rw [← ha, cosSq_proj₂] at h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have hn := (point y).2.2
  have h := congrArg norm (eq_smul_of_projFl ha (point y).2.1)
  rw [norm_smul, norm_tens_sphere, mul_one, Real.norm_eq_abs] at h
  rw [h, sq_abs] at hn
  exact unitVec_ne_zero (unitComb a.1 a.2 huv _ _ hn)

private theorem tClass_power_zero {n s : ℕ} (h : n < 2 ^ s) :
    power (tClass n) (2 ^ s - 1) = 0 := by
  let a := pull (triMap n) R 1 (charClass (triP_cover n) {Fin.succ 0})
  have ha : power a n = 0 := by
    refine power_pull_char_zero {Fin.succ 0} (fun y => (unitVec 0 y : Vec n))
      (continuous_subtype_val.comp (continuous_apply _)) ?_
      (fun _ _ _ => unitVec_ne_zero _)
    intro y i j
    rw [unitVec_flip]
    split <;> simp_all
  have hb : power (tClass n + a) n = 0 := by
    have he : pull (triMap n) R 1 (charClass (triP_cover n) {0, Fin.succ 0}) =
        tClass n + a := by
      rw [charClass, Finset.sum_insert (by simp), map_add, ← Postnikov.pull_comp]
      exact congrArg (· + a) (Postnikov.pull_id (tClass n))
    rw [← he]
    exact power_pull_char_zero _ _ (continuous_twist n) twist_flip twist_ne_zero
  have hle : n ≤ 2 ^ s - 1 := by omega
  have hq : 2 ^ s - 1 + 1 = 2 ^ s := by omega
  have ha' := congrArg cupAction (persist _ ha hle)
  have hb' := congrArg cupAction (persist _ hb hle)
  rw [cupAction_power, cupAction_zero, hq] at ha' hb'
  rw [cupAction_add, cupAction_frobenius, ha', add_zero] at hb'
  apply cupAction_injective
  rw [cupAction_power, hq, hb', cupAction_zero]

/-- If `q > n` is a power of two with `q ≥ 2`, then the sum of the two line classes on
the orthogonal flag space `Fl n` has vanishing `(q - 1)`st power. -/
theorem power_eq_zero_fl {n s : ℕ} (h : n < 2 ^ (s + 1)) :
    mono (flClass n) (2 ^ (s + 1) - 1) = 0 := by
  have hz := tClass_power_zero h
  change mono (tClass n) (2 ^ (s + 1) - 1 + 1) = 0 at hz
  rw [mono_tClass_succ] at hz
  have hd : 1 ≤ 2 ^ (s + 1) - 1 := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := s)
    omega
  exact of_not_not fun hn => cup_tClass_ne_zero hd hn hz

end TopComb.ProjectiveConf
