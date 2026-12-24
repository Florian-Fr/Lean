module

public import TopComb.Cohomology.BorelInvolution.TrivialAction

/-!
# Fixed points of involutions and integral Borel cohomology

Let `G = ℤ/2` act on a Hausdorff space `X`. Let `R` be the ring of integers or another ring with a
reduction to `𝔽₂` as in `TopComb.ResidueTwo`, let `t ∈ H²(BG; R)` be the Bockstein class of the
nonzero class `s ∈ H¹(BG; 𝔽₂)`, `S` the set of powers of `t` and `η : H*(BG; R) → 𝔽₂` the
homomorphism with `η(t) = 1`.

* `BorelInvolution.Special`: the group `H*_G(X; R) ⊗ 𝔽₂`, formed along `η`, by generators and
  relations. The parity of the degree is well-defined since `η` vanishes in odd degrees.
* `BorelInvolution.toFixedPoints`: the homomorphism from this group to `H*(X^G; 𝔽₂)` given by
  restriction to `X^G` followed by the even part. It respects the grading modulo two
  (`BorelInvolution.fixedPart_component`).
* `BorelInvolution.injective_toFixedPoints`, `BorelInvolution.surjective_toFixedPoints`: this
  homomorphism is an isomorphism if the restriction to `X^G` is a local isomorphism for `S`.

These statements are a part of T. tom Dieck, *Transformation Groups*, III (4.45), Exercise 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.BorelInvolution

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing BorelCyclicDegrees ResidueTwo

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)

/-- The set `S` of the powers of `t`, as homogeneous classes of `H*(BG; R)`. -/
abbrev powersT (s : Coh 2 1) : Set (BorelClass (Cg 2) R) :=
  {a | BorelClass.Powers ⟨2, classT π s⟩ a}

/-- `η(1) = 1`. -/
theorem evR_one : evR π hs 0 (BG 2).singularCohomologyZeroOne = 1 := by
  have h := evR_cup π hs (zero_add 2) (BG 2).singularCohomologyZeroOne (classT π s)
  have h1 : cupH (zero_add 2) (BG 2).singularCohomologyZeroOne (classT π s) = classT π s :=
    (BG 2).singularCup_singularCohomologyZeroOne_left _ _
  rw [h1, evR_classT, mul_one] at h
  exact h.symm

/-- The value of `η` on the powers of `t` is one. -/
theorem evR_powers {u : BorelClass (Cg 2) R} (hu : u ∈ powersT π s) : evR π hs u.1 u.2 = 1 := by
  change BorelClass.Powers _ _ at hu
  induction hu with
  | one => exact evR_one π hs
  | self => exact evR_classT π hs
  | mul a b c h _ _ iha ihb => exact (evR_cup π hs h a.2 b.2).trans (by rw [iha, ihb, one_mul])

/-- There are powers of `t` in all even degrees. -/
theorem exists_mem_powersT (s : Coh 2 1) (k : ℕ) : ∃ u ∈ powersT π s, u.1 = 2 * k := by
  induction k with
  | zero => exact ⟨_, BorelClass.Powers.one, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, hk⟩ := ih
    exact ⟨_, BorelClass.Powers.mul ⟨2, classT π s⟩ u _ rfl .self hu,
      show 2 + u.1 = 2 * (k + 1) by omega⟩

section Action

variable {X : Type} [TopologicalSpace X] [MulAction (Cg 2) X]

/-- The action of `H*(BG; R)` on `H*_G(X; R)` is associative. -/
theorem actionR_mul {a b c i j : ℕ} (hab : a + b = c) (hi : c + i = j)
    (u : Coho R (BG 2) a) (v : Coho R (BG 2) b) (x : Coho R (Base 2 X) i) :
    actionR X hi (cupH hab u v) x =
      actionR X (show a + (b + i) = j by omega) u (actionR X rfl v x) := by
  unfold actionR cupH
  rw [← TopCat.singularCup_naturality]
  exact (Base 2 X).singularCup_assoc_unit R hab hi rfl (by omega) _ _ _

variable (X) in
/-- Total Borel cohomology `H*_G(X; R)`. -/
abbrev TotalBorelR (R : Type) [CommRing R] : Type := ⨁ i, Coho R (Base 2 X) i

variable (X) in
/-- The relations `u x = r x` for `u ∈ H*(BG; R)`, `x ∈ H*_G(X; R)` and `r ∈ R` with
`η(u) = r mod 2`. -/
def relations : AddSubgroup (TotalBorelR X R) :=
  AddSubgroup.closure {z | ∃ (a b c : ℕ) (h : a + b = c) (u : Coho R (BG 2) a)
    (x : Coho R (Base 2 X) b) (r : R), π.red r = evR π hs a u ∧
      z = DirectSum.of (fun i => Coho R (Base 2 X) i) c (actionR X h u x) -
        DirectSum.of (fun i => Coho R (Base 2 X) i) b (r • x)}

variable (X) in
/-- **The tensor product `H*_G(X; R) ⊗ 𝔽₂`** over `H*(BG; R)` along `η`, by generators and
relations. -/
abbrev Special : Type := TotalBorelR X R ⧸ relations π hs X

/-- The class of `x ⊗ 1` for a homogeneous class `x`. -/
def special (i : ℕ) : Coho R (Base 2 X) i →+ Special π hs X :=
  (QuotientAddGroup.mk' _).comp (DirectSum.of (fun i => Coho R (Base 2 X) i) i)

/-- In the tensor product, `u x ⊗ 1 = r x ⊗ 1` if `η(u)` is the residue class of `r`. -/
theorem special_actionR {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : Coho R (Base 2 X) b) (r : R) (hr : π.red r = evR π hs a u) :
    special π hs c (actionR X h u x) = special π hs b (r • x) :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure ⟨a, b, c, h, u, x, r, hr, rfl⟩)

/-- In the tensor product, powers of `t` act trivially. -/
theorem special_powers {u : BorelClass (Cg 2) R} (hu : u ∈ powersT π s) {b c : ℕ}
    (h : u.1 + b = c) (x : Coho R (Base 2 X) b) :
    special π hs c (actionR X h u.2 x) = special π hs b x := by
  rw [special_actionR π hs h u.2 x 1 (by rw [map_one, evR_powers π hs hu]), one_smul]

/-- In the tensor product, `t` acts trivially. -/
theorem special_classT {b c : ℕ} (h : 2 + b = c) (x : Coho R (Base 2 X) b) :
    special π hs c (actionR X h (classT π s) x) = special π hs b x := by
  rw [special_actionR π hs h (classT π s) x 1 (by rw [map_one, evR_classT]), one_smul]

/-- A homomorphism on homogeneous classes that is semilinear along `η` extends to the tensor
product. -/
def liftSpecial {N : Type} [AddCommGroup N] (f : ∀ i, Coho R (Base 2 X) i →+ N)
    (hf : ∀ (a b c : ℕ) (h : a + b = c) (u : Coho R (BG 2) a) (x : Coho R (Base 2 X) b) (r : R),
      π.red r = evR π hs a u → f c (actionR X h u x) = f b (r • x)) : Special π hs X →+ N :=
  QuotientAddGroup.lift _ (DirectSum.toAddMonoid f) (by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, b, c, h, u, x, r, hr, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, DirectSum.toAddMonoid_of,
      DirectSum.toAddMonoid_of, hf a b c h u x r hr, sub_self])

/-- The value of an extended homomorphism on the class of a homogeneous element. -/
theorem liftSpecial_special {N : Type} [AddCommGroup N] (f : ∀ i, Coho R (Base 2 X) i →+ N)
    (hf) (i : ℕ) (x : Coho R (Base 2 X) i) :
    liftSpecial π hs f hf (special π hs i x) = f i x :=
  DirectSum.toAddMonoid_of f i x

/-- Homogeneous classes of the same parity have a common representative of their sum. -/
theorem exists_special_add {i j : ℕ} (hij : Even (i + j)) (x : Coho R (Base 2 X) i)
    (y : Coho R (Base 2 X) j) :
    ∃ (k : ℕ) (z : Coho R (Base 2 X) k), Even (i + k) ∧
      special π hs k z = special π hs i x + special π hs j y := by
  obtain ⟨u, hu, hu'⟩ := exists_mem_powersT π s j
  obtain ⟨v, hv, hv'⟩ := exists_mem_powersT π s ((i + j) / 2)
  obtain ⟨m, hm⟩ := hij
  have h2 : v.1 + j = u.1 + i := by omega
  refine ⟨u.1 + i, actionR X rfl u.2 x + actionR X h2 v.2 y, ⟨j + i, by omega⟩, ?_⟩
  rw [map_add, special_powers π hs hu, special_powers π hs hv]

/-- Every element of the tensor product is the sum of the classes of a homogeneous element of even
degree and a homogeneous element of odd degree. -/
theorem exists_special_eq (z : Special π hs X) :
    ∃ (i j : ℕ) (x : Coho R (Base 2 X) i) (y : Coho R (Base 2 X) j), Even i ∧ ¬ Even j ∧
      z = special π hs i x + special π hs j y := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, 1, 0, 0, Even.zero, by decide, by simp⟩
  | of i x =>
    by_cases hi : Even i
    · exact ⟨i, 1, x, 0, hi, by decide, by rw [map_zero, add_zero]; rfl⟩
    · exact ⟨0, i, 0, x, Even.zero, hi, by rw [map_zero, zero_add]; rfl⟩
  | add z w hz hw =>
    obtain ⟨i, j, x, y, hi, hj, hz⟩ := hz
    obtain ⟨i', j', x', y', hi', hj', hw⟩ := hw
    obtain ⟨k, v, hk, hv⟩ := exists_special_add π hs (hi.add hi') x x'
    obtain ⟨l, w, hl, hw'⟩ := exists_special_add π hs
      (show Even (j + j') by rw [Nat.even_add]; tauto) y y'
    refine ⟨k, l, v, w, ?_, ?_, ?_⟩
    · rw [Nat.even_add] at hk
      tauto
    · rw [Nat.even_add] at hl
      tauto
    · rw [map_add, hz, hw, hv, hw']
      abel

end Action

section Fixed

variable (X : Type) [TopologicalSpace X] [MulAction (Cg 2) X]

local notation "F" => (fixedSetSubMulAction (Cg 2) X)

omit [TopologicalSpace X] in
/-- The action on the fixed point set is trivial. -/
theorem smul_fixedSet (g : Cg 2) (x : F) : g • x = x :=
  Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)

/-- Restriction of Borel cohomology to the fixed point set. -/
def resR (R : Type) [CommRing R] (i : ℕ) : Coho R (Base 2 X) i →ₗ[R] Coho R (Base 2 F) i :=
  (borelCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg 2) X)) i).hom

/-- The restriction to the fixed point set is linear over `H*(BG; R)`. -/
theorem resR_actionR {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : Coho R (Base 2 X) b) :
    resR X R c (actionR X h u x) = actionR F h u (resR X R b x) :=
  (borelCupAction_borelCohomologyMap R (ModuleCat.of R R)
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg 2) X)) a b c h u x).symm

/-- Restriction to the fixed point set, followed by the even part. -/
def fixedPart (i : ℕ) : Coho R (Base 2 X) i →+ TotalOrdinary 2 F :=
  (evenPart π hs (smul_fixedSet X) i).comp (resR X R i).toAddMonoidHom

/-- The value of `fixedPart` is the even part of the restriction to the fixed point set. -/
theorem fixedPart_apply (i : ℕ) (x : Coho R (Base 2 X) i) :
    fixedPart π hs X i x = evenPart π hs (smul_fixedSet X) i (resR X R i x) := rfl

/-- The even part of a multiple. -/
theorem evenPart_smul {c : ℕ} (r : R) (x : Coho R (Base 2 F) c) :
    evenPart π hs (smul_fixedSet X) c (r • x) = π.red r • evenPart π hs (smul_fixedSet X) c x := by
  rw [evenPart_apply, reduce_smul, map_smul, evenPart_apply]

/-- `fixedPart` is semilinear along `η`. -/
theorem fixedPart_actionR (a b c : ℕ) (h : a + b = c) (u : Coho R (BG 2) a)
    (x : Coho R (Base 2 X) b) (r : R) (hr : π.red r = evR π hs a u) :
    fixedPart π hs X c (actionR X h u x) = fixedPart π hs X b (r • x) := by
  rw [fixedPart_apply, resR_actionR, evenPart_actionR, fixedPart_apply, map_smul, evenPart_smul,
    hr]

/-- The homomorphism `H*_G(X; R) ⊗ 𝔽₂ → H*(X^G; 𝔽₂)` given by restriction to the fixed point set
and the even part. -/
def toFixedPoints : Special π hs X →+ TotalOrdinary 2 F :=
  liftSpecial π hs (fixedPart π hs X) (fixedPart_actionR π hs X)

/-- The value of `toFixedPoints` on the class of a homogeneous element. -/
theorem toFixedPoints_special (i : ℕ) (x : Coho R (Base 2 X) i) :
    toFixedPoints π hs X (special π hs i x) = fixedPart π hs X i x :=
  liftSpecial_special π hs _ _ i x

variable (hloc : IsBorelLocalIso (ModuleCat.of R R) (powersT π s)
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg 2) X)))

include hloc in
/-- If the restriction to the fixed point set is a local isomorphism, then a class with restriction
zero is annihilated by a power of `t`. -/
theorem exists_powersT_action_eq_zero (i : ℕ) (x : Coho R (Base 2 X) i)
    (h : resR X R i x = 0) :
    ∃ u ∈ powersT π s, (actionR X (rfl : u.1 + i = u.1 + i) u.2 x : Coho R (Base 2 X) _) = 0 :=
  hloc.1 i x h

include hloc in
/-- If the restriction to the fixed point set is a local isomorphism, then every class of `X^G`
becomes a restriction after multiplication by a power of `t`. -/
theorem exists_resR_eq (i : ℕ) (y : Coho R (Base 2 F) i) :
    ∃ u ∈ powersT π s, ∃ x : Coho R (Base 2 X) (u.1 + i),
      resR X R _ x = actionR F (rfl : u.1 + i = u.1 + i) u.2 y :=
  hloc.2 i y

include hloc in
/-- If the restriction to the fixed point set is a local isomorphism, then a homogeneous class with
image zero in `H*(X^G; 𝔽₂)` is zero in the tensor product. -/
theorem special_eq_zero {i : ℕ} (x : Coho R (Base 2 X) i) (h : fixedPart π hs X i x = 0) :
    special π hs i x = 0 := by
  have h1 : resR X R (i + 2) (actionR X (show 2 + i = i + 2 by omega) (classT π s) x) = 0 := by
    rw [resR_actionR]
    exact classT_action_eq_zero π hs (smul_fixedSet X) h
  obtain ⟨u, hu, h2⟩ := exists_powersT_action_eq_zero π X hloc (i + 2)
    (actionR X (show 2 + i = i + 2 by omega) (classT π s) x) h1
  have h3 := special_powers π hs hu rfl
    (actionR X (show 2 + i = i + 2 by omega) (classT π s) x)
  rw [h2, map_zero, special_classT] at h3
  exact h3.symm

/-- The components of the image of a class of degree `i` in degrees of the other parity vanish. -/
theorem fixedPart_component {b i : ℕ} (h : ¬ Even (b + i)) (x : Coho R (Base 2 X) i) :
    DirectSum.component (ZMod 2) ℕ (H 2 (TopCat.of F)) b (fixedPart π hs X i x) = 0 :=
  evenPart_component π hs (smul_fixedSet X) h (resR X R i x)

/-- The images of classes of even and of odd degree are linearly independent. -/
theorem fixedPart_eq_zero_of_add {i j : ℕ} (hi : Even i) (hj : ¬ Even j)
    (x : Coho R (Base 2 X) i) (y : Coho R (Base 2 X) j)
    (h : fixedPart π hs X i x + fixedPart π hs X j y = 0) : fixedPart π hs X i x = 0 := by
  refine DirectSum.ext_component (ZMod 2) fun b => ?_
  rw [map_zero]
  by_cases hb : Even b
  · have h1 := congrArg (DirectSum.component (ZMod 2) ℕ (H 2 (TopCat.of F)) b) h
    rwa [map_add, map_zero, fixedPart_component π hs X
      (show ¬ Even (b + j) by rw [Nat.even_add]; tauto), add_zero] at h1
  · exact fixedPart_component π hs X (show ¬ Even (b + i) by rw [Nat.even_add]; tauto) x

include hloc in
/-- If the restriction to the fixed point set is a local isomorphism, then every homogeneous class
of `H*(X^G; 𝔽₂)` is the image of a homogeneous class of `H*_G(X; R)`. -/
theorem exists_fixedPart_eq (b : ℕ) (y : H 2 (TopCat.of F) b) :
    ∃ (i : ℕ) (x : Coho R (Base 2 X) i), fixedPart π hs X i x = inclOrdinary 2 F b y := by
  obtain ⟨u, hu, x, hx⟩ := exists_resR_eq π X hloc _ (π.bockstein (Base 2 F) (b + 1)
    (action 2 F s b (b + 1) (add_comm 1 b) (fromFiber 2 (smul_fixedSet X) b y)))
  refine ⟨_, x, ?_⟩
  rw [fixedPart_apply, hx, evenPart_actionR, evR_powers π hs hu, one_smul, evenPart_bockstein]

include hloc in
/-- **Injectivity.** If the restriction to the fixed point set is a local isomorphism, then
`H*_G(X; R) ⊗ 𝔽₂ → H*(X^G; 𝔽₂)` is injective. -/
theorem injective_toFixedPoints : Function.Injective (toFixedPoints π hs X) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨i, j, x, y, hi, hj, rfl⟩ := exists_special_eq π hs z
  rw [map_add, toFixedPoints_special, toFixedPoints_special] at hz
  have hx := fixedPart_eq_zero_of_add π hs X hi hj x y hz
  rw [hx, zero_add] at hz
  rw [special_eq_zero π hs X hloc x hx, special_eq_zero π hs X hloc y hz, add_zero]

include hloc in
/-- **Surjectivity.** If the restriction to the fixed point set is a local isomorphism, then
`H*_G(X; R) ⊗ 𝔽₂ → H*(X^G; 𝔽₂)` is surjective. -/
theorem surjective_toFixedPoints : Function.Surjective (toFixedPoints π hs X) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of b y =>
    obtain ⟨i, x, hx⟩ := exists_fixedPart_eq π hs X hloc b y
    exact ⟨special π hs i x, (toFixedPoints_special π hs X i x).trans hx⟩
  | add z w hz hw =>
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨w, rfl⟩ := hw
    exact ⟨z + w, map_add _ _ _⟩

end Fixed

end TopComb.BorelInvolution
