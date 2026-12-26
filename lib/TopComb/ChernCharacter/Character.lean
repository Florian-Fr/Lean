module

public import TopComb.ChernCharacter.TensorPowerSums
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Chern character

Let `R` be a commutative `ℚ`-algebra and `E` a complex vector bundle over `X` with the power sums
`s_k(E)`. The Chern character of `E` is the power series `∑ s_k(E)/k! · t^k` over the even
cohomology of `X`; the coefficient of `t^k` is homogeneous of degree `2k`. For a line bundle `L` it
is `exp (c_1(L) t)`, and in general it is `∑ exp (y i t)` with the roots `y i`. It is additive for
direct sums and multiplicative for tensor products, and for a connected space `X` it defines a ring
homomorphism on `K(X)`.

* `ComplexProjectionBundle.HasRank.character`: the Chern character of a bundle, with
  `HasRank.character_of_line`, `IsLineSum.character_eq`, `HasRank.character_sum`,
  `HasRank.character_tensor`, `FiberMap.character_eq`;
* `KTheory.chernCharacter R`: **the ring homomorphism** `K(X) → H^{ev}(X; R)⟦t⟧`, with
  `KTheory.chernCharacter_toK`, `KTheory.chernCharacter_toProj` and naturality
  `KTheory.chernCharacter_pull`;
* `KTheory.chernPart R k`: the part `K(X) → H^{2k}(X; R)`, with `KTheory.chernPart_mul`,
  `KTheory.chernPart_pull` and `KTheory.chernPart_eq_kPowerSum`.

See M. F. Atiyah, F. Hirzebruch, *Vector bundles and homogeneous spaces* (1961), §1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module PowerSeries

namespace TopComb

namespace ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : ComplexProjectionBundle X V} {F : ComplexProjectionBundle X W} {r s : ℕ}
  (R : Type) [CommRing R] [Algebra ℚ R] (hr : E.HasRank r) (hs : F.HasRank s)

/-- **The Chern character** of a complex vector bundle: the power series `∑ s_k(E)/k! · t^k` over
the even cohomology. -/
def HasRank.character : (EvenCohomology R (TopCat.of X))⟦X⟧ :=
  .mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ • hr.evenPowerSum R k

theorem HasRank.coeff_character (k : ℕ) :
    coeff k (hr.character R) = algebraMap ℚ R (k.factorial : ℚ)⁻¹ • hr.evenPowerSum R k :=
  coeff_mk _ _

/-- The Chern character does not depend on the name of the rank. -/
theorem HasRank.character_congr {r' : ℕ} (hr' : E.HasRank r') :
    hr.character R = hr'.character R :=
  PowerSeries.ext fun k ↦ by rw [coeff_character, coeff_character, hr.evenPowerSum_congr R hr']

/-- The coefficients of the exponential series of a root. -/
theorem coeff_rescale_exp (y : EvenCohomology R (TopCat.of X)) (k : ℕ) :
    coeff k (rescale y (PowerSeries.map (algebraMap R _) (exp R))) =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • y ^ k := by
  rw [coeff_rescale, coeff_map, coeff_exp, one_div, Algebra.smul_def, mul_comm]

/-- **The Chern character of a line bundle** is `exp (c_1(L) t)`. -/
theorem HasRank.character_of_line (h : E.HasRank 1) : h.character R =
    rescale (h.evenChern R 1) (PowerSeries.map (algebraMap R _) (exp R)) :=
  PowerSeries.ext fun k ↦ by
    rw [coeff_rescale_exp, coeff_character, h.evenPowerSum_of_line R]

/-- **The Chern character in terms of the roots** is `∑ exp (y i t)`. -/
theorem IsLineSum.character_eq {n : ℕ} {L : Fin n → ComplexProjectionBundle X V}
    (h : IsLineSum E L) : hr.character R = ∑ i, rescale ((h.hasRank_one i).evenChern R 1)
      (PowerSeries.map (algebraMap R _) (exp R)) := PowerSeries.ext fun k ↦ by
  rw [HasRank.coeff_character, h.evenPowerSum_eq R hr, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_rescale_exp R _ k).symm

/-- **Naturality** of the Chern character. -/
theorem FiberMap.character_eq {Y : Type} [TopologicalSpace Y] {E' : ComplexProjectionBundle Y W}
    {g : C(X, Y)} (φ : FiberMap g E E') (hr' : E'.HasRank r) : hr.character R =
      PowerSeries.map (evenMap (TopCat.ofHom g)).toRingHom (hr'.character R) :=
  PowerSeries.ext fun k ↦ by
    rw [coeff_map, HasRank.coeff_character, HasRank.coeff_character, φ.evenPowerSum_eq R hr hr']
    exact (map_smul (evenMap (TopCat.ofHom g)) _ _).symm

/-- Bundles that are identified by a fibrewise injective map have the same Chern character. -/
theorem FiberMap.character_eq_of_id (φ : FiberMap (.id X) E F) (hs : F.HasRank r) :
    hr.character R = hs.character R :=
  PowerSeries.ext fun k ↦ by
    rw [HasRank.coeff_character, HasRank.coeff_character, φ.evenPowerSum_eq_of_id R hr hs]

/-- **The Chern character is additive** for direct sums. -/
theorem HasRank.character_sum :
    (hr.sum hs).character R = hr.character R + hs.character R :=
  PowerSeries.ext fun k ↦ by
    rw [map_add, coeff_character, coeff_character, coeff_character, hr.evenPowerSum_sum R hs,
      smul_add]

/-- The numerical identity behind the multiplicativity of the Chern character. -/
theorem mk_smul_mul_mk_smul {A : Type*} [CommRing A] [Algebra R A] (a b : ℕ → A) :
    (PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ • a k) *
        (PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ • b k) =
      PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        ∑ i ∈ Finset.range (k + 1), k.choose i * a i * b (k - i) := by
  ext k
  rw [coeff_mul, coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h : (k.factorial : ℚ)⁻¹ * k.choose i = (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
    have h₁ := Nat.choose_mul_factorial_mul_factorial hi'
    have h₂ : (k.choose i : ℚ) * i.factorial * (k - i).factorial = k.factorial := by
      exact_mod_cast h₁
    have h₃ : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have h₄ : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (k - i).factorial_ne_zero
    have h₅ : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    field_simp
    linarith
  simp only [coeff_mk]
  rw [smul_mul_smul_comm, ← map_mul, ← h, map_mul, map_natCast, mul_smul, mul_assoc,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- **The Chern character is multiplicative** for tensor products. -/
theorem HasRank.character_tensor :
    (hr.tensor hs).character R = hr.character R * hs.character R := by
  refine Eq.trans (PowerSeries.ext fun k ↦ ?_) (mk_smul_mul_mk_smul R _ _).symm
  rw [coeff_character, coeff_mk, hr.evenPowerSum_tensor R hs]

/-- The coefficient of `t^k` is homogeneous. -/
theorem HasRank.coeff_character_eq (k : ℕ) : coeff k (hr.character R) =
    evenClass (even_two_mul k) (algebraMap ℚ R (k.factorial : ℚ)⁻¹ • hr.powerSum R k) := by
  rw [map_smul, hr.evenClass_powerSum R, coeff_character]

/-- The Chern character of a trivial bundle is the rank. -/
theorem HasRank.character_of_chernClass_eq_zero (h : ∀ i ≠ 0, hr.chernClass R i = 0) :
    hr.character R = (r : (EvenCohomology R (TopCat.of X))⟦X⟧) := PowerSeries.ext fun k ↦ by
  rw [coeff_character, ← map_natCast (PowerSeries.C (R := EvenCohomology R (TopCat.of X))),
    coeff_C]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hr.evenPowerSum_zero R]
    simp
  · rw [hr.evenPowerSum_eq_zero R h hk, smul_zero, ite_eq_right hk.ne']

end ComplexProjectionBundle

namespace KTheory

open ComplexProjectionBundle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N M : ℕ}
  (R : Type) [CommRing R] [Algebra ℚ R] [ConnectedSpace X] [ConnectedSpace Y]

/-- The Chern character of the bundle of a family of projection matrices over a connected space. -/
def Proj.character (P : Proj X N) : (EvenCohomology R (TopCat.of X))⟦X⟧ :=
  P.toBundle.exists_hasRank.choose_spec.character R

theorem Proj.character_eq (P : Proj X N) {r : ℕ} (hr : P.toBundle.HasRank r) :
    P.character R = hr.character R := HasRank.character_congr R _ hr

variable (X) in
/-- The Chern character on the semiring of the classes of families of projection matrices. -/
def vectCharacter : Vect X →+* (EvenCohomology R (TopCat.of X))⟦X⟧ where
  toFun := Quotient.lift (fun a ↦ a.2.character R) fun a b h ↦ by
    obtain ⟨φ⟩ := MvNEquiv.fiberMap h
    obtain ⟨r, hr⟩ := a.2.toBundle.exists_hasRank
    have hr' : b.2.toBundle.HasRank r := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, ← Proj.rank_eq_of_mvnEquiv h x,
        ← Proj.finrank_fiber_toBundle, hr x]
    change a.2.character R = b.2.character R
    rw [Proj.character_eq R _ hr, Proj.character_eq R _ hr', φ.character_eq_of_id R hr hr']
  map_zero' := by
    have h : (Proj.one X 0).toBundle.HasRank 0 := fun x ↦
      Nat.le_zero.1 ((Submodule.finrank_le _).trans (finrank_euclideanSpace_fin (𝕜 := ℂ)).le)
    refine (Proj.character_eq R (Proj.one X 0) h).trans ?_
    rw [h.character_of_chernClass_eq_zero R fun i hi ↦
      h.chernClass_of_lt R (Nat.pos_of_ne_zero hi), Nat.cast_zero]
  map_one' := by
    have h : (Proj.one X 1).toBundle.HasRank 1 := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, Proj.rank_one]
    refine (Proj.character_eq R (Proj.one X 1) h).trans ?_
    rw [h.character_of_chernClass_eq_zero R fun i hi ↦ ?_, Nat.cast_one]
    exact h.chernClass_of_trivialization R (FiberMap.toTrivial _ (.const X (.id ℂ _))
      fun _ _ _ h ↦ h) (finrank_euclideanSpace_fin (𝕜 := ℂ)) hi
  map_add' a b := by
    induction a using Vect.ind with | h N P => ?_
    induction b using Vect.ind with | h M Q => ?_
    obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
    obtain ⟨s, hs⟩ := Q.toBundle.exists_hasRank
    have h : (P.blockSum Q).toBundle.HasRank (r + s) := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, Proj.rank_blockSum, ← Proj.finrank_fiber_toBundle,
        ← Proj.finrank_fiber_toBundle, hr x, hs x]
    change (P.blockSum Q).character R = P.character R + Q.character R
    rw [Proj.character_eq R _ hr, Proj.character_eq R _ hs, Proj.character_eq R _ h,
      ← hr.character_sum R hs, (P.sumMap Q).character_eq_of_id R (hr.sum hs) h]
  map_mul' a b := by
    induction a using Vect.ind with | h N P => ?_
    induction b using Vect.ind with | h M Q => ?_
    obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
    obtain ⟨s, hs⟩ := Q.toBundle.exists_hasRank
    have h : (P.kron Q).toBundle.HasRank (r * s) := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, Proj.rank_kron, ← Proj.finrank_fiber_toBundle,
        ← Proj.finrank_fiber_toBundle, hr x, hs x]
    change (P.kron Q).character R = P.character R * Q.character R
    rw [Proj.character_eq R _ hr, Proj.character_eq R _ hs, Proj.character_eq R _ h,
      ← hr.character_tensor R hs, (P.kronMap Q).character_eq_of_id R (hr.tensor hs) h]

variable (X) in
/-- **The Chern character** `K(X) → H^{ev}(X; R)⟦t⟧` of a connected space `X`, a ring homomorphism.
The coefficient of `t^k` is the part in `H^{2k}(X; R)`. -/
def chernCharacter : K X →+* (EvenCohomology R (TopCat.of X))⟦X⟧ :=
  K.liftRingHom (vectCharacter X R)

/-- The value on the class of a family of projection matrices. -/
theorem chernCharacter_toK (P : Proj X N) {r : ℕ} (hr : P.toBundle.HasRank r) :
    chernCharacter X R P.toK = hr.character R :=
  (K.liftRingHom_toK _ P.toVect).trans (P.character_eq R hr)

/-- The value on the class of a complex vector bundle. -/
theorem chernCharacter_toProj {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (E : ComplexProjectionBundle X V) (b : OrthonormalBasis (Fin N) ℂ V)
    {r : ℕ} (hr : E.HasRank r) : chernCharacter X R (E.toProj b).toK = hr.character R :=
  (chernCharacter_toK R _ (hr.toProj b)).trans
    ((E.toProjMap b).character_eq_of_id R hr (hr.toProj b)).symm

/-- **Naturality** of the Chern character. -/
theorem chernCharacter_pull (f : C(X, Y)) (a : K Y) : chernCharacter X R (pull f a) =
    PowerSeries.map (evenMap (TopCat.ofHom f)).toRingHom (chernCharacter Y R a) := by
  refine DFunLike.congr_fun (f := (chernCharacter X R).comp (pull f))
    (g := (PowerSeries.map (evenMap (TopCat.ofHom f)).toRingHom).comp (chernCharacter Y R))
    (K.ringHom_ext fun P ↦ ?_) a
  obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
  have hr' : (P.comp f).toBundle.HasRank r := fun x ↦ hr (f x)
  change chernCharacter X R (pull f P.toK) =
    PowerSeries.map (evenMap (TopCat.ofHom f)).toRingHom (chernCharacter Y R P.toK)
  rw [pull_toK, chernCharacter_toK R _ hr', chernCharacter_toK R _ hr]
  exact (FiberMap.ofPullback P.toBundle f).character_eq R hr' hr

/-! ### The homogeneous parts -/

variable (X) in
/-- **The part of the Chern character in** `H^{2k}(X; R)`. -/
def chernPart (k : ℕ) : K X →+ CohomologyGroup R (TopCat.of X) (2 * k) where
  toFun a := (coeff k (chernCharacter X R a)).val (2 * k)
  map_zero' := by rw [map_zero, map_zero, map_zero]; rfl
  map_add' a b := by rw [map_add, map_add, map_add]; rfl

theorem chernPart_apply (k : ℕ) (a : K X) :
    chernPart X R k a = (coeff k (chernCharacter X R a)).val (2 * k) := rfl

/-- The part of degree `2k` on the class of a family of projection matrices is `s_k/k!`. -/
theorem chernPart_toK (k : ℕ) (P : Proj X N) {r : ℕ} (hr : P.toBundle.HasRank r) :
    chernPart X R k P.toK = algebraMap ℚ R (k.factorial : ℚ)⁻¹ • hr.powerSum R k := by
  rw [chernPart_apply, chernCharacter_toK R P hr, hr.coeff_character_eq R, val_evenClass,
    cohomologyOf_apply_same]

/-- The coefficients of the Chern character are homogeneous. -/
theorem evenClass_chernPart (k : ℕ) (a : K X) :
    evenClass (even_two_mul k) (chernPart X R k a) = coeff k (chernCharacter X R a) := by
  refine DFunLike.congr_fun (f := (evenClass (even_two_mul k)).toAddMonoidHom.comp
    (chernPart X R k)) (g := (coeff k).toAddMonoidHom.comp (chernCharacter X R).toAddMonoidHom)
    (K.addMonoidHom_ext fun P ↦ ?_) a
  obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
  change evenClass (even_two_mul k) (chernPart X R k P.toK) = coeff k (chernCharacter X R P.toK)
  rw [chernPart_toK R k P hr, chernCharacter_toK R P hr, hr.coeff_character_eq R]

/-- For `k > 0` the part of degree `2k` is `s_k/k!`. -/
theorem chernPart_eq_kPowerSum {k : ℕ} (hk : 0 < k) (a : K X) :
    chernPart X R k a = algebraMap ℚ R (k.factorial : ℚ)⁻¹ • kPowerSum X R hk a := by
  refine DFunLike.congr_fun (f := chernPart X R k) (g := (LinearMap.toAddMonoidHom
    (LinearMap.lsmul R _ (algebraMap ℚ R (k.factorial : ℚ)⁻¹))).comp (kPowerSum X R hk))
    (K.addMonoidHom_ext fun P ↦ ?_) a
  obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
  refine (chernPart_toK R k P hr).trans ?_
  exact congrArg _ (kPowerSum_toK R hk P hr).symm

/-- The part of degree `0` is the rank. -/
theorem coeff_zero_chernCharacter (x : X) (a : K X) :
    coeff 0 (chernCharacter X R a) = ((K.rankAt x a : ℤ) : EvenCohomology R (TopCat.of X)) := by
  refine DFunLike.congr_fun (f := (coeff 0).toAddMonoidHom.comp (chernCharacter X R).toAddMonoidHom)
    (g := (Int.castRingHom _).toAddMonoidHom.comp (K.rankAt x).toAddMonoidHom)
    (K.addMonoidHom_ext fun P ↦ ?_) a
  obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
  change coeff 0 (chernCharacter X R P.toK) = ((K.rankAt x P.toK : ℤ) : EvenCohomology R _)
  rw [chernCharacter_toK R P hr, hr.coeff_character R, hr.evenPowerSum_zero R, K.rankAt_toK,
    ← Proj.finrank_fiber_toBundle, hr x]
  simp

/-- **Multiplicativity in terms of the cup product.** -/
theorem chernPart_mul (k : ℕ) (a b : K X) : chernPart X R k (a * b) =
    ∑ ij : Finset.antidiagonal k, cohomologyCup (p := 2 * ij.1.1) (q := 2 * ij.1.2) (n := 2 * k)
      (by rw [← mul_add, Finset.mem_antidiagonal.1 ij.2]) (chernPart X R ij.1.1 a)
        (chernPart X R ij.1.2 b) := by
  refine evenClass_injective (even_two_mul k) ?_
  rw [evenClass_chernPart, map_mul, coeff_mul, map_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [← evenClass_chernPart, ← evenClass_chernPart]
  exact evenClass_mul _ _ _ _ _ _

/-- **Naturality** of the homogeneous parts. -/
theorem chernPart_pull (k : ℕ) (f : C(X, Y)) (a : K Y) : chernPart X R k (pull f a) =
    cohomologyMap (TopCat.ofHom f) (2 * k) (chernPart Y R k a) := by
  rw [chernPart_apply, chernCharacter_pull, coeff_map]
  exact cohomologyRingMap_apply _ _ _

end KTheory

end TopComb
