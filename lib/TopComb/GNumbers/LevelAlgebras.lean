module

public import TopComb.GNumbers.Basic
public import TopComb.GNumbers.SumsOfMSequences

/-!
# Level algebras and level sequences

Let `A = K[x] / I` be the quotient of a polynomial ring in finitely many variables over a field, let
`A_i` be its part of degree `i` and `a_i = dim A_i`. The socle of `A` consists of the elements that
are annihilated by all variables.

* `TopComb.GNumbers.IsLevel I s`: the graded algebra `A` is Artinian and **level** of socle degree
  `s`: `I` is a proper homogeneous ideal, `A_i = 0` for `i > s`, `A_s ≠ 0`, and the socle vanishes
  in the degrees below `s`.
* `TopComb.GNumbers.IsLevelSequence s g`: the numbers `g_0, …, g_s` are a **level sequence**, the
  Hilbert function of a level algebra of socle degree `s`.
* `TopComb.GNumbers.isLevelSequence_finrank`: if the socle of `A` vanishes in all degrees below `s`
  and `A ≠ 0`, then `(a_0, …, a_s)` is a level sequence.

For a quotient `A ≠ 0` with vanishing socle in all degrees below `s`:

* `TopComb.GNumbers.finrank_quotientPiece_le_mul`: `a_i ≤ a_j a_{i+j}` for `i + j ≤ s`.
* `TopComb.GNumbers.finrank_quotientPiece_symm`: if `a_s = 1`, then `a_i = a_{s-i}`.
* `TopComb.GNumbers.exists_isMSequence_sum_eq_finrank_reverse`: the reversed sequence
  `(a_s, a_{s-1}, …, a_0)` is a sum of `a_s` M-sequences.
* `TopComb.GNumbers.isMSequence_finrank_reverse`: `(1, a_{s-1}, …, a_1, 1)` is an M-sequence.

The corresponding statements for level sequences are `IsLevelSequence.truncate`,
`IsLevelSequence.le_mul`, `IsLevelSequence.symm`, `IsLevelSequence.exists_isMSequence_sum_reverse`
and `IsLevelSequence.isMSequence_reverse`. They are the properties of level sequences in Theorem 6.3
of arXiv:2604.16905.

A homogeneous polynomial of degree `i ≤ s` that is multiplied into `I` by all homogeneous
polynomials of degree `s - i` belongs to `I`; this follows from the condition on the socle by
induction. Hence the products with the linear functionals on `A_s` define a graded module, generated
by `a_s` elements of degree zero, whose part of degree `j` is dual to `A_{s-j}`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
* A. V. Geramita, T. Harima, J. C. Migliore, Y. S. Shin, *The Hilbert function of a level algebra*,
  Mem. Amer. Math. Soc. 186 (2007), no. 872.
* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, Birkhäuser, 1996.
-/

@[expose] public section

open MvPolynomial Module TopComb.GTheorem

namespace TopComb.GNumbers

universe u v

variable {ι : Type v} {K : Type u} [Field K]

/-! ### The dimension of the graded pieces -/

section Pieces

variable [Finite ι]

instance finiteDimensional_homogeneousSubmodule (i : ℕ) :
    FiniteDimensional K (homogeneousSubmodule ι K i) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

instance finiteDimensional_quotientPiece (I : Ideal (MvPolynomial ι K)) (i : ℕ) :
    FiniteDimensional K (quotientPiece I i) :=
  Module.Finite.map _ _

/-- The dimension of `A_i` is the rank of every linear map on the homogeneous polynomials of degree
`i` whose kernel consists of the polynomials in the ideal. -/
theorem finrank_quotientPiece_eq_finrank_range {I : Ideal (MvPolynomial ι K)} {i : ℕ} {W : Type*}
    [AddCommGroup W] [Module K W] (f : homogeneousSubmodule ι K i →ₗ[K] W)
    (hf : ∀ p, f p = 0 ↔ (p : MvPolynomial ι K) ∈ I) :
    finrank K (quotientPiece I i) = finrank K (LinearMap.range f) := by
  let g := (I.restrictScalars K).mkQ.domRestrict (homogeneousSubmodule ι K i)
  have h1 : LinearMap.ker g = LinearMap.ker f := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hf]
    exact Submodule.Quotient.mk_eq_zero _
  have h2 := g.finrank_range_add_finrank_ker
  have h3 := f.finrank_range_add_finrank_ker
  rw [h1, LinearMap.range_domRestrict] at h2
  exact Nat.add_right_cancel (h2.trans h3.symm)

theorem finrank_quotientPiece_congr {I J : Ideal (MvPolynomial ι K)} {i : ℕ}
    (h : ∀ p : MvPolynomial ι K, p.IsHomogeneous i → (p ∈ I ↔ p ∈ J)) :
    finrank K (quotientPiece I i) = finrank K (quotientPiece J i) :=
  (finrank_quotientPiece_eq_finrank_range
    ((J.restrictScalars K).mkQ.domRestrict (homogeneousSubmodule ι K i)) fun p =>
      (Submodule.Quotient.mk_eq_zero _).trans (h p p.2).symm).trans
    (congrArg (fun V : Submodule K _ => finrank K V) (LinearMap.range_domRestrict _ _))

omit [Finite ι] in
theorem finrank_quotientPiece_eq_zero {I : Ideal (MvPolynomial ι K)} {i : ℕ}
    (h : ∀ p : MvPolynomial ι K, p.IsHomogeneous i → p ∈ I) :
    finrank K (quotientPiece I i) = 0 := by
  have h1 : quotientPiece I i = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h p hp)
  rw [h1, finrank_bot]

theorem finrank_quotientPiece_zero {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) :
    finrank K (quotientPiece I 0) = 1 :=
  (isMSequence_finrank hI).zero

end Pieces

/-! ### Products with polynomials of a fixed degree -/

variable {I : Ideal (MvPolynomial ι K)} {s : ℕ}

/-- If the socle vanishes in all degrees below `s`, then a homogeneous polynomial of degree `i` that
is multiplied into the ideal by all homogeneous polynomials of degree `j`, `i + j ≤ s`, belongs to
the ideal. -/
theorem mem_of_forall_mul_mem (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) {i j : ℕ}
    (hij : i + j ≤ s) {p : MvPolynomial ι K} (hp : p.IsHomogeneous i)
    (h : ∀ q : MvPolynomial ι K, q.IsHomogeneous j → q * p ∈ I) : p ∈ I := by
  induction j generalizing i p with
  | zero => simpa using h 1 (isHomogeneous_one _ _)
  | succ j ih =>
    refine hsoc i (by omega) p ⟨hp, fun v => ih (by omega) ((add_comm 1 i) ▸
      (isHomogeneous_X K v).mul hp) fun q hq => ?_⟩
    rw [← mul_assoc]
    exact h _ (hq.mul (isHomogeneous_X K v))

variable [Finite ι]

/-- **The inequality `a_i ≤ a_j a_{i+j}`** for `i + j ≤ s`, if the socle vanishes in all degrees
below `s`: the space `A_i` embeds into the space of the linear maps `A_j → A_{i+j}`. -/
theorem finrank_quotientPiece_le_mul (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) {i j : ℕ}
    (hij : i + j ≤ s) : finrank K (quotientPiece I i) ≤
      finrank K (quotientPiece I j) * finrank K (quotientPiece I (i + j)) := by
  let b := finBasis K (quotientPiece I j)
  -- Homogeneous polynomials that represent a basis of `A_j`.
  have hex : ∀ k, ∃ q : MvPolynomial ι K, q.IsHomogeneous j ∧
      (I.restrictScalars K).mkQ q = b k := fun k => (b k).2
  choose q hq hqb using hex
  let f : homogeneousSubmodule ι K i →ₗ[K]
      (Fin (finrank K (quotientPiece I j)) → quotientPiece I (i + j)) :=
    LinearMap.pi fun k => (((I.restrictScalars K).mkQ.comp (LinearMap.mulLeft K (q k))).domRestrict
      (homogeneousSubmodule ι K i)).codRestrict (quotientPiece I (i + j)) fun p =>
        ⟨q k * p, add_comm j i ▸ (hq k).mul p.2, rfl⟩
  have hf : ∀ p, f p = 0 ↔ ∀ k, q k * (p : MvPolynomial ι K) ∈ I := fun p => by
    rw [funext_iff]
    refine forall_congr' fun k => Subtype.ext_iff.trans ?_
    exact Submodule.Quotient.mk_eq_zero (I.restrictScalars K)
  rw [finrank_quotientPiece_eq_finrank_range f fun p => (hf p).trans ⟨fun h => ?_, fun h k =>
    I.mul_mem_left _ h⟩]
  · refine (Submodule.finrank_le _).trans ?_
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · refine mem_of_forall_mul_mem hsoc hij p.2 fun r hr => ?_
    have h1 := congrArg Subtype.val (b.sum_repr ⟨_, r, hr, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← hqb, ← map_smul, ← map_sum] at h1
    have h2 : (∑ k, b.repr ⟨_, r, hr, rfl⟩ k • q k) - r ∈ I :=
      (Submodule.Quotient.eq (I.restrictScalars K)).mp h1
    have h3 : (∑ k, b.repr ⟨_, r, hr, rfl⟩ k • q k) * (p : MvPolynomial ι K) ∈ I := by
      rw [Finset.sum_mul]
      refine I.sum_mem fun k _ => ?_
      rw [smul_mul_assoc]
      exact (I.restrictScalars K).smul_mem _ (h k)
    have h4 := I.sub_mem h3 (I.mul_mem_right (p : MvPolynomial ι K) h2)
    rwa [← sub_mul, sub_sub_cancel] at h4

/-- If the socle of a nonzero quotient vanishes in all degrees below `s`, then `A_i ≠ 0` for all
`i ≤ s`. -/
theorem finrank_quotientPiece_pos (hI : I ≠ ⊤) (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) {i : ℕ}
    (hi : i ≤ s) : 0 < finrank K (quotientPiece I i) := by
  have h1 := finrank_quotientPiece_le_mul hsoc (i := 0) (j := i) (by omega)
  rw [finrank_quotientPiece_zero hI] at h1
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1

/-- **Symmetry in the Gorenstein case**: if the socle vanishes in all degrees below `s` and `A_s`
has dimension one, then `a_i = a_{s-i}` for `i ≤ s`. -/
theorem finrank_quotientPiece_symm (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I)
    (hs : finrank K (quotientPiece I s) = 1) {i : ℕ} (hi : i ≤ s) :
    finrank K (quotientPiece I i) = finrank K (quotientPiece I (s - i)) := by
  have h1 := finrank_quotientPiece_le_mul hsoc (i := i) (j := s - i) (by omega)
  have h2 := finrank_quotientPiece_le_mul hsoc (i := s - i) (j := i) (by omega)
  rw [show i + (s - i) = s by omega, hs, mul_one] at h1
  rw [show s - i + i = s by omega, hs, mul_one] at h2
  exact le_antisymm h1 h2

/-! ### The reversed Hilbert function -/

/-- The left and the right rank of a bilinear form agree. -/
private theorem finrank_range_flip {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (B : V →ₗ[K] W →ₗ[K] K) :
    finrank K (LinearMap.range B.flip) = finrank K (LinearMap.range B) := by
  have h1 : B.flip = B.dualMap.comp (Module.evalEquiv K W).toLinearMap := by
    ext w v
    rfl
  rw [h1, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- **The reversed Hilbert function is a sum of M-sequences.** If the socle of the quotient by
`I` vanishes in all degrees below `s`, then `(a_s, a_{s-1}, …, a_0)`, extended by zero, is a sum
of `a_s` M-sequences. This is contained in part 3 of Theorem 6.3 of arXiv:2604.16905. -/
theorem exists_isMSequence_sum_eq_finrank_reverse (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) :
    ∃ g : Fin (finrank K (quotientPiece I s)) → ℕ → ℕ, (∀ u, IsMSequence (g u)) ∧
      ∀ j, ∑ u, g u j = if j ≤ s then finrank K (quotientPiece I (s - j)) else 0 := by
  set r := finrank K (quotientPiece I s) with hr
  let b := finBasis K (quotientPiece I s)
  -- The class in `A_s` of the component of degree `s`.
  let c : MvPolynomial ι K →ₗ[K] quotientPiece I s :=
    ((I.restrictScalars K).mkQ.comp (homogeneousComponent s)).codRestrict (quotientPiece I s)
      fun p => ⟨_, homogeneousComponent_isHomogeneous s p, rfl⟩
  have hc : ∀ p : MvPolynomial ι K, p.IsHomogeneous s → (c p = 0 ↔ p ∈ I) := fun p hp => by
    refine Subtype.ext_iff.trans ((Submodule.Quotient.mk_eq_zero (I.restrictScalars K)).trans ?_)
    rw [homogeneousComponent_of_mem hp, ite_eq_left rfl]
    rfl
  have hc' : ∀ (p : MvPolynomial ι K) (i : ℕ), p.IsHomogeneous i → i ≠ s → c p = 0 :=
    fun p i hp hi => Subtype.ext <| by
      change (I.restrictScalars K).mkQ (homogeneousComponent s p) = 0
      rw [homogeneousComponent_of_mem hp, ite_eq_right hi.symm, map_zero]
  -- The pairing of the free module of rank `a_s` with the polynomial ring.
  let B : (Fin r → MvPolynomial ι K) →ₗ[K] MvPolynomial ι K →ₗ[K] K :=
    ∑ u, (((LinearMap.mul K (MvPolynomial ι K)).compr₂ ((b.coord u).comp c)).comp
      (LinearMap.proj u))
  have hB : ∀ f p, B f p = ∑ u, b.coord u (c (f u * p)) := fun f p => by
    simp only [B, LinearMap.sum_apply]
    rfl
  let N : Submodule (MvPolynomial ι K) (Fin r → MvPolynomial ι K) :=
    { carrier := {f | ∀ p, B f p = 0}
      add_mem' := fun {f g} hf hg p => by rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
      zero_mem' := fun p => by rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun q f hf p => by
        refine Eq.trans ?_ (hf (q * p))
        rw [hB, hB]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_comm q, mul_assoc] }
  have hN : ∀ f, f ∈ N ↔ ∀ p, B f p = 0 := fun f => Iff.rfl
  have hfg : ∀ j, FiniteDimensional K (freePiece (Fin r) ι K j) := fun j =>
    Module.Finite.of_injective (LinearMap.pi fun u => ((LinearMap.proj u).domRestrict
      (freePiece (Fin r) ι K j)).codRestrict (homogeneousSubmodule ι K j) fun f =>
        mem_freePiece.mp f.2 u) fun f g h => Subtype.ext (funext fun u =>
          congrArg Subtype.val (congrFun h u))
  have key : ∀ j, finrank K ((freePiece (Fin r) ι K j).map (N.restrictScalars K).mkQ) =
      if j ≤ s then finrank K (quotientPiece I (s - j)) else 0 := fun j => by
    split_ifs with hj
    · have := hfg j
      let F := freePiece (Fin r) ι K j
      let P := homogeneousSubmodule ι K (s - j)
      let B' : F →ₗ[K] P →ₗ[K] K := B.compl₁₂ F.subtype P.subtype
      have hB' : ∀ f p, B' f p = B f p := fun f p => rfl
      -- The left kernel.
      have h1 : ∀ f : F, B' f = 0 ↔ (f : Fin r → MvPolynomial ι K) ∈ N := fun f => by
        rw [hN]
        refine ⟨fun h p => ?_, fun h => LinearMap.ext fun p => h p⟩
        rw [← sum_homogeneousComponent p, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hp := homogeneousComponent_isHomogeneous i p
        by_cases hi : i = s - j
        · subst hi
          exact LinearMap.congr_fun h ⟨_, hp⟩
        · rw [hB]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [hc' _ _ ((mem_freePiece.mp f.2 u).mul hp) (by omega), map_zero]
      -- The right kernel.
      have h2 : ∀ p : P, B'.flip p = 0 ↔ (p : MvPolynomial ι K) ∈ I := fun p => by
        have hdeg : ∀ q : MvPolynomial ι K, q.IsHomogeneous j → (q * p).IsHomogeneous s :=
          fun q hq => (show j + (s - j) = s by omega) ▸ hq.mul p.2
        constructor
        · refine fun h => mem_of_forall_mul_mem hsoc (j := j) (by omega) p.2 fun q hq => ?_
          rw [← hc _ (hdeg q hq)]
          refine b.ext_elem fun u => ?_
          have h3 : Pi.single u q ∈ freePiece (Fin r) ι K j := mem_freePiece.mpr fun w => by
            by_cases hw : w = u
            · subst hw
              rwa [Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne hw]
              exact isHomogeneous_zero _ _ _
          have h4 : B (Pi.single u q) p = 0 := LinearMap.congr_fun h ⟨_, h3⟩
          rw [hB, Finset.sum_eq_single u (fun w _ hw => by
            rw [Pi.single_eq_of_ne hw, zero_mul, map_zero, map_zero])
            fun h => absurd (Finset.mem_univ u) h, Pi.single_eq_same] at h4
          rw [map_zero]
          exact h4
        · refine fun h => LinearMap.ext fun f => ?_
          change B f p = 0
          rw [hB]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [(hc _ (hdeg _ (mem_freePiece.mp f.2 u))).mpr (I.mul_mem_left _ h), map_zero]
      rw [finrank_quotientPiece_eq_finrank_range B'.flip h2, finrank_range_flip]
      let g := (N.restrictScalars K).mkQ.domRestrict F
      have h3 : LinearMap.ker g = LinearMap.ker B' := by
        ext f
        rw [LinearMap.mem_ker, LinearMap.mem_ker, h1]
        exact Submodule.Quotient.mk_eq_zero _
      have h4 := g.finrank_range_add_finrank_ker
      have h5 := B'.finrank_range_add_finrank_ker
      rw [h3, LinearMap.range_domRestrict] at h4
      exact Nat.add_right_cancel (h4.trans h5.symm)
    · have h1 : (freePiece (Fin r) ι K j).map (N.restrictScalars K).mkQ = ⊥ := by
        refine (Submodule.eq_bot_iff _).mpr ?_
        rintro _ ⟨f, hf, rfl⟩
        refine (Submodule.Quotient.mk_eq_zero _).mpr ((hN f).mpr fun p => ?_)
        rw [← sum_homogeneousComponent p, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hB]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [hc' _ _ ((mem_freePiece.mp hf u).mul (homogeneousComponent_isHomogeneous i p))
          (by omega), map_zero]
      rw [h1, finrank_bot]
  obtain ⟨g, hg, hsum⟩ := exists_isMSequence_sum_eq_finrank N
  refine ⟨g, ?_, fun j => (hsum j).trans (key j)⟩
  -- All `a_s` terms are nonzero, since each of them contributes at most one in degree zero.
  have hle : ∀ u, g u 0 ≤ 1 := fun u => (hg u).elim (fun h => by simp [h]) fun h => h.zero.le
  have h0 : ∑ u, g u 0 = ∑ _u : Fin r, 1 := by
    rw [hsum, key, ite_eq_left (Nat.zero_le s), Nat.sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have h1 := (Finset.sum_eq_sum_iff_of_le fun u _ => hle u).mp h0
  refine fun u => (hg u).resolve_left fun h => ?_
  have h2 := h1 u (Finset.mem_univ u)
  rw [h] at h2
  exact zero_ne_one h2

/-- **The sequence `(1, a_{s-1}, …, a_1, 1)` is an M-sequence** if the socle of the nonzero quotient
by `I` vanishes in all degrees below `s`. For `s = 0` this is the sequence `(1)`. -/
theorem isMSequence_finrank_reverse (hI : I ≠ ⊤) (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) :
    IsMSequence fun j => if j = 0 then 1 else
      if j ≤ s then finrank K (quotientPiece I (s - j)) else 0 := by
  obtain ⟨g, hg, hsum⟩ := exists_isMSequence_sum_eq_finrank_reverse hsoc
  have h1 := isMSequence_sum (S := Finset.univ)
    ⟨⟨0, finrank_quotientPiece_pos hI hsoc le_rfl⟩, Finset.mem_univ _⟩ fun u _ => hg u
  simpa only [hsum] using h1

/-! ### Level algebras -/

omit [Finite ι] in
variable (I s) in
/-- **Level algebras.** The quotient of the polynomial ring by the ideal `I` is a graded Artinian
algebra that is level of socle degree `s`: the ideal is proper and homogeneous, all homogeneous
polynomials of degree greater than `s` are in `I`, the part of degree `s` of the quotient is not
zero, and the socle vanishes in all degrees below `s`. The algebra is Gorenstein if in addition the
part of degree `s` has dimension one. -/
structure IsLevel : Prop where
  ne_top : I ≠ ⊤
  homogeneousComponent_mem : ∀ p ∈ I, ∀ i, homogeneousComponent i p ∈ I
  mem_of_lt : ∀ i, s < i → ∀ p : MvPolynomial ι K, p.IsHomogeneous i → p ∈ I
  exists_notMem : ∃ p : MvPolynomial ι K, p.IsHomogeneous s ∧ p ∉ I
  mem_of_isSocle : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I

/-- **Level sequences.** The numbers `g_0, …, g_s` are the Hilbert function of a level algebra of
socle degree `s`, a quotient of a polynomial ring in finitely many variables over a field. The
values `g_i` for `i > s` are not used. The universe parameters are those of the field and of the
set of variables. -/
def IsLevelSequence (s : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ (K : Type u) (_ : Field K) (ι : Type v) (_ : Finite ι) (I : Ideal (MvPolynomial ι K)),
    IsLevel I s ∧ ∀ i ≤ s, finrank K (quotientPiece I i) = g i

variable (I s) in
/-- The ideal of the polynomials whose homogeneous components of degree at most `s` are in `I`. The
quotient has the same parts as the quotient by `I` in the degrees up to `s`, and its parts of degree
greater than `s` are zero. -/
def truncationIdeal : Ideal (MvPolynomial ι K) where
  carrier := {p | ∀ i ≤ s, homogeneousComponent i p ∈ I}
  add_mem' hp hq i hi := by
    rw [map_add]
    exact I.add_mem (hp i hi) (hq i hi)
  zero_mem' i _ := by
    rw [map_zero]
    exact I.zero_mem
  smul_mem' q p hp := by
    rw [smul_eq_mul]
    induction q using MvPolynomial.induction_on generalizing p with
    | C a =>
      intro i hi
      rw [homogeneousComponent_C_mul]
      exact I.mul_mem_left _ (hp i hi)
    | add q r hq hr =>
      intro i hi
      rw [add_mul, map_add]
      exact I.add_mem (hq p hp i hi) (hr p hp i hi)
    | mul_X q v hq =>
      rw [mul_assoc]
      refine hq _ fun i hi => ?_
      cases i with
      | zero =>
        rw [homogeneousComponent_zero_mul (isHomogeneous_X K v)]
        exact I.zero_mem
      | succ i =>
        rw [homogeneousComponent_succ_mul (isHomogeneous_X K v)]
        exact I.mul_mem_left _ (hp i (by omega))

omit [Finite ι] in
theorem mem_truncationIdeal_iff {i : ℕ} (hi : i ≤ s) {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous i) : p ∈ truncationIdeal I s ↔ p ∈ I := by
  constructor
  · intro h
    have h1 := h i hi
    rwa [homogeneousComponent_of_mem hp, ite_eq_left rfl] at h1
  · intro h j _
    rw [homogeneousComponent_of_mem hp]
    split_ifs
    · exact h
    · exact I.zero_mem

/-- **Truncation.** If the socle of the nonzero quotient by `I` vanishes in all degrees below `s`,
then the quotient by `truncationIdeal I s`, that is `A_0 ⊕ … ⊕ A_s`, is level of socle degree
`s`. -/
theorem isLevel_truncationIdeal (hI : I ≠ ⊤) (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) :
    IsLevel (truncationIdeal I s) s where
  ne_top h := hI ((Ideal.eq_top_iff_one I).mpr ((mem_truncationIdeal_iff (Nat.zero_le s)
    (isHomogeneous_one _ _)).mp (h ▸ Submodule.mem_top)))
  homogeneousComponent_mem p hp i j hj := by
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous i p)]
    split_ifs with h
    · exact h ▸ hp j hj
    · exact I.zero_mem
  mem_of_lt i hi p hp j hj := by
    rw [homogeneousComponent_of_mem hp, ite_eq_right (by omega)]
    exact I.zero_mem
  exists_notMem := by
    by_contra! h
    exact (finrank_quotientPiece_pos hI hsoc le_rfl).ne' (finrank_quotientPiece_eq_zero fun p hp =>
      (mem_truncationIdeal_iff le_rfl hp).mp (h p hp))
  mem_of_isSocle i hi p hp := by
    refine (mem_truncationIdeal_iff hi.le hp.1).mpr (hsoc i hi p ⟨hp.1, fun v => ?_⟩)
    exact (mem_truncationIdeal_iff (i := 1 + i) (by omega)
      ((isHomogeneous_X K v).mul hp.1)).mp (hp.2 v)

/-- If the socle of the nonzero quotient by `I` vanishes in all degrees below `s`, then
`(a_0, …, a_s)` is a level sequence. -/
theorem isLevelSequence_finrank (hI : I ≠ ⊤) (hsoc : ∀ i < s, ∀ p, IsSocle I i p → p ∈ I) :
    IsLevelSequence.{u, v} s fun i => finrank K (quotientPiece I i) :=
  ⟨K, inferInstance, ι, inferInstance, truncationIdeal I s, isLevel_truncationIdeal hI hsoc,
    fun _ hi => finrank_quotientPiece_congr fun _ hp => mem_truncationIdeal_iff hi hp⟩

/-! ### Level sequences -/

namespace IsLevelSequence

variable {g : ℕ → ℕ}

theorem congr {g' : ℕ → ℕ} (h : IsLevelSequence.{u, v} s g) (hg : ∀ i ≤ s, g i = g' i) :
    IsLevelSequence.{u, v} s g' := by
  obtain ⟨K, hK, ι, hι, I, hI, h⟩ := h
  exact ⟨K, hK, ι, hι, I, hI, fun i hi => (h i hi).trans (hg i hi)⟩

/-- A level sequence begins with `1`. -/
theorem zero (h : IsLevelSequence.{u, v} s g) : g 0 = 1 := by
  obtain ⟨K, _, ι, _, I, hI, h⟩ := h
  rw [← h 0 (Nat.zero_le s), finrank_quotientPiece_zero hI.ne_top]

/-- The entries of a level sequence are positive. -/
theorem pos (h : IsLevelSequence.{u, v} s g) {i : ℕ} (hi : i ≤ s) : 0 < g i := by
  obtain ⟨K, _, ι, _, I, hI, h⟩ := h
  rw [← h i hi]
  exact finrank_quotientPiece_pos hI.ne_top hI.mem_of_isSocle hi

/-- A level sequence, extended by zero, is an M-sequence. -/
theorem isMSequence (h : IsLevelSequence.{u, v} s g) :
    IsMSequence fun i => if i ≤ s then g i else 0 := by
  obtain ⟨K, _, ι, _, I, hI, h⟩ := h
  refine (funext fun i => ?_ : (fun i => _) = _) ▸
    (isMSequence_finrank hI.ne_top).truncate s
  split_ifs with hi
  · exact (h i hi).symm
  · rfl

/-- **Truncations of level sequences are level sequences.** This is part 1 of Theorem 6.3 of
arXiv:2604.16905. -/
theorem truncate (h : IsLevelSequence.{u, v} s g) {t : ℕ} (ht : t ≤ s) :
    IsLevelSequence.{u, v} t g := by
  obtain ⟨K, _, ι, _, I, hI, h⟩ := h
  exact (isLevelSequence_finrank hI.ne_top fun i hi => hI.mem_of_isSocle i (by omega)).congr
    fun i hi => h i (hi.trans ht)

/-- **The inequality `g_i ≤ g_j g_{i+j}` for level sequences.** This is part 2 of Theorem 6.3 of
arXiv:2604.16905. -/
theorem le_mul (h : IsLevelSequence.{u, v} s g) {i j : ℕ} (hij : i + j ≤ s) :
    g i ≤ g j * g (i + j) := by
  obtain ⟨K, _, ι, _, I, hI, h⟩ := h
  rw [← h i (by omega), ← h j (by omega), ← h (i + j) hij]
  exact finrank_quotientPiece_le_mul hI.mem_of_isSocle hij

/-- **A level sequence with last entry `1` is symmetric.** This is contained in part 3 of
Theorem 6.3 of arXiv:2604.16905. -/
theorem symm (h : IsLevelSequence.{u, v} s g) (hs : g s = 1) {i : ℕ} (hi : i ≤ s) :
    g i = g (s - i) := by
  have h1 := h.le_mul (i := i) (j := s - i) (by omega)
  have h2 := h.le_mul (i := s - i) (j := i) (by omega)
  rw [show i + (s - i) = s by omega, hs, mul_one] at h1
  rw [show s - i + i = s by omega, hs, mul_one] at h2
  exact le_antisymm h1 h2

/-- **The reversed level sequence `(g_s, …, g_1, 1)`, extended by zero, is a sum of `g_s`
M-sequences.** This is contained in part 3 of Theorem 6.3 of arXiv:2604.16905. -/
theorem exists_isMSequence_sum_reverse (h : IsLevelSequence.{u, v} s g) :
    ∃ m : Fin (g s) → ℕ → ℕ, (∀ u, IsMSequence (m u)) ∧
      ∀ j, ∑ u, m u j = if j ≤ s then g (s - j) else 0 := by
  obtain ⟨K, _, ι, _, I, hI, h⟩ := h
  obtain ⟨m, hm, hsum⟩ := exists_isMSequence_sum_eq_finrank_reverse hI.mem_of_isSocle
  rw [← h s le_rfl]
  refine ⟨m, hm, fun j => (hsum j).trans ?_⟩
  rw [h (s - j) (Nat.sub_le s j)]

/-- **The sequence `(1, g_{s-1}, …, g_1, 1)` is an M-sequence** if `(g_0, …, g_s)` is a level
sequence. For `s = 0` this is the sequence `(1)`. -/
theorem isMSequence_reverse (h : IsLevelSequence.{u, v} s g) :
    IsMSequence fun j => if j = 0 then 1 else if j ≤ s then g (s - j) else 0 := by
  obtain ⟨m, hm, hsum⟩ := h.exists_isMSequence_sum_reverse
  have h1 := isMSequence_sum (S := Finset.univ) ⟨⟨0, h.pos le_rfl⟩, Finset.mem_univ _⟩
    fun u _ => hm u
  simpa only [hsum] using h1

end IsLevelSequence

end TopComb.GNumbers
