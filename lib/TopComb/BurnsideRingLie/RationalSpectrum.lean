module

public import TopComb.BurnsideRing.LocallyConstantSpectrum
public import TopComb.BurnsideRingLie.PrimeIdeals
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The rational Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(4.9)-(4.13) (pp. 253–255) and
Exercise IV.(4.15) 3 (p. 256). Let `G` be a compact Lie group, `A(G)₀ = ℚ ⊗ A(G)`, and let
`C(φ(G), ℚ)` be the ring of locally constant functions on the space `φ(G)`.

* `LieBurnsideRing.exists_smul_mem_range_ghost`: `C(G)/A(G)` is a torsion group;
* `LieBurnsideRing.rationalGhost G : A(G)₀ → C(φ(G), ℚ)` ((4.10)), an isomorphism
  (`LieBurnsideRing.bijective_rationalGhost`, (4.13)(iii));
* `LieBurnsideRing.rationalPrime c`, the prime ideal `q(H, 0) = ker(φ_H ⊗ ℚ)` ((4.9)), and
  `LieBurnsideRing.rationalPrimeHomeomorph G : φ(G) ≃ₜ Spec A(G)₀` ((4.13)(ii));
* `LieBurnsideRing.isFractionRing`, `LieBurnsideRing.isIntegral_iff` (Exercise 3): `A(G)₀` is
  the total quotient ring of `A(G)`, and `C(G)` is the integral closure of `A(G)` in it.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise TensorProduct

namespace TopComb

/-- Every locally constant function on a compact space with rational values has an integral multiple
with integral values. -/
theorem LocallyConstant.exists_natCast_mul_eq_intCast {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f : LocallyConstant X ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ w : LocallyConstant X ℤ, ∀ x, (N : ℚ) * f x = w x := by
  classical
  let S := f.range_finite.toFinset
  let N : ℕ := ∏ q ∈ S, q.den
  refine ⟨N, Finset.prod_ne_zero_iff.2 fun q _ => q.den_nz,
    f.map fun q => q.num * ((N / q.den : ℕ) : ℤ), fun x => ?_⟩
  have hdvd : (f x).den ∣ N :=
    Finset.dvd_prod_of_mem _ (f.range_finite.mem_toFinset.2 (mem_range_self x))
  obtain ⟨m, hm⟩ := hdvd
  rw [LocallyConstant.map_apply, Function.comp_apply, hm, Nat.mul_div_cancel_left _ (f x).pos]
  push_cast
  rw [mul_right_comm, mul_comm ((f x).den : ℚ), Rat.mul_den_eq_num]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

/-- The space `φ(G)` is compact. -/
theorem compactSpace_finiteWeylClasses : CompactSpace (finiteWeylClasses G) :=
  isCompact_iff_compactSpace.1 (isClosed_finiteWeylClasses hG.out).isCompact

omit [T2Space G] in
/-- The space `φ(G)` is totally disconnected. -/
theorem totallyDisconnectedSpace_finiteWeylClasses :
    TotallyDisconnectedSpace (finiteWeylClasses G) :=
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  inferInstance

namespace LieBurnsideRing

/-- **`C(G)/A(G)` is a torsion group** (tom Dieck, *Transformation Groups*, p. 255): every function
in `C(G)` has a nonzero multiple in the image of `A(G)`. -/
theorem exists_smul_mem_range_ghost (z : LocallyConstant (finiteWeylClasses G) ℤ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ x : LieBurnsideRing G, ghost G x = N • z := by
  have hz : z ∈ Submodule.span ℤ (range (ghostBasis G)) := by
    rw [(ghostBasis G).span_eq]
    trivial
  induction hz using Submodule.span_induction with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, smul_zero]⟩
  | smul n z _ hz =>
    obtain ⟨N, hN, x, hx⟩ := hz
    exact ⟨N, hN, n • x, by rw [map_zsmul, hx, smul_comm]⟩
  | add y z _ _ hy hz =>
    obtain ⟨N, hN, x, hx⟩ := hy
    obtain ⟨M, hM, x', hx'⟩ := hz
    refine ⟨N * M, mul_ne_zero hN hM, M • x + N • x', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hx, hx', smul_add, ← mul_smul, ← mul_smul, mul_comm M N]
  | mem z hz =>
    obtain ⟨c, rfl⟩ := hz
    refine ⟨Nat.card (NormalizerQuotient c.1.rep.toSubgroup), Nat.card_pos.ne', orbit c.1.rep, ?_⟩
    rw [ghostBasis_apply, ← card_smul_ghostVector, natCast_zsmul]

variable (G) in
/-- The marks with rational values, `x ↦ ((H) ↦ φ_H(x))`, as a homomorphism of `ℤ`-algebras. -/
def ghostRat : LieBurnsideRing G →ₐ[ℤ] LocallyConstant (finiteWeylClasses G) ℚ :=
  ((LocallyConstant.mapRingHom (Int.castRingHom ℚ)).comp (ghost G)).toIntAlgHom

/-- The values of `ghostRat`. -/
@[simp]
theorem ghostRat_apply (x : LieBurnsideRing G) (c : finiteWeylClasses G) :
    ghostRat G x c = (ghost G x c : ℚ) := rfl

variable (G) in
/-- **The map `φ : A(G)₀ → C(φ(G), ℚ)`** (tom Dieck, *Transformation Groups*, IV.(4.10) (p. 253)):
`r ⊗ x ↦ r φ(x)`, where `A(G)₀ = ℚ ⊗ A(G)`. -/
def rationalGhost : ℚ ⊗[ℤ] LieBurnsideRing G →ₐ[ℚ] LocallyConstant (finiteWeylClasses G) ℚ :=
  AlgHom.liftEquiv ℤ ℚ (LieBurnsideRing G) (LocallyConstant (finiteWeylClasses G) ℚ) (ghostRat G)

/-- `φ(r ⊗ x) = r φ(x)`. -/
@[simp]
theorem rationalGhost_tmul (r : ℚ) (x : LieBurnsideRing G) :
    rationalGhost G (r ⊗ₜ x) = r • ghostRat G x := by
  simp [rationalGhost]

omit [T2Space G] in
/-- Every element of `ℚ ⊗ A` has a nonzero integral multiple of the form `1 ⊗ x`. -/
theorem exists_natCast_smul_eq_one_tmul {A : Type*} [AddCommGroup A] (t : ℚ ⊗[ℤ] A) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ x : A, N • t = (1 : ℚ) ⊗ₜ x := by
  induction t with
  | tmul r x =>
    refine ⟨r.den, r.den_nz, r.num • x, ?_⟩
    rw [tmul_smul, smul_tmul', smul_tmul', nsmul_eq_mul, Rat.den_mul_eq_num, zsmul_eq_mul, mul_one]
  | add s t hs ht =>
    obtain ⟨N, hN, x, hx⟩ := hs
    obtain ⟨M, hM, y, hy⟩ := ht
    refine ⟨N * M, mul_ne_zero hN hM, M • x + N • y, ?_⟩
    rw [tmul_add, tmul_smul, tmul_smul, ← hx, ← hy, smul_add, ← mul_smul, ← mul_smul, mul_comm M N]

variable (G) in
/-- `φ : A(G)₀ → C(φ(G), ℚ)` is injective (tom Dieck, *Transformation Groups*, IV.(4.10)
(p. 253)). -/
theorem injective_rationalGhost : Function.Injective (rationalGhost G) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨N, hN, x, hx⟩ := exists_natCast_smul_eq_one_tmul t
  have h : ghostRat G x = 0 := by
    rw [← one_smul ℚ (ghostRat G x), ← rationalGhost_tmul, ← hx, map_nsmul, ht, smul_zero]
  have hx0 : x = 0 := ghost_injective G (LocallyConstant.ext fun c => by
    have := LocallyConstant.congr_fun h c
    rw [ghostRat_apply, LocallyConstant.zero_apply] at this
    rw [map_zero, LocallyConstant.zero_apply]
    exact_mod_cast this)
  rw [hx0, tmul_zero] at hx
  have hx' : (N : ℚ) • t = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  exact (smul_eq_zero.1 hx').resolve_left (Nat.cast_ne_zero.2 hN)

/-- Every function in `C(φ(G), ℚ)` has the form `N⁻¹ φ(x)` with `x ∈ A(G)`. -/
theorem exists_natCast_smul_eq_ghostRat (f : LocallyConstant (finiteWeylClasses G) ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ x : LieBurnsideRing G, ghostRat G x = (N : ℚ) • f := by
  have := compactSpace_finiteWeylClasses (G := G)
  obtain ⟨N, hN, w, hw⟩ := LocallyConstant.exists_natCast_mul_eq_intCast f
  obtain ⟨M, hM, x, hx⟩ := exists_smul_mem_range_ghost w
  refine ⟨M * N, mul_ne_zero hM hN, x, LocallyConstant.ext fun c => ?_⟩
  rw [ghostRat_apply, hx, LocallyConstant.smul_apply, LocallyConstant.smul_apply, nsmul_eq_mul,
    Int.cast_mul, ← hw, smul_eq_mul]
  push_cast
  ring

variable (G) in
/-- **`φ : A(G)₀ → C(φ(G), ℚ)` is bijective** (tom Dieck, *Transformation Groups*,
Proposition IV.(4.13)(iii) (p. 254)). -/
theorem bijective_rationalGhost : Function.Bijective (rationalGhost G) := by
  refine ⟨injective_rationalGhost G, fun f => ?_⟩
  obtain ⟨N, hN, x, hx⟩ := exists_natCast_smul_eq_ghostRat f
  refine ⟨(N : ℚ)⁻¹ ⊗ₜ x, ?_⟩
  rw [rationalGhost_tmul, hx, inv_smul_smul₀ (Nat.cast_ne_zero.2 hN)]

variable (G) in
/-- The isomorphism `φ : A(G)₀ ≃ C(φ(G), ℚ)` of `ℚ`-algebras. -/
def rationalGhostEquiv :
    ℚ ⊗[ℤ] LieBurnsideRing G ≃ₐ[ℚ] LocallyConstant (finiteWeylClasses G) ℚ :=
  .ofBijective (rationalGhost G) (bijective_rationalGhost G)

/-! ### The prime spectrum -/

/-- The homomorphism `φ_H ⊗ ℚ : A(G)₀ → ℚ`, `r ⊗ x ↦ r φ_H(x)`. -/
def rationalMark (H : SubgroupSpace G) : ℚ ⊗[ℤ] LieBurnsideRing G →ₐ[ℚ] ℚ :=
  AlgHom.liftEquiv ℤ ℚ (LieBurnsideRing G) ℚ ((Int.castRingHom ℚ).comp (mark H)).toIntAlgHom

/-- `(φ_H ⊗ ℚ)(r ⊗ x) = r φ_H(x)`. -/
@[simp]
theorem rationalMark_tmul (H : SubgroupSpace G) (r : ℚ) (x : LieBurnsideRing G) :
    rationalMark H (r ⊗ₜ x) = r * mark H x := by
  simp [rationalMark]

/-- `φ_H ⊗ ℚ` is the value of `φ : A(G)₀ → C(φ(G), ℚ)` at `(H)`. -/
theorem rationalGhost_apply (t : ℚ ⊗[ℤ] LieBurnsideRing G) (c : finiteWeylClasses G) :
    rationalGhost G t c = rationalMark c.1.rep t := by
  induction t with
  | tmul r x =>
    rw [rationalGhost_tmul, rationalMark_tmul, LocallyConstant.smul_apply, ghostRat_apply,
      ghost_apply, mark_apply, c.1.mk_rep, smul_eq_mul]
  | add s t hs ht => rw [map_add, map_add, LocallyConstant.add_apply, hs, ht]

/-- **The prime ideal `q(H, 0) = ker(φ_H ⊗ ℚ)`** of `A(G)₀`, for `(H) ∈ φ(G)` (tom Dieck,
*Transformation Groups*, IV.(4.9) (p. 253)). -/
def rationalPrime (c : finiteWeylClasses G) : PrimeSpectrum (ℚ ⊗[ℤ] LieBurnsideRing G) :=
  ⟨RingHom.ker (rationalMark c.1.rep).toRingHom, RingHom.ker_isPrime _⟩

/-- `t ∈ q(H, 0)` if and only if `(φ_H ⊗ ℚ)(t) = 0`. -/
theorem mem_rationalPrime {c : finiteWeylClasses G} {t : ℚ ⊗[ℤ] LieBurnsideRing G} :
    t ∈ (rationalPrime c).asIdeal ↔ rationalMark c.1.rep t = 0 := Iff.rfl

/-- **`Spec φ ∘ F = q`** (tom Dieck, *Transformation Groups*, IV.(4.12) (p. 254)), where
`F : φ(G) → Spec C(φ(G), ℚ)`, `F(x) = {f | f(x) = 0}`. -/
theorem comap_rationalGhost_pointPrime (c : finiteWeylClasses G) :
    PrimeSpectrum.comap (rationalGhost G).toRingHom
      (LocallyConstantSpectrum.pointPrime (finiteWeylClasses G) ℚ c) = rationalPrime c := by
  refine PrimeSpectrum.ext (Ideal.ext fun t => ?_)
  rw [mem_rationalPrime, ← rationalGhost_apply]
  exact LocallyConstantSpectrum.mem_pointPrime

variable (G) in
/-- **`q : φ(G) → Spec A(G)₀` is a homeomorphism** (tom Dieck, *Transformation Groups*,
Proposition IV.(4.13)(ii) (p. 254)). -/
def rationalPrimeHomeomorph :
    finiteWeylClasses G ≃ₜ PrimeSpectrum (ℚ ⊗[ℤ] LieBurnsideRing G) :=
  have := compactSpace_finiteWeylClasses (G := G)
  have := totallyDisconnectedSpace_finiteWeylClasses (G := G)
  (LocallyConstantSpectrum.pointPrimeHomeomorph (finiteWeylClasses G) ℚ).trans
    (PrimeSpectrum.homeomorphOfRingEquiv (rationalGhostEquiv G).toRingEquiv).symm

/-- The homeomorphism `rationalPrimeHomeomorph G` is the map `q`. -/
theorem rationalPrimeHomeomorph_apply (c : finiteWeylClasses G) :
    rationalPrimeHomeomorph G c = rationalPrime c :=
  comap_rationalGhost_pointPrime c

/-! ### The total quotient ring and the integral closure -/

/-- An element of `A(G)` is not a zero divisor if and only if none of the numbers `φ_H(x)`,
`(H) ∈ φ(G)`, is zero. -/
theorem mem_nonZeroDivisors_iff {x : LieBurnsideRing G} :
    x ∈ nonZeroDivisors (LieBurnsideRing G) ↔ ∀ c, ghost G x c ≠ 0 := by
  classical
  constructor
  · intro hx c hc
    let z : LocallyConstant (finiteWeylClasses G) ℤ :=
      (ghost G x).map fun n => if n = 0 then 1 else 0
    obtain ⟨N, hN, y, hy⟩ := exists_smul_mem_range_ghost z
    have hz : ∀ d, ghost G y d = N * if ghost G x d = 0 then 1 else 0 := fun d => by
      rw [hy, LocallyConstant.smul_apply, nsmul_eq_mul]
      rfl
    have hyx : y * x = 0 := ghost_injective G (LocallyConstant.ext fun d => by
      rw [map_mul, LocallyConstant.mul_apply, hz, map_zero, LocallyConstant.zero_apply]
      split_ifs with h
      · rw [h, mul_zero]
      · rw [mul_zero, zero_mul])
    have h := hz c
    rw [(mul_right_mem_nonZeroDivisors_eq_zero_iff hx).1 hyx, map_zero, ite_eq_left hc, mul_one,
      LocallyConstant.zero_apply] at h
    exact hN (by exact_mod_cast h.symm)
  · intro h
    refine mem_nonZeroDivisors_iff_right.2 fun y hy => ghost_injective G
      (LocallyConstant.ext fun d => ?_)
    have := LocallyConstant.congr_fun (congrArg (ghost G) hy) d
    rw [map_mul, LocallyConstant.mul_apply, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_right (h d)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (G) in
/-- **`A(G)₀` is the total quotient ring of `A(G)`** (tom Dieck, *Transformation Groups*,
Exercise IV.(4.15) 3 (p. 256)): the localization at the set of all elements which are not zero
divisors, for the homomorphism `x ↦ 1 ⊗ x`. -/
theorem isFractionRing :
    IsFractionRing (LieBurnsideRing G) (ℚ ⊗[ℤ] LieBurnsideRing G) := by
  have halg : ∀ x : LieBurnsideRing G,
      algebraMap (LieBurnsideRing G) (ℚ ⊗[ℤ] LieBurnsideRing G) x = 1 ⊗ₜ x := fun _ => rfl
  have hval : ∀ x : LieBurnsideRing G, rationalGhost G (1 ⊗ₜ x) = ghostRat G x := fun x => by
    rw [rationalGhost_tmul, one_smul]
  refine ⟨fun x => ?_, fun t => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · have hx := mem_nonZeroDivisors_iff.1 x.2
    rw [halg, ← MulEquiv.isUnit_map (rationalGhostEquiv G)]
    refine IsUnit.of_mul_eq_one ((ghostRat G x).map (·⁻¹)) (LocallyConstant.ext fun c => ?_)
    change (rationalGhost G (1 ⊗ₜ (x : LieBurnsideRing G)) * _) c = 1
    rw [hval, LocallyConstant.mul_apply, LocallyConstant.map_apply, Function.comp_apply,
      ghostRat_apply]
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 (hx c))
  · obtain ⟨N, hN, x, hx⟩ := exists_natCast_smul_eq_one_tmul t
    refine ⟨(x, ⟨N, mem_nonZeroDivisors_iff.2 fun c => ?_⟩), ?_⟩
    · rw [map_natCast]
      exact (Nat.cast_ne_zero (R := ℤ)).2 hN
    · change t * algebraMap _ _ (N : LieBurnsideRing G) = 1 ⊗ₜ x
      rw [← hx, map_natCast, mul_comm, nsmul_eq_mul]
  · rw [halg, halg] at h
    have h' := (hval x).symm.trans ((congrArg (rationalGhost G) h).trans (hval y))
    have : x = y := ghost_injective G (LocallyConstant.ext fun c => by
      have := LocallyConstant.congr_fun h' c
      rw [ghostRat_apply, ghostRat_apply] at this
      exact_mod_cast this)
    rw [this]

/-- **`C(G)` is the integral closure of `A(G)`** in its total quotient ring
`A(G)₀ ≅ C(φ(G), ℚ)` (tom Dieck, *Transformation Groups*, Exercise IV.(4.15) 3 (p. 256)): an element
is integral over `A(G)` if and only if the corresponding function has integral values. -/
theorem isIntegral_iff (t : ℚ ⊗[ℤ] LieBurnsideRing G) :
    IsIntegral (LieBurnsideRing G) t ↔
      ∃ z : LocallyConstant (finiteWeylClasses G) ℤ, ∀ c, rationalGhost G t c = z c := by
  constructor
  · rintro ⟨P, hP, hPt⟩
    have hint : ∀ c, IsIntegral ℤ (rationalGhost G t c) := fun c => by
      refine ⟨P.map (mark c.1.rep), hP.map _, ?_⟩
      rw [Polynomial.eval₂_map, rationalGhost_apply]
      have := congrArg (rationalMark c.1.rep).toRingHom hPt
      rw [Polynomial.hom_eval₂, map_zero] at this
      convert this using 2
      refine RingHom.ext fun x => ?_
      change (mark c.1.rep x : ℚ) = rationalMark c.1.rep (1 ⊗ₜ x)
      rw [rationalMark_tmul, one_mul]
    refine ⟨(rationalGhost G t).map Rat.num, fun c => ?_⟩
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hint c)
    rw [LocallyConstant.map_apply, Function.comp_apply, ← hn]
    simp
  · rintro ⟨z, hz⟩
    obtain ⟨P, hP, hPz⟩ := isIntegral_ghost G z
    refine ⟨P, hP, injective_rationalGhost G ?_⟩
    have h := congrArg (LocallyConstant.mapRingHom (Int.castRingHom ℚ)) hPz
    rw [Polynomial.hom_eval₂, map_zero] at h
    have h' := Polynomial.hom_eval₂ P (algebraMap (LieBurnsideRing G) (ℚ ⊗[ℤ] LieBurnsideRing G))
      (rationalGhost G).toRingHom t
    rw [map_zero]
    refine h'.trans (Eq.trans ?_ h)
    congr 1
    · refine RingHom.ext fun x => ?_
      change rationalGhost G (1 ⊗ₜ x) = ghostRat G x
      rw [rationalGhost_tmul, one_smul]
    · exact LocallyConstant.ext hz

end LieBurnsideRing

end TopComb
