module

public import TopComb.BurnsideRing.LocallyConstantSpectrum
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The prime spectrum of the ring of continuous integral valued functions

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(4.15) 2 (p. 255), used in
Section IV.7 (p. 267). Let `X` be a compact space and `R` a commutative ring, with the discrete
topology, so that the ring `C(X, R)` of continuous functions is `LocallyConstant X R`.

* `LocallyConstantSpectrum.pointPrimeAt x p`: the prime ideal `{f | f(x) ∈ p}`, for a prime ideal
  `p` of `R`;
* `LocallyConstantSpectrum.exists_eq_pointPrimeAt`: every prime ideal of `C(X, R)` is of this form;
* `LocallyConstantSpectrum.pointPrimeAtHomeomorph` (Exercise 2 (i)): `X × Spec R ≅ Spec C(X, R)` for
  a compact, totally disconnected Hausdorff space `X`;
* `LocallyConstantSpectrum.isIntegral_subtype` (Exercise 2 (ii)): `C(X, ℤ)` is integral over each of
  its subrings.
-/

@[expose] public section

open Topology TopologicalSpace

namespace TopComb

namespace LocallyConstantSpectrum

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R]

/-- The prime ideal `{f | f(x) ∈ p}` of `C(X, R)` for a point `x` and a prime ideal `p` of `R`. -/
def pointPrimeAt (x : X) (p : PrimeSpectrum R) : PrimeSpectrum (LocallyConstant X R) :=
  PrimeSpectrum.comap (LocallyConstant.evalRingHom x) p

/-- `f` belongs to the prime ideal of `(x, p)` if and only if `f(x) ∈ p`. -/
@[simp]
theorem mem_pointPrimeAt {x : X} {p : PrimeSpectrum R} {f : LocallyConstant X R} :
    f ∈ (pointPrimeAt x p).asIdeal ↔ f x ∈ p.asIdeal :=
  Iff.rfl

/-- The product of `f - f(x)` and the characteristic function of `{y | f(y) = f(x)}` is zero. -/
theorem charFn_mul_sub_const (f : LocallyConstant X R) (x : X) :
    LocallyConstant.charFn R (f.isLocallyConstant.isClopen_fiber (f x)) *
      (f - LocallyConstant.const X (f x)) = 0 := by
  classical
  ext y
  simp only [LocallyConstant.coe_mul, Pi.mul_apply, LocallyConstant.coe_charFn,
    LocallyConstant.coe_sub, Pi.sub_apply, LocallyConstant.coe_const, Function.const_apply,
    LocallyConstant.coe_zero, Pi.zero_apply, Set.indicator_apply]
  split_ifs with h
  · have : f y = f x := h
    simp [this]
  · simp

/-- **The prime ideals of `C(X, R)`** for a compact space `X`: each of them is
`{f | f(x) ∈ p}` for a point `x` and a prime ideal `p` of `R`. -/
theorem exists_eq_pointPrimeAt [CompactSpace X] (b : PrimeSpectrum (LocallyConstant X R)) :
    ∃ (x : X) (p : PrimeSpectrum R), b = pointPrimeAt x p := by
  classical
  have key : ∃ x : X, ∀ U : Set X, ∀ hU : IsClopen U, x ∈ U →
      LocallyConstant.charFn R hU ∉ b.asIdeal := by
    by_contra! h
    choose U hU hxU hb using h
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => (hU x).isOpen.mem_nhds (hxU x)
    have h0 : ∏ x ∈ t, (1 - LocallyConstant.charFn R (hU x)) = 0 := by
      ext y
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
      refine (map_prod (LocallyConstant.evalRingHom y) _ t).trans (Finset.prod_eq_zero hx ?_)
      change (1 : R) - LocallyConstant.charFn R (hU x) y = 0
      simp [LocallyConstant.coe_charFn, hy]
    obtain ⟨x, -, hx⟩ := (b.isPrime.prod_mem_iff).1 (h0 ▸ b.asIdeal.zero_mem)
    exact b.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (by simpa using b.asIdeal.add_mem hx (hb x)))
  obtain ⟨x, hx⟩ := key
  have hsub : ∀ f : LocallyConstant X R, f - LocallyConstant.const X (f x) ∈ b.asIdeal := fun f =>
    (b.isPrime.mem_or_mem (charFn_mul_sub_const f x ▸ b.asIdeal.zero_mem)).resolve_left
      (hx _ _ rfl)
  refine ⟨x, PrimeSpectrum.comap LocallyConstant.constRingHom b, ?_⟩
  ext f
  change f ∈ b.asIdeal ↔ LocallyConstant.const X (f x) ∈ b.asIdeal
  exact ⟨fun h => by simpa using b.asIdeal.sub_mem h (hsub f),
    fun h => by simpa using b.asIdeal.add_mem (hsub f) h⟩

/-- `(x, p) ↦ {f | f(x) ∈ p}` is continuous. -/
theorem continuous_pointPrimeAt :
    Continuous fun q : X × PrimeSpectrum R => pointPrimeAt q.1 q.2 := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, p⟩ hp
  have hp' : f x ∉ p.asIdeal := hp
  refine Filter.mem_of_superset (prod_mem_nhds
    ((f.isLocallyConstant.isOpen_fiber (f x)).mem_nhds rfl)
    ((PrimeSpectrum.basicOpen (f x)).isOpen.mem_nhds hp')) ?_
  rintro ⟨y, p'⟩ ⟨hy, hp''⟩
  have hy' : f y = f x := hy
  change f y ∉ p'.asIdeal
  rw [hy']
  exact hp''

variable [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]

/-- The point `x` and the prime ideal `p` are determined by the ideal `{f | f(x) ∈ p}`. -/
theorem pointPrimeAt_injective :
    Function.Injective fun q : X × PrimeSpectrum R => pointPrimeAt q.1 q.2 := by
  rintro ⟨x, p⟩ ⟨y, p'⟩ h
  replace h : ∀ f : LocallyConstant X R, f x ∈ p.asIdeal ↔ f y ∈ p'.asIdeal := fun f => by
    rw [← mem_pointPrimeAt, ← mem_pointPrimeAt]
    exact iff_of_eq (congrArg (fun q : PrimeSpectrum (LocallyConstant X R) => f ∈ q.asIdeal) h)
  have hp : p = p' := by
    ext r
    exact h (LocallyConstant.const X r)
  refine Prod.ext ?_ hp
  by_contra hne
  obtain ⟨U, hU, hxU, hUy⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (Set.mem_compl_singleton_iff.mpr hne) isOpen_compl_singleton
  have h1 := (h (LocallyConstant.charFn R hU)).2 (by
    have : y ∉ U := fun hy => hUy hy rfl
    simp [LocallyConstant.coe_charFn, this])
  have hxU' : x ∈ U := hxU
  simp only [LocallyConstant.coe_charFn, Set.indicator_of_mem hxU', Pi.one_apply] at h1
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- The map `X × Spec R → Spec C(X, R)` is open. -/
theorem isOpenMap_pointPrimeAt :
    IsOpenMap fun q : X × PrimeSpectrum R => pointPrimeAt q.1 q.2 := by
  refine (isTopologicalBasis_isClopen.prod
    PrimeSpectrum.isTopologicalBasis_basic_opens).isOpenMap_iff.mpr ?_
  rintro _ ⟨U, hU, _, ⟨r, rfl⟩, rfl⟩
  have : (fun q : X × PrimeSpectrum R => pointPrimeAt q.1 q.2) ''
      (U ×ˢ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))) =
        PrimeSpectrum.basicOpen (LocallyConstant.const X r * LocallyConstant.charFn R hU) := by
    ext b
    obtain ⟨x, p, rfl⟩ := exists_eq_pointPrimeAt b
    have hmem : pointPrimeAt x p ∈
        PrimeSpectrum.basicOpen (LocallyConstant.const X r * LocallyConstant.charFn R hU) ↔
          x ∈ U ∧ r ∉ p.asIdeal := by
      change ¬ (r * LocallyConstant.charFn R hU x) ∈ p.asIdeal ↔ _
      by_cases hx : x ∈ U <;> simp [LocallyConstant.coe_charFn, hx]
    refine Iff.trans ⟨?_, fun h => ⟨(x, p), h, rfl⟩⟩ hmem.symm
    rintro ⟨q, hq, h⟩
    obtain rfl : q = (x, p) := pointPrimeAt_injective h
    exact hq
  rw [this]
  exact PrimeSpectrum.isOpen_basicOpen

variable (X R) in
/-- **`X × Spec R ≅ Spec C(X, R)`** (tom Dieck, *Transformation Groups*, Exercise IV.(4.15) 2 (i)
(p. 255), for `R = ℤ`), for a compact, totally disconnected Hausdorff space `X`. -/
noncomputable def pointPrimeAtHomeomorph :
    X × PrimeSpectrum R ≃ₜ PrimeSpectrum (LocallyConstant X R) :=
  (Equiv.ofBijective (fun q : X × PrimeSpectrum R => pointPrimeAt q.1 q.2)
    ⟨pointPrimeAt_injective, fun b =>
      let ⟨x, p, h⟩ := exists_eq_pointPrimeAt b
      ⟨(x, p), h.symm⟩⟩).toHomeomorphOfContinuousOpen continuous_pointPrimeAt isOpenMap_pointPrimeAt

/-- The value of the homeomorphism `X × Spec R ≅ Spec C(X, R)`. -/
@[simp]
theorem pointPrimeAtHomeomorph_apply (q : X × PrimeSpectrum R) :
    pointPrimeAtHomeomorph X R q = pointPrimeAt q.1 q.2 := rfl

omit [T2Space X] [TotallyDisconnectedSpace X] in
/-- **Continuous integral valued functions are integral over every subring** (tom Dieck,
*Transformation Groups*, Exercise IV.(4.15) 2 (ii) (p. 255)): on a compact space such a function `f`
has finitely many values `c`, and `∏ (f - c) = 0`. -/
theorem isIntegral_subtype (A : Subring (LocallyConstant X ℤ)) : A.subtype.IsIntegral := by
  intro f
  have hfin : (Set.range f).Finite := f.range_finite
  refine ⟨∏ c ∈ hfin.toFinset, (Polynomial.X - Polynomial.C (c : A)),
    Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.eval₂_finsetProd]
  ext x
  refine (map_prod (LocallyConstant.evalRingHom x) _ _).trans
    (Finset.prod_eq_zero (hfin.mem_toFinset.2 ⟨x, rfl⟩) ?_)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_intCast, map_sub,
    map_intCast]
  exact sub_self _

end LocallyConstantSpectrum

end TopComb
