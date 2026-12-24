module

public import TopComb.Algebra.ExteriorIntegral
public import TopComb.BorelCech.GysinProducts
public import TopComb.CechBorel.ProjectiveTorsion

/-!
# Spaces with the cohomology ring of a product of odd-dimensional spheres

Let `n₁, …, n_k` be odd. `TopComb.Cech.IsOddSphereProduct R X n` says that the Čech cohomology ring
`Ȟ^*(X; R)` is an exterior algebra over `R` on `k` generators of degrees `n₁, …, n_k`, as the
cohomology ring of `S^{n₁} × ⋯ × S^{n_k}` (Bredon, *Introduction to Compact Transformation Groups*,
Section VII.10, p. 422).

* `TopComb.Cech.ringCup_comm`: cup products are graded commutative;
* `TopComb.Cech.isOddSphereProduct_iff`: the definition in terms of classes `aᵢ ∈ Ȟ^{nᵢ}(X; R)`
  whose ordered products are a basis;
* `TopComb.Cech.isOddSphereProduct_of_prod_ne_zero`: over a field, classes of odd degrees with
  squares zero and with nonzero product generate `Ȟ^*(X)` if the dimension is at most `2ᵏ`;
* `TopComb.Cech.IsOddSphereProduct.tsum_rank`: the total rank is `2ᵏ`;
* `TopComb.Cech.isOddSphereProduct_int`: the passage from `ℤ_p` for all primes `p` to `ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Set

universe u v

namespace TopComb.Cech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid

/-- **Cohomology products of odd-dimensional spheres** (Bredon, *Introduction to Compact
Transformation Groups*, p. 422): the Čech cohomology ring of `X` with coefficients in `R` is that
of `S^{n₁} × ⋯ × S^{n_k}`, the numbers `nᵢ` being odd. That is, there are classes
`aᵢ ∈ Ȟ^{nᵢ}(X; R)` and an isomorphism of `R`-algebras `Λ_R(e₁, …, e_k) ≅ Ȟ^*(X; R)` that takes
`eᵢ` to `aᵢ`. The oddness of the `nᵢ` is a separate hypothesis in the statements. -/
def IsOddSphereProduct (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] {k : ℕ}
    (n : Fin k → ℕ) : Prop :=
  ∃ (a : ∀ i, CohomologyGroup R X (n i))
    (E : ExteriorAlgebra R (Fin k → R) ≃ₐ[R] CohomologyRing R X),
      ∀ i, E (ExteriorAlgebra.ι R (Pi.single i 1)) =
        DirectSum.of (CohomologyGroup R X) (n i) (a i)

section General

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- **Graded commutativity of the cup product**: `x ∪ y = (−1)^{pq} y ∪ x`. -/
theorem ringCup_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (x : CohomologyGroup R X p)
    (y : CohomologyGroup R X q) : ringCup h x y = (-1 : R) ^ (p * q) • ringCup h' y x :=
  BorelCech.cechCup_comm _ _ (fun a b => by
    apply ULift.ext
    exact mul_comm _ _) _ _ h h' x y

/-- Classes of even degree are central in the cohomology ring. -/
theorem of_mul_comm {p : ℕ} (hp : Even p) (x : CohomologyGroup R X p) (z : CohomologyRing R X) :
    DirectSum.of (CohomologyGroup R X) p x * z = z * DirectSum.of (CohomologyGroup R X) p x := by
  induction z using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add y z hy hz => rw [mul_add, add_mul, hy, hz]
  | of q y =>
    rw [of_mul_of_eq rfl, of_mul_of_eq (Nat.add_comm q p), ringCup_comm rfl (Nat.add_comm q p),
      (hp.mul_right q).neg_one_pow, one_smul]

/-- Classes of odd degrees anticommute. -/
theorem of_mul_anticomm {p q : ℕ} (hp : Odd p) (hq : Odd q) (x : CohomologyGroup R X p)
    (y : CohomologyGroup R X q) :
    (DirectSum.of (CohomologyGroup R X) p x * DirectSum.of (CohomologyGroup R X) q y :
      CohomologyRing R X) =
        -(DirectSum.of (CohomologyGroup R X) q y * DirectSum.of (CohomologyGroup R X) p x) := by
  rw [of_mul_of_eq rfl, of_mul_of_eq (Nat.add_comm q p), ringCup_comm rfl (Nat.add_comm q p),
    (hp.mul hq).neg_one_pow, neg_one_smul, map_neg]

/-- Squares of classes of odd degree have order at most `2`. -/
theorem two_nsmul_of_mul_self {p : ℕ} (hp : Odd p) (x : CohomologyGroup R X p) :
    2 • (DirectSum.of (CohomologyGroup R X) p x * DirectSum.of (CohomologyGroup R X) p x :
      CohomologyRing R X) = 0 := by
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.1 (of_mul_anticomm hp hp x x)

/-- **The definition in terms of classes**: `Ȟ^*(X; R)` is an exterior algebra on generators of
degrees `nᵢ` if and only if there are anticommuting classes `aᵢ ∈ Ȟ^{nᵢ}(X; R)` of square zero such
that the homomorphism `Λ(Rᵏ) → Ȟ^*(X; R)`, `eᵢ ↦ aᵢ`, is bijective. -/
theorem isOddSphereProduct_iff {k : ℕ} {n : Fin k → ℕ} : IsOddSphereProduct R X n ↔
    ∃ (a : ∀ i, CohomologyGroup R X (n i))
      (ha : IsAnticommuting fun i => DirectSum.of (CohomologyGroup R X) (n i) (a i)),
      Function.Bijective (exteriorMap R ha) := by
  constructor
  · rintro ⟨a, E, hE⟩
    have ha := isAnticommuting_of_algHom E.toAlgHom hE
    refine ⟨a, ha, ?_⟩
    rw [← eq_exteriorMap ha E.toAlgHom hE]
    exact E.bijective
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, AlgEquiv.ofBijective _ hb, exteriorMap_single ha⟩

/-- Homeomorphic spaces, one of which is a cohomology product of spheres. -/
theorem IsOddSphereProduct.of_homeomorph {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y) {k : ℕ}
    {n : Fin k → ℕ} (h : IsOddSphereProduct R Y n) : IsOddSphereProduct R X n := by
  obtain ⟨a, E, hE⟩ := h
  have h₁ : ∀ x : CohomologyRing R X,
      cohomologyRingMap e.continuous (cohomologyRingMap e.symm.continuous x) = x := fun x => by
    refine DFinsupp.ext fun n => ?_
    rw [cohomologyRingMap_apply, cohomologyRingMap_apply]
    have h : ∀ (f : X → X) (hf : Continuous f), f = id → groupMap hf n (x n) = x n := by
      rintro f hf rfl
      exact groupMap_id hf _
    exact (groupMap_comp e.continuous e.symm.continuous (e.symm.continuous.comp e.continuous)
      (x n)).symm.trans (h _ _ e.symm_comp_self)
  have h₂ : ∀ x : CohomologyRing R Y,
      cohomologyRingMap e.symm.continuous (cohomologyRingMap e.continuous x) = x := fun x => by
    refine DFinsupp.ext fun n => ?_
    rw [cohomologyRingMap_apply, cohomologyRingMap_apply]
    have h : ∀ (f : Y → Y) (hf : Continuous f), f = id → groupMap hf n (x n) = x n := by
      rintro f hf rfl
      exact groupMap_id hf _
    exact (groupMap_comp e.symm.continuous e.continuous (e.continuous.comp e.symm.continuous)
      (x n)).symm.trans (h _ _ e.self_comp_symm)
  refine ⟨fun i => groupMap e.continuous (n i) (a i), E.trans (AlgEquiv.ofBijective _
    (Function.bijective_iff_has_inverse.2 ⟨_, h₂, h₁⟩)), fun i => ?_⟩
  exact (congrArg (cohomologyRingMap e.continuous) (hE i)).trans (cohomologyRingMap_of _ _ _)

end General

section Field

variable {K : Type v} [Field K] {X : Type u} [TopologicalSpace X] {k : ℕ} {n : Fin k → ℕ}

/-- The dimension of the cohomology ring is `2ᵏ`. -/
theorem IsOddSphereProduct.finrank (h : IsOddSphereProduct K X n) :
    FiniteDimensional K (CohomologyRing K X) ∧ Module.finrank K (CohomologyRing K X) = 2 ^ k := by
  obtain ⟨a, E, -⟩ := h
  have : FiniteDimensional K (ExteriorAlgebra K (Fin k → K)) := .of_basis (extBasis K k)
  exact ⟨Module.Finite.equiv E.toLinearEquiv,
    E.toLinearEquiv.finrank_eq.symm.trans (finrank_exteriorAlgebra K k)⟩

/-- The total rank of the cohomology is the dimension of the cohomology ring. -/
theorem tsum_rankENat_eq_finrank [FiniteDimensional K (CohomologyRing K X)] :
    ∑' j, rankENat K (CohomologyGroup K X j) =
      (Module.finrank K (CohomologyRing K X) : ℕ∞) := by
  obtain ⟨N, hN⟩ := exists_forall_subsingleton K (CohomologyGroup K X)
  have hfd : ∀ i, FiniteDimensional K (CohomologyGroup K X i) := finiteDimensional_degree
  rw [tsum_eq_sum (s := Finset.range N) fun i hi => by
    have := hN i (not_lt.1 fun h => hi (Finset.mem_range.2 h))
    exact rankENat_eq_zero, finrank_eq_sum_of_bounded hN, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => rankENat_eq_finrank

/-- **The total rank** of the cohomology of a product of `k` spheres is `2ᵏ`. -/
theorem IsOddSphereProduct.tsum_rank (h : IsOddSphereProduct K X n) :
    ∑' j, rankENat K (CohomologyGroup K X j) = ((2 ^ k : ℕ) : ℕ∞) := by
  obtain ⟨h₁, h₂⟩ := h.finrank
  rw [tsum_rankENat_eq_finrank, h₂]

/-- The cohomology ring has finite dimension if the total rank is finite. -/
theorem finiteDimensional_cohomologyRing
    (h : ∑' j, rankENat K (CohomologyGroup K X j) < ⊤) :
    FiniteDimensional K (CohomologyRing K X) := by
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top h
  have hfd : ∀ i, FiniteDimensional K (CohomologyGroup K X i) := fun i =>
    finiteDimensional_of_rankENat_lt_top
      ((le_tsum (fun i => rankENat K (CohomologyGroup K X i)) i).trans_lt h)
  exact finiteDimensional_of_bounded fun i hi =>
    rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 (hN i hi))

/-- **Recognition over a field**: classes `aᵢ` of odd degrees `nᵢ` with squares zero and with
`a₁ ⋯ a_k ≠ 0` generate `Ȟ^*(X; K)` as an exterior algebra if the total rank is at most `2ᵏ`. -/
theorem isOddSphereProduct_of_prod_ne_zero (hn : ∀ i, Odd (n i))
    (a : ∀ i, CohomologyGroup K X (n i))
    (hsq : ∀ i, (DirectSum.of (CohomologyGroup K X) (n i) (a i) *
      DirectSum.of (CohomologyGroup K X) (n i) (a i) : CohomologyRing K X) = 0)
    (h : (List.ofFn fun i => (DirectSum.of (CohomologyGroup K X) (n i) (a i) :
      CohomologyRing K X)).prod ≠ 0)
    (hr : ∑' j, rankENat K (CohomologyGroup K X j) ≤ ((2 ^ k : ℕ) : ℕ∞)) :
    IsOddSphereProduct K X n := by
  have := finiteDimensional_cohomologyRing (hr.trans_lt (ENat.natCast_lt_top _))
  rw [tsum_rankENat_eq_finrank, Nat.cast_le] at hr
  exact isOddSphereProduct_iff.2 ⟨a, ⟨hsq, fun i j => of_mul_anticomm (hn i) (hn j) _ _⟩,
    bijective_exteriorMap _ h hr⟩

end Field

section Integral

variable {Y : Type u} [TopologicalSpace Y]

/-- Reduction modulo `p` of the cohomology ring of a space without `p`-torsion. -/
theorem isGradedReduction_reduceRingHom (p : ℕ) [Fact p.Prime]
    (h : ∀ i (x : CohomologyGroup ℤ Y i), p • x = 0 → x = 0) :
    IsGradedReduction p (CohomologyGroup ℤ Y) (CohomologyGroup (ZMod p) Y) (reduceRingHom p Y)
      (reduceHom p ∅) where
  map_of := reduceRingHom_of p
  surjective n := surjective_reduceHom p (h (n + 1))
  eq_zero_iff _ x := reduceHom_eq_zero_iff p x

/-- **From all primes to the integers** (Bredon, *Introduction to Compact Transformation Groups*,
p. 424): let `Ȟ^*(Y; ℤ)` be finitely generated without torsion, and for every prime `p` let
`Ȟ^*(Y; ℤ_p)` be the cohomology ring of a product of `k` spheres of odd dimensions `r_{p,i}`. Then
`Ȟ^*(Y; ℤ)` is the cohomology ring of a product of `k` spheres, of the dimensions `r_{q,i}`, for
every prime `q`. The integral generators are chosen as a basis modulo decomposable classes. -/
theorem isOddSphereProduct_int (h : CohomologyFG Y ∅ intCoeff.{u})
    (htf : ∀ p : ℕ, p.Prime → ∀ i (x : CohomologyGroup ℤ Y i), p • x = 0 → x = 0) {k : ℕ}
    {r : Nat.Primes → Fin k → ℕ} (hr : ∀ p i, Odd (r p i))
    (hY : ∀ p : Nat.Primes, IsOddSphereProduct (ZMod p) Y (r p)) (q : Nat.Primes) :
    IsOddSphereProduct ℤ Y (r q) := by
  have hp : ∀ p : Nat.Primes, Fact (p : ℕ).Prime := fun p => ⟨p.2⟩
  have hf : ∀ i, Module.Finite ℤ (CohomologyGroup ℤ Y i) := h.1
  have := finite_cohomologyRing h
  obtain ⟨N, hN⟩ := h.2
  choose a ha hb using fun p => isOddSphereProduct_iff.1 (hY p)
  exact isOddSphereProduct_iff.2 (exists_bijective_exteriorMap_int
    (fun p => isGradedReduction_reduceRingHom p (htf p p.2)) hN (fun n => htf 2 Nat.prime_two n)
    (fun i j a b hi hj => of_mul_anticomm hi hj a b) ha hb hr q)

/-- Classes of odd degree have square zero if `Ȟ^*(Y; ℤ)` has no `2`-torsion. -/
theorem mul_self_eq_zero_int (htf : ∀ i (x : CohomologyGroup ℤ Y i), 2 • x = 0 → x = 0) {p : ℕ}
    (hp : Odd p) (x : CohomologyGroup ℤ Y p) :
    (DirectSum.of (CohomologyGroup ℤ Y) p x * DirectSum.of (CohomologyGroup ℤ Y) p x :
      CohomologyRing ℤ Y) = 0 := by
  have h := two_nsmul_of_mul_self hp x
  rw [of_mul_of_eq rfl, ← map_nsmul] at h
  rw [of_mul_of_eq rfl, htf _ _ (DirectSum.of_injective _ (h.trans (map_zero _).symm)), map_zero]

/-- **Squares of classes of odd degree modulo `p`** are zero if `Ȟ^*(Y; ℤ)` has no `p`-torsion
(Bredon, *Introduction to Compact Transformation Groups*, p. 423). For odd `p` this is graded
commutativity; for `p = 2` the class is the reduction of an integral class. -/
theorem mul_self_eq_zero_mod (q : ℕ) [Fact q.Prime]
    (htf : ∀ i (x : CohomologyGroup ℤ Y i), q • x = 0 → x = 0) {p : ℕ} (hp : Odd p)
    (x : CohomologyGroup (ZMod q) Y p) :
    (DirectSum.of (CohomologyGroup (ZMod q) Y) p x * DirectSum.of (CohomologyGroup (ZMod q) Y) p x :
      CohomologyRing (ZMod q) Y) = 0 := by
  obtain rfl | hq := eq_or_ne q 2
  · obtain ⟨y, rfl⟩ := surjective_reduceHom 2 (htf (p + 1)) x
    rw [← reduceRingHom_of, ← map_mul, mul_self_eq_zero_int htf hp, map_zero]
  · have h := two_nsmul_of_mul_self hp x
    rw [← Nat.cast_smul_eq_nsmul (ZMod q)] at h
    refine (smul_eq_zero_iff_right fun h2 => hq ?_).1 h
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 q).1 h2))

/-- If the integral cohomology ring is a finitely generated group, the cohomology groups are
finitely generated and vanish in high degrees. -/
theorem cohomologyFG_of_finite_ring [hfin : Module.Finite ℤ (CohomologyRing ℤ Y)] :
    CohomologyFG Y ∅ intCoeff.{u} := by
  refine ⟨fun i => Module.Finite.of_injective (DirectSum.lof ℤ ℕ (CohomologyGroup ℤ Y) i)
    (DirectSum.of_injective i), ?_⟩
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose N hN using fun x : CohomologyRing ℤ Y => exists_forall_apply_eq_zero x
  refine ⟨s.sup N, fun i hi => ?_⟩
  have h : ∀ x : CohomologyRing ℤ Y, x i = 0 := fun x => by
    have hx : x ∈ Submodule.span ℤ (s : Set (CohomologyRing ℤ Y)) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact hN x i ((Finset.le_sup hx).trans hi.le)
    | zero => rfl
    | add x y _ _ hx hy => rw [DirectSum.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [DirectSum.smul_apply, hx, smul_zero]
  have h0 : ∀ x : CohomologyGroup ℤ Y i, x = 0 := fun x =>
    (DirectSum.of_eq_same (β := CohomologyGroup ℤ Y) i x).symm.trans (h _)
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- If the integral cohomology ring is a free abelian group, the cohomology groups have no
torsion. -/
theorem torsion_free_of_free_ring [Module.Free ℤ (CohomologyRing ℤ Y)] {m : ℕ} (hm : m ≠ 0) (i : ℕ)
    (x : CohomologyGroup ℤ Y i) (hx : m • x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis ℤ (CohomologyRing ℤ Y)
  have hy : m • DirectSum.of (CohomologyGroup ℤ Y) i x = 0 := by rw [← map_nsmul, hx, map_zero]
  refine DirectSum.of_injective i ((b.repr.map_eq_zero_iff.1 (Finsupp.ext fun j => ?_)).trans
    (map_zero _).symm)
  have h₁ := DFunLike.congr_fun ((map_nsmul b.repr m _).symm.trans
    ((congrArg b.repr hy).trans (map_zero _))) j
  have h₂ : m • b.repr (DirectSum.of (CohomologyGroup ℤ Y) i x) j = 0 := h₁
  rw [nsmul_eq_mul] at h₂
  exact (mul_eq_zero.1 h₂).resolve_left (Int.natCast_ne_zero.2 hm)

/-- **The integral cohomology ring** of a cohomology product of spheres is a finitely generated free
abelian group. -/
theorem IsOddSphereProduct.free_finite {k : ℕ} {n : Fin k → ℕ} (h : IsOddSphereProduct ℤ Y n) :
    Module.Free ℤ (CohomologyRing ℤ Y) ∧ Module.Finite ℤ (CohomologyRing ℤ Y) := by
  obtain ⟨a, E, -⟩ := h
  have b := (extBasis ℤ k).map E.toLinearEquiv
  exact ⟨.of_basis b, .of_basis b⟩

/-- **The integral cohomology** of a cohomology product of spheres is finitely generated. -/
theorem IsOddSphereProduct.cohomologyFG {k : ℕ} {n : Fin k → ℕ} (h : IsOddSphereProduct ℤ Y n) :
    CohomologyFG Y ∅ intCoeff.{u} :=
  have := h.free_finite.2
  cohomologyFG_of_finite_ring

/-- **The integral cohomology** of a cohomology product of spheres has no torsion. -/
theorem IsOddSphereProduct.torsion_free {k : ℕ} {n : Fin k → ℕ} (h : IsOddSphereProduct ℤ Y n)
    {m : ℕ} (hm : m ≠ 0) (i : ℕ) (x : CohomologyGroup ℤ Y i) (hx : m • x = 0) : x = 0 :=
  have := h.free_finite.1
  torsion_free_of_free_ring hm i x hx

/-- **Reduction modulo `p`**: an integral cohomology product of odd-dimensional spheres is one over
`ℤ_p`, with the same dimensions. -/
theorem IsOddSphereProduct.reduce {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, Odd (n i))
    (h : IsOddSphereProduct ℤ Y n) (p : ℕ) [Fact p.Prime] : IsOddSphereProduct (ZMod p) Y n := by
  have htf := h.torsion_free (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha, hb⟩ := isOddSphereProduct_iff.1 h
  have ha' : IsAnticommuting fun i => reduceRingHom p Y
      (DirectSum.of (CohomologyGroup ℤ Y) (n i) (a i)) := by
    have h₁ : ∀ i, reduceRingHom p Y (DirectSum.of (CohomologyGroup ℤ Y) (n i) (a i)) =
      DirectSum.of (CohomologyGroup (ZMod p) Y) (n i) (reduceHom p ∅ (n i) (a i)) := fun i =>
        reduceRingHom_of p _ _
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [h₁]
      exact mul_self_eq_zero_mod p htf (hn i) _
    · rw [h₁, h₁]
      exact of_mul_anticomm (hn i) (hn j) _ _
  have hb' := bijective_exteriorMap_reduce (isGradedReduction_reduceRingHom p htf) ha ha' hb
  refine isOddSphereProduct_iff.2 ⟨fun i => reduceHom p ∅ (n i) (a i), ?_⟩
  have h₂ : (fun i => reduceRingHom p Y (DirectSum.of (CohomologyGroup ℤ Y) (n i) (a i))) =
      fun i => DirectSum.of (CohomologyGroup (ZMod p) Y) (n i) (reduceHom p ∅ (n i) (a i)) :=
    funext fun i => reduceRingHom_of p _ _
  revert ha' hb'
  rw [h₂]
  exact fun ha' hb' => ⟨ha', hb'⟩

/-- **The ranks of the integral cohomology** of a cohomology product of `k` spheres have sum
`2ᵏ`. -/
theorem IsOddSphereProduct.tsum_finrank_int {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, Odd (n i))
    (h : IsOddSphereProduct ℤ Y n) :
    ∑' j, (Module.finrank ℤ (CohomologyGroup ℤ Y j) : ℕ∞) = ((2 ^ k : ℕ) : ℕ∞) := by
  have h₁ := h.reduce hn 2
  rw [← h₁.tsum_rank]
  have := h₁.finrank.1
  have hfd : ∀ i, FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2) Y i) :=
    finiteDimensional_degree
  refine tsum_congr fun j => ?_
  rw [rankENat_eq_finrank, finrank_mod_eq_finrank_int 2 h.cohomologyFG
    (h.torsion_free two_ne_zero)]

end Integral

end TopComb.Cech
