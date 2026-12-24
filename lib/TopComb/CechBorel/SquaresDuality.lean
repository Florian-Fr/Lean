module

public import TopComb.CechBorel.DualityProducts
public import TopComb.CechBorel.Ranks
public import TopComb.CechBorel.SquaresInvolution
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

@[expose] public section

/-!
# Involutions on cohomology products of two spheres of the same dimension and on duality spaces

Two applications of `CechBorel.restrict_ne_zero_of_cup_smul_ne_zero`, for a group `G = {1, T}` of
order two that acts on a finitistic paracompact Hausdorff space `X` with fixed set `F`.

* `CechBorel.isModCohomologySphere_fixedPoints_of_sphereProduct`: if `X ∼₂ Sⁿ × Sⁿ`, `n ≥ 1`, and
  `T^* ≠ 1` on `Ȟⁿ(X; ℤ₂)`, then `F ∼₂ Sⁿ` (Bredon, *Introduction to Compact Transformation
  Groups*, Corollary VII.7.5, p. 407).
* `CechBorel.exists_restrict_ne_zero_of_odd_eulerChar`: if `X` satisfies Poincaré duality over `ℤ₂`
  and its Euler characteristic is odd, then its formal dimension is an even number `2n`, and
  `Ȟⁿ(X; ℤ₂) → Ȟⁿ(F; ℤ₂)` is not zero (Bredon, Corollary VII.7.6, p. 408).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module Finset
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Algebra

/-- An injective endomorphism of a line over `ℤ₂` is the identity. -/
theorem eq_self_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : finrank (ZMod 2) V = 1) {f : V →ₗ[ZMod 2] V} (hf : Function.Injective f) (x : V) :
    f x = x := by
  have key : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' x hx).1 hV (f x)
    have hc' : c = 1 := key c fun h0 => hx (hf (by rw [← hc, h0, zero_smul, map_zero]))
    rw [← hc, hc', one_smul]

/-- Alternating sums and sums agree modulo two. -/
theorem intCast_alternating_sum (a : ℕ → ℕ) (s : Finset ℕ) :
    ((∑ j ∈ s, (-1 : ℤ) ^ j * (a j : ℤ) : ℤ) : ZMod 2) = ((∑ j ∈ s, a j : ℕ) : ZMod 2) := by
  rw [Int.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  rw [Int.cast_mul, Int.cast_pow, h, one_pow, one_mul, Int.cast_natCast]

/-- **The middle rank of a symmetric sequence with an odd sum**: if `h i = h (N - i)` for `i ≤ N`
and `∑_{i ≤ N} h i` is odd, then `N = 2n` and `h n` is odd. -/
theorem exists_odd_middle {h : ℕ → ℕ} {N : ℕ} (hs : ∀ i ≤ N, h i = h (N - i))
    (ho : Odd (∑ i ∈ range (N + 1), h i)) : ∃ n, n + n = N ∧ Odd (h n) := by
  by_contra! hn
  refine (ZMod.natCast_ne_zero_iff_odd.2 ho) ?_
  rw [Nat.cast_sum]
  refine Finset.sum_involution (fun j _ => N - j) (fun j hj => ?_) (fun j hj h0 he => ?_)
    (fun j _ => ?_) (fun j hj => ?_)
  · rw [← hs j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
    exact Steenrod.add_self_mod_two _
  · have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact Nat.not_even_iff_odd.2 (ZMod.natCast_ne_zero_iff_odd.1 h0) (hn j (by omega))
  · exact mem_range.2 (by omega)
  · have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    omega

end Algebra

section Classes

variable {X : Type u} [TopologicalSpace X]

/-- The product `Ȟⁱ(X; ℤ₂) × Ȟʲ(X; ℤ₂) → Ȟⁿ(X; ℤ₂)`, `i + j = n`. -/
abbrev cupTwo {i j n : ℕ} (h : i + j = n) :
    Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) i →ₗ[ZMod 2]
      Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) j →ₗ[ZMod 2]
        Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n :=
  Cech.cup (smulPairing (ZMod 2) (Fp.{u} 2)) (Set.subset_union_left (s := ∅) (t := ∅)) h

/-- The products `Ȟⁱ(X; ℤ₂) × Ȟʲ(X; ℤ₂) → Ȟⁿ(X; ℤ₂)` of the theory of duality pairs. -/
theorem pairCup_eq_cupTwo {i j n : ℕ} (h : i + j = n) :
    Cech.pairCup (k := ZMod 2) (X := X) (A := ∅) h = cupTwo h :=
  rfl

/-- The products `Ȟⁱ(X; ℤ₂) × Ȟʲ(X; ℤ₂) → Ȟⁿ(X; ℤ₂)` of the cohomology ring. -/
theorem ringCup_eq_cupTwo {i j n : ℕ} (h : i + j = n) :
    ringCup (R := ZMod 2) (X := X) h = cupTwo h :=
  rfl

/-- **Classes of the same degree commute** modulo two, since `x ↦ x² = Sqⁿ x` is additive. -/
theorem cupTwo_comm {n N : ℕ} (h : n + n = N)
    (x y : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n) : cupTwo h x y = cupTwo h y x := by
  have e := map_add (Cech.sq (∅ : Set X) n n N h).hom x y
  rw [Cech.sq_self, Cech.sq_self, Cech.sq_self, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply] at e
  have e' : cupTwo h x y + cupTwo h y x = 0 := by
    refine add_left_cancel (a := cupTwo h x x + cupTwo h y y) ?_
    rw [add_zero]
    refine Eq.trans ?_ e
    abel
  exact (add_eq_zero_iff_eq_neg.1 e').trans (eq_neg_of_add_eq_zero_left (zmod_two_add_self _)).symm

/-- **Generators of a cohomology product `Sⁿ × Sⁿ`**, `n ≥ 1`: the group `Ȟⁿ(X; ℤ₂)` is spanned by
two classes `a`, `b` with `a² = 0 = b²` and `a b ≠ 0`. -/
theorem exists_generators_of_sphereProduct {n : ℕ} (hn : 0 < n)
    (h : IsCohomologySphereProduct (ZMod 2) X n n) :
    ∃ a b : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n, (∀ x, ∃ c d : ZMod 2, x = c • a + d • b) ∧
      cupTwo (two_mul n).symm a a = 0 ∧ cupTwo (two_mul n).symm b b = 0 ∧
        cupTwo (two_mul n).symm a b ≠ 0 := by
  classical
  obtain ⟨a, b, hb, ha2, hb2⟩ := h
  rw [ite_eq_right hn.ne'] at ha2 hb2
  have hinj := DirectSum.of_injective (β := CohomologyGroup (ZMod 2) X) (2 * n)
  refine ⟨a, b, fun x => ?_, ?_, ?_, fun h0 => ?_⟩
  · let Q : ∀ i, Submodule (ZMod 2) (CohomologyGroup (ZMod 2) X i) := fun i =>
      ⨅ h : i = n, (Submodule.span (ZMod 2) {a, b}).comap
        (LinearEquiv.cast (R := ZMod 2) (M := CohomologyGroup (ZMod 2) X) h).toLinearMap
    have hQ : ∀ {i} (hi : i ≠ n) (v : CohomologyGroup (ZMod 2) X i), v ∈ Q i := fun hi v =>
      Submodule.mem_iInf _ |>.2 fun h => absurd h hi
    have hx := mem_of_sphereProduct_basis hb Q (hQ hn.ne _)
      (Submodule.mem_iInf _ |>.2 fun _ => Submodule.subset_span (Or.inl rfl))
      (Submodule.mem_iInf _ |>.2 fun _ => Submodule.subset_span (Or.inr rfl))
      (hQ (by omega) _) x
    obtain ⟨c, d, h⟩ := Submodule.mem_span_pair.1 ((Submodule.mem_iInf _).1 hx rfl)
    exact ⟨c, d, h.symm⟩
  · exact hinj ((of_mul_of_eq (two_mul n).symm a a).symm.trans (ha2.trans (map_zero _).symm))
  · exact hinj ((of_mul_of_eq (two_mul n).symm b b).symm.trans (hb2.trans (map_zero _).symm))
  · have h1 : DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
        DirectSum.of (CohomologyGroup (ZMod 2) X) n b = 0 :=
      (of_mul_of_eq (two_mul n).symm a b).trans ((congrArg _ h0).trans (map_zero _))
    have e := hb.1 (a₁ := ![0, 0, 0, 1]) (a₂ := 0) (by
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero, h1,
        smul_zero])
    exact one_ne_zero (congrFun e 3)

/-- In a cohomology product `Sⁿ × Sⁿ` the product of two different nonzero classes of degree `n` is
not zero. -/
theorem cupTwo_ne_zero_of_sphereProduct {n : ℕ} (hn : 0 < n)
    (h : IsCohomologySphereProduct (ZMod 2) X n n)
    {x y : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    cupTwo (two_mul n).symm x y ≠ 0 := by
  obtain ⟨a, b, hs, ha, hb, hab⟩ := exists_generators_of_sphereProduct hn h
  obtain ⟨c, d, rfl⟩ := hs x
  obtain ⟨c', d', rfl⟩ := hs y
  have e : cupTwo (two_mul n).symm (c • a + d • b) (c' • a + d' • b) =
      (c * d' + d * c') • cupTwo (two_mul n).symm a b := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, ha, hb, cupTwo_comm _ b a]
    module
  have key : ∀ c d c' d' : ZMod 2, c * d' + d * c' = 0 →
      (c = 0 ∧ d = 0) ∨ (c' = 0 ∧ d' = 0) ∨ (c = c' ∧ d = d') := by decide
  rw [e]
  refine smul_ne_zero (fun h0 => ?_) hab
  rcases key c d c' d' h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx (by rw [zero_smul, zero_smul, add_zero])
  · exact hy (by rw [zero_smul, zero_smul, add_zero])
  · exact hxy rfl

end Classes

section Action

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (hG : Nat.card G = 2) (T : G)

variable (X) in
/-- **The map `T^*`** on `Ȟⁿ(X; ℤ₂)`. -/
abbrev pullTwo (n : ℕ) : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n →ₗ[ZMod 2]
    Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n :=
  (smulCohomologyMap (Fp.{u} 2) n (smul_empty_subset (G := G) (X := X)) T).hom

include hG in
theorem pullTwo_pullTwo (n : ℕ) (x : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n) :
    pullTwo X T n (pullTwo X T n x) = x := by
  have h := smulCohomologyMap_mul (Fp.{u} 2) n (smul_empty_subset (G := G) (X := X)) T T
  rw [mul_self_of_card_two hG, smulCohomologyMap_one] at h
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x).symm

include hG in
theorem injective_pullTwo (n : ℕ) : Function.Injective (pullTwo X T n) :=
  Function.LeftInverse.injective (pullTwo_pullTwo hG T n)

end Action

section Fixed

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)
  (hX : Finitistic X)

include hG hT hX

/-- **Involutions on cohomology products `Sⁿ × Sⁿ`** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary VII.7.5, p. 407): let `G = {1, T}` act on the finitistic space
`X ∼₂ Sⁿ × Sⁿ`, `n ≥ 1`, such that `T^*` is not the identity on `Ȟⁿ(X; ℤ₂)`. Then the fixed set `F`
is not empty, and `F ∼₂ Sⁿ`. -/
theorem isModCohomologySphere_fixedPoints_of_sphereProduct {n : ℕ} (hn : 0 < n)
    (hS : IsCohomologySphereProduct (ZMod 2) X n n) (hTn : pullTwo X T n ≠ LinearMap.id) :
    (MulAction.fixedPoints G X).Nonempty ∧
      IsModCohomologySphere 2 (MulAction.fixedPoints G X) n := by
  classical
  have hfin := fun i => (hS.finrank_eq i).1
  have hf : ∀ i, finrank (ZMod 2) (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) i) =
      (if i = 0 then 1 else 0) + (if i = n then 2 else 0) + if i = 2 * n then 1 else 0 :=
    fun i => (hS.finrank_eq i).2.trans (by split_ifs <;> omega)
  have hrank := fun i => (rankENat_eq_finrank (k := ZMod 2)
    (M := Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) i)).trans (congrArg Nat.cast (hf i))
  have hm : ∀ i > 2 * n, Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) i) := fun i hi =>
    finrank_zero_iff.1 (by rw [hf, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)])
  have htop : finrank (ZMod 2) (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) (2 * n)) = 1 := by
    rw [hf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  -- the class with a nontrivial restriction
  obtain ⟨x, hx⟩ : ∃ x, pullTwo X T n x ≠ x := by
    by_contra! h
    exact hTn (LinearMap.ext h)
  have hinj := injective_pullTwo (X := X) hG T
  have hx₀ : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have hx₁ : pullTwo X T n x ≠ 0 := fun h => hx₀ (hinj n (h.trans (map_zero _).symm))
  have hr := restrict_ne_zero_of_cup_smul_ne_zero smul_empty_subset hG hT isClosed_empty hX
    (two_mul n).symm hm (eq_self_of_finrank_eq_one htop (hinj (2 * n)))
    (cupTwo_ne_zero_of_sphereProduct hn hS hx₀ hx₁ (Ne.symm hx))
  have hF := nonempty_fixedPoints_of_ne_zero hr
  refine ⟨hF, ?_⟩
  -- the ranks of the fixed set
  obtain ⟨g, hg, -⟩ := exists_generator_two.{u} hG
  have : Finite G := finite_of_card hG
  obtain ⟨a, ha, haN, hle, hmod⟩ := exists_fixed_ranks (n := 2 * n) hG hg hX isClosed_empty
    (smul_empty_subset (G := G) (X := X)) _ hrank fun j hj => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsum : ∑ j ∈ range (2 * n + 1), ((if j = 0 then 1 else 0) + (if j = n then 2 else 0) +
      if j = 2 * n then 1 else 0) = 4 := by
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_range.2 (by omega)), ite_eq_left (mem_range.2 (by omega)),
      ite_eq_left (mem_range.2 (by omega))]
  have heven : Even (∑ j ∈ range (2 * n + 1), a j) := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ 2).2 hmod
    rw [intCast_alternating_sum a] at h
    refine (ZMod.natCast_eq_zero_iff_even).1 (h.trans ((intCast_alternating_sum _ _).trans ?_))
    rw [hsum]
    rfl
  have hne : ∑ j ∈ range (2 * n + 1), a j ≠ 4 := fun h4 => hTn <| by
    have ha' : ∀ i, finrank (ZMod 2) (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' (∅ : Set X)) (Fp.{u} 2) i) = a i := fun i => by
      have := finiteDimensional_of_rankENat_lt_top ((ha i).trans_lt (ENat.natCast_lt_top _))
      exact Nat.cast_injective (R := ℕ∞) (rankENat_eq_finrank.symm.trans (ha i))
    have hT' := (sum_finrank_fixed_eq_iff 2 hG (∅ : Set X) isClosed_empty smul_empty_subset hX
      (2 * n) hm).1 (by
        rw [sum_congr rfl fun i _ => ha' i, sum_congr rfl fun i _ => hf i, h4, hsum])
    exact congrArg ModuleCat.Hom.hom (smulCohomologyMap_eq_id 2 smul_empty_subset hT' T n)
  have h0 : 1 ≤ a 0 := by
    have : Nonempty (MulAction.fixedPoints G X) := hF.to_subtype
    exact Nat.cast_le.1 ((one_le_rankENat_cohomology_zero 2
      (X := MulAction.fixedPoints G X)).trans_eq (ha 0))
  have h1 : 1 ≤ a n := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    have := rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 ((ha n).trans (congrArg Nat.cast h)))
    exact hr (Subsingleton.elim (α := fixedPointsCohomology G X 2 (Fp.{u} 2) ∅ n) _ _)
  have h2 : a 0 + a n ≤ ∑ j ∈ range (2 * n + 1), a j := by
    rw [← sum_pair (f := a) hn.ne]
    exact sum_le_sum_of_subset fun j hj => by
      rcases mem_insert.1 hj with rfl | hj
      · exact mem_range.2 (by omega)
      · exact mem_range.2 (by rw [mem_singleton.1 hj]; omega)
  rw [hsum] at hle
  obtain ⟨k, hk⟩ := heven
  intro i
  refine (ha i).trans (congrArg Nat.cast ?_)
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left rfl, ite_eq_right hn.ne]
    omega
  by_cases hin : i = n
  · subst hin
    rw [ite_eq_right hi0, ite_eq_left rfl]
    omega
  rw [ite_eq_right hi0, ite_eq_right hin]
  by_cases hiN : 2 * n < i
  · exact haN i hiN
  have h3 : a i + (a 0 + a n) ≤ ∑ j ∈ range (2 * n + 1), a j := by
    rw [← sum_pair (f := a) hn.ne, ← sum_insert (by
      rw [mem_insert, mem_singleton]
      exact not_or.2 ⟨hi0, hin⟩)]
    exact sum_le_sum_of_subset fun j hj => by
      rcases mem_insert.1 hj with rfl | hj
      · exact mem_range.2 (by omega)
      rcases mem_insert.1 hj with rfl | hj
      · exact mem_range.2 (by omega)
      · exact mem_range.2 (by rw [mem_singleton.1 hj]; omega)
  omega

/-- **Involutions on duality spaces with odd Euler characteristic** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary VII.7.6, p. 408): let `G = {1, T}` act on the finitistic
space `X`, and let `X` be a Poincaré duality space over `ℤ₂` of formal dimension `N`. If `χ(X)` is
odd, then `N = 2n` is even and there is a class `a ∈ Ȟⁿ(X; ℤ₂)` with `a|F ≠ 0`. -/
theorem exists_restrict_ne_zero_of_odd_eulerChar {N : ℕ}
    (hP : IsPoincareDualityPair (ZMod 2) X ∅ N)
    (hχ : Odd (gradedEulerChar (ZMod 2)
      fun j => (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) j : Type u))) :
    ∃ n, n + n = N ∧ ∃ a : Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) n,
      (cechFixedRestriction G ∅ n).hom a ≠ 0 := by
  have hfin := hP.finite
  have hm := hP.subsingleton
  have hnd : ∀ {i j : ℕ} (h : i + j = N), (cupTwo (X := X) h).Nondegenerate := fun h =>
    pairCup_eq_cupTwo (X := X) h ▸ hP.nondegenerate h
  rw [gradedEulerChar_eq_sum (N + 1) fun j hj => hm j hj] at hχ
  have ho : Odd (∑ j ∈ range (N + 1),
      finrank (ZMod 2) (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) j)) := by
    have h := (ZMod.intCast_eq_one_iff_odd).2 hχ
    rw [intCast_alternating_sum] at h
    exact (ZMod.natCast_eq_one_iff_odd).1 h
  obtain ⟨n, hn, hodd⟩ := exists_odd_middle (fun i hi =>
    (hP.finite_relative_and_finrank_eq (Nat.add_sub_cancel' hi)).2) ho
  refine ⟨n, hn, ?_⟩
  have hinj := injective_pullTwo (X := X) hG T
  by_contra! h0
  refine Nat.not_even_iff_odd.2 hodd (LinearMap.IsAlt.even_finrank_of_injective
    (L := (cupTwo hn).compl₂ (pullTwo X T n)) (fun a => ?_) ?_ hP.finrank_top)
  · by_contra ha
    exact restrict_ne_zero_of_cup_smul_ne_zero smul_empty_subset hG hT isClosed_empty hX hn hm
      (eq_self_of_finrank_eq_one hP.finrank_top (hinj N)) ha (h0 a)
  · refine (injective_iff_map_eq_zero _).2 fun a ha => (hnd hn).1 a fun y => ?_
    rw [← pullTwo_pullTwo hG T n y]
    exact LinearMap.congr_fun ha (pullTwo X T n y)

end Fixed

end TopComb.CechBorel
