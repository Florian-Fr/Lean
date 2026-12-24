module

public import TopComb.CechBorel.InvolutionSquaresPairs
public import TopComb.CechBorel.InvolutionSquaresMaps
public import TopComb.CechBorel.SquaresInvolution

/-!
# Steenrod squares of the fixed set of an involution on a space with two cells

Let `T` be an involution on a finitistic space `X` such that `Ȟ^*(X; ℤ₂)` has the ranks of
`H^*(Sⁿ ∨ Sⁿ⁺ᵏ; ℤ₂)` and the cohomology `Ȟ^*(F; ℤ₂)` of the fixed set `F` has the ranks of
`H^*(S^q ∨ S^{q+r}; ℤ₂)`, where `q ≤ n < q + r ≤ n + k`.

* `CechBorel.sq_fixed_eq_zero_of_lt`: if `r < k`, then `Sqʳ = 0` on `Ȟ^q(F; ℤ₂)`.
* `CechBorel.sq_fixed_eq_zero_iff`: if `r = k`, then `Sqʳ = 0` on `Ȟ^q(F; ℤ₂)` if and only if
  `Sqᵏ = 0` on `Ȟⁿ(X; ℤ₂)`.
* `CechBorel.involution_sphereMap_eq`: let `φ : (Sᵐ⁺ᵏ⁻¹, T_u) → (Sᵐ, T_w)` be equivariant, `u < k`,
  such that `Sqᵏ` is nonzero on the mapping cone of `φ`. Then `u = w`, and `Sqᵏ` is nonzero on the
  mapping cone of the restriction of `φ` to the fixed sets.

These are Exercises VII.11 and VII.7 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 429.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
open scoped Pointwise

namespace TopComb.CechBorel

universe u

attribute [local instance] fixedAction

section Pairs

variable {G : Type} [Group G] (hG : Nat.card G = 2)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] {A : Set X}
  [ContinuousConstSMul G X] [ParacompactSpace X] (hX : Finitistic X) (hA : IsClosed A)
  (hA' : ∀ g : G, g • A ⊆ A) {n k q r : ℕ}
  (hr : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) X A i) =
    if i = n ∨ i = n + k then 1 else 0)
  (hF : ∀ i, Module.rank (ZMod 2)
    (PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) i) =
      if i = q ∨ i = q + r then 1 else 0)
  (h₀ : q ≤ n) (h₁ : n < q + r) (h₂ : q + r ≤ n + k)

omit [ParacompactSpace X] in
include hG hA' in
/-- A class of `Ȟᵐ⁺¹_G(X, A; ℤ₂)` that is zero on the fibre is the product of the generator of
`H^*(BG; ℤ₂)` with a class of degree `m`. -/
theorem exists_eq_wAct_of_toCech_eq_zero (W : ClassifyingGenerators.{u} 2 G) {m : ℕ}
    {z : HG 2 G A (m + 1)} (hz : (toCech (G := G) A (Fp.{u} 2) (m + 1)).hom z = 0) :
    ∃ y : HG 2 G A m, z = wAct W (m + 1) m y := by
  obtain ⟨g, hg, h0⟩ := exists_generator_two.{u} hG
  obtain ⟨y, rfl⟩ := (exact_gysin_two 2 hG g hg A rfl m hA' z).1 hz
  refine ⟨y, ?_⟩
  rw [wAct_eq W (Nat.add_comm 1 m), ← sigmaClass_eq hG h0, sigmaClass_eq hG (W.ne_zero 1)]

include hG hX hA hA' hr hF h₀ h₁ h₂ in
/-- **Total nonhomology and the restriction of the lower class** in the situation of this file: the
pair `(X, A)` is totally nonhomologous to zero, and a class `α ∈ Ȟⁿ_G(X, A; ℤ₂)` that lifts the
generator of degree `n` restricts to `t^{n - q} x` with `0 ≠ x ∈ Ȟ^q(F, A ∩ F; ℤ₂)`. -/
theorem exists_lower_class (W : ClassifyingGenerators.{u} 2 G) :
    TotallyNonhomologous (G := G) 2 A ∧ ∃ α : HG 2 G A n,
      (toCech (G := G) A (Fp.{u} 2) n).hom α ≠ 0 ∧ fixedCoord W hG q n α ≠ 0 ∧
        ∀ l, l ≠ q → fixedCoord W hG l n α = 0 := by
  have hz : ∀ i, ¬(i = n ∨ i = n + k) → Subsingleton (PairGroup (ZMod 2) X A i) := fun i hi =>
    rank_zero_iff.1 ((hr i).trans (ite_eq_right hi))
  have hzF : ∀ i, ¬(i = q ∨ i = q + r) → Subsingleton (PairGroup (ZMod 2)
      (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) i) := fun i hi =>
    rank_zero_iff.1 ((hF i).trans (ite_eq_right hi))
  have e1 : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) X A i) =
      if i = n ∨ i = n + k then 1 else 0 :=
    fun i => by simp [finrank, hr i, apply_ite Cardinal.toNat]
  have e2 : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X)
      (Subtype.val ⁻¹' A) i) = if i = q ∨ i = q + r then 1 else 0 :=
    fun i => by simp [finrank, hF i, apply_ite Cardinal.toNat]
  have : ∀ i, FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) X A i) := fun i =>
    Module.rank_lt_aleph0_iff.1 (by
      rw [hr i]
      split_ifs
      exacts [Cardinal.one_lt_aleph0, Cardinal.aleph0_pos])
  have hcard : ∀ a b, a < b → b < n + k + 1 →
      Finset.card ((Finset.range (n + k + 1)).filter fun i => i = a ∨ i = b) = 2 := by
    intro a b hab hb
    rw [show ((Finset.range (n + k + 1)).filter fun i => i = a ∨ i = b) = {a, b} from ?_,
      Finset.card_pair hab.ne]
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hN : ∀ i > n + k, Subsingleton (PairGroup (ZMod 2) X A i) := fun i hi => hz i (by omega)
  have hT : TotallyNonhomologous (G := G) 2 A :=
    (sum_finrank_fixed_eq_iff 2 hG A hA hA' hX (n + k) hN).1 (by
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones,
        hcard q (q + r) (by omega) (by omega), hcard n (n + k) (by omega) (by omega)])
  obtain ⟨a, ha⟩ : ∃ a : PairGroup (ZMod 2) X A n, a ≠ 0 := by
    have : Nontrivial (PairGroup (ZMod 2) X A n) :=
      rank_pos_iff_nontrivial.1 ((hr n).trans (ite_eq_left (Or.inl rfl)) ▸ zero_lt_one)
    exact exists_ne 0
  obtain ⟨α, rfl⟩ := hT n a
  have h0 : ∀ l, l ≠ q → fixedCoord W hG l n α = 0 := fun l hl => by
    by_cases hlr : l = q + r
    · exact fixedCoord_of_lt W hG (hlr ▸ h₁) α
    · have := hzF l (by tauto)
      exact Subsingleton.elim _ _
  refine ⟨hT, α, ha, fun hq => ha ?_, h0⟩
  have e := ext_fixedCoord W hG hX hA hA' hN hT (z := α) (z' := 0) fun l => by
    rw [map_zero]
    by_cases hl : l = q
    · rw [hl, hq]
    · exact h0 l hl
  rw [e, map_zero]

include hG hX hA hA' hr hF h₀ h₁ h₂ in
/-- **Squares below the difference of the degrees** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.11, p. 429, for pairs): if `q ≤ n < q + r ≤ n + k` and `r < k`, then `Sqʳ` is
zero on `Ȟ^q(F, A ∩ F; ℤ₂)`. -/
theorem sq_fixed_pair_eq_zero_of_lt (hrk : r < k) :
    Cech.sq (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) r q (q + r)
      (Nat.add_comm r q) = 0 := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨hT, α, ha, hq, h0⟩ := exists_lower_class hG hX hA hA' hr hF h₀ h₁ h₂ W
  have hrn := (hr n).trans (ite_eq_left (Or.inl rfl))
  have hrq := (hF q).trans (ite_eq_left (Or.inl rfl))
  obtain ⟨c, hc⟩ := exists_eq_smul_wAct hG W hA' hT (N := n + k) (α := α)
    (exists_smul_of_rank_one hrn ha) (fun i hi hin => rank_zero_iff.1 ((hr i).trans
      (ite_eq_right (by omega)))) (by omega : n + r < n + k)
      ((sq Set.univ A r n (n + r) (Nat.add_comm r n)).hom α)
  have h3 := (fixedCoord_sq_of_two W hG (by omega : 0 < r) (α := α) (fun l hl _ => h0 l hl) r).2
  rw [hc, map_smul, fixedCoord_wAct W hG (Nat.le_add_right n r), h0 _ (by omega), smul_zero,
    smul_zero, zero_add, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    one_smul] at h3
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨d, rfl⟩ := exists_smul_of_rank_one hrq hq x
  exact (map_smul _ _ _).trans ((congrArg (d • ·) h3.symm).trans (smul_zero d))

include hG hX hA hA' hr hF h₀ h₁ h₂ in
/-- **Squares in the difference of the degrees** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.11, p. 429, for pairs): if `q ≤ n < q + r ≤ n + k` and `r = k`, then `Sqᵏ` is
zero on `Ȟ^q(F, A ∩ F; ℤ₂)` if and only if it is zero on `Ȟⁿ(X, A; ℤ₂)`. -/
theorem sq_fixed_pair_eq_zero_iff (hrk : r = k) :
    Cech.sq (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) r q (q + r)
      (Nat.add_comm r q) = 0 ↔ Cech.sq A k n (n + k) (Nat.add_comm k n) = 0 := by
  subst hrk
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨hT, α, ha, hq, h0⟩ := exists_lower_class hG hX hA hA' hr hF h₀ h₁ h₂ W
  have hr0 : 0 < r := by omega
  have hrn := (hr n).trans (ite_eq_left (Or.inl rfl))
  have hrq := (hF q).trans (ite_eq_left (Or.inl rfl))
  have hco := fixedCoord_sq_of_two W hG hr0 (α := α) (fun l hl _ => h0 l hl) r
  rw [h0 (q + r) (by omega), smul_zero, zero_add, ite_eq_left le_rfl, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, one_smul] at hco
  have h4 := toCech_sq_apply (A := A) r n (n + r) (Nat.add_comm r n) α
  constructor
  · intro hS
    have e : (sq Set.univ A r n (n + r) (Nat.add_comm r n)).hom α =
        ((n - q).choose r : ZMod 2) • wAct W (n + r) n α := by
      refine ext_fixedCoord W hG hX hA hA' (N := n + r) (fun i hi => rank_zero_iff.1 ((hr i).trans
        (ite_eq_right (by omega)))) hT fun l => ?_
      rw [map_smul, fixedCoord_wAct W hG (Nat.le_add_right n r)]
      by_cases hlq : l = q
      · subst hlq
        exact hco.1
      · rw [h0 l hlq, smul_zero]
        by_cases hlr : l = q + r
        · subst hlr
          rw [hco.2, hS]
          rfl
        · have : Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X)
              (Subtype.val ⁻¹' A) l) := rank_zero_iff.1 ((hF l).trans (ite_eq_right (by tauto)))
          exact Subsingleton.elim _ _
    rw [e, map_smul, toCech_wAct W hG hA' (by omega), smul_zero] at h4
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨d, rfl⟩ := exists_smul_of_rank_one hrn ha x
    exact (map_smul _ _ _).trans ((congrArg (d • ·) h4.symm).trans (smul_zero d))
  · intro hS
    obtain ⟨m, hm⟩ : ∃ m, n + r = m + 1 := ⟨n + r - 1, by omega⟩
    rw [hS] at h4
    have key : ∀ {N : ℕ} (hN : N = m + 1) (z : HG 2 G A N),
        (toCech (G := G) A (Fp.{u} 2) N).hom z = 0 → fixedCoord W hG (q + r) N z = 0 := by
      rintro N rfl z hz
      obtain ⟨y, rfl⟩ := exists_eq_wAct_of_toCech_eq_zero hG hA' W hz
      obtain ⟨c, rfl⟩ := exists_eq_smul_wAct hG W hA' hT (N := n + r) (α := α)
        (exists_smul_of_rank_one hrn ha) (fun i hi hin => rank_zero_iff.1 ((hr i).trans
          (ite_eq_right (by omega)))) (by omega : m < n + r) y
      rw [fixedCoord_wAct W hG (Nat.le_succ m), map_smul, fixedCoord_wAct W hG (by omega),
        h0 _ (by omega), smul_zero]
    have h5 := hco.2.symm.trans (key hm _ h4)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨d, rfl⟩ := exists_smul_of_rank_one hrq hq x
    exact (map_smul _ _ _).trans ((congrArg (d • ·) h5).trans (smul_zero d))

end Pairs

section Absolute

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- **The ranks of the cohomology relative to a point**: the rank in degree zero drops by one. -/
theorem rank_pair_singleton (y : Y) {d : ℕ → ℕ}
    (h : ∀ i, rankENat (ZMod 2) (CohomologyGroup (ZMod 2) Y i) =
      (((if i = 0 then 1 else 0) + d i : ℕ) : ℕ∞)) (i : ℕ) :
    Module.rank (ZMod 2) (PairGroup (ZMod 2) Y {y} i) = d i := by
  have hfd : ∀ i, FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2) Y i) := fun i =>
    finiteDimensional_of_rankENat_lt_top ((h i).trans_lt (ENat.natCast_lt_top _))
  have hd : ∀ i, finrank (ZMod 2) (CohomologyGroup (ZMod 2) Y i) = (if i = 0 then 1 else 0) + d i :=
    fun i => Nat.cast_injective (R := ℕ∞) (rankENat_eq_finrank.symm.trans (h i))
  let j := (cohomologyMapOfSubset PUnit.{1} .rel (Set.empty_subset ({y} : Set Y))
    (fieldCoeff.{0, u} (ZMod 2)) i).hom
  have hj : Function.Injective j := injective_ofSubset_singleton _ y i
  have : FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) Y {y} i) :=
    Module.Finite.of_injective (N := CohomologyGroup (ZMod 2) Y i) j hj
  rw [← Module.finrank_eq_rank, Nat.cast_inj]
  have h1 : finrank (ZMod 2) (LinearMap.range j) =
      finrank (ZMod 2) (PairGroup (ZMod 2) Y {y} i) := LinearMap.finrank_range_of_inj hj
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · let ρ := (cohomologyRestriction ({y} : Set Y) (fieldCoeff.{0, u} (ZMod 2)) 0).hom
    have hρ : Function.Surjective ρ := surjective_cohomologyRestriction_singleton _ y 0
    have hex : LinearMap.ker ρ = LinearMap.range j :=
      LinearMap.exact_iff.1 (exact_closedPair₁ ({y} : Set Y) _ 0 isClosed_singleton)
    have h2 := ρ.finrank_range_add_finrank_ker
    have h3 : finrank (ZMod 2) (CohomologyGroup (ZMod 2) ({y} : Set Y) 0) = 1 :=
      finrank_zero_eq_one_of_connectedSpace
    have h4 := hd 0
    rw [LinearMap.range_eq_top.2 hρ, finrank_top, hex] at h2
    rw [ite_eq_left rfl] at h4
    have h5 : finrank (ZMod 2) (CohomologyGroup (ZMod 2) ({y} : Set Y) 0) +
        finrank (ZMod 2) (LinearMap.range j) =
          finrank (ZMod 2) (CohomologyGroup (ZMod 2) Y 0) := h2
    omega
  · have h2 := LinearMap.range_eq_top.2
      (surjective_ofSubset_singleton (fieldCoeff.{0, u} (ZMod 2)) y hi)
    have h3 : finrank (ZMod 2) (LinearMap.range j) =
        finrank (ZMod 2) (CohomologyGroup (ZMod 2) Y i) := by
      rw [show LinearMap.range j = ⊤ from h2, finrank_top]
    have h4 := hd i
    rw [ite_eq_right hi.ne'] at h4
    omega

/-- **Squares relative to a point**: for `k > 0`, `Sqᵏ` is zero on `Ȟⁿ(Y; ℤ₂)` if and only if it is
zero on `Ȟⁿ(Y, y; ℤ₂)`. -/
theorem sq_singleton_eq_zero_iff (y : Y) {k n m : ℕ} (hk : 0 < k) (h : k + n = m) :
    Cech.sq ({y} : Set Y) k n m h = 0 ↔ Cech.sq (∅ : Set Y) k n m h = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true (Cech.sq_eq_zero h hk) (Cech.sq_eq_zero h hk)
  refine (not_iff_not.1 (sq_ne_zero_iff_of_bijective continuous_id (Set.empty_subset _) h
    fun j hj => ?_)).symm
  rw [show Cech.cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, u} (ZMod 2)) j continuous_id
    (fun _ _ => rfl) (Set.empty_subset (id ⁻¹' ({y} : Set Y))) = _ from
      Cech.cohomologyMap_id_eq_ofSubset _ ({y} : Set Y) j]
  exact ⟨injective_ofSubset_singleton _ y j, surjective_ofSubset_singleton _ y (by omega)⟩

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X] (hX : Finitistic X) {n k q r : ℕ}
  (hr : ∀ i, rankENat (ZMod 2) (CohomologyGroup (ZMod 2) X i) =
    (((if i = 0 then 1 else 0) + ((if i = n then 1 else 0) + if i = n + k then 1 else 0) : ℕ) :
      ℕ∞))
  (hF : ∀ i, rankENat (ZMod 2) (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) i) =
    (((if i = 0 then 1 else 0) + ((if i = q then 1 else 0) + if i = q + r then 1 else 0) : ℕ) :
      ℕ∞))
  (h₀ : q ≤ n) (h₁ : n < q + r) (h₂ : q + r ≤ n + k)

omit [ContinuousConstSMul G X] [ParacompactSpace X] in
include hr hF h₀ h₁ h₂ in
/-- The ranks relative to a fixed point, which exists. -/
theorem exists_fixed_pair_ranks : ∃ x : MulAction.fixedPoints G X,
    (∀ g : G, g • ({x.1} : Set X) ⊆ {x.1}) ∧
    (Subtype.val ⁻¹' {x.1} : Set (MulAction.fixedPoints G X)) = {x} ∧
    (∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) X {x.1} i) =
      if i = n ∨ i = n + k then 1 else 0) ∧
    ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X) {x} i) =
      if i = q ∨ i = q + r then 1 else 0 := by
  obtain ⟨x⟩ : Nonempty (MulAction.fixedPoints G X) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := (hF 0).symm.trans
      (rankENat_cohomology_of_isEmpty 2 (X := MulAction.fixedPoints G X) ∅ 0)
    rw [ite_eq_left rfl] at h1
    have h2 := Nat.cast_injective (R := ℕ∞) (h1.trans Nat.cast_zero.symm)
    omega
  have key : ∀ (a b i : ℕ), a < b →
      (((if i = a then 1 else 0) + if i = b then 1 else 0 : ℕ) : Cardinal.{u}) =
        if i = a ∨ i = b then 1 else 0 := fun a b i hab => by
    split_ifs <;> first | omega | simp
  refine ⟨x, fun g => ?_, Set.ext fun y => Subtype.ext_iff.symm, fun i => ?_, fun i => ?_⟩
  · rw [Set.smul_set_singleton, x.2 g]
  · exact (rank_pair_singleton x.1 hr i).trans (key _ _ _ (by omega))
  · exact (rank_pair_singleton x hF i).trans (key _ _ _ (by omega))

include hG hX hr hF h₀ h₁ h₂

/-- **Squares below the difference of the degrees** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.11, p. 429): let `Ȟ^*(X; ℤ₂)` have the ranks of `H^*(Sⁿ ∨ Sⁿ⁺ᵏ; ℤ₂)` and let
`Ȟ^*(F; ℤ₂)` have the ranks of `H^*(S^q ∨ S^{q+r}; ℤ₂)`, `q ≤ n < q + r ≤ n + k`. If `r < k`, then
`Sqʳ` is zero on `Ȟ^q(F; ℤ₂)`. -/
theorem sq_fixed_eq_zero_of_lt (hrk : r < k) : Cech.sq (∅ : Set (MulAction.fixedPoints G X)) r q
    (q + r) (Nat.add_comm r q) = 0 := by
  obtain ⟨x, hx, hx', h3, h4⟩ := exists_fixed_pair_ranks hr hF h₀ h₁ h₂
  rw [← hx'] at h4
  have h := sq_fixed_pair_eq_zero_of_lt hG hX isClosed_singleton hx h3 h4 h₀ h₁ h₂ hrk
  rw [hx'] at h
  exact (sq_singleton_eq_zero_iff x (by omega) _).1 h

/-- **Squares in the difference of the degrees** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.11, p. 429): in the situation of `CechBorel.sq_fixed_eq_zero_of_lt` with
`r = k` in the place of `r < k`, `Sqʳ` is zero on `Ȟ^q(F; ℤ₂)` if and only if `Sqᵏ` is zero on
`Ȟⁿ(X; ℤ₂)`. -/
theorem sq_fixed_eq_zero_iff (hrk : r = k) : Cech.sq (∅ : Set (MulAction.fixedPoints G X)) r q
    (q + r) (Nat.add_comm r q) = 0 ↔ Cech.sq (∅ : Set X) k n (n + k) (Nat.add_comm k n) = 0 := by
  obtain ⟨x, hx, hx', h3, h4⟩ := exists_fixed_pair_ranks hr hF h₀ h₁ h₂
  rw [← hx'] at h4
  have h := sq_fixed_pair_eq_zero_iff hG hX isClosed_singleton hx h3 h4 h₀ h₁ h₂ hrk
  rw [hx'] at h
  rw [← sq_singleton_eq_zero_iff x (by omega), h, sq_singleton_eq_zero_iff x.1 (by omega)]

end Absolute

section Maps

open Set

variable {m k u w : ℕ}

/-- The ranks of a mapping cylinder relative to its source, for a map `Sᵖ⁺ᵏ⁻¹ → Sᵖ`, `k > 0`, if
their sum in the degrees up to `N` is at least two. -/
theorem rank_cylinder_of_two_le {p N : ℕ} (hk : 0 < k)
    (f : C(UnitSphere (p + k), UnitSphere (p + 1)))
    (h : 2 ≤ ∑ i ∈ Finset.range (N + 1),
      finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) i)) (i : ℕ) :
    Module.rank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) i) =
      if i = p ∨ i = p + k then 1 else 0 := by
  have hb := finrank_cylinder_le f (Homeomorph.refl _) (Homeomorph.refl _)
  have := fun i => (hb i).1
  have hle : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) i) ≤
      if i = p ∨ i = p + k then 1 else 0 := fun i => (hb i).2.trans (by split_ifs <;> omega)
  have hsum : ∀ s : Finset ℕ, ∑ i ∈ s, (if i = p ∨ i = p + k then 1 else 0) ≤ 2 := fun s => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.card_eq_sum_ones]
    refine (Finset.card_le_card (t := {p, p + k}) fun i hi => ?_).trans Finset.card_le_two
    simpa using (Finset.mem_filter.1 hi).2
  rw [← Module.finrank_eq_rank]
  have h1 : finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) i) =
      if i = p ∨ i = p + k then 1 else 0 := by
    refine le_antisymm (hle i) ?_
    by_contra hlt
    have h2 := Finset.sum_le_sum_of_subset (f := fun i => finrank (ZMod 2) (PairGroup (ZMod 2)
      (MappingCylinder f) (range (incl f)) i)) (Finset.subset_insert i (Finset.range (N + 1)))
    have h3 := Finset.sum_lt_sum (s := insert i (Finset.range (N + 1))) (fun j _ => hle j)
      ⟨i, Finset.mem_insert_self _ _, not_le.1 hlt⟩
    have h4 := hsum (insert i (Finset.range (N + 1)))
    omega
  rw [h1]
  split_ifs
  · exact Nat.cast_one
  · exact Nat.cast_zero

/-- **The mapping cylinder of an equivariant map between spheres whose fixed point sets have the
same codimension**: let `φ : Sᵐ⁺ᵏ⁻¹ → Sᵐ` be equivariant with the restriction `ψ : Sᵈ⁺ᵏ⁻¹ → Sᵈ` to
the fixed point sets, `d ≤ m < d + k`. If `Sqᵏ` is nonzero on `Ȟᵐ(M_φ, Sᵐ⁺ᵏ⁻¹; ℤ₂)`, then it is
nonzero on `Ȟᵈ(M_ψ, Sᵈ⁺ᵏ⁻¹; ℤ₂)`. -/
theorem involution_cylinder_pair_eq {G : Type} [Group G] (hG : Nat.card G = 2) {d : ℕ}
    [MulAction G (UnitSphere (m + k))] [MulAction G (UnitSphere (m + 1))]
    [ContinuousConstSMul G (UnitSphere (m + k))] [ContinuousConstSMul G (UnitSphere (m + 1))]
    (Φ : EquivariantMap G (UnitSphere (m + k)) (UnitSphere (m + 1)))
    (ψ : C(UnitSphere (d + k), UnitSphere (d + 1)))
    {a : C(UnitSphere (d + k), UnitSphere (m + k))} {b : C(UnitSphere (d + 1), UnitSphere (m + 1))}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ha' : range a = MulAction.fixedPoints G (UnitSphere (m + k)))
    (hb' : range b = MulAction.fixedPoints G (UnitSphere (m + 1)))
    (h : ∀ x, Φ.toContinuousMap (a x) = b (ψ x)) (hk : 0 < k) (hdm : d ≤ m) (hmd : m < d + k)
    (hSq : Cech.sq (range (incl Φ.toContinuousMap)) k m (m + k) (Nat.add_comm k m) ≠ 0) :
    Cech.sq (range (incl ψ)) k d (d + k) (Nat.add_comm k d) ≠ 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : CompactSpace (MappingCylinder Φ.toContinuousMap) := MappingCylinder.compactSpace _
  have hX : Finitistic (MappingCylinder Φ.toContinuousMap) := finitistic_of_compactSpace
  have hA : IsClosed (range (incl Φ.toContinuousMap)) := isClosedEmbedding_incl.isClosed_range
  have hA' := smul_range_incl_subset Φ
  -- the ranks of the pair `(M_φ, S)`
  obtain ⟨x, hx⟩ : ∃ x, (Cech.sq (range (incl Φ.toContinuousMap)) k m (m + k)
      (Nat.add_comm k m)).hom x ≠ 0 := by
    by_contra hcon
    refine hSq (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact not_not.1 fun h0 => hcon ⟨x, h0⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (map_zero _)
  have hfd := fun i =>
    (finrank_cylinder_le Φ.toContinuousMap (Homeomorph.refl _) (Homeomorph.refl _) i).1
  have hp : ∀ {i : ℕ} (z : PairGroup (ZMod 2) (MappingCylinder Φ.toContinuousMap)
      (range (incl Φ.toContinuousMap)) i), z ≠ 0 →
      1 ≤ finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder Φ.toContinuousMap)
        (range (incl Φ.toContinuousMap)) i) :=
    fun z hz =>
      have : Nontrivial _ := ⟨⟨z, 0, hz⟩⟩
      Module.finrank_pos
  have hrk := rank_cylinder_of_two_le (N := m + k) hk Φ.toContinuousMap (by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := {m, m + k}) fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_range.2 (by omega))
    rw [Finset.sum_pair (by omega)]
    exact Nat.add_le_add (hp x hx0) (hp _ hx))
  -- the ranks of the pair of the fixed sets
  let H := fixedCylinderHomeomorph Φ ψ ha hb
    ha' hb' h
  have hH := fixedCylinderHomeomorph_preimage Φ ψ ha
    hb ha' hb' h
  let ε := fun i =>
    (cohomologyIsoOfHomeomorph .rel (fieldCoeff.{0, 0} (ZMod 2)) i H hH).toLinearEquiv
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} 2 hG
  obtain ⟨hT, -⟩ := exists_square_lift hG hX hA hA' hrk hSq W
  have hsum := (sum_finrank_fixed_eq_iff 2 hG _ hA hA' hX (m + k) (fun i hi =>
    rank_zero_iff.1 ((hrk i).trans (ite_eq_right (by omega))))).2 hT
  have hF : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2)
      (MulAction.fixedPoints G (MappingCylinder Φ.toContinuousMap))
        (Subtype.val ⁻¹' range (incl Φ.toContinuousMap)) i) =
          if i = d ∨ i = d + k then 1 else 0 := fun i => by
    refine (ε i).rank_eq.trans (rank_cylinder_of_two_le (N := m + k) hk ψ ?_ i)
    refine le_of_le_of_eq ?_ ((Finset.sum_congr rfl fun i _ => (ε i).finrank_eq).symm.trans
      hsum).symm
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := {m, m + k}) fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_range.2 (by omega))
    rw [Finset.sum_pair (by omega)]
    exact Nat.add_le_add (hp x hx0) (hp _ hx)
  intro h0
  refine hSq ((sq_fixed_pair_eq_zero_iff hG hX hA hA' hrk hF hdm hmd
    (Nat.add_le_add_right hdm k) rfl).1 (ModuleCat.hom_ext (LinearMap.ext fun z => ?_)))
  refine (ε (d + k)).injective ((Cech.cohomologyMap_sq H.continuous hH.ge k d (d + k)
    (Nat.add_comm k d) z).trans ?_)
  rw [h0]
  exact (map_zero (ε (d + k))).symm

/-- **Equivariant maps between spheres with few signs** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.7, p. 429): let `φ : (Sᵐ⁺ᵏ⁻¹, T_u) → (Sᵐ, T_w)` be equivariant,
`u < k`, such that `Sqᵏ` is nonzero on `Ȟᵐ` of the mapping cone of `φ`. Then `u = w ≤ m`, and `Sqᵏ`
is nonzero on `Ȟᵈ`, `d = m - w`, of the mapping cone of the restriction `ψ : Sᵈ⁺ᵏ⁻¹ → Sᵈ` of `φ` to
the fixed point sets. -/
theorem involution_sphereMap_eq (hu : u < k) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + k), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) k m (m + k) (Nat.add_comm k m) ≠ 0) :
    u = w ∧ ∃ (d : ℕ) (hu' : u + (d + k) = m + k) (hw' : w + (d + 1) = m + 1)
      (ψ : C(UnitSphere (d + k), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) k d (d + k) (Nat.add_comm k d) ≠ 0 := by
  have hk : 0 < k := by omega
  let _ := involutionAction _ (flipSphere_involutive (N := m + k) u)
  let _ := involutionAction _ (flipSphere_involutive (N := m + 1) w)
  have := continuousConstSMul_involutionAction _ (flipSphere_involutive (N := m + k) u)
    (continuous_flipSphere u)
  have := continuousConstSMul_involutionAction _ (flipSphere_involutive (N := m + 1) w)
    (continuous_flipSphere w)
  let Φ : EquivariantMap ℤˣ (UnitSphere (m + k)) (UnitSphere (m + 1)) := ⟨φ, fun g x => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact (congrArg φ (one_smul ℤˣ x)).trans (one_smul ℤˣ (φ x)).symm
    · exact (congrArg φ (involutionAction_neg_one_smul _ _ x)).trans ((hφ x).trans
        (involutionAction_neg_one_smul _ (flipSphere_involutive w) (φ x)).symm)⟩
  have hSq' := (sq_mapCone_ne_zero_iff φ hk _).1 hSq
  obtain ⟨ψ₀, hψ₀⟩ := exists_fixed_restriction (u := u) (e := m + k - u) (by omega)
    (Nat.add_sub_of_le hw) φ hφ
  have huw : u = w := by
    by_contra h
    have := (involution_sphereMap hk _ _ φ hφ hSq ψ₀ hψ₀).2 h
    omega
  obtain ⟨d, hd⟩ : ∃ d, w + (d + 1) = m + 1 := by
    obtain ⟨p, hp, -⟩ := involution_cylinder_pair nat_card_units_int Φ ψ₀
      (fixedInclusion_injective _) (fixedInclusion_injective _)
      (Set.ext fun x => (mem_range_fixedInclusion _).trans
        (mem_fixedPoints_involutionAction _ (flipSphere_involutive u)).symm)
      (Set.ext fun x => (mem_range_fixedInclusion _).trans
        (mem_fixedPoints_involutionAction _ (flipSphere_involutive w)).symm)
      hψ₀ hk (Homeomorph.refl _) (Homeomorph.refl _) (Homeomorph.refl _) (Homeomorph.refl _) hSq'
    exact ⟨p, by omega⟩
  subst huw
  have hu' : u + (d + k) = m + k := by omega
  obtain ⟨ψ, hψ⟩ := exists_fixed_restriction hu' hd φ hφ
  refine ⟨rfl, d, hu', hd, ψ, hψ, (sq_mapCone_ne_zero_iff ψ hk _).2 ?_⟩
  have hf₁ : range (fixedInclusion hu') = MulAction.fixedPoints ℤˣ (UnitSphere (m + k)) :=
    Set.ext fun x => (mem_range_fixedInclusion _).trans
      (mem_fixedPoints_involutionAction _ (flipSphere_involutive u)).symm
  have hf₂ : range (fixedInclusion hd) = MulAction.fixedPoints ℤˣ (UnitSphere (m + 1)) :=
    Set.ext fun x => (mem_range_fixedInclusion _).trans
      (mem_fixedPoints_involutionAction _ (flipSphere_involutive u)).symm
  exact involution_cylinder_pair_eq nat_card_units_int Φ ψ (fixedInclusion_injective hu')
    (fixedInclusion_injective hd) hf₁ hf₂ hψ hk (by omega) (by omega) hSq'

end Maps

end TopComb.CechBorel
