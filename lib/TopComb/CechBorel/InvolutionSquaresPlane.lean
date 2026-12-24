module

public import TopComb.CechBorel.InvolutionSquaresProducts

/-!
# Involutions on products of spheres with fixed point set a point and `P²(q)`

Let the group `G` of order two act on a finitistic space `X` with the mod 2 cohomology ring of
`Sⁿ × Sᵐ`, `n ≤ m`, and let the fixed point set `F` be the union of an open and closed subset `D`
with the mod 2 cohomology ring of `P²(q)` and of an acyclic set. Then
(`CechBorel.involution_projectivePlane`) `1 ≤ q < n` and `2 q ≤ m`, and if `n < 2 q` and `Sq^q` is
zero on `Ȟⁿ(X; ℤ₂)`, then `m < n + q`.

This is the part of the proof of Theorem VII.8.3 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 414, which uses the cohomology of the Borel
construction. Lifts `α`, `β` of the generators of degree `n` and `m` restrict to `D`, for `t = 1`,
such that `1, α, β` are linearly independent in `Ȟ^*(D; ℤ₂)`, and `Sq^q` is computed by the Cartan
formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

universe u

namespace TopComb

/-! ### Cohomology projective planes -/

namespace Cech

variable {Z : Type u} [TopologicalSpace Z] {q : ℕ}

/-- The degree of the generator of a mod 2 cohomology projective space of length at least two is
positive, because classes of degree zero are idempotent. -/
theorem IsCohomologyProjectiveSpace.degree_pos {l : ℕ} (hl : 1 ≤ l)
    (hP : IsCohomologyProjectiveSpace (ZMod 2) Z l q) : 1 ≤ q := by
  by_contra hq
  obtain rfl : q = 0 := by omega
  obtain ⟨a, ha⟩ := hP
  set b := DirectSum.of (CohomologyGroup (ZMod 2) Z) 0 a with hb
  have e : b * b = b :=
    ((cechSquares Z).sq_self 0 a).symm.trans ((cechSquares Z).sq_zero 0 a)
  have hp : ∀ j : ℕ, b ^ (j + 1) = b := fun j => by
    induction j with
    | zero => exact pow_one b
    | succ j ih => rw [pow_succ, ih, e]
  have h0 : b = 0 := (hp l).symm.trans ha.pow_eq_zero
  have h1 := ha.bijective.1 (a₁ := Pi.single ⟨1, by omega⟩ 1) (a₂ := 0) (by
    dsimp only
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (l + 1)) (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, zero_smul]) fun h => absurd (Finset.mem_univ _) h, pow_one, h0,
      smul_zero]
    simp)
  exact one_ne_zero (α := ZMod 2) (by simpa using congrFun h1 ⟨1, by omega⟩)

/-- The dimensions of the cohomology groups of a cohomology projective plane `P²(q)`. -/
theorem IsCohomologyProjectiveSpace.finrank_plane
    (hP : IsCohomologyProjectiveSpace (ZMod 2) Z 2 q) (i : ℕ) :
    FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) Z ∅ i) ∧
      finrank (ZMod 2) (PairGroup (ZMod 2) Z ∅ i) =
        ((if i = 0 then 1 else 0) + if i = q then 1 else 0) + if i = 2 * q then 1 else 0 := by
  have hq := hP.degree_pos (by norm_num)
  obtain ⟨a, hb⟩ := (isTruncatedPolynomial_iff hq).1 hP
  obtain ⟨hf, e⟩ := finrank_of_homogeneous_basis (d := fun j : Fin (2 + 1) => (j : ℕ) * q)
    (fun j => degreePart_pow_same (R := ZMod 2) a j) hb i
  refine ⟨hf, e.trans ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, eq_comm (b := i)]

/-- The total rank of a cohomology projective plane is three. -/
theorem IsCohomologyProjectiveSpace.totalRank_plane
    (hP : IsCohomologyProjectiveSpace (ZMod 2) Z 2 q) {N : ℕ} (hN : 2 * q ≤ N) :
    totalRank (ZMod 2) Z N = 3 := by
  rw [totalRank, Finset.range_eq_Ico, Finset.sum_congr rfl fun i _ => (hP.finrank_plane i).2,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite,
    ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

/-- **The classes of a cohomology projective plane**: there is a class `u` of degree `q` such that
`1, u, u²` is a basis of the cohomology ring, and the component of degree `2 q` of
`p₀ + p₁ u + p₂ u²` is zero if and only if `p₂ = 0`. -/
theorem IsCohomologyProjectiveSpace.exists_plane_basis
    (hP : IsCohomologyProjectiveSpace (ZMod 2) Z 2 q) : ∃ u : CohomologyGroup (ZMod 2) Z q,
      (∀ y : CohomologyRing (ZMod 2) Z, ∃ p₀ p₁ p₂ : ZMod 2, y = p₀ • 1 +
        p₁ • DirectSum.of (CohomologyGroup (ZMod 2) Z) q u + p₂ • (DirectSum.of _ q u *
          DirectSum.of _ q u) ∧ y q = p₁ • u ∧ (y (q + q) = 0 → p₂ = 0)) ∧
      ∀ p₀ p₁ p₂ : ZMod 2, p₀ • 1 + p₁ • DirectSum.of (CohomologyGroup (ZMod 2) Z) q u +
        p₂ • (DirectSum.of _ q u * DirectSum.of _ q u) = 0 → p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  have hq := hP.degree_pos (by norm_num)
  obtain ⟨u, hb⟩ := (isTruncatedPolynomial_iff hq).1 hP
  have hsum : ∀ c : Fin (2 + 1) → ZMod 2,
      ∑ j, c j • DirectSum.of (CohomologyGroup (ZMod 2) Z) q u ^ (j : ℕ) = c 0 • 1 +
        c 1 • DirectSum.of (CohomologyGroup (ZMod 2) Z) q u + c 2 • (DirectSum.of _ q u *
          DirectSum.of _ q u) := fun c => by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two]
  have hind : ∀ p₀ p₁ p₂ : ZMod 2, p₀ • 1 + p₁ • DirectSum.of (CohomologyGroup (ZMod 2) Z) q u +
        p₂ • (DirectSum.of _ q u * DirectSum.of _ q u) = 0 → p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
    intro p₀ p₁ p₂ h
    have e := hb.1 (a₁ := ![p₀, p₁, p₂]) (a₂ := 0) (by
      dsimp only
      rw [hsum, hsum]
      simpa using h)
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
  refine ⟨u, fun y => ?_, hind⟩
  obtain ⟨c, hc⟩ := hb.2 y
  dsimp only at hc
  rw [hsum] at hc
  have e : ∀ l, y l = c 0 • DirectSum.of (CohomologyGroup (ZMod 2) Z) 0 (one PUnit.{1} Z (ZMod 2)) l
      + c 1 • DirectSum.of (CohomologyGroup (ZMod 2) Z) q u l +
        c 2 • DirectSum.of (CohomologyGroup (ZMod 2) Z) (q + q) (ringCup rfl u u) l := fun l => by
    rw [← hc, of_mul_of_eq rfl u u]
    rfl
  refine ⟨c 0, c 1, c 2, hc.symm, ?_, fun h0 => ?_⟩
  · rw [e, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by omega),
      DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero, smul_zero, zero_add, add_zero]
  · rw [e, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by omega),
      DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero, smul_zero, zero_add, zero_add] at h0
    refine (hind 0 0 (c 2) ?_).2.2
    rw [zero_smul, zero_smul, zero_add, zero_add, of_mul_of_eq rfl u u]
    exact (map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Z) (q + q)) _ _).symm.trans
      ((congrArg _ h0).trans (map_zero _))

/-- The square `Sq^q` on a class of degree `q` of a subspace is the square of the class. -/
theorem of_sq_self {X : Type u} [TopologicalSpace X] {F : Set X}
    (y : ∀ l, PairGroup (ZMod 2) F (Subtype.val ⁻¹' ∅) l) {l q : ℕ} (hl : l = q)
    (h : q + l = q + q) :
    DirectSum.of (CohomologyGroup (ZMod 2) F) (q + q)
        ((sq (Subtype.val ⁻¹' ∅ : Set F) q l (q + q) h).hom (y l)) =
      DirectSum.of (CohomologyGroup (ZMod 2) F) q (y q) *
        DirectSum.of (CohomologyGroup (ZMod 2) F) q (y q) := by
  subst hl
  exact (cechSquares F).sq_self l (y l)

end Cech

namespace CechBorel

attribute [local instance] fixedAction

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]

section Expansion

variable {n m : ℕ} {a : CohomologyGroup (ZMod 2) X n} {b : CohomologyGroup (ZMod 2) X m}
  (hb : Function.Bijective fun c : Fin 4 → ZMod 2 =>
    ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod 2) X) n a,
      DirectSum.of (CohomologyGroup (ZMod 2) X) m b,
      DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
        DirectSum.of (CohomologyGroup (ZMod 2) X) m b] : Fin 4 → CohomologyRing (ZMod 2) X) j)

omit [T2Space X] in
include hb in
/-- The classes `1, a, b, a b` are linearly independent. -/
theorem sphereProduct_independent (c₀ c₁ c₂ c₃ : ZMod 2) (h : c₀ • 1 +
      c₁ • DirectSum.of (CohomologyGroup (ZMod 2) X) n a +
      c₂ • DirectSum.of (CohomologyGroup (ZMod 2) X) m b +
        c₃ • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
          DirectSum.of (CohomologyGroup (ZMod 2) X) m b) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have e := hb.1 (a₁ := ![c₀, c₁, c₂, c₃]) (a₂ := 0) (by
    simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero]
    exact h)
  exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩

variable {α : BorelGroup 2 G X n} {β : BorelGroup 2 G X m}
  (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α = a)
  (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) m).hom β = b)

include hb hα hβ in
/-- **The expansion in low degrees**: for `0 < n < m` a class `z` of `Ȟᵏ_G(X; ℤ₂)`, `k ≤ m`, is a
combination of `1` and `α`, if `k < m` or if the restriction of `z` to the fibre is zero. -/
theorem exists_evalOf_eq_low (hn : 0 < n) (hnm : n < m) {k : ℕ} (hk : k ≤ m)
    (z : BorelGroup 2 G X k)
    (hz : k = m → (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z = 0) :
    ∃ c₀ c₁ : ZMod 2, evalOf W hG X k z = c₀ • 1 + c₁ • evalOf W hG X n α := by
  let P : ∀ k, Submodule (ZMod 2) (BorelGroup 2 G X k) := fun k =>
    { carrier := {z | ∃ c₀ c₁ c₂ : ZMod 2, (k ≤ m → evalOf W hG X k z = c₀ • 1 +
        c₁ • evalOf W hG X n α + c₂ • evalOf W hG X m β) ∧ (k < m → c₂ = 0) ∧
        (k = m → DirectSum.of (CohomologyGroup (ZMod 2) X) k
          ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) =
            c₂ • DirectSum.of (CohomologyGroup (ZMod 2) X) m b)}
      zero_mem' := ⟨0, 0, 0, fun _ => by simp only [map_zero, zero_smul, add_zero], fun _ => rfl,
        fun _ => by rw [map_zero, map_zero, zero_smul]⟩
      add_mem' := by
        rintro z z' ⟨c₀, c₁, c₂, h, h', h''⟩ ⟨d₀, d₁, d₂, e, e', e''⟩
        refine ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
        · rw [map_add, h hk, e hk]
          module
        · rw [h' hk, e' hk, add_zero]
        · rw [map_add, map_add, h'' hk, e'' hk, add_smul]
      smul_mem' := by
        rintro c z ⟨c₀, c₁, c₂, h, h', h''⟩
        refine ⟨c * c₀, c * c₁, c * c₂, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
        · rw [map_smul, h hk]
          module
        · rw [h' hk, mul_zero]
        · rw [map_smul, mul_smul, ← h'' hk]
          exact map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) X) k) c _ }
  obtain ⟨c₀, c₁, c₂, h, h', h''⟩ : z ∈ P k := by
    refine mem_of_lifts W hG (fun g => smul_empty_subset g) P (fun {k i} hik z hz => ?_)
      (fun k x => ?_) z
    · rcases hik.eq_or_lt with rfl | hlt
      · rwa [wAct_self]
      obtain ⟨c₀, c₁, c₂, h, h', -⟩ := hz
      refine ⟨c₀, c₁, 0, fun hk => ?_, fun _ => rfl, fun hk => ?_⟩
      · refine (fixedEval_wAct W hG hik z).trans ((h (by omega)).trans ?_)
        rw [h' (by omega)]
      · rw [toCech_wAct W hG (fun g => smul_empty_subset g) hlt, map_zero, zero_smul]
    · refine mem_of_sphereProduct_basis hb (fun k => (P k).map
        (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom)
          ⟨borelOne, ⟨1, 0, 0, fun _ => ?_, fun _ => rfl, fun h => by omega⟩, toCech_borelOne⟩
          ⟨α, ⟨0, 1, 0, fun _ => ?_, fun _ => rfl, fun h => by omega⟩, hα⟩
          ⟨β, ⟨0, 0, 1, fun _ => ?_, fun h => absurd h (lt_irrefl _), fun _ => ?_⟩, hβ⟩
          ⟨borelCup rfl α β, ⟨0, 0, 0, fun h => by omega, fun h => by omega, fun h => by omega⟩,
            (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
      · refine (fixedEval_one W hG).trans ?_
        module
      · module
      · module
      · rw [hβ, one_smul]
  have hc : c₂ = 0 := by
    rcases hk.lt_or_eq with hk | hk
    · exact h' hk
    · refine (sphereProduct_independent hb 0 0 c₂ 0 ?_).2.2.1
      rw [← h'' hk, hz hk, map_zero]
      module
  refine ⟨c₀, c₁, (h hk).trans ?_⟩
  rw [hc, zero_smul, add_zero]

end Expansion

/-- Two vectors of the plane `ℤ₂²` without second coordinates. -/
theorem exists_relation_plane : ∀ p₀ p₁ r₀ r₁ : ZMod 2, ∃ c₀ c₁ c₂ : ZMod 2,
    c₀ + c₁ * p₀ + c₂ * r₀ = 0 ∧ c₁ * p₁ + c₂ * r₁ = 0 ∧ ¬(c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) := by
  decide

omit [ContinuousConstSMul G X] in
include W hG in
/-- **The square of the lowest component**: let `α ∈ Ȟⁿ_G(X; ℤ₂)`, `n < 2 q`, and let
`Ȟˡ(F; ℤ₂) = 0` for `q < l < 2 q`. Then the component of degree `2 q` of the restriction of `Sq^q α`
to the fixed point set `F` is the square of the component of degree `q` of `α`. -/
theorem fixedCoord_sq_double {n q : ℕ} (hn : n < 2 * q)
    (h0 : ∀ l, q < l → l < 2 * q →
      Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ l)) (α : BorelGroup 2 G X n) :
    DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) (q + q)
        (fixedCoord (A := (∅ : Set X)) W hG (q + q) (n + q)
          ((sq Set.univ ∅ q n (n + q) (Nat.add_comm q n)).hom α)) =
      DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q
          (fixedCoord (A := (∅ : Set X)) W hG q n α) *
        DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q
          (fixedCoord (A := (∅ : Set X)) W hG q n α) := by
  have hz : ∀ l, q < l → fixedCoord W hG l n α = 0 := fun l hl => by
    by_cases hl2 : l < 2 * q
    · have := h0 l hl hl2
      exact Subsingleton.elim (α := PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ l) _ _
    · exact fixedCoord_of_lt W hG (by omega) α
  rw [fixedCoord_sq, Finset.sum_eq_single_of_mem q (Finset.mem_range.2 (Nat.lt_succ_self q))
    fun i hi hiq => ?_, dite_eq_left (Nat.le_add_left q q), Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, one_smul]
  · exact Cech.of_sq_self (F := MulAction.fixedPoints G X) (fun l => fixedCoord W hG l n α)
      (Nat.add_sub_cancel q q) (by omega)
  · have := Finset.mem_range.1 hi
    split_ifs
    · rw [hz _ (by omega), map_zero, smul_zero]
    · rfl

omit [ContinuousConstSMul G X] in
include W hG in
/-- If the component of degree `2 q` of `Sq^q α` is zero in the situation of
`TopComb.CechBorel.fixedCoord_sq_double`, then the square of the component of degree `q` of `α` is
zero. -/
theorem fixedCoord_mul_self_eq_zero {n q : ℕ} (hn : n < 2 * q)
    (h0 : ∀ l, q < l → l < 2 * q →
      Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ l)) (α : BorelGroup 2 G X n)
    (h : fixedCoord (A := (∅ : Set X)) W hG (q + q) (n + q)
      ((sq Set.univ ∅ q n (n + q) (Nat.add_comm q n)).hom α) = 0) :
    DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q
        (fixedCoord (A := (∅ : Set X)) W hG q n α) *
      DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q
        (fixedCoord (A := (∅ : Set X)) W hG q n α) = 0 := by
  rw [← fixedCoord_sq_double W hG hn h0 α, h]
  exact map_zero _

section Main

variable [ParacompactSpace X] (hX : Finitistic X) {n m q : ℕ} (hnm : n ≤ m)
  (h : IsCohomologySphereProduct (ZMod 2) X n m)
  {D : Set (MulAction.fixedPoints G X)} (hD : IsClopen D) (hd : IsModCohomologyDisk 2 ↥Dᶜ ∅ 0)
  (hP : IsCohomologyProjectiveSpace (ZMod 2) D 2 q)

include hX hnm in
/-- **Independence on a part of the fixed point set**: let the fixed point set have the total rank
four, let the classes of the complement of the open and closed part `D` be constants, and let `α`,
`β` be lifts of the generators of degree `n` and `m`, `0 < n ≤ m`. Then the restrictions of
`1, α, β` to `D`, for `t = 1`, are linearly independent. -/
theorem independent_on_part {a : CohomologyGroup (ZMod 2) X n} {b : CohomologyGroup (ZMod 2) X m}
    (hb : Function.Bijective fun c : Fin 4 → ZMod 2 =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod 2) X) n a,
        DirectSum.of (CohomologyGroup (ZMod 2) X) m b,
        DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
          DirectSum.of (CohomologyGroup (ZMod 2) X) m b] : Fin 4 → CohomologyRing (ZMod 2) X) j)
    {α : BorelGroup 2 G X n} {β : BorelGroup 2 G X m}
    (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α = a)
    (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) m).hom β = b) (hn : 0 < n)
    (ha2 : DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
      DirectSum.of (CohomologyGroup (ZMod 2) X) n a = 0)
    (hN : ∀ i > n + m, Subsingleton (PairGroup (ZMod 2) X ∅ i))
    [∀ i, FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ i)]
    (hV : ∀ i > n + m, Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ i))
    (hr : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) = 4)
    {D : Set (MulAction.fixedPoints G X)} (hD : IsClopen D)
    (hcon : ∀ y : CohomologyRing (ZMod 2) ↥Dᶜ, ∃ c : ZMod 2, y = algebraMap (ZMod 2) _ c)
    (c₀ c₁ c₂ : ZMod 2) (h0 : c₀ • 1 + c₁ • partMap G X D (evalOf W hG X n α) +
      c₂ • partMap G X D (evalOf W hG X m β) = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hm : 0 < m := hn.trans_le hnm
  set A := evalOf W hG X n α with hA
  set B := evalOf W hG X m β with hB
  -- the classes `1, A, B, A B` are a basis of the cohomology of the fixed point set
  have hind : ∀ c₀ c₁ c₂ c₃ : ZMod 2, c₀ • 1 + c₁ • A + c₂ • B + c₃ • (A * B) = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) :=
      Fintype.linearCombination (ZMod 2) ![1, A, B, A * B]
    have hL : ∀ c, L c = c 0 • 1 + c 1 • A + c 2 • B + c 3 • (A * B) := fun c => by
      rw [Fintype.linearCombination_apply, Fin.sum_univ_four]
      rfl
    have hbd : ∀ i ≥ n + m + 1, Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ i) :=
      fun i hi => hV i hi
    have : FiniteDimensional (ZMod 2) (CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) :=
      finiteDimensional_of_bounded (k := ZMod 2) hbd
    have hL1 : Function.Injective L := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 fun y => ?_
      · rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
        exact (hr.symm.trans (finrank_eq_sum_of_bounded (k := ZMod 2) hbd).symm)
      · obtain ⟨z, hz⟩ := exists_fixedEval_eq W hG hX hN y
        obtain ⟨c₀, c₁, c₂, c₃, e, -, -⟩ := exists_evalOf_eq W hG hb hα hβ hn hm z
        exact ⟨![c₀, c₁, c₂, c₃], (hL _).trans (e.symm.trans hz)⟩
    intro c₀ c₁ c₂ c₃ h0
    have e := hL1 (a₁ := ![c₀, c₁, c₂, c₃]) (a₂ := 0) ((hL _).trans (h0.trans (map_zero L).symm))
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
  obtain ⟨d₀, d₁, d₂, hAA⟩ : ∃ d₀ d₁ d₂ : ZMod 2, A * A = d₀ • 1 + d₁ • A + d₂ • B := by
    obtain ⟨c₀, c₁, c₂, c₃, h, h', h''⟩ :=
      exists_evalOf_eq W hG hb hα hβ hn hm (borelCup rfl α α)
    have hc₃ : c₃ = 0 := by
      rcases (Nat.add_le_add_left hnm n).lt_or_eq with hk | hk
      · exact h' hk
      · have e := (h'' hk).symm.trans ((congrArg _ (toCech_borelCup rfl α α)).trans
          ((of_mul_of_eq rfl _ _).symm.trans (by rw [hα, ha2])))
        exact (sphereProduct_independent hb 0 0 0 c₃ (by rw [e]; module)).2.2.2
    refine ⟨c₀, c₁, c₂, ?_⟩
    have e := ((congrArg (fixedEval W hG X) (borelOf_mul_of_eq rfl α α).symm).trans
      (fixedEval_mul W hG _ _)).symm.trans h
    rw [hc₃, zero_smul, add_zero] at e
    exact e
  have he : partMap G X D (c₀ • 1 + c₁ • A + c₂ • B) = 0 := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_one]
    exact h0
  have hcomm : ∀ Y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X), ∃ s : ZMod 2,
      (c₀ • 1 + c₁ • A + c₂ • B) * Y = s • (c₀ • 1 + c₁ • A + c₂ • B) := fun Y => by
    obtain ⟨t, ht⟩ := hcon (partMap G X Dᶜ (c₀ • 1 + c₁ • A + c₂ • B))
    obtain ⟨s, hs⟩ := hcon (partMap G X Dᶜ Y)
    refine ⟨s, ext_partMap hD ?_ ?_⟩
    · rw [map_mul, he, zero_mul, map_smul, he, smul_zero]
    · rw [map_mul, map_smul, ht, hs, Algebra.smul_def, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨s, hs⟩ := hcomm A
  have hBA := cohomologyRing_two_mul_comm B A
  have e₂ := hind (c₁ * d₀ - s * c₀) (c₀ + c₁ * d₁ - s * c₁) (c₁ * d₂ - s * c₂) c₂ (by
    have e := sub_eq_zero.2 hs
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, hAA, hBA] at e
    refine Eq.trans ?_ e
    module)
  obtain rfl := e₂.2.2.2
  obtain ⟨s, hs⟩ := hcomm B
  have e₁ := hind (-(s * c₀)) (-(s * c₁)) c₀ c₁ (by
    have e := sub_eq_zero.2 hs
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, zero_smul,
      zero_smul] at e
    refine Eq.trans ?_ e
    module)
  exact ⟨e₁.2.2.1, e₁.2.2.2, rfl⟩

include hG hX hnm h hD hd hP in
/-- **Involutions with a fixed point set of the type of a point and `P²(q)`** (Bredon, *Introduction
to Compact Transformation Groups*, Theorems VII.8.1 and VII.8.3, pp. 410 and 414): let the group `G`
of order two act on the finitistic space `X` with the mod 2 cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`,
and let the fixed point set be the union of an open and closed set `D` with the mod 2 cohomology
ring of `P²(q)` and of an acyclic set. Then `1 ≤ q < n` and `2 q ≤ m`. If `n < 2 q` and `Sq^q` is
zero on `Ȟⁿ(X; ℤ₂)`, then `m < n + q`. -/
theorem involution_projectivePlane : 1 ≤ q ∧ q < n ∧ 2 * q ≤ m ∧
    (n < 2 * q → (∀ x : CohomologyGroup (ZMod 2) X n,
      (Cech.sq (∅ : Set X) q n (n + q) (Nat.add_comm q n)).hom x = 0) → m < n + q) := by
  have hq := hP.degree_pos (by norm_num)
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  have hfd : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) ↥Dᶜ ∅ i) = if i = 0 then 1 else 0 :=
    fun i => by
      have := finiteDimensional_of_isClopen (k := ZMod 2) hD.compl i
      have e := (rankENat_eq_finrank (k := ZMod 2) (M := PairGroup (ZMod 2) ↥Dᶜ ∅ i)).symm.trans
        (hd i)
      exact_mod_cast e
  have hqN : 2 * q ≤ n + m := by
    by_contra hlt
    have := subsingleton_of_isClopen (k := ZMod 2) hD (hV (2 * q) (by omega))
    have e := (hP.finrank_plane (2 * q)).2
    rw [finrank_zero_of_subsingleton, ite_eq_left rfl] at e
    omega
  have hr3 := hP.totalRank_plane hqN
  have hr1 : totalRank (ZMod 2) ↥Dᶜ (n + m) = 1 := by
    rw [totalRank, Finset.sum_congr rfl fun i _ => hfd i, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 (Nat.succ_pos _))]
  have hr : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) = 4 := by
    rw [totalRank_eq_add_compl (k := ZMod 2) hD, hr3, hr1]
  have hT : TotallyNonhomologous (G := G) 2 (∅ : Set X) :=
    (sum_finrank_fixed_eq_iff 2 hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX (n + m) hN).1
      (hr.trans h.totalRank_eq.symm)
  have hne : D.Nonempty := by
    by_contra hne
    have : IsEmpty D := Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hne)
    rw [totalRank_of_isEmpty] at hr3
    omega
  have hne' : Nonempty ↥Dᶜ := by
    by_contra hne'
    have := not_nonempty_iff.1 hne'
    rw [totalRank_of_isEmpty] at hr1
    omega
  have : Nonempty D := hne.to_subtype
  have h0D : finrank (ZMod 2) (PairGroup (ZMod 2) D ∅ 0) = 1 := by
    rw [(hP.finrank_plane 0).2, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  -- the classes of the complement of `D` are constants
  have hcon : ∀ y : CohomologyRing (ZMod 2) ↥Dᶜ, ∃ c : ZMod 2, y = algebraMap (ZMod 2) _ c :=
    exists_eq_algebraMap ((hfd 0).trans (ite_eq_left rfl)) fun i hi => by
      have := finiteDimensional_of_isClopen (k := ZMod 2) hD.compl i
      exact finrank_zero_iff.1 ((hfd i).trans (ite_eq_right hi.ne'))
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨a, b, hb, ha2, -⟩ := h
  have hn : 0 < n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one h0D
      (groupMap (R := ZMod 2) (continuous_subtype_val : Continuous (Subtype.val : D → _)) 0
        (groupMap (R := ZMod 2) (X := MulAction.fixedPoints G X) continuous_subtype_val 0 a))
    have := fun i => finiteDimensional_of_isClopen (k := ZMod 2) hD i
    have := totalRank_le_two hG hX hT hb hN hD hne hc hV
    omega
  have hm : 0 < m := hn.trans_le hnm
  rw [ite_eq_right hn.ne'] at ha2
  have hqn : q < n := by
    by_contra hlt
    obtain ⟨hlow, hsq⟩ := hP.low_degrees le_rfl hq hn (not_lt.1 hlt)
    refine false_of_low_degrees hG hX hT hb hN hn hm ha2
      (f := (Subtype.val : D → _)) continuous_subtype_val
      (g := (Subtype.val : ↥Dᶜ → _)) continuous_subtype_val
      (fun y y' hy hy' => ext_partMap hD hy hy') (fun y => ?_) hcon hlow hsq
    obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one h0D y
    exact ⟨c, (congrArg _ hc).trans (DirectSum.algebraMap_apply _ _ c).symm⟩
  obtain ⟨α, hα⟩ := hT n a
  obtain ⟨β, hβ⟩ := hT m b
  set A := evalOf W hG X n α with hA
  set B := evalOf W hG X m β with hB
  have hindD := independent_on_part W hG hX hnm hb hα hβ hn ha2 hN hV hr hD hcon
  rw [← hA, ← hB] at hindD
  -- the coordinates of `A` and `B` on `D`
  obtain ⟨u, hu, huind⟩ := hP.exists_plane_basis
  have hcomp : ∀ (y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) l, partMap G X D y l =
      groupMap (R := ZMod 2) (continuous_subtype_val : Continuous (Subtype.val : D → _)) l (y l) :=
    fun y l => cohomologyRingMap_apply _ y l
  have hlt : ∀ {k : ℕ} (z : BorelGroup 2 G X k), k < q + q →
      partMap G X D (evalOf W hG X k z) (q + q) = 0 := fun z hk => by
    rw [hcomp]
    exact (congrArg _ (fixedEval_apply_of_lt W hG hk z)).trans (map_zero _)
  obtain ⟨p₀, p₁, p₂, hpA, hpq, hp2⟩ := hu (partMap G X D A)
  obtain ⟨r₀, r₁, r₂, hrB, -, hr2⟩ := hu (partMap G X D B)
  refine ⟨hq, hqn, ?_, fun hn2 hsq => ?_⟩
  · by_contra hm2
    obtain rfl := hp2 (hlt α (by omega))
    obtain rfl := hr2 (hlt β (by omega))
    obtain ⟨c₀, c₁, c₂, e₁, e₂, e₃⟩ := exists_relation_plane p₀ p₁ r₀ r₁
    refine e₃ (hindD c₀ c₁ c₂ ?_)
    rw [hpA, hrB]
    refine Eq.trans (b := (c₀ + c₁ * p₀ + c₂ * r₀) • 1 +
      (c₁ * p₁ + c₂ * r₁) • DirectSum.of (CohomologyGroup (ZMod 2) D) q u) ?_ ?_
    · module
    · rw [e₁, e₂, zero_smul, zero_smul, add_zero]
  · by_contra hmn
    obtain rfl := hp2 (hlt α (by omega))
    obtain ⟨c₀, c₁, hz⟩ := exists_evalOf_eq_low W hG hb hα hβ hn (by omega : n < m)
      (by omega : n + q ≤ m) ((sq Set.univ ∅ q n (n + q) (Nat.add_comm q n)).hom α) fun _ => by
        rw [toCech_sq_apply, hα]
        exact hsq a
    -- the component of degree `2 q` of `Sq^q α` is the square of the component of degree `q`
    have hA2 : fixedCoord (A := (∅ : Set X)) W hG (q + q) n α = 0 :=
      fixedCoord_of_lt W hG (by omega) α
    have hz2 : fixedCoord (A := (∅ : Set X)) W hG (q + q) (n + q)
        ((sq Set.univ ∅ q n (n + q) (Nat.add_comm q n)).hom α) = 0 := by
      rw [fixedCoord_eq_fixedEval]
      refine (congrArg (fun y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) => y (q + q))
        hz).trans ?_
      have e₁ : (1 : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) (q + q) = 0 :=
        DirectSum.of_eq_of_ne (β := CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) 0 (q + q)
          (one PUnit.{1} _ (ZMod 2)) (by omega)
      have e₂ : A (q + q) = 0 := (fixedCoord_eq_fixedEval W hG (q + q) n α).symm.trans hA2
      change c₀ • (1 : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) (q + q) +
        c₁ • A (q + q) = 0
      rw [e₁, e₂, smul_zero, smul_zero, add_zero]
    have e₁ := fixedCoord_mul_self_eq_zero W hG hn2 (fun l h₁ h₂ => by
      refine (finrank_zero_iff (R := ZMod 2)).1 ?_
      rw [finrank_eq_add_compl (k := ZMod 2) hD, hfd, (hP.finrank_plane _).2,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) α hz2
    have e₂ := (map_mul (partMap G X D) _ _).symm.trans ((congrArg (partMap G X D) e₁).trans
      (map_zero _))
    have e₃ : partMap G X D (DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X))
        q (fixedCoord (A := (∅ : Set X)) W hG q n α)) =
          p₁ • DirectSum.of (CohomologyGroup (ZMod 2) D) q u := by
      refine (cohomologyRingMap_of _ q _).trans ?_
      rw [fixedCoord_eq_fixedEval]
      refine (congrArg _ ((hcomp A q).symm.trans hpq)).trans ?_
      exact map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) D) q) _ _
    rw [e₃, smul_mul_smul_comm] at e₂
    have e₄ := (huind 0 0 (p₁ * p₁) (by rw [e₂]; module)).2.2
    obtain rfl := mul_self_eq_zero.1 e₄
    have e₅ := hindD (-p₀) 1 0 (by rw [hpA]; module)
    exact one_ne_zero e₅.2.1

end Main

end CechBorel

end TopComb
