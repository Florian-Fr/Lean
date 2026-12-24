module

public import TopComb.CechBorel.DualityInvolution
public import TopComb.CechBorel.InvolutionSquaresBinomial
public import TopComb.CechBorel.InvolutionSquaresEvaluation

/-!
# Involutions on products of spheres with fixed point set `P²(q) # −P²(q)`

Let the group `G` of order two act on a finitistic space `X` with the mod 2 cohomology ring of
`Sⁿ × Sᵐ`, `n ≤ m`, and let the fixed point set `F` have the mod 2 cohomology ring of
`P²(q) # −P²(q)`. Then (`CechBorel.involution_projectiveSum`):

* if `Sqⁿ : Ȟᵐ(X; ℤ₂) → Ȟⁿ⁺ᵐ(X; ℤ₂)` is zero, then `q ≤ n < 2 q ≤ m`;
* if it is not zero, then `n < m`, and `n = q` or `n = 2 q`.

This is Theorem VII.8.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 412. The proof uses the Cartan formula and the binomial coefficients modulo two. It
does not use the relations between the squares, and it does not use that `q` is a power of two.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

attribute [local instance] fixedAction

section Algebra

variable {S : Type*} [Ring S] [Algebra (ZMod 2) S] {U V : S}

/-- Products in the cohomology ring of `P²(q) # −P²(q)` of classes without constant term. -/
theorem projectiveSum_mul (huv : U * V = 0) (hvu : V * U = 0) (hvv : V * V = U * U)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ZMod 2) :
    (a₁ • U + a₂ • V + a₃ • (U * U)) * (b₁ • U + b₂ • V + b₃ • (U * U)) =
      (a₁ * b₁ + a₂ * b₂) • (U * U) := by
  have h₁ : U * (U * U) = 0 := by rw [← hvv, ← mul_assoc, huv, zero_mul]
  have h₂ : V * (U * U) = 0 := by rw [← mul_assoc, hvu, zero_mul]
  have h₃ : U * U * U = 0 := by rw [mul_assoc, h₁]
  have h₄ : U * U * V = 0 := by rw [mul_assoc, huv, mul_zero]
  have h₅ : U * U * (U * U) = 0 := by rw [mul_assoc, h₁, mul_zero]
  simp only [add_mul, mul_add, smul_mul_smul_comm, huv, hvu, hvv, h₁, h₂, h₃, h₄, h₅, smul_zero,
    add_zero, zero_add, add_smul]

/-- The coefficients of two classes that generate the plane `ℤ₂²`. -/
theorem det_eq_one_of_span : ∀ a₁ a₂ b₁ b₂ : ZMod 2,
    (∃ c₁ c₂ : ZMod 2, c₁ * a₁ + c₂ * b₁ = 1 ∧ c₁ * a₂ + c₂ * b₂ = 0) →
    (∃ c₁ c₂ : ZMod 2, c₁ * a₁ + c₂ * b₁ = 0 ∧ c₁ * a₂ + c₂ * b₂ = 1) →
      a₁ * b₂ + a₂ * b₁ = 1 := by
  decide

theorem eq_zero_of_det_eq_one : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ZMod 2, a₁ * b₂ + a₂ * b₁ = 1 →
    c₁ * a₁ + c₂ * b₁ = 0 → c₁ * a₂ + c₂ * b₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
  decide

theorem coeff_of_det_eq_one : ∀ a₁ a₂ b₁ b₂ : ZMod 2, a₁ * b₂ + a₂ * b₁ = 1 →
    a₁ * a₁ + a₂ * a₂ = 0 →
      b₁ * b₁ + b₂ * b₂ = 1 ∧ a₁ * b₁ + a₂ * b₂ = 1 := by
  decide

end Algebra

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]

variable (X) in
/-- The restriction with `t = 1` on the group `Ȟⁱ_G(X; ℤ₂)`. -/
abbrev evalOf (i : ℕ) : BorelGroup 2 G X i →ₗ[ZMod 2]
    CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) :=
  fixedEval W hG X ∘ₗ DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) i

section Expansion

variable {n m : ℕ} {a : CohomologyGroup (ZMod 2) X n} {b : CohomologyGroup (ZMod 2) X m}
  (hb : Function.Bijective fun c : Fin 4 → ZMod 2 =>
    ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod 2) X) n a,
      DirectSum.of (CohomologyGroup (ZMod 2) X) m b,
      DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
        DirectSum.of (CohomologyGroup (ZMod 2) X) m b] : Fin 4 → CohomologyRing (ZMod 2) X) j)
  {α : BorelGroup 2 G X n} {β : BorelGroup 2 G X m}
  (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α = a)
  (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) m).hom β = b)

include hb hα hβ in
/-- **The expansion of a class of `Ȟ_G^*(X; ℤ₂)`** in the generators `1, α, β, αβ` for a cohomology
product of two spheres of positive dimensions. -/
theorem exists_evalOf_eq (hn : 0 < n) (hm : 0 < m) {k : ℕ} (z : BorelGroup 2 G X k) :
    ∃ c₀ c₁ c₂ c₃ : ZMod 2, evalOf W hG X k z = c₀ • 1 + c₁ • evalOf W hG X n α +
        c₂ • evalOf W hG X m β + c₃ • (evalOf W hG X n α * evalOf W hG X m β) ∧
      (k < n + m → c₃ = 0) ∧
      (k = n + m → DirectSum.of (CohomologyGroup (ZMod 2) X) k
          ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) =
        c₃ • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
          DirectSum.of (CohomologyGroup (ZMod 2) X) m b)) := by
  let P : ∀ k, Submodule (ZMod 2) (BorelGroup 2 G X k) := fun k =>
    { carrier := {z | ∃ c₀ c₁ c₂ c₃ : ZMod 2, evalOf W hG X k z = c₀ • 1 + c₁ • evalOf W hG X n α +
        c₂ • evalOf W hG X m β + c₃ • (evalOf W hG X n α * evalOf W hG X m β) ∧
      (k < n + m → c₃ = 0) ∧
      (k = n + m → DirectSum.of (CohomologyGroup (ZMod 2) X) k
          ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) =
        c₃ • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
          DirectSum.of (CohomologyGroup (ZMod 2) X) m b))}
      zero_mem' := ⟨0, 0, 0, 0, by simp only [map_zero, zero_smul, add_zero], fun _ => rfl,
        fun _ => by rw [map_zero, map_zero, zero_smul]⟩
      add_mem' := by
        rintro z z' ⟨c₀, c₁, c₂, c₃, h, h', h''⟩ ⟨d₀, d₁, d₂, d₃, e, e', e''⟩
        refine ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, c₃ + d₃, ?_, fun hk => ?_, fun hk => ?_⟩
        · rw [map_add, h, e]
          module
        · rw [h' hk, e' hk, add_zero]
        · rw [map_add, map_add, h'' hk, e'' hk, add_smul]
      smul_mem' := by
        rintro c z ⟨c₀, c₁, c₂, c₃, h, h', h''⟩
        refine ⟨c * c₀, c * c₁, c * c₂, c * c₃, ?_, fun hk => ?_, fun hk => ?_⟩
        · rw [map_smul, h]
          module
        · rw [h' hk, mul_zero]
        · rw [map_smul, mul_smul, ← h'' hk]
          exact map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) X) k) c _ }
  refine mem_of_lifts W hG (fun g => smul_empty_subset g) P (fun {k i} hik z hz => ?_)
    (fun k x => ?_) z
  · rcases hik.eq_or_lt with rfl | hlt
    · rwa [wAct_self]
    obtain ⟨c₀, c₁, c₂, c₃, h, h', -⟩ := hz
    refine ⟨c₀, c₁, c₂, c₃, (fixedEval_wAct W hG hik z).trans h, fun hk => h' (by omega),
      fun hk => ?_⟩
    rw [toCech_wAct W hG (fun g => smul_empty_subset g) hlt, map_zero, h' (by omega), zero_smul]
  · refine mem_of_sphereProduct_basis hb (fun k => (P k).map
      (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom) ⟨borelOne, ⟨1, 0, 0, 0, ?_, fun _ => rfl,
        fun h => by omega⟩, toCech_borelOne⟩ ⟨α, ⟨0, 1, 0, 0, ?_, fun _ => rfl,
        fun h => by omega⟩, hα⟩ ⟨β, ⟨0, 0, 1, 0, ?_, fun _ => rfl, fun h => by omega⟩, hβ⟩
      ⟨borelCup rfl α β, ⟨0, 0, 0, 1, ?_, fun h => absurd h (lt_irrefl _), fun _ => ?_⟩,
        (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
    · refine (fixedEval_one W hG).trans ?_
      module
    · module
    · module
    · refine ((congrArg (fixedEval W hG X) (borelOf_mul_of_eq rfl α β).symm).trans
        (fixedEval_mul W hG _ _)).trans ?_
      simp only [zero_smul, zero_add, one_smul]
      rfl
    · rw [toCech_borelCup, hα, hβ, one_smul]
      exact (of_mul_of_eq rfl a b).symm

end Expansion

section ProjectiveSum

variable {F : Type u} [TopologicalSpace F] {q : ℕ} {u v : CohomologyGroup (ZMod 2) F q}
  (hbF : Function.Bijective fun c : Fin 4 → ZMod 2 =>
    ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod 2) F) q u,
      DirectSum.of (CohomologyGroup (ZMod 2) F) q v,
      DirectSum.of (CohomologyGroup (ZMod 2) F) q u *
        DirectSum.of (CohomologyGroup (ZMod 2) F) q u] : Fin 4 → CohomologyRing (ZMod 2) F) j)

variable (u v) in
/-- The class `s₀ + s₁ u + s₂ v + s₃ u²`. -/
def projectiveSumClass (s₀ s₁ s₂ s₃ : ZMod 2) : CohomologyRing (ZMod 2) F :=
  s₀ • 1 + s₁ • DirectSum.of (CohomologyGroup (ZMod 2) F) q u +
    s₂ • DirectSum.of (CohomologyGroup (ZMod 2) F) q v +
      s₃ • (DirectSum.of (CohomologyGroup (ZMod 2) F) q u *
        DirectSum.of (CohomologyGroup (ZMod 2) F) q u)

include hbF in
theorem exists_eq_projectiveSumClass (y : CohomologyRing (ZMod 2) F) :
    ∃ s₀ s₁ s₂ s₃, y = projectiveSumClass u v s₀ s₁ s₂ s₃ := by
  obtain ⟨c, hc⟩ := hbF.2 y
  refine ⟨c 0, c 1, c 2, c 3, hc.symm.trans ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  rfl

include hbF in
theorem projectiveSumClass_inj {s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : ZMod 2}
    (h : projectiveSumClass u v s₀ s₁ s₂ s₃ = projectiveSumClass u v t₀ t₁ t₂ t₃) :
    s₀ = t₀ ∧ s₁ = t₁ ∧ s₂ = t₂ ∧ s₃ = t₃ := by
  have e := hbF.1 (a₁ := ![s₀, s₁, s₂, s₃]) (a₂ := ![t₀, t₁, t₂, t₃]) (by
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    exact h)
  exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩

/-- The components of the class `s₀ + s₁ u + s₂ v + s₃ u²` for `q > 0`. -/
theorem projectiveSumClass_apply (hq : 0 < q) (s₀ s₁ s₂ s₃ : ZMod 2) :
    projectiveSumClass u v s₀ s₁ s₂ s₃ 0 = s₀ • one PUnit.{1} F (ZMod 2) ∧
    projectiveSumClass u v s₀ s₁ s₂ s₃ q = s₁ • u + s₂ • v ∧
    projectiveSumClass u v s₀ s₁ s₂ s₃ (q + q) = s₃ • ringCup rfl u u ∧
    ∀ l, l ≠ 0 → l ≠ q → l ≠ q + q → projectiveSumClass u v s₀ s₁ s₂ s₃ l = 0 := by
  have e : ∀ l, projectiveSumClass u v s₀ s₁ s₂ s₃ l =
      s₀ • DirectSum.of (CohomologyGroup (ZMod 2) F) 0 (one PUnit.{1} F (ZMod 2)) l +
        s₁ • DirectSum.of (CohomologyGroup (ZMod 2) F) q u l +
          s₂ • DirectSum.of (CohomologyGroup (ZMod 2) F) q v l +
            s₃ • DirectSum.of (CohomologyGroup (ZMod 2) F) (q + q) (ringCup rfl u u) l :=
        fun l => by
    rw [projectiveSumClass, of_mul_of_eq rfl u u]
    rfl
  refine ⟨?_, ?_, ?_, fun l h₀ h₁ h₂ => ?_⟩
  · rw [e, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hq.ne, DirectSum.of_eq_of_ne _ _ _
      hq.ne, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    simp only [smul_zero, add_zero]
  · rw [e, DirectSum.of_eq_same, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hq.ne',
      DirectSum.of_eq_of_ne _ _ _ (by omega)]
    simp only [smul_zero, add_zero, zero_add]
  · rw [e, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by omega),
      DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (by omega)]
    simp only [smul_zero, zero_add]
  · rw [e, DirectSum.of_eq_of_ne _ _ _ h₀, DirectSum.of_eq_of_ne _ _ _ h₁,
      DirectSum.of_eq_of_ne _ _ _ h₁, DirectSum.of_eq_of_ne _ _ _ h₂]
    simp only [smul_zero, add_zero]

include hbF in
/-- The degree `q` of the generators of the cohomology ring of `P²(q) # −P²(q)` is positive, because
classes of degree zero are idempotent. -/
theorem projectiveSum_degree_pos : 0 < q := by
  by_contra hq
  obtain rfl : q = 0 := by omega
  have e : DirectSum.of (CohomologyGroup (ZMod 2) F) 0 u *
      DirectSum.of (CohomologyGroup (ZMod 2) F) 0 u =
        DirectSum.of (CohomologyGroup (ZMod 2) F) 0 u :=
    ((cechSquares F).sq_self 0 u).symm.trans ((cechSquares F).sq_zero 0 u)
  have h := projectiveSumClass_inj hbF (s₀ := 0) (s₁ := 1) (s₂ := 0) (s₃ := 0) (t₀ := 0) (t₁ := 0)
    (t₂ := 0) (t₃ := 1) (by simp only [projectiveSumClass, e, zero_smul, zero_add, add_zero])
  exact one_ne_zero h.2.1

end ProjectiveSum

section Main

variable [ParacompactSpace X] (hX : Finitistic X) {n m q : ℕ}
  (h : IsCohomologySphereProduct (ZMod 2) X n m)
  (hF : IsCohomologyProjectiveSum (ZMod 2) (MulAction.fixedPoints G X) q)

include hG hX h hF in
/-- A cohomology product of two spheres whose fixed point set is a cohomology `P²(q) # −P²(q)` is
totally nonhomologous to zero, because both have the total rank four. -/
theorem totallyNonhomologous_of_projectiveSum :
    TotallyNonhomologous (G := G) 2 (∅ : Set X) := by
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  refine (sum_finrank_fixed_eq_iff 2 hG (∅ : Set X) isClosed_empty (smul_empty_subset (G := G)) hX
    (n + m) hN).1 (Eq.trans ?_ h.totalRank_eq.symm)
  obtain ⟨u, v, hbF, -, -⟩ := hF
  have h₁ := (LinearEquiv.ofBijective (Fintype.linearCombination (ZMod 2) _) hbF).finrank_eq
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_eq_sum_of_bounded (k := ZMod 2)
    (N := n + m + 1) fun i hi => subsingleton_fixedPoints hG hX hN hi] at h₁
  exact h₁.symm

include hG hX h hF in
/-- **The degrees of a fixed point set `P²(q) # −P²(q)`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.8.2, p. 412): let the group `G` of order two act on the
finitistic space `X` with the mod 2 cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`, and let the fixed point
set have the mod 2 cohomology ring of `P²(q) # −P²(q)`. If
`Sqⁿ : Ȟᵐ(X; ℤ₂) → Ȟⁿ⁺ᵐ(X; ℤ₂)` is zero, then `q ≤ n < 2 q ≤ m`. If it is not zero, then `n < m`,
and `n = q` or `n = 2 q`. -/
theorem involution_projectiveSum (hnm : n ≤ m) :
    (Cech.sq (∅ : Set X) n m (n + m) rfl = 0 → q ≤ n ∧ n < 2 * q ∧ 2 * q ≤ m) ∧
      (Cech.sq (∅ : Set X) n m (n + m) rfl ≠ 0 → n < m ∧ (n = q ∨ n = 2 * q)) := by
  have hT := totallyNonhomologous_of_projectiveSum hG hX h hF
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have hfr := h.finrank_eq
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨a, b, hb, ha2, hb2⟩ := h
  obtain ⟨u, v, hbF, huv, huu⟩ := hF
  have hq := projectiveSum_degree_pos hbF
  have hvv : DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q v *
      DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q v =
        DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q u *
          DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q u :=
    ((ZModModule.neg_eq_self _).symm.trans huu.symm)
  have hvu := (cohomologyRing_two_mul_comm (DirectSum.of _ q v) (DirectSum.of _ q u)).trans huv
  have hex := exists_eq_projectiveSumClass hbF
  have hinj := @projectiveSumClass_inj _ _ _ _ _ hbF
  have hmul : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ZMod 2, projectiveSumClass u v 0 a₁ a₂ a₃ *
      projectiveSumClass u v 0 b₁ b₂ b₃ =
        projectiveSumClass u v 0 0 0 (a₁ * b₁ + a₂ * b₂) := fun a₁ a₂ a₃ b₁ b₂ b₃ => by
    simp only [projectiveSumClass, zero_smul, zero_add]
    exact projectiveSum_mul huv hvu hvv _ _ _ _ _ _
  have hlin : ∀ c₀ c₁ c₂ c₃ a₁ a₂ a₃ b₁ b₂ b₃ d : ZMod 2, c₀ • 1 +
      c₁ • projectiveSumClass u v 0 a₁ a₂ a₃ + c₂ • projectiveSumClass u v 0 b₁ b₂ b₃ +
        c₃ • projectiveSumClass u v 0 0 0 d = projectiveSumClass u v c₀ (c₁ * a₁ + c₂ * b₁)
          (c₁ * a₂ + c₂ * b₂) (c₁ * a₃ + c₂ * b₃ + c₃ * d) := by
    intro c₀ c₁ c₂ c₃ a₁ a₂ a₃ b₁ b₂ b₃ d
    simp only [projectiveSumClass]
    module
  -- independence of the classes `1, a, b, ab`
  have hind : ∀ c₀ c₁ c₂ c₃ : ZMod 2, c₀ • 1 + c₁ • DirectSum.of (CohomologyGroup (ZMod 2) X) n a +
      c₂ • DirectSum.of (CohomologyGroup (ZMod 2) X) m b +
        c₃ • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
          DirectSum.of (CohomologyGroup (ZMod 2) X) m b) = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := fun c₀ c₁ c₂ c₃ h => by
    have e := hb.1 (a₁ := ![c₀, c₁, c₂, c₃]) (a₂ := 0) (by
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero]
      exact h)
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
  -- `q ≤ n`
  obtain ⟨α, hα⟩ := hT n a
  obtain ⟨β, hβ⟩ := hT m b
  have hqn : q ≤ n := by
    by_contra hlt
    obtain ⟨s₀, s₁, s₂, s₃, hs⟩ := hex (evalOf W hG X n α)
    obtain ⟨-, h₁, h₂, -⟩ := projectiveSumClass_apply (u := u) (v := v) hq s₀ s₁ s₂ s₃
    rw [← hs] at h₁ h₂
    have h₃ : projectiveSumClass u v 0 s₁ s₂ s₃ = 0 := by
      have k₁ := h₁.symm.trans (fixedEval_apply_of_lt W hG (not_le.1 hlt) α)
      have k₂ := h₂.symm.trans (fixedEval_apply_of_lt W hG (by omega : n < q + q) α)
      obtain ⟨j₀, j₁, j₂, j₃⟩ := projectiveSumClass_apply (u := u) (v := v) hq 0 s₁ s₂ s₃
      refine DFinsupp.ext fun l => ?_
      by_cases l₀ : l = 0
      · subst l₀
        exact j₀.trans (zero_smul _ _)
      by_cases l₁ : l = q
      · subst l₁
        exact j₁.trans k₁
      by_cases l₂ : l = q + q
      · subst l₂
        exact j₂.trans k₂
      · exact j₃ l l₀ l₁ l₂
    have h₄ : α = s₀ • wAct W n 0 borelOne := by
      refine sub_eq_zero.1 (injective_fixedEval W hG hX hN hT ?_)
      refine (map_sub (evalOf W hG X n) _ _).trans (sub_eq_zero.2 ?_)
      rw [map_smul, hs]
      refine Eq.trans ?_ (congrArg (s₀ • ·) ((fixedEval_wAct W hG (Nat.zero_le n) _).trans
        (fixedEval_one W hG))).symm
      have e : projectiveSumClass u v s₀ s₁ s₂ s₃ =
          s₀ • 1 + projectiveSumClass u v 0 s₁ s₂ s₃ := by
        simp only [projectiveSumClass]
        module
      rw [e, h₃, add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [wAct_self] at h₄
      have h₅ := hα.symm.trans (congrArg _ h₄)
      rw [map_smul, toCech_borelOne] at h₅
      have h₆ := hind (-s₀) 1 0 0 (by
        rw [h₅]
        have e : DirectSum.of (CohomologyGroup (ZMod 2) X) 0 (s₀ • one PUnit.{1} X (ZMod 2)) =
            s₀ • 1 := map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) X) 0) s₀ _
        rw [e]
        module)
      exact one_ne_zero h₆.2.1
    · have h₅ := hα.symm.trans (congrArg _ h₄)
      rw [map_smul, toCech_wAct W hG (fun g => smul_empty_subset g) hn, smul_zero] at h₅
      have h₆ := hind 0 1 0 0 (by rw [h₅, map_zero]; module)
      exact one_ne_zero h₆.2.1
  have hn : 0 < n := hq.trans_le hqn
  have hm : 0 < m := hn.trans_le hnm
  rw [ite_eq_right hn.ne'] at ha2
  rw [ite_eq_right hm.ne'] at hb2
  -- lifts without constant term
  have hnorm : ∀ {k : ℕ} (hk : 0 < k) (z : BorelGroup 2 G X k), ∃ (z' : BorelGroup 2 G X k)
      (s₁ s₂ s₃ : ZMod 2), (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z' =
        (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z ∧
          evalOf W hG X k z' = projectiveSumClass u v 0 s₁ s₂ s₃ := by
    intro k hk z
    obtain ⟨s₀, s₁, s₂, s₃, hs⟩ := hex (evalOf W hG X k z)
    refine ⟨z - s₀ • wAct W k 0 borelOne, s₁, s₂, s₃, ?_, ?_⟩
    · rw [map_sub, map_smul, toCech_wAct W hG (fun g => smul_empty_subset g) hk, smul_zero,
        sub_zero]
    · rw [map_sub, map_smul, hs]
      refine (congrArg (fun y => _ - s₀ • y) ((fixedEval_wAct W hG (Nat.zero_le k) _).trans
        (fixedEval_one W hG))).trans ?_
      simp only [projectiveSumClass]
      module
  obtain ⟨α, a₁, a₂, a₃, hα', hφα⟩ := hnorm hn α
  obtain ⟨β, b₁, b₂, b₃, hβ', hφβ⟩ := hnorm hm β
  replace hα := hα'.trans hα
  replace hβ := hβ'.trans hβ
  -- the expansion of a class in the generators
  have hexp : ∀ {k : ℕ} (z : BorelGroup 2 G X k), ∃ c₀ c₁ c₂ c₃ : ZMod 2, evalOf W hG X k z =
      projectiveSumClass u v c₀ (c₁ * a₁ + c₂ * b₁) (c₁ * a₂ + c₂ * b₂)
        (c₁ * a₃ + c₂ * b₃ + c₃ * (a₁ * b₁ + a₂ * b₂)) ∧ (k < n + m → c₃ = 0) ∧
      (k = n + m → DirectSum.of (CohomologyGroup (ZMod 2) X) k
          ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) =
        c₃ • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
          DirectSum.of (CohomologyGroup (ZMod 2) X) m b)) := fun {k} z => by
    obtain ⟨c₀, c₁, c₂, c₃, h, h', h''⟩ := exists_evalOf_eq W hG hb hα hβ hn hm z
    refine ⟨c₀, c₁, c₂, c₃, ?_, h', h''⟩
    rw [h, hφα, hφβ, hmul, hlin]
  have hsurj : ∀ t₁ t₂ : ZMod 2, ∃ c₁ c₂ : ZMod 2,
      c₁ * a₁ + c₂ * b₁ = t₁ ∧ c₁ * a₂ + c₂ * b₂ = t₂ := fun t₁ t₂ => by
    obtain ⟨z, hz⟩ := exists_fixedEval_eq W hG hX hN (projectiveSumClass u v 0 t₁ t₂ 0)
    obtain ⟨c₀, c₁, c₂, c₃, h, -, -⟩ := hexp z
    have e := hinj (h.symm.trans hz)
    exact ⟨c₁, c₂, e.2.1, e.2.2.1⟩
  have hdet := det_eq_one_of_span a₁ a₂ b₁ b₂ (hsurj 1 0) (hsurj 0 1)
  -- classes of `X` of degree at most `(n + m) / 2` with square zero
  have hsquare : ∀ {k : ℕ} (z : BorelGroup 2 G X k) (s₁ s₂ s₃ : ZMod 2), k + k ≤ n + m →
      evalOf W hG X k z = projectiveSumClass u v 0 s₁ s₂ s₃ →
      DirectSum.of (CohomologyGroup (ZMod 2) X) k
          ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) *
        DirectSum.of (CohomologyGroup (ZMod 2) X) k
          ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) = 0 →
      s₁ * s₁ + s₂ * s₂ = 0 := by
    intro k z s₁ s₂ s₃ hk hz h0
    obtain ⟨c₀, c₁, c₂, c₃, h, h', h''⟩ := hexp (borelCup rfl z z)
    have hc₃ : c₃ = 0 := by
      rcases hk.lt_or_eq with hk | hk
      · exact h' hk
      · have e := (h'' hk).symm.trans ((congrArg _ (toCech_borelCup rfl z z)).trans
          ((of_mul_of_eq rfl _ _).symm.trans h0))
        exact (hind 0 0 0 c₃ (by rw [e]; module)).2.2.2
    have e : evalOf W hG X (k + k) (borelCup rfl z z) =
        projectiveSumClass u v 0 0 0 (s₁ * s₁ + s₂ * s₂) :=
      ((congrArg (fixedEval W hG X) (borelOf_mul_of_eq rfl z z).symm).trans
        ((fixedEval_mul W hG _ _).trans (congrArg₂ (· * ·) hz hz))).trans (hmul _ _ _ _ _ _)
    obtain ⟨-, e₁, e₂, e₃⟩ := hinj (h.symm.trans e)
    obtain ⟨rfl, rfl⟩ := eq_zero_of_det_eq_one _ _ _ _ _ _ hdet e₁ e₂
    rw [← e₃, hc₃]
    ring
  have hsa := hsquare α a₁ a₂ a₃ (by omega) hφα (by rw [hα, ha2])
  obtain ⟨hbb, hab⟩ := coeff_of_det_eq_one _ _ _ _ hdet hsa
  have hnm' : n < m := by
    refine lt_of_le_of_ne hnm fun hnm => ?_
    exact one_ne_zero (hbb.symm.trans (hsquare β b₁ b₂ b₃ (by omega) hφβ (by rw [hβ, hb2])))
  -- the components of `β`
  obtain ⟨j₀, j₁, j₂, j₃⟩ := projectiveSumClass_apply (u := u) (v := v) hq 0 b₁ b₂ b₃
  have hβq : fixedCoord W hG q m β = b₁ • u + b₂ • v := by
    rw [fixedCoord_eq_fixedEval]
    exact (congrArg (fun y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) => y q)
      hφβ).trans j₁
  have hβ2 : fixedCoord W hG (q + q) m β = b₃ • ringCup rfl u u := by
    rw [fixedCoord_eq_fixedEval]
    exact (congrArg (fun y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) => y (q + q))
      hφβ).trans j₂
  have hβ0 : ∀ l, l ≠ q → l ≠ q + q → fixedCoord W hG l m β = 0 := fun l l₁ l₂ => by
    rw [fixedCoord_eq_fixedEval]
    refine (congrArg (fun y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) => y l)
      hφβ).trans ?_
    by_cases l₀ : l = 0
    · subst l₀
      exact j₀.trans (zero_smul _ _)
    · exact j₃ l l₀ l₁ l₂
  have huu0 : ∀ s t : ZMod 2, s • ringCup rfl u u = t • ringCup rfl u u → s = t := by
    intro s t hst
    have e : ∀ s : ZMod 2, projectiveSumClass u v 0 0 0 s =
        DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) (q + q)
          (s • ringCup rfl u u) := fun s => by
      simp only [projectiveSumClass, zero_smul, zero_add]
      rw [of_mul_of_eq rfl]
      exact (map_smul (DirectSum.lof (ZMod 2) ℕ _ (q + q)) s _).symm
    exact (hinj ((e s).trans ((congrArg _ hst).trans (e t).symm))).2.2.2
  have hsqq : (Cech.sq (Subtype.val ⁻¹' (∅ : Set X) : Set (MulAction.fixedPoints G X)) q q (q + q)
      (Nat.add_comm q q)).hom (b₁ • u + b₂ • v) = ringCup rfl u u := by
    refine DirectSum.of_injective (β := CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X))
      (q + q) (((cechSquares (MulAction.fixedPoints G X)).sq_self q (b₁ • u + b₂ • v)).trans ?_)
    have e : DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q
        (b₁ • u + b₂ • v) = projectiveSumClass u v 0 b₁ b₂ 0 := by
      simp only [projectiveSumClass, zero_smul, zero_add, add_zero]
      exact (map_add (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) _) q) _ _).trans
        (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    rw [e, hmul, hbb, ← of_mul_of_eq rfl]
    simp only [projectiveSumClass, zero_smul, zero_add, one_smul]
  have huvi : ∀ s₁ s₂ t₁ t₂ : ZMod 2, s₁ • u + s₂ • v = t₁ • u + t₂ • v → s₁ = t₁ ∧ s₂ = t₂ := by
    intro s₁ s₂ t₁ t₂ hst
    have e : ∀ s₁ s₂ : ZMod 2, projectiveSumClass u v 0 s₁ s₂ 0 =
        DirectSum.of (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) q
          (s₁ • u + s₂ • v) := fun s₁ s₂ => by
      simp only [projectiveSumClass, zero_smul, zero_add, add_zero]
      exact ((map_add (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) _) q) _ _).trans
        (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
    have h := hinj ((e s₁ s₂).trans ((congrArg _ hst).trans (e t₁ t₂).symm))
    exact ⟨h.2.1, h.2.2.1⟩
  -- the coefficients of `Sqⁱ β`
  have hsq : ∀ i, 0 < i → i ≤ n → ∃ c : ZMod 2, b₃ * (m - 2 * q).choose i +
      (if q ≤ i then ((m - q).choose (i - q) : ZMod 2) else 0) + b₃ * (m - q).choose i = c ∧
        (i < n → c = 0) ∧ (i = n → DirectSum.of (CohomologyGroup (ZMod 2) X) (m + i)
          ((Cech.sq (∅ : Set X) i m (m + i) (Nat.add_comm i m)).hom b) =
            c • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
              DirectSum.of (CohomologyGroup (ZMod 2) X) m b)) := by
    intro i hi hin
    obtain ⟨c₀, c₁, c₂, c₃, h, h', h''⟩ :=
      hexp ((sq Set.univ ∅ i m (m + i) (Nat.add_comm i m)).hom β)
    refine ⟨c₃, ?_, fun hi => h' (by omega), fun hi => ?_⟩
    · obtain ⟨e₁, e₂⟩ := fixedCoord_sq_of_two W hG hq hβ0 i
      obtain ⟨-, k₁, k₂, -⟩ := projectiveSumClass_apply (u := u) (v := v) hq c₀
        (c₁ * a₁ + c₂ * b₁) (c₁ * a₂ + c₂ * b₂) (c₁ * a₃ + c₂ * b₃ + c₃ * (a₁ * b₁ + a₂ * b₂))
      rw [fixedCoord_eq_fixedEval] at e₁ e₂
      have hev := fun l => congrArg
        (fun y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) => y l) h
      have r₁ := e₁.symm.trans ((hev q).trans k₁)
      have r₂ := e₂.symm.trans ((hev (q + q)).trans k₂)
      rw [hβq, smul_add, smul_smul, smul_smul] at r₁
      obtain ⟨t₁, t₂⟩ := huvi _ _ _ _ r₁
      obtain ⟨rfl, hc₂⟩ := eq_zero_of_det_eq_one _ _ _ _ c₁ (c₂ - (m - q).choose i) hdet
        (by linear_combination -t₁) (by linear_combination -t₂)
      rw [hβ2, hβq, hsqq, smul_smul] at r₂
      have r₃ : (((m - (q + q)).choose i : ZMod 2) * b₃ + if q ≤ i then
          ((m - q).choose (i - q) : ZMod 2) else 0) • ringCup rfl u u =
            (0 * a₃ + c₂ * b₃ + c₃ * (a₁ * b₁ + a₂ * b₂)) • ringCup rfl u u := by
        rw [← r₂, add_smul]
        split_ifs
        · rfl
        · rw [zero_smul]
      have r₄ := huu0 _ _ r₃
      rw [hab, sub_eq_zero.1 hc₂, ← two_mul q] at r₄
      have h2 : ((m - q).choose i : ZMod 2) * b₃ + (m - q).choose i * b₃ = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination r₄ + h2
    · rw [← h'' (by omega), toCech_sq_apply, hβ]
  -- the square `Sqⁿ` is zero if and only if `Sqⁿ b = 0`
  obtain ⟨c, hc, -, hcn⟩ := hsq n hn le_rfl
  have hB : ∀ s : ZMod 2, s • (DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
      DirectSum.of (CohomologyGroup (ZMod 2) X) m b) = 0 → s = 0 := fun s hs =>
    (hind 0 0 0 s (by rw [hs]; module)).2.2.2
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hind 0 0 1 0 (by rw [map_zero]; module)).2.2.1
  have hspan : ∀ x : PairGroup (ZMod 2) X ∅ m, ∃ s : ZMod 2, s • b = x := by
    refine (finrank_eq_one_iff_of_ne_zero' b hb0).1 ((hfr m).2.trans ?_)
    rw [ite_eq_right hm.ne', ite_eq_right hnm'.ne', ite_eq_left rfl, ite_eq_right (by omega)]
  have hiff : ∀ {k : ℕ} (hk : n + m = k), m + n = k →
      (Cech.sq (∅ : Set X) n m k hk = 0 ↔ c = 0) := by
    rintro _ hk rfl
    constructor
    · intro h0
      refine hB c ((hcn rfl).symm.trans ?_)
      rw [h0]
      exact map_zero _
    · rintro rfl
      have h0 : (Cech.sq (∅ : Set X) n m (m + n) hk).hom b = 0 :=
        DirectSum.of_injective (β := CohomologyGroup (ZMod 2) X) (m + n)
          ((hcn rfl).trans ((zero_smul _ _).trans (map_zero _).symm))
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨s, rfl⟩ := hspan x
      rw [map_smul, h0, smul_zero]
      rfl
  have hiff := hiff rfl (Nat.add_comm m n)
  have hD : b₃ ≠ 0 → 2 * q ≤ m := fun h0 => by
    by_contra hlt
    exact h0 (huu0 b₃ 0 (hβ2.symm.trans ((fixedCoord_of_lt W hG (by omega) β).trans
      (zero_smul _ _).symm)))
  have key := degrees_of_binomial_sum hq hqn (c := c) hD fun i hi hin => by
    obtain ⟨c', h₁, h₂, -⟩ := hsq i hi hin
    rcases eq_or_ne i n with rfl | hi'
    · exact hc.trans (ite_eq_left rfl).symm
    · exact (h₁.trans (h₂ (by omega))).trans (ite_eq_right hi').symm
  exact ⟨fun h0 => ⟨hqn, key.1 (hiff.1 h0)⟩, fun h0 => ⟨hnm', key.2 fun h => h0 (hiff.2 h)⟩⟩

end Main

end TopComb.CechBorel
