module

public import TopComb.CechBorel.DualityEvaluation
public import TopComb.CechBorel.DualityClassification

/-!
# Degrees of the classes of the fixed point set of an involution

Let `G` have order two and act on a finitistic space `X` with the mod 2 cohomology ring of
`Sⁿ × Sᵐ`, `n ≤ m`, such that `X` is totally nonhomologous to zero, and let `F` be the fixed point
set. The bounds for the degrees in cases (3), (4) and (5) of Theorem VII.8.1 of Bredon,
*Introduction to Compact Transformation Groups* (p. 410):

* `CechBorel.subsingleton_of_low_degrees`: an open and closed part of `F` without cohomology in the
  degrees `1, …, m` has no cohomology in positive degrees;
* `CechBorel.false_of_low_degrees`: for `n ≥ 1`, `F` has no component with `Ȟⁱ = 0` for `0 < i < n`
  in which `u² ≠ 0` for all `u ≠ 0` of degree `n`, if the rest of `F` is acyclic or empty.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

attribute [local instance] fixedAction

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] (hX : Finitistic X)
  (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X)) {n m : ℕ}
  {a : CohomologyGroup (ZMod 2) X n} {b : CohomologyGroup (ZMod 2) X m}
  (hb : Function.Bijective fun c : Fin 4 → ZMod 2 =>
    ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod 2) X) n a,
      DirectSum.of (CohomologyGroup (ZMod 2) X) m b,
      DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
        DirectSum.of (CohomologyGroup (ZMod 2) X) m b] : Fin 4 → CohomologyRing (ZMod 2) X) j)
  (hN : ∀ i > n + m, Subsingleton (PairGroup (ZMod 2) X ∅ i))

variable (G X) in
/-- The restriction of `Ȟ^*(F; ℤ₂)` to a part `D` of the fixed point set `F`. -/
abbrev partMap (D : Set (MulAction.fixedPoints G X)) :
    CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) →ₐ[ZMod 2] CohomologyRing (ZMod 2) D :=
  cohomologyRingMap (continuous_subtype_val : Continuous (Subtype.val : D → _))

include hG hX hT hb hN in
/-- **A part of the fixed point set without cohomology in low degrees**: if `Y` is open and closed
in the fixed point set and `Ȟⁱ(Y; ℤ₂) = 0` for `0 < i ≤ m`, then `Ȟⁱ(Y; ℤ₂) = 0` for all
`i > 0`. -/
theorem subsingleton_of_low_degrees (hnm : n ≤ m) {Y : Set (MulAction.fixedPoints G X)}
    (hY : IsClopen Y) (hne : Y.Nonempty)
    (h : ∀ i, 0 < i → i ≤ m → Subsingleton (CohomologyGroup (ZMod 2) Y i)) {i : ℕ} (hi : 0 < i) :
    Subsingleton (CohomologyGroup (ZMod 2) Y i) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  let ψ : BorelRing 2 G X →ₗ[ZMod 2] CohomologyRing (ZMod 2) Y :=
    (partMap G X Y).toLinearMap ∘ₗ fixedEval W hG X
  let S : Submodule (ZMod 2) (CohomologyRing (ZMod 2) Y) :=
    LinearMap.range (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) 0)
  have hS : ∀ y : CohomologyRing (ZMod 2) Y, (∀ j, 0 < j → y j = 0) → y ∈ S := fun y hy => by
    refine ⟨y 0, DFinsupp.ext fun j => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact DirectSum.of_eq_same _ _
    · exact (DirectSum.of_eq_of_ne _ _ _ hj.ne').trans (hy j hj).symm
  have hψ : ∀ {k : ℕ} (z : BorelGroup 2 G X k), k ≤ m →
      ψ (DirectSum.of (BorelGroup 2 G X) k z) ∈ S := fun {k} z hk => by
    refine hS _ fun j hj => ?_
    by_cases hjk : j ≤ k
    · have := h j hj (hjk.trans hk)
      exact Subsingleton.elim _ _
    · refine (cohomologyRingMap_apply _ _ j).trans ?_
      rw [fixedEval_apply_of_lt W hG (not_le.1 hjk), map_zero]
  let P : ∀ k, Submodule (ZMod 2) (BorelGroup 2 G X k) := fun k =>
    S.comap (ψ ∘ₗ DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) k)
  obtain ⟨α, hα⟩ := hT n a
  obtain ⟨β, hβ⟩ := hT m b
  have hall : ∀ {k : ℕ} (z : BorelGroup 2 G X k), z ∈ P k := fun {k} z => by
    refine mem_of_lifts W hG (fun g => smul_empty_subset g) P (fun {k j} hjk z hz => ?_)
      (fun k x => ?_) z
    · have e : ψ (DirectSum.of (BorelGroup 2 G X) k (wAct W k j z)) =
          ψ (DirectSum.of (BorelGroup 2 G X) j z) :=
        congrArg (partMap G X Y) (fixedEval_wAct W hG hjk z)
      exact (congrArg (· ∈ S) e).mpr hz
    · refine mem_of_sphereProduct_basis hb (fun k => (P k).map
        (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom) ⟨borelOne, hψ _ (Nat.zero_le _),
          toCech_borelOne⟩ ⟨α, hψ _ hnm, hα⟩ ⟨β, hψ _ le_rfl, hβ⟩
        ⟨borelCup rfl α β, ?_, (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
      have e : ψ (DirectSum.of (BorelGroup 2 G X) (n + m) (borelCup rfl α β)) =
          ψ (DirectSum.of (BorelGroup 2 G X) n α) * ψ (DirectSum.of (BorelGroup 2 G X) m β) := by
        refine (congrArg ψ (borelOf_mul_of_eq rfl α β).symm).trans ?_
        exact (congrArg (partMap G X Y) (fixedEval_mul W hG _ _)).trans (map_mul _ _ _)
      obtain ⟨y, hy⟩ := hψ α hnm
      obtain ⟨y', hy'⟩ := hψ β le_rfl
      refine (congrArg (· ∈ S) e).mpr ⟨ringCup (zero_add 0) y y', ?_⟩
      rw [← hy, ← hy']
      exact (of_mul_of_eq (zero_add 0) y y').symm
  refine ⟨fun y y' => ?_⟩
  suffices h0 : ∀ y : CohomologyGroup (ZMod 2) Y i, y = 0 by rw [h0 y, h0 y']
  intro y
  obtain ⟨x, hx⟩ := surjective_cohomologyRingMap_of_isClopen (R := ZMod 2) hY hne
    (DirectSum.of (CohomologyGroup (ZMod 2) Y) i y)
  obtain ⟨z, hz⟩ := exists_fixedEval_eq W hG hX hN x
  obtain ⟨y₀, hy₀⟩ := hall z
  have e₁ : DirectSum.of (CohomologyGroup (ZMod 2) Y) 0 y₀ =
      DirectSum.of (CohomologyGroup (ZMod 2) Y) i y :=
    hy₀.trans ((congrArg (partMap G X Y) hz).trans hx)
  have e₂ := congrArg (fun y : CohomologyRing (ZMod 2) Y => y i) e₁
  dsimp only at e₂
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hi.ne'] at e₂
  exact e₂.symm

omit [ContinuousConstSMul G X] [ParacompactSpace X] in
/-- Classes of `F` are determined by the restrictions to an open and closed part and to its
complement. -/
theorem ext_partMap {D : Set (MulAction.fixedPoints G X)} (hD : IsClopen D)
    [ParacompactSpace (MulAction.fixedPoints G X)]
    {x y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)}
    (h : partMap G X D x = partMap G X D y) (h' : partMap G X Dᶜ x = partMap G X Dᶜ y) : x = y := by
  refine DFinsupp.ext fun i => ext_relRestrict isClosed_empty hD ?_ ?_
  · have e := congrArg (fun y : CohomologyRing (ZMod 2) D => y i) h
    exact (cohomologyRingMap_apply _ x i).symm.trans (e.trans (cohomologyRingMap_apply _ y i))
  · have e := congrArg (fun y : CohomologyRing (ZMod 2) ↥Dᶜ => y i) h'
    exact (cohomologyRingMap_apply _ x i).symm.trans (e.trans (cohomologyRingMap_apply _ y i))

include hG hX hT hb hN in
/-- **The degree of a class with nontrivial square**: let `n ≥ 1`, `a² = 0`, and let `f : D → F` and
`g : C → F` be maps to the fixed point set such that a class of `F` is determined by its images in
`Ȟ^*(D; ℤ₂)` and `Ȟ^*(C; ℤ₂)`. Assume that the classes of degree zero of `D` and all classes of `C`
are constants. If `Ȟⁱ(D; ℤ₂) = 0` for `0 < i < n`, then there is a class `u ≠ 0` of degree `n` of
`D` with `u² = 0`; that is, it is impossible that `u² = 0` implies `u = 0` in this degree. This is
used for a decomposition of `F` into open and closed parts `D` and `C`, and for `D = F`. -/
theorem false_of_low_degrees (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : DirectSum.of (CohomologyGroup (ZMod 2) X) n a *
      DirectSum.of (CohomologyGroup (ZMod 2) X) n a = 0)
    {D C : Type u} [TopologicalSpace D] [TopologicalSpace C]
    {f : D → MulAction.fixedPoints G X} (hf : Continuous f)
    {g : C → MulAction.fixedPoints G X} (hg : Continuous g)
    (hext : ∀ x y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X),
      cohomologyRingMap hf x = cohomologyRingMap hf y →
      cohomologyRingMap hg x = cohomologyRingMap hg y → x = y)
    (h0 : ∀ y : CohomologyGroup (ZMod 2) D 0, ∃ c : ZMod 2,
      DirectSum.of (CohomologyGroup (ZMod 2) D) 0 y = algebraMap (ZMod 2) _ c)
    (hC : ∀ y : CohomologyRing (ZMod 2) C, ∃ c : ZMod 2, y = algebraMap (ZMod 2) _ c)
    (hlow : ∀ i, 0 < i → i < n → Subsingleton (CohomologyGroup (ZMod 2) D i))
    (hsq : ∀ u : CohomologyGroup (ZMod 2) D n, DirectSum.of (CohomologyGroup (ZMod 2) D) n u *
      DirectSum.of (CohomologyGroup (ZMod 2) D) n u = 0 → u = 0) : False := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨α, hα⟩ := hT n a
  obtain ⟨β, hβ⟩ := hT m b
  let φ := fixedEval W hG X
  have hoα := fun j (hj : n < j) => fixedEval_apply_of_lt W hG hj α
  let v : CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) n :=
    groupMap (R := ZMod 2) (X := MulAction.fixedPoints G X) continuous_subtype_val n a
  have hoα' : φ (DirectSum.of (BorelGroup 2 G X) n α) n = v :=
    (fixedEval_apply_self W hG n α).trans (congrArg _ hα)
  -- the restriction of `a` to `D` is zero
  have hv : groupMap (R := ZMod 2) hf n v =
      0 := by
    refine hsq _ ?_
    have e₁ : DirectSum.of (CohomologyGroup (ZMod 2) D) n (groupMap (R := ZMod 2)
        hf n v) =
          cohomologyRingMap (R := ZMod 2) hf
            (cohomologyRingMap (R := ZMod 2) (X := MulAction.fixedPoints G X)
            continuous_subtype_val (DirectSum.of (CohomologyGroup (ZMod 2) X) n a)) := by
      rw [cohomologyRingMap_of, cohomologyRingMap_of]
    rw [e₁, ← map_mul, ← map_mul, ha, map_zero, map_zero]
  obtain ⟨c, hc⟩ := h0 (cohomologyRingMap (R := ZMod 2) hf
    (φ (DirectSum.of (BorelGroup 2 G X) n α)) 0)
  have h₁ : cohomologyRingMap (R := ZMod 2) hf (φ (DirectSum.of (BorelGroup 2 G X) n α)) =
      algebraMap (ZMod 2) _ c := by
    rw [← hc]
    refine DFinsupp.ext fun j => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (DirectSum.of_eq_same _ _).symm
    refine Eq.trans ?_ (DirectSum.of_eq_of_ne _ _ _ hj.ne').symm
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · have := hlow j hj hjn
      exact Subsingleton.elim _ _
    · rw [cohomologyRingMap_apply, hoα', hv]
    · rw [cohomologyRingMap_apply]
      exact (congrArg _ (hoα j hjn)).trans (map_zero _)
  -- a lift of `a` that vanishes on `D`
  let α' : BorelGroup 2 G X n := α - c • wAct W n 0 borelOne
  have hα' : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α' = a := by
    rw [map_sub, map_smul, toCech_wAct W hG (fun g => smul_empty_subset g) hn, smul_zero, sub_zero,
      hα]
  have hφα' : φ (DirectSum.of (BorelGroup 2 G X) n α') =
      φ (DirectSum.of (BorelGroup 2 G X) n α) - algebraMap (ZMod 2) _ c := by
    have e₁ : DirectSum.of (BorelGroup 2 G X) n α' = DirectSum.of (BorelGroup 2 G X) n α -
        c • DirectSum.of (BorelGroup 2 G X) n (wAct W n 0 borelOne) :=
      (map_sub (DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) n) _ _).trans
        (congrArg _ (map_smul (DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) n) c _))
    rw [e₁, map_sub, map_smul, Algebra.algebraMap_eq_smul_one]
    refine congrArg (fun y => _ - c • y) ((fixedEval_wAct W hG (Nat.zero_le n) _).trans ?_)
    exact fixedEval_one W hG
  have h₂ : cohomologyRingMap (R := ZMod 2) hf (φ (DirectSum.of (BorelGroup 2 G X) n α')) = 0 := by
    rw [hφα', map_sub, h₁, AlgHom.commutes, sub_self]
  obtain ⟨c', hc'⟩ := hC (cohomologyRingMap (R := ZMod 2) hg
    (φ (DirectSum.of (BorelGroup 2 G X) m β)))
  -- the relation `α' β = c' w_m α'`
  let δ : BorelGroup 2 G X (n + m) := borelCup rfl α' β - c' • wAct W (n + m) n α'
  have hφδ : φ (DirectSum.of (BorelGroup 2 G X) (n + m) δ) =
      φ (DirectSum.of (BorelGroup 2 G X) n α') * (φ (DirectSum.of (BorelGroup 2 G X) m β) -
        algebraMap (ZMod 2) _ c') := by
    have e₁ : DirectSum.of (BorelGroup 2 G X) (n + m) δ =
        DirectSum.of (BorelGroup 2 G X) n α' * DirectSum.of (BorelGroup 2 G X) m β -
          c' • DirectSum.of (BorelGroup 2 G X) (n + m) (wAct W (n + m) n α') :=
      (map_sub (DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) (n + m)) _ _).trans
        (congrArg₂ (· - ·) (borelOf_mul_of_eq rfl _ _).symm
          (map_smul (DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) (n + m)) c' _))
    rw [e₁, map_sub, map_smul, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
    exact congrArg₂ (fun x y => x - c' • y) (fixedEval_mul W hG _ _)
      (fixedEval_wAct W hG (Nat.le_add_right n m) α')
  have hδ : δ = 0 := by
    refine injective_fixedEval W hG hX hN hT (hφδ.trans (hext _ _ ?_ ?_))
    · rw [map_mul, h₂, zero_mul, map_zero]
    · have e₁ : cohomologyRingMap (R := ZMod 2) hg (φ (DirectSum.of (BorelGroup 2 G X) m β) -
          algebraMap (ZMod 2) _ c') = 0 :=
        (map_sub (cohomologyRingMap (R := ZMod 2) hg) _ _).trans
          (by rw [hc', AlgHom.commutes, sub_self])
      rw [map_mul, e₁, mul_zero, map_zero]
  have hab : ringCup rfl a b = (0 : CohomologyGroup (ZMod 2) X (n + m)) := by
    have e := congrArg (toCech (G := G) (∅ : Set X) (Fp.{u} 2) (n + m)).hom hδ
    rw [map_sub, map_smul, toCech_wAct W hG (fun g => smul_empty_subset g) (by omega), smul_zero,
      sub_zero, map_zero] at e
    have e' := (toCech_borelCup rfl α' β).symm.trans e
    rwa [hα', hβ] at e'
  have h₃ := congrFun (hb.1 (a₁ := Pi.single 3 1) (a₂ := 0) (by
    simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero]
    rw [of_mul_of_eq rfl, hab, map_zero]
    simp)) 3
  exact one_ne_zero h₃

end TopComb.CechBorel
