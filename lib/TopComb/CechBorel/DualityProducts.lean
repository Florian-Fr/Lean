module

public import TopComb.CechBorel.DualityDegrees
public import TopComb.CechBorel.DualityRanks

/-!
# Cohomology products of two spheres

Spaces `X` with the cohomology ring of `Sⁿ × Sᵐ`:

* `Cech.IsCohomologySphereProduct.finrank_eq`, `Cech.IsCohomologySphereProduct.totalRank_eq`: the
  dimensions of the cohomology groups; the total rank is four;
* `Cech.IsCohomologySphereProduct.isPoincareDualityPair`: for `n, m ≥ 1` the space `X` is a Poincaré
  duality space of formal dimension `n + m`;
* `CechBorel.totalRank_le_two`: for `n = 0` a part of the fixed point set of an involution on which
  the class of degree zero is constant has total rank at most two.

Furthermore `Cech.IsCohomologyProjectiveSpace.low_degrees`: in a cohomology projective space of
length at least two, generated in degree `q`, the groups of degrees `0 < i < q` vanish, and the
square of a class `u ≠ 0` of degree at most `q` is not zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb

namespace Cech

section Ranks

variable {k : Type} [Field k] {X : Type u} [TopologicalSpace X] {n m : ℕ}

theorem IsCohomologySphereProduct.finrank_eq (h : IsCohomologySphereProduct k X n m) (i : ℕ) :
    FiniteDimensional k (PairGroup k X ∅ i) ∧ finrank k (PairGroup k X ∅ i) =
      (((if i = 0 then 1 else 0) + if i = n then 1 else 0) + if i = m then 1 else 0) +
        if i = n + m then 1 else 0 := by
  obtain ⟨a, b, hb, -, -⟩ := h
  have h := finrank_of_homogeneous_basis (d := ![0, n, m, n + m]) (fun j => by
    fin_cases j
    · exact degreePart_of_same (R := k) (V := CohomologyGroup k X) 0 (one PUnit.{1} X k)
    · exact degreePart_of_same (R := k) n a
    · exact degreePart_of_same (R := k) m b
    · refine (congrArg (degreePart k (CohomologyGroup k X) (n + m))
        (of_mul_of_eq rfl a b)).trans ((degreePart_of_same (R := k) _ _).trans
          (of_mul_of_eq rfl a b).symm)) hb i
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val, eq_comm (b := i)]

theorem IsCohomologySphereProduct.subsingleton (h : IsCohomologySphereProduct k X n m) {i : ℕ}
    (hi : n + m < i) : Subsingleton (PairGroup k X ∅ i) := by
  have := (h.finrank_eq i).1
  refine (finrank_zero_iff (R := k)).1 ((h.finrank_eq i).2.trans ?_)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem sum_Ico_ite (j N d : ℕ) : ∑ i ∈ Finset.Ico j (N + 1), (if i = d then 1 else 0) =
    if j ≤ d ∧ d ≤ N then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  exact if_congr (Finset.mem_Ico.trans (and_congr_right fun _ => Nat.lt_succ_iff)) rfl rfl

theorem IsCohomologySphereProduct.sum_Ico (h : IsCohomologySphereProduct k X n m) (j : ℕ) :
    ∑ i ∈ Finset.Ico j (n + m + 1), finrank k (PairGroup k X ∅ i) =
      (((if j ≤ 0 then 1 else 0) + if j ≤ n then 1 else 0) + if j ≤ m then 1 else 0) +
        if j ≤ n + m then 1 else 0 := by
  rw [Finset.sum_congr rfl fun i _ => (h.finrank_eq i).2, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite,
    sum_Ico_ite]
  simp only [Nat.zero_le, Nat.le_add_right, Nat.le_add_left, le_refl, and_true]

theorem IsCohomologySphereProduct.totalRank_eq (h : IsCohomologySphereProduct k X n m) :
    totalRank k X (n + m) = 4 := by
  rw [totalRank, Finset.range_eq_Ico, h.sum_Ico]
  simp

end Ranks

section Duality

variable {X : Type u} [TopologicalSpace X] {n m : ℕ}

/-- **Cohomology products of two spheres of positive dimensions are Poincaré duality spaces**. -/
theorem IsCohomologySphereProduct.isPoincareDualityPair
    (h : IsCohomologySphereProduct (ZMod 2) X n m) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsPoincareDualityPair (ZMod 2) X ∅ (n + m) := by
  have hdim := h.finrank_eq
  have hsub := fun i (hi : i > n + m) => h.subsingleton hi
  obtain ⟨a, b, hb, ha2, hb2⟩ := h
  rw [ite_eq_right (by omega)] at ha2 hb2
  have hcomm := cohomologyRing_two_mul_comm (Y := X)
  set A := DirectSum.of (CohomologyGroup (ZMod 2) X) n a with hA
  set B := DirectSum.of (CohomologyGroup (ZMod 2) X) m b with hB
  have hhom : ∀ j, degreePart (ZMod 2) (CohomologyGroup (ZMod 2) X) ((![0, n, m, n + m] :
      Fin 4 → ℕ) j) ((![1, A, B, A * B] : Fin 4 → CohomologyRing (ZMod 2) X) j) =
        (![1, A, B, A * B] : Fin 4 → CohomologyRing (ZMod 2) X) j := fun j => by
    fin_cases j
    · exact degreePart_of_same (R := ZMod 2) (V := CohomologyGroup (ZMod 2) X) 0
        (one PUnit.{1} X (ZMod 2))
    · exact degreePart_of_same (R := ZMod 2) n a
    · exact degreePart_of_same (R := ZMod 2) m b
    · refine (congrArg (degreePart (ZMod 2) (CohomologyGroup (ZMod 2) X) (n + m))
        (of_mul_of_eq rfl a b)).trans ((degreePart_of_same (R := ZMod 2) _ _).trans
          (of_mul_of_eq rfl a b).symm)
  -- linear independence
  have hind : ∀ c₀ c₁ c₂ c₃ : ZMod 2, c₀ • 1 + c₁ • A + c₂ • B + c₃ • (A * B) = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := fun c₀ c₁ c₂ c₃ h => by
    have e := hb.1 (a₁ := ![c₀, c₁, c₂, c₃]) (a₂ := 0) (by
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero]
      exact h)
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
  have h₁ : A * B * B = 0 := by rw [mul_assoc, hb2, mul_zero]
  have h₂ : A * B * A = 0 := by rw [mul_assoc, hcomm B A, ← mul_assoc, ha2, zero_mul]
  have hleft : ∀ {i j : ℕ} (h : i + j = n + m) (x : PairGroup (ZMod 2) X ∅ i),
      (∀ y : PairGroup (ZMod 2) X ∅ j, pairCup h x y = 0) → x = 0 := by
    intro i j h x hx
    have hx' : ∀ y : PairGroup (ZMod 2) X ∅ j, DirectSum.of (CohomologyGroup (ZMod 2) X) i x *
        DirectSum.of (CohomologyGroup (ZMod 2) X) j y = 0 := fun y =>
      (of_mul_of_eq h x y).trans ((congrArg _ (hx y)).trans (map_zero _))
    obtain ⟨c, hc⟩ := hb.2 (DirectSum.of (CohomologyGroup (ZMod 2) X) i x)
    have hc0 := fun j => coeff_eq_zero_of_ne (d := ![0, n, m, n + m]) hhom hb x hc (j := j)
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
    have e₀ : c 0 = 0 := by
      by_cases hi : (0 : ℕ) = i
      · subst hi
        obtain rfl : j = n + m := by omega
        have e := hx' (ringCup rfl a b)
        rw [← hc, ← of_mul_of_eq rfl a b] at e
        change _ * (A * B) = 0 at e
        rw [add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          smul_mul_assoc, one_mul, ← mul_assoc A, ha2, zero_mul, hcomm B, h₁, ← mul_assoc, h₂,
          zero_mul, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero] at e
        exact (hind 0 0 0 (c 0) (by rw [e]; simp)).2.2.2
      · exact hc0 0 hi
    have e₁ : c 1 = 0 := by
      by_cases hi : n = i
      · subst hi
        obtain rfl : j = m := by omega
        have e := hx' b
        rw [← hc] at e
        change _ * B = 0 at e
        rw [add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          smul_mul_assoc, hb2, h₁, e₀, zero_smul, smul_zero, smul_zero, add_zero, add_zero,
          zero_add] at e
        exact (hind 0 0 0 (c 1) (by rw [e]; simp)).2.2.2
      · exact hc0 1 hi
    have e₂ : c 2 = 0 := by
      by_cases hi : m = i
      · subst hi
        obtain rfl : j = n := by omega
        have e := hx' a
        rw [← hc] at e
        change _ * A = 0 at e
        rw [add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          smul_mul_assoc, ha2, h₂, e₀, zero_smul, smul_zero, smul_zero, add_zero, zero_add,
          zero_add, hcomm] at e
        exact (hind 0 0 0 (c 2) (by rw [e]; simp)).2.2.2
      · exact hc0 2 hi
    have e₃ : c 3 = 0 := by
      by_cases hi : n + m = i
      · subst hi
        obtain rfl : j = 0 := by omega
        have e := (hx (one PUnit.{1} X (ZMod 2))).symm.trans (pairCup_one _ x)
        rw [← e, map_zero] at hc
        exact (hind _ _ _ _ hc).2.2.2
      · exact hc0 3 hi
    rw [e₀, e₁, e₂, e₃] at hc
    refine DirectSum.of_injective i (hc.symm.trans ?_)
    simp
  refine ⟨isClosed_empty, fun i => (hdim i).1, hsub, (hdim _).2.trans ?_, fun {i j} h =>
    ⟨fun x hx => hleft h x hx, fun y hy => hleft ((add_comm j i).trans h) y fun x => ?_⟩, hsub⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  · refine (pairCup_comm _ h y x).trans ?_
    rw [hy x, smul_zero]

/-- **Cohomology projective spaces in low degrees.** -/
theorem IsCohomologyProjectiveSpace.low_degrees {h q : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod 2) X h q) (hh : 2 ≤ h) (hq : 1 ≤ q) {n : ℕ}
    (hn : 1 ≤ n) (hnq : n ≤ q) :
    (∀ i, 0 < i → i < n → Subsingleton (CohomologyGroup (ZMod 2) X i)) ∧
      ∀ u : CohomologyGroup (ZMod 2) X n, DirectSum.of (CohomologyGroup (ZMod 2) X) n u *
        DirectSum.of (CohomologyGroup (ZMod 2) X) n u = 0 → u = 0 := by
  obtain ⟨a, hb⟩ := (isTruncatedPolynomial_iff hq).1 hP
  have hhom : ∀ j : Fin (h + 1), degreePart (ZMod 2) (CohomologyGroup (ZMod 2) X) (j * q)
      (DirectSum.of (CohomologyGroup (ZMod 2) X) q a ^ (j : ℕ)) =
        DirectSum.of (CohomologyGroup (ZMod 2) X) q a ^ (j : ℕ) := fun j =>
    degreePart_pow_same (R := ZMod 2) a j
  have hsub : ∀ i, 0 < i → i < q → Subsingleton (CohomologyGroup (ZMod 2) X i) := by
    intro i hi hiq
    obtain ⟨hf, e⟩ := finrank_of_homogeneous_basis (d := fun j : Fin (h + 1) => (j : ℕ) * q)
      hhom hb i
    refine (finrank_zero_iff (R := ZMod 2)).1 (e.trans (Finset.sum_eq_zero fun j _ => ?_))
    refine ite_eq_right fun hj => ?_
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · rw [h0, zero_mul] at hj
      omega
    · have := Nat.le_mul_of_pos_left q h0
      omega
  refine ⟨fun i hi hin => hsub i hi (by omega), fun u hu => ?_⟩
  rcases hnq.lt_or_eq with hlt | rfl
  · have := hsub n hn hlt
    exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := hb.2 (DirectSum.of (CohomologyGroup (ZMod 2) X) n u)
  have h1 : (1 : ℕ) < h + 1 := by omega
  have hc' : c ⟨1, h1⟩ • DirectSum.of (CohomologyGroup (ZMod 2) X) n a =
      DirectSum.of (CohomologyGroup (ZMod 2) X) n u := by
    rw [← hc]
    refine Eq.trans ?_ (Finset.sum_eq_single (⟨1, h1⟩ : Fin (h + 1)) (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ _) h).symm
    · rw [pow_one]
    · have hj' : c j = 0 := by
        refine coeff_eq_zero_of_ne (d := fun j : Fin (h + 1) => (j : ℕ) * n) hhom hb u hc ?_
        intro h
        refine hj (Fin.ext ?_)
        exact Nat.eq_of_mul_eq_mul_right hn (h.trans (one_mul n).symm)
      rw [hj', zero_smul]
  have ha2 : DirectSum.of (CohomologyGroup (ZMod 2) X) n a ^ 2 ≠ 0 := fun h0 => by
    have e := congrFun (hb.1 (a₁ := Pi.single ⟨2, by omega⟩ 1) (a₂ := 0) (by
      dsimp only
      rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (h + 1)) (fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, zero_smul]) fun h => absurd (Finset.mem_univ _) h, h0,
        smul_zero]
      simp)) ⟨2, by omega⟩
    rw [Pi.single_eq_same] at e
    exact one_ne_zero e
  rw [← hc', smul_mul_smul_comm] at hu
  have h0 := mul_self_eq_zero.1 ((smul_eq_zero.1 hu).resolve_right
    fun h => ha2 ((pow_two _).trans h))
  rw [h0, zero_smul] at hc'
  exact DirectSum.of_injective n (hc'.symm.trans (map_zero _).symm)

end Duality

end Cech

namespace CechBorel

open TopComb.Cech

attribute [local instance] fixedAction

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] (hX : Finitistic X)
  (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X)) {m : ℕ}
  {a : CohomologyGroup (ZMod 2) X 0} {b : CohomologyGroup (ZMod 2) X m}
  (hb : Function.Bijective fun c : Fin 4 → ZMod 2 =>
    ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod 2) X) 0 a,
      DirectSum.of (CohomologyGroup (ZMod 2) X) m b,
      DirectSum.of (CohomologyGroup (ZMod 2) X) 0 a *
        DirectSum.of (CohomologyGroup (ZMod 2) X) m b] : Fin 4 → CohomologyRing (ZMod 2) X) j)
  (hN : ∀ i > 0 + m, Subsingleton (PairGroup (ZMod 2) X ∅ i))

include hG hX hT hb hN in
/-- **The case `n = 0`**: an open and closed part `D` of the fixed point set on which the class `a`
of degree zero is constant has total rank at most two, since `Ȟ^*(D; ℤ₂)` is spanned by the unit and
the image of a lift of `b`. -/
theorem totalRank_le_two {D : Set (MulAction.fixedPoints G X)} (hD : IsClopen D)
    (hne : D.Nonempty) {c : ZMod 2}
    (hc : groupMap (R := ZMod 2) (continuous_subtype_val : Continuous (Subtype.val : D → _)) 0
      (groupMap (R := ZMod 2) (X := MulAction.fixedPoints G X) continuous_subtype_val 0 a) =
        c • one PUnit.{1} D (ZMod 2))
    (hV : ∀ i > 0 + m, Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ i))
    [∀ i, FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) D ∅ i)] :
    totalRank (ZMod 2) D (0 + m) ≤ 2 := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  let ψ : BorelRing 2 G X →ₗ[ZMod 2] CohomologyRing (ZMod 2) D :=
    (partMap G X D).toLinearMap ∘ₗ fixedEval W hG X
  obtain ⟨α, hα⟩ := hT 0 a
  obtain ⟨β, hβ⟩ := hT m b
  let L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] CohomologyRing (ZMod 2) D :=
    Fintype.linearCombination (ZMod 2) ![1, ψ (DirectSum.of (BorelGroup 2 G X) m β)]
  have hL₁ : 1 ∈ LinearMap.range L := ⟨![1, 0], by
    simp [L, Fintype.linearCombination_apply, Fin.sum_univ_two]⟩
  have hLβ : ψ (DirectSum.of (BorelGroup 2 G X) m β) ∈ LinearMap.range L := ⟨![0, 1], by
    simp [L, Fintype.linearCombination_apply, Fin.sum_univ_two]⟩
  have hψ1 : ψ (DirectSum.of (BorelGroup 2 G X) 0 borelOne) = 1 :=
    (congrArg (partMap G X D) (fixedEval_one W hG)).trans (map_one _)
  have hψα : ψ (DirectSum.of (BorelGroup 2 G X) 0 α) = c • 1 := by
    refine DFinsupp.ext fun j => ?_
    refine (cohomologyRingMap_apply (continuous_subtype_val : Continuous (Subtype.val : D → _))
      (fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) 0 α)) j).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [fixedEval_apply_self, hα]
      refine hc.trans ?_
      exact (congrArg (c • ·) (DirectSum.of_eq_same (β := CohomologyGroup (ZMod 2) D) 0
        (one PUnit.{1} D (ZMod 2))).symm)
    · rw [fixedEval_apply_of_lt W hG hj, map_zero]
      refine Eq.trans ?_ (congrArg (c • ·) (DirectSum.of_eq_of_ne
        (β := CohomologyGroup (ZMod 2) D) 0 j (one PUnit.{1} D (ZMod 2)) hj.ne').symm)
      exact (smul_zero c).symm
  let P : ∀ k, Submodule (ZMod 2) (BorelGroup 2 G X k) := fun k =>
    (LinearMap.range L).comap (ψ ∘ₗ DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) k)
  have hall : ∀ {k : ℕ} (z : BorelGroup 2 G X k), z ∈ P k := fun {k} z => by
    refine mem_of_lifts W hG (fun g => smul_empty_subset g) P (fun {k j} hjk z hz => ?_)
      (fun k x => ?_) z
    · have e : ψ (DirectSum.of (BorelGroup 2 G X) k (wAct W k j z)) =
          ψ (DirectSum.of (BorelGroup 2 G X) j z) :=
        congrArg (partMap G X D) (fixedEval_wAct W hG hjk z)
      exact (congrArg (· ∈ LinearMap.range L) e).mpr hz
    · refine mem_of_sphereProduct_basis hb (fun k => (P k).map
        (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom)
          ⟨borelOne, (congrArg (· ∈ LinearMap.range L) hψ1).mpr hL₁, toCech_borelOne⟩
          ⟨α, (congrArg (· ∈ LinearMap.range L) hψα).mpr (Submodule.smul_mem _ c hL₁), hα⟩
          ⟨β, hLβ, hβ⟩
          ⟨borelCup rfl α β, ?_, (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
      have e : ψ (DirectSum.of (BorelGroup 2 G X) (0 + m) (borelCup rfl α β)) =
          c • ψ (DirectSum.of (BorelGroup 2 G X) m β) := by
        refine (congrArg ψ (borelOf_mul_of_eq rfl α β).symm).trans ?_
        refine ((congrArg (partMap G X D) (fixedEval_mul W hG _ _)).trans (map_mul _ _ _)).trans ?_
        refine (congrArg (· * _) hψα).trans ?_
        rw [smul_mul_assoc, one_mul]
        rfl
      exact (congrArg (· ∈ LinearMap.range L) e).mpr (Submodule.smul_mem _ c hLβ)
  have htop : LinearMap.range L = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨x, hx⟩ := surjective_cohomologyRingMap_of_isClopen (R := ZMod 2) hD hne y
    obtain ⟨z, hz⟩ := exists_fixedEval_eq W hG hX hN x
    have e : ψ (DirectSum.of (BorelGroup 2 G X) (0 + m + 1) z) = y :=
      (congrArg (partMap G X D) hz).trans hx
    exact (congrArg (· ∈ LinearMap.range L) e).mp (hall z)
  have h₁ := L.finrank_range_le
  rw [htop, finrank_top, finrank_fin_fun] at h₁
  refine le_trans (le_of_eq ?_) h₁
  exact (finrank_eq_sum_of_bounded (k := ZMod 2) (V := CohomologyGroup (ZMod 2) D) (N := 0 + m + 1)
    fun i hi => subsingleton_of_isClopen hD (hV i hi)).symm

end CechBorel

end TopComb
