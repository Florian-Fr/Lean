module

public import TopComb.CechBorel.DualityNonhomologous
public import TopComb.CechBorel.ProjectiveDehomogenize

/-!
# Coordinates in a free module over the cohomology of the classifying space

Let `(X, A)` be a pair with an action of a group `G` of prime order `p` that is totally
nonhomologous to zero, and let `l` be a section of the restriction `i^*` to the fibre. Every class
`z ∈ Ȟᵐ_G(X, A; ℤ_p)` is `∑_{i ≤ m} w_{m−i} · l(aᵢ)` for unique `aᵢ ∈ Ȟⁱ(X, A; ℤ_p)`, where `w_a`
generates `Hᵃ(BG; ℤ_p)`. This file studies the coordinate `aₙ` of `z`
(`CechBorel.coord`):

* `CechBorel.coord_wAct`: it vanishes on `w_{m−i} · z` for `z` of degree `i < n`, and it is `i^*(z)`
  for `i = n`;
* `CechBorel.coord_act`: it is linear over `H^*(BG; ℤ_p)`.

For a Poincaré duality pair of formal dimension `n` every class `z ≠ 0` of `Ȟ_G^*(X, A; ℤ_p)` has a
product `b z` with a class of `X` such that the coordinate of `b z` in degree `n` is not zero
(`CechBorel.exists_coord_pairCup_ne_zero`), and every class `z ≠ 0` of `Ȟ_G^*(X; ℤ_p)` has a product
with a class of `Ȟ_G^*(X, A; ℤ_p)` that is not zero (`CechBorel.exists_pairCup_ne_zero`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}

/-- **The product with the class `w_{m−i}`**, as a map `Ȟⁱ_G(X, A; ℤ_p) → Ȟᵐ_G(X, A; ℤ_p)`; it is
zero for `i > m`. -/
def wAct (m i : ℕ) : HG p G A i →ₗ[ZMod p] HG p G A m :=
  if h : i ≤ m then
    act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.sub_add_cancel h) (W.w (m - i))
  else 0

theorem wAct_eq {a m i : ℕ} (h : a + i = m) (z : HG p G A i) :
    wAct W m i z = act Set.univ A (trivialCoeff G (Fp.{u} p)) h (W.w a) z := by
  obtain rfl : a = m - i := by omega
  rw [wAct, dite_eq_left (by omega)]

theorem wAct_self (m : ℕ) (z : HG p G A m) : wAct W m m z = z := by
  rw [wAct_eq W (zero_add m), W.w_zero, one_act]

variable (p) in
/-- The factor `κ` in `w_a w_b = κ w_{a+b}`: it is `0` if `p`, `a` and `b` are odd, and `1`
otherwise. -/
def wSign (a b : ℕ) : ZMod p :=
  open Classical in if p = 2 ∨ Even a ∨ Even b then 1 else 0

theorem wSign_eq_one {a b : ℕ} (h : p = 2 ∨ Even a ∨ Even b) : wSign p a b = 1 := ite_eq_left h

theorem act_wAct {a m m' i : ℕ} (h : a + m = m') (hi : i ≤ m) (z : HG p G A i) :
    act Set.univ A (trivialCoeff G (Fp.{u} p)) h (W.w a) (wAct W m i z) =
      wSign p a (m - i) • wAct W m' i z := by
  rw [wAct_eq W (Nat.sub_add_cancel hi), wAct_eq W (by omega : a + (m - i) + i = m'),
    act_act _ _ rfl]
  by_cases hs : p = 2 ∨ Even a ∨ Even (m - i)
  · rw [W.mul rfl hs, wSign_eq_one hs, one_smul]
  · have hs' := hs
    push Not at hs'
    rw [W.mul_odd rfl hs'.1 hs'.2.1 hs'.2.2,
      map_zero, LinearMap.zero_apply, wSign, ite_eq_right hs, zero_smul]

/-- The class `w_a` passes through a product from the first factor. -/
theorem pairCup_wAct_left {m i j n n' : ℕ} (hi : i ≤ m) (h : m + j = n) (h' : i + j = n')
    (x : BorelGroup p G X i) (z : HG p G A j) :
    pairCup h (wAct W (A := (∅ : Set X)) m i x) z = wAct W n n' (pairCup h' x z) := by
  rw [wAct_eq W (Nat.sub_add_cancel hi), wAct_eq W (by omega : (m - i) + n' = n)]
  exact act_pairCup _ _ _ _ _ _ _

/-- The class `w_a` passes through a product from the second factor, up to sign. -/
theorem pairCup_wAct_right {m i j n n' : ℕ} (hi : i ≤ m) (h : j + m = n) (h' : j + i = n')
    (x : BorelGroup p G X j) (z : HG p G A i) :
    pairCup h x (wAct W m i z) =
      (-1 : ZMod p) ^ ((m - i) * j) • wAct W n n' (pairCup h' x z) := by
  rw [wAct_eq W (Nat.sub_add_cancel hi), wAct_eq W (by omega : (m - i) + n' = n)]
  exact pairCup_act _ _ _ _ _ _ _

/-- A linear map of vector spaces that is onto has a section. -/
theorem exists_section {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] {f : V →ₗ[k] V'} (hf : Function.Surjective f) :
    ∃ l : V' →ₗ[k] V, ∀ x, f (l x) = x :=
  let ⟨l, hl⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  ⟨l, fun x => LinearMap.congr_fun hl x⟩

section Coordinates

variable [ContinuousConstSMul G X] [T2Space X] (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A)

include hG hA in
/-- The products with classes of positive degree of `BG` restrict to zero on the fibre. -/
theorem toCech_act_succ {a r n : ℕ} (h : a + 1 + r = n) (w : HBG.{u} p G (a + 1))
    (z : HG p G A r) : (toCech (G := G) A (Fp.{u} p) n).hom
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) h w z) = 0 := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain rfl : a + r + 1 = n := by omega
  obtain ⟨v, rfl⟩ := (bijective_fromKernelConnecting_point hg a).2 w
  rw [act_apply, scalarPairing_eq_rightPairing]
  refine (congrArg _ (cup_pullPoint_connecting (coeffExact_const.{u} hg) hA rfl h v z)).trans ?_
  exact (exact_fromKernel_toCech p A hA hg (a + r)).apply_apply_eq_zero _

include hG hA in
theorem toCech_wAct {m i : ℕ} (h : i < m) (z : HG p G A i) :
    (toCech (G := G) A (Fp.{u} p) m).hom (wAct W m i z) = 0 := by
  rw [wAct_eq W (by omega : (m - i - 1) + 1 + i = m)]
  exact toCech_act_succ hG hA _ _ z

variable (l : ∀ i, PairGroup (ZMod p) X A i →ₗ[ZMod p] HG p G A i)
  (hl : ∀ i x, (toCech (G := G) A (Fp.{u} p) i).hom (l i x) = x)

/-- **The isomorphism** `(aᵢ) ↦ ∑_{i ≤ m} w_{m−i} · l(aᵢ)`. -/
def coordEquiv (m : ℕ) : (∀ i : Fin (m + 1), PairGroup (ZMod p) X A i) ≃ₗ[ZMod p] HG p G A m :=
  LinearEquiv.ofBijective (∑ i : Fin (m + 1), wAct W m i ∘ₗ l i ∘ₗ LinearMap.proj i) (by
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp
      (bijective_of_lifts p A hG l hl hA W.w W.ne_zero m)
    refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
    exact Finset.sum_congr rfl fun i _ => (wAct_eq W _ _).symm)

theorem coordEquiv_apply (m : ℕ) (x : ∀ i : Fin (m + 1), PairGroup (ZMod p) X A i) :
    coordEquiv W hG hA l hl m x = ∑ i : Fin (m + 1), wAct W m i (l i (x i)) :=
  LinearMap.sum_apply _ _ _

/-- **The coordinate `aₙ` of a class** `∑_{i ≤ m} w_{m−i} · l(aᵢ)` of degree `m`; it is zero for
`n > m`. -/
def coord (n m : ℕ) : HG p G A m →ₗ[ZMod p] PairGroup (ZMod p) X A n :=
  if h : n < m + 1 then
    LinearMap.proj (⟨n, h⟩ : Fin (m + 1)) ∘ₗ (coordEquiv W hG hA l hl m).symm.toLinearMap
  else 0

/-- **The expansion of a class.** -/
theorem sum_wAct_coord (m : ℕ) (z : HG p G A m) :
    ∑ i ∈ Finset.range (m + 1), wAct W m i (l i (coord W hG hA l hl i m z)) = z := by
  refine Eq.trans ?_ ((coordEquiv W hG hA l hl m).apply_symm_apply z)
  rw [coordEquiv_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord, dite_eq_left i.2]
  rfl

theorem coord_wAct_lift {n m i : ℕ} (hi : i ≤ m) (a : PairGroup (ZMod p) X A i) :
    (i ≠ n → coord W hG hA l hl n m (wAct W m i (l i a)) = 0) ∧
      ∀ h : i = n, coord W hG hA l hl n m (wAct W m i (l i a)) = h ▸ a := by
  classical
  have e : (coordEquiv W hG hA l hl m).symm (wAct W m i (l i a)) =
      Pi.single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) a := by
    rw [LinearEquiv.symm_apply_eq, coordEquiv_apply, Finset.sum_eq_single
      (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)), Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨fun h => ?_, ?_⟩
  · rw [coord]
    split_ifs with hn
    · refine (congrFun e ⟨n, hn⟩).trans (Pi.single_eq_of_ne ?_ _)
      exact fun h' => h (congrArg Fin.val h').symm
    · rfl
  · rintro rfl
    rw [coord, dite_eq_left (Nat.lt_succ_of_le hi)]
    exact (congrFun e ⟨i, _⟩).trans (Pi.single_eq_same _ _)

/-- In its own degree the coordinate is the restriction to the fibre. -/
theorem coord_self (m : ℕ) (z : HG p G A m) :
    coord W hG hA l hl m m z = (toCech (G := G) A (Fp.{u} p) m).hom z := by
  conv_rhs => rw [← sum_wAct_coord W hG hA l hl m z]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, wAct_self, hl]
  exact fun i hi => toCech_wAct W hG hA (Finset.mem_range.1 hi) _

/-- **The coordinate of `w_{m−i} · z`**: it is zero for `z` of degree `i < n`, and `i^*(z)` for
`i = n`. -/
theorem coord_wAct_of_lt {n m i : ℕ} (hi : i < n) (z : HG p G A i) :
    coord W hG hA l hl n m (wAct W m i z) = 0 := by
  by_cases him : i ≤ m
  · rw [← sum_wAct_coord W hG hA l hl i z, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [wAct_eq W (Nat.sub_add_cancel him), act_wAct W _ hj', map_smul,
      (coord_wAct_lift W hG hA l hl (hj'.trans him) _).1 (by omega), smul_zero]
  · rw [wAct, dite_eq_right him, LinearMap.zero_apply, map_zero]

theorem coord_wAct {n m : ℕ} (hn : n ≤ m) (z : HG p G A n) :
    coord W hG hA l hl n m (wAct W m n z) = (toCech (G := G) A (Fp.{u} p) n).hom z := by
  rw [← coord_self W hG hA l hl n z]
  conv_lhs => rw [← sum_wAct_coord W hG hA l hl n z]
  rw [map_sum, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, wAct_self]
  · exact (coord_wAct_lift W hG hA l hl hn _).2 rfl
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    refine (congrArg _ ((wAct_eq W (Nat.sub_add_cancel hn) _).trans
      (act_wAct W _ hj'.le _))).trans ?_
    rw [map_smul, (coord_wAct_lift W hG hA l hl (hj'.le.trans hn) _).1 hj'.ne, smul_zero]

/-- **The coordinate is linear over `H^*(BG; ℤ_p)`**: `(w_a · z)ₙ = κ zₙ` for `z` of degree
`m ≥ n`, where `w_a w_{m−n} = κ w_{a+m−n}`. -/
theorem coord_act {n a m m' : ℕ} (h : a + m = m') (hn : n ≤ m) (z : HG p G A m) :
    coord W hG hA l hl n m' (act Set.univ A (trivialCoeff G (Fp.{u} p)) h (W.w a) z) =
      wSign p a (m - n) • coord W hG hA l hl n m z := by
  conv_lhs => rw [← sum_wAct_coord W hG hA l hl m z]
  rw [map_sum, map_sum, Finset.sum_eq_single n]
  · rw [act_wAct W _ hn, map_smul]
    exact congrArg _ ((coord_wAct_lift W hG hA l hl (by omega) _).2 rfl)
  · intro j hj hjn
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [act_wAct W _ hj', map_smul, (coord_wAct_lift W hG hA l hl (by omega) _).1 hjn, smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h

/-- **A class that is not zero has a last coordinate that is not zero.** -/
theorem exists_last_coord {n : ℕ} (hn : ∀ i > n, Subsingleton (PairGroup (ZMod p) X A i)) {m : ℕ}
    {z : HG p G A m} (hz : z ≠ 0) : ∃ i ≤ m, i ≤ n ∧ coord W hG hA l hl i m z ≠ 0 ∧
      ∀ j, i < j → coord W hG hA l hl j m z = 0 := by
  classical
  have h₁ : ∃ i, coord W hG hA l hl i m z ≠ 0 := by
    by_contra! h
    refine hz ((sum_wAct_coord W hG hA l hl m z).symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [h i, map_zero, map_zero]
  have h₂ : ∀ i, coord W hG hA l hl i m z ≠ 0 → i ≤ m ∧ i ≤ n := fun i hi => by
    refine ⟨by_contra fun h => hi ?_, by_contra fun h => hi ?_⟩
    · rw [coord, dite_eq_right (by omega), LinearMap.zero_apply]
    · have := hn i (not_le.1 h)
      exact Subsingleton.elim _ _
  obtain ⟨i₀, hi₀⟩ := h₁
  have h₃ := Nat.findGreatest_spec (P := fun i => coord W hG hA l hl i m z ≠ 0) (h₂ i₀ hi₀).1 hi₀
  refine ⟨_, (h₂ _ h₃).1, (h₂ _ h₃).2, h₃, fun j hj => ?_⟩
  by_contra h
  exact absurd hj (not_lt.2 (Nat.le_findGreatest (h₂ j h).1 h))

end Coordinates

section Duality

variable [ContinuousConstSMul G X] [T2Space X] (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A)
  (l : ∀ i, PairGroup (ZMod p) X A i →ₗ[ZMod p] HG p G A i)
  (hl : ∀ i x, (toCech (G := G) A (Fp.{u} p) i).hom (l i x) = x) {n : ℕ}
  (hP : IsPoincareDualityPair (ZMod p) X A n)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X))

include hP hT in
/-- **Nondegeneracy for `Ȟ_G^*(X, A; ℤ_p)`**: for a class `z ≠ 0` there is a class `b` of `X` such
that the coordinate of `b z` in the formal dimension `n` is not zero. -/
theorem exists_coord_pairCup_ne_zero {m : ℕ} {z : HG p G A m} (hz : z ≠ 0) :
    ∃ (j : ℕ) (b : BorelGroup p G X j),
      coord W hG hA l hl n (j + m) (pairCup (rfl : j + m = j + m) b z) ≠ 0 := by
  obtain ⟨i, him, hin, hi, hj⟩ := exists_last_coord W hG hA l hl hP.subsingleton hz
  obtain ⟨j, h, u, hu⟩ := hP.exists_pairCup_ne_zero hi
  obtain ⟨b, rfl⟩ := hT j u
  refine ⟨j, b, ?_⟩
  rw [← sum_wAct_coord W hG hA l hl m z, map_sum, map_sum, Finset.sum_eq_single i]
  · rw [pairCup_wAct_right W him _ h, map_smul, coord_wAct W hG hA l hl (by omega),
      toCech_pairCup, hl]
    exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu
  · intro i' hi' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [pairCup_wAct_right W (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')) _ rfl, map_smul,
        coord_wAct_of_lt W hG hA l hl (by omega), smul_zero]
    · rw [hj i' hlt, map_zero, map_zero, map_zero, map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le him)) h

include W hG hA l hl hP hT in
/-- **Nondegeneracy for `Ȟ_G^*(X; ℤ_p)`**: a class `z ≠ 0` has a product with a class of
`Ȟ_G^*(X, A; ℤ_p)` that is not zero. -/
theorem exists_pairCup_ne_zero {m : ℕ} {z : BorelGroup p G X m} (hz : z ≠ 0) :
    ∃ (j : ℕ) (y : HG p G A j), pairCup (rfl : m + j = m + j) z y ≠ 0 := by
  choose l' hl'' using fun i => exists_section (hT i)
  obtain ⟨i, him, hin, hi, hj⟩ := exists_last_coord W hG (fun g => smul_empty_subset g) l' hl''
    hP.subsingleton_absolute hz
  obtain ⟨j, h, x, hx⟩ := hP.exists_pairCup_ne_zero' hi
  refine ⟨j, l j x, fun h0 => ?_⟩
  have e := congrArg (coord W hG hA l hl n (m + j)) h0
  rw [map_zero, ← sum_wAct_coord W hG (fun g => smul_empty_subset g) l' hl'' m z, map_sum,
    LinearMap.sum_apply, map_sum, Finset.sum_eq_single i] at e
  · rw [pairCup_wAct_left W him _ h, coord_wAct W hG hA l hl (by omega), toCech_pairCup, hl,
      hl''] at e
    exact hx e
  · intro i' hi' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [pairCup_wAct_left W (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')) _ rfl,
        coord_wAct_of_lt W hG hA l hl (by omega)]
    · rw [hj i' hlt, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le him)) h

end Duality

end TopComb.CechBorel
