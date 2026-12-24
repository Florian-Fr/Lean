module

public import TopComb.CechBorel.OddPrimeConnecting

/-!
# Lifts of classes that vanish at fixed points, for an odd prime

Let a group `G` of odd prime order `p` act on the finitistic space `X`, let `n ≤ m`, `0 < m`, and
let `a ∈ Ȟⁿ(X; ℤ_p)`, `b ∈ Ȟᵐ(X; ℤ_p)`.

* `CechBorel.exists_lift_atPoint_eq_zero`: under a condition on the groups `Ȟʲ(X; ℤ_p)`, `j < n`,
  the class `a` has a lift to `Ȟ_Gⁿ(X; ℤ_p)` that vanishes at a given fixed point, up to a constant
  if `n = 0`;
* `CechBorel.exists_connecting_eq_smul`: the difference `π(b) ∈ Ȟᵐ_G(X; I)` is a multiple of
  `D(w_{m−1−n} α)`, for a lift `α` of `a` that vanishes at a fixed point;
* `CechBorel.exists_cup_ne_zero`: if the transfer of `b` is zero, then there is a class
  `γ ∈ Ȟ_G^{m+1}(X; ℤ_p)` that vanishes at a given fixed point such that `α γ` does not vanish on
  the fixed point set.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

attribute [local instance] fixedAction

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  (hG : Nat.card G = p)

section Multiples

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}

include hG in
/-- The products of a class of `BG` with the classes `w_{j−i} z`, `i ≤ j`, are multiples of the
classes `w_{n−i} z`. -/
theorem exists_act_wAct_eq {a j n i : ℕ} (h : a + j = n) (w : HBG.{u} p G a) (z : HG p G A i) :
    ∃ c : ZMod p, act Set.univ A (trivialCoeff G (Fp.{u} p)) h w (wAct W j i z) =
      c • wAct W n i z := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG p hG a) (W.ne_zero a) w
  by_cases hi : i ≤ j
  · refine ⟨c * wSign p a (j - i), ?_⟩
    rw [map_smul, LinearMap.smul_apply, act_wAct W h hi, mul_smul]
  · refine ⟨0, ?_⟩
    rw [wAct, dite_eq_right hi, LinearMap.zero_apply, map_zero, zero_smul]

/-- The product with `t` maps `w_{j−i} z` to a multiple of `w_{j+2−i} z` that is not zero. -/
theorem exists_tTwo_act_wAct_eq (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {B : Set Y} {j i : ℕ},
      i ≤ j → ∀ z : HG p G B i, act Set.univ B (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 j)
        (tTwo p hG g hg) (wAct W j i z) = c • wAct W (j + 2) i z := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG p hG 2) (W.ne_zero 2)
    (tTwo.{u} p hG g hg)
  refine ⟨c, fun h0 => ?_, fun {Y _ _ B j i} hi z => ?_⟩
  · rw [h0, zero_smul] at hc
    have h := (bijective_tTwo p hG g hg 0).1.ne (classifyingOne_ne_zero (G := G) p)
    rw [map_zero, ← hc, map_zero, LinearMap.zero_apply] at h
    exact h rfl
  · rw [← hc, map_smul, LinearMap.smul_apply, act_wAct W _ hi, wSign_eq_one (.inr (.inl even_two)),
      one_smul]

end Multiples

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

include hG in
/-- **A multiple of `w_j` with `t y = 0` is zero** if `G` has a fixed point; more generally the
coefficient of `w_j` is zero for a combination of `w_j` and `w_{j−n} α`, where `α` vanishes at a
fixed point. -/
theorem eq_zero_of_tTwo_act (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (x : MulAction.fixedPoints G X) {n j : ℕ} {α : BorelGroup p G X n} (hα : atPoint x n α = 0)
    (hnj : n ≤ j) {c c' : ZMod p}
    (h : act Set.univ ∅ (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 j) (tTwo p hG g hg)
      (c • wAct W j 0 borelOne + c' • wAct W j n α : BorelGroup p G X j) = 0) : c = 0 := by
  obtain ⟨d, hd, e⟩ := exists_tTwo_act_wAct_eq W hG g hg
  rw [map_add, map_smul, map_smul, e (Nat.zero_le j), e hnj] at h
  have h' := congrArg (atPoint x (j + 2)) h
  rw [map_add, map_smul, map_smul, map_smul, map_smul, atPoint_wAct W x α, hα, map_zero, smul_zero,
    smul_zero, add_zero, map_zero, smul_smul] at h'
  exact (mul_eq_zero.1 ((smul_eq_zero.1 h').resolve_right
    (atPoint_wAct_one_ne_zero W x (j + 2)))).resolve_right hd

include hG in
/-- Every class has a multiple of `w_n` with the same value at a fixed point. -/
theorem exists_atPoint_sub_eq_zero (x : MulAction.fixedPoints G X) {n : ℕ}
    (y : BorelGroup p G X n) :
    ∃ c : ZMod p, atPoint x n (y - c • wAct W n 0 borelOne) = 0 := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG p hG n)
    (atPoint_wAct_one_ne_zero W x n) (atPoint x n y)
  exact ⟨c, by rw [map_sub, map_smul, hc, sub_self]⟩

variable [ContinuousConstSMul G X] [T2Space X]

variable {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

/-- The subspace spanned by the classes `w_j` and `w_{j−n} α`. -/
def liftSpan {n : ℕ} (α : BorelGroup p G X n) (j : ℕ) : Submodule (ZMod p) (BorelGroup p G X j) :=
  Submodule.span (ZMod p) {wAct W j 0 borelOne, wAct W j n α}

include hG in
omit [ContinuousConstSMul G X] [T2Space X] in
theorem act_mem_liftSpan {n : ℕ} (α : BorelGroup p G X n) {a j k : ℕ} (h : a + j = k)
    (w : HBG.{u} p G a) (y : BorelGroup p G X j) (hy : y ∈ liftSpan W α j) :
    act Set.univ ∅ (trivialCoeff G (Fp.{u} p)) h w y ∈ liftSpan W α k := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  | mem y hy =>
    rcases hy with rfl | rfl
    · obtain ⟨c, hc⟩ := exists_act_wAct_eq W hG h w (borelOne : BorelGroup p G X 0)
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (.inl rfl))
    · obtain ⟨c, hc⟩ := exists_act_wAct_eq W hG h w α
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (.inr rfl))

variable {n : ℕ} {a : CohomologyGroup (ZMod p) X n}

include hG in
/-- **Lifts that vanish at a fixed point.** Let `Ȟ⁰(X; ℤ_p)` consist of the constants and let
`Ȟʲ(X; ℤ_p) = 0` for `0 < j < n`, if `n ≥ 1`. If `g^* a = a` for a class `a` of degree `n`, then
there is a class of `Ȟ_Gⁿ(X; ℤ_p)` that vanishes at the fixed point `x` and restricts to
`a − c · w_n` for a constant `c`; note that `w_n` restricts to zero for `n ≥ 1`. -/
theorem exists_lift_atPoint_eq_zero [Finite G] (x : MulAction.fixedPoints G X)
    (ha : (kernelToCech (G := G) p ∅ smul_empty_subset n).hom
      ((diffToKernel (p := p) ∅ smul_empty_subset hg n).hom a) = 0)
    (h0 : 0 < n → ∀ y : CohomologyGroup (ZMod p) X 0, ∃ c : ZMod p, c • one PUnit.{1} X _ = y)
    (h1 : ∀ j, 0 < j → j < n → Subsingleton (CohomologyGroup (ZMod p) X j)) :
    ∃ (α : BorelGroup p G X n) (c : ZMod p), atPoint x n α = 0 ∧
      (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a - c •
        (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne) := by
  have hl : ∃ α, (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a := by
    cases n with
    | zero => exact exists_lift_zero hg smul_empty_subset ha
    | succ n =>
      obtain ⟨y, hy, ht⟩ := exists_connecting_eq hG hg smul_empty_subset ha
      have hy' : y ∈ liftSpan W (0 : BorelGroup p G X 0) n := by
        have key : ∀ j < n + 1, ∀ z : CohomologyGroup (ZMod p) X j,
            ∃ y ∈ liftSpan W (0 : BorelGroup p G X 0) j,
              (toCech (G := G) (∅ : Set X) (Fp.{u} p) j).hom y = z := fun j hj z => by
          cases j with
          | zero =>
            obtain ⟨c, rfl⟩ := h0 (Nat.succ_pos n) z
            refine ⟨c • wAct W 0 0 borelOne, Submodule.smul_mem _ c
              (Submodule.subset_span (.inl rfl)), ?_⟩
            rw [map_smul, wAct_self, toCech_borelOne]
          | succ j =>
            have := h1 (j + 1) (Nat.succ_pos j) hj
            exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩
        exact mem_of_lifts_of_lt hG smul_empty_subset _ (act_mem_liftSpan W hG 0)
          (fun j hj => key j (by omega)) y (key n (Nat.lt_succ_self n) _)
      obtain ⟨c, c', rfl⟩ := Submodule.mem_span_pair.1 hy'
      have hc := eq_zero_of_tTwo_act W hG g hg x (map_zero _) (Nat.zero_le n) ht
      rw [hc, zero_smul, map_zero, smul_zero, add_zero, map_zero] at hy
      exact (exact_toCech_diff p ∅ smul_empty_subset hg (n + 1) a).1 hy.symm
  obtain ⟨α, rfl⟩ := hl
  obtain ⟨c, hc⟩ := exists_atPoint_sub_eq_zero W hG x α
  exact ⟨_, c, hc, by rw [map_sub, map_smul]⟩

include hG in
/-- **The difference of a class `b` of degree `k + 1`**: if `g^* b = b` and the classes of degree at
most `k` are the restrictions of combinations of `w_j` and `w_{j−n} α`, where `α` vanishes at a
fixed point, then `π(b)` is a multiple of `D(w_{k−n} α)`. -/
theorem exists_connecting_eq_smul [Finite G] (x : MulAction.fixedPoints G X)
    {α : BorelGroup p G X n} (hα : atPoint x n α = 0) {k : ℕ} (hnk : n ≤ k)
    (hl : ∀ j ≤ k, ∀ z : CohomologyGroup (ZMod p) X j, ∃ y ∈ liftSpan W α j,
      (toCech (G := G) (∅ : Set X) (Fp.{u} p) j).hom y = z)
    {b : CohomologyGroup (ZMod p) X (k + 1)}
    (hb : (kernelToCech (G := G) p ∅ smul_empty_subset (k + 1)).hom
      ((diffToKernel (p := p) ∅ smul_empty_subset hg (k + 1)).hom b) = 0) :
    ∃ c : ZMod p, (diffToKernel (p := p) (G := G) ∅ smul_empty_subset hg (k + 1)).hom b =
      (toKernelConnecting p ∅ smul_empty_subset k).hom (c • wAct W k n α : BorelGroup p G X k) := by
  obtain ⟨y, hy, ht⟩ := exists_connecting_eq hG hg smul_empty_subset hb
  obtain ⟨c, c', rfl⟩ := Submodule.mem_span_pair.1 (mem_of_lifts_of_lt hG smul_empty_subset _
    (act_mem_liftSpan W hG α) (fun j hj => hl j (by omega)) y (hl k le_rfl _))
  have hc := eq_zero_of_tTwo_act W hG g hg x hα hnk ht
  rw [hc, zero_smul, zero_add] at hy
  exact ⟨c', hy.symm⟩

include W hG hg in
/-- **Products that do not vanish on the fixed point set.** Let `Ȟⁱ(X; ℤ_p) = 0` for `i > d`, let
`g^*` be the identity in degree `d`, let `α ∈ Ȟ_Gⁿ(X; ℤ_p)` and let `b` be a class of degree
`d − n ≥ 1` with transfer zero such that `i^*(α) b ≠ 0`. Then for each fixed point `y` there is a
class `γ` of degree `d − n + 1` that vanishes at `y` such that `α γ` does not vanish on the fixed
point set. -/
theorem exists_cup_ne_zero [Finite G] [ParacompactSpace X] (hX : Finitistic X) {d : ℕ}
    (hd : ∀ i > d, Subsingleton (PairGroup (ZMod p) X ∅ i))
    (hπ : ∀ h : PairGroup (ZMod p) X ∅ d, (kernelToCech p ∅ smul_empty_subset d).hom
      ((diffToKernel (p := p) (G := G) ∅ smul_empty_subset hg d).hom h) = 0)
    (y : MulAction.fixedPoints G X) (α : BorelGroup p G X n) {k : ℕ} (hk : n + (k + 1) = d)
    {b : CohomologyGroup (ZMod p) X (k + 1)}
    (hb : (finiteTransfer (G := G) p ∅ smul_empty_subset (k + 1)).hom b = 0)
    (hab : ringCup hk ((toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α) b ≠ 0) :
    ∃ γ : BorelGroup p G X (k + 2), atPoint y (k + 2) γ = 0 ∧
      pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
        val_smul_fixed (Set.empty_subset _) (d + 1)
          (borelCup (by omega : n + (k + 2) = d + 1) α γ) ≠ 0 := by
  obtain ⟨ζ, rfl⟩ := (exact_kernelToCech_transfer p ∅ smul_empty_subset (k + 1) b).1 hb
  obtain ⟨c, hc⟩ := exists_atPoint_sub_eq_zero W hG y
    ((fromKernelConnecting (p := p) (∅ : Set X) smul_empty_subset hg (k + 1)).hom ζ)
  obtain ⟨c', hc', e⟩ := exists_tTwo_act_wAct_eq W hG g hg
  have e' := e (B := (∅ : Set X)) (Nat.zero_le k) borelOne
  rw [tTwo_act p ∅ smul_empty_subset hG g hg k] at e'
  let ζ' : HK p G (∅ : Set X) (k + 1) := ζ - (c * c'⁻¹) •
    (toKernelConnecting p ∅ smul_empty_subset k).hom (wAct W k 0 borelOne : BorelGroup p G X k)
  have h₁ : (fromKernelConnecting (p := p) (∅ : Set X) smul_empty_subset hg (k + 1)).hom ζ' =
      (fromKernelConnecting (p := p) (∅ : Set X) smul_empty_subset hg (k + 1)).hom ζ -
        c • wAct W (k + 2) 0 borelOne := by
    rw [map_sub, map_smul, e', smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one]
  have h₂ : (kernelToCech (G := G) p (∅ : Set X) smul_empty_subset (k + 1)).hom ζ' =
      (kernelToCech p ∅ smul_empty_subset (k + 1)).hom ζ := by
    rw [map_sub, map_smul, (exact_toKernel_kernelToCech p ∅ smul_empty_subset
      k).apply_apply_eq_zero, smul_zero, sub_zero]
  refine ⟨_, hc, fun h0 => ?_⟩
  rw [← h₁] at h0
  refine restrict_fromKernelConnecting_ne_zero hG hg hX hd hπ (z := kernelCup p hk α ζ') ?_ ?_
  · rw [kernelToCech_kernelCup, h₂]
    exact hab
  · rw [fromKernelConnecting_kernelCup smul_empty_subset hg hk (by omega), map_smul]
    exact (congrArg _ h0).trans (smul_zero _)

end TopComb.CechBorel
