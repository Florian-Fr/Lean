module

public import TopComb.CechBorel.InvolutionSquaresBinomial
public import TopComb.CechBorel.InvolutionSquaresEvaluation

/-!
# Involutions on pairs with two cohomology groups that are joined by a Steenrod square

Let the group `G` of order two act on a finitistic space `X` with fixed point set `F`, and let `A`
be a closed invariant subspace. Suppose that `Ȟⁱ(X, A; ℤ₂)` is `ℤ₂` for `i = n, n + k` and zero
otherwise, and that `Sqᵏ : Ȟⁿ(X, A; ℤ₂) → Ȟⁿ⁺ᵏ(X, A; ℤ₂)` is not zero.

* `CechBorel.involution_square_pair`: if `Ȟⁱ(F, A ∩ F; ℤ₂)` is `ℤ₂` for `i = q, q + r` and zero
  otherwise, and `r ≠ k`, then `q + r ≤ n`; if `r < k`, then `2 r = k` and
  `Sqʳ : Ȟ^q(F, A ∩ F; ℤ₂) → Ȟ^{q+r}(F, A ∩ F; ℤ₂)` is not zero; if `r > k`, then `r = k + 2 k i`
  for some `i > 0`.
* `CechBorel.not_involution_square_single`: for `k > 0` the groups `Ȟⁱ(F, A ∩ F; ℤ₂)` are not zero
  in more than one degree.

For `A` a fixed point this is Theorem VII.11.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 425. The proof uses the Cartan formula and the
binomial coefficients modulo two; it does not use the relations between the squares, and `k` need
not be known to be a power of two.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

attribute [local instance] fixedAction

section Lines

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- In a vector space of dimension one over `ℤ₂` every vector is a multiple of a given vector that
is not zero. -/
theorem exists_smul_of_rank_one (h : Module.rank (ZMod 2) V = 1) {v : V} (hv : v ≠ 0) (x : V) :
    ∃ c : ZMod 2, x = c • v := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).1 (Module.finrank_eq_of_rank_eq
    (h.trans Nat.cast_one.symm)) x
  exact ⟨c, hc.symm⟩

end Lines

variable {G : Type} [Group G] (hG : Nat.card G = 2)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] {A : Set X}
  [ContinuousConstSMul G X]

section Generation

variable (W : ClassifyingGenerators.{u} 2 G) (hA' : ∀ g : G, g • A ⊆ A)
  (hT : TotallyNonhomologous (G := G) 2 A)

include hG hA' hT in
/-- If the pair `(X, A)` is totally nonhomologous to zero and `α` lifts a class of degree `n` which
spans the cohomology in degrees below `N`, then `α` generates `Ȟ_G^*(X, A; ℤ₂)` in these degrees. -/
theorem exists_eq_smul_wAct {n N : ℕ} {α : HG 2 G A n}
    (hα : ∀ x : PairGroup (ZMod 2) X A n, ∃ c : ZMod 2,
      x = c • (toCech (G := G) A (Fp.{u} 2) n).hom α)
    (h0 : ∀ i < N, i ≠ n → Subsingleton (PairGroup (ZMod 2) X A i)) {m : ℕ} (hm : m < N)
    (z : HG 2 G A m) : ∃ c : ZMod 2, z = c • wAct W m n α := by
  let P : ∀ i, Submodule (ZMod 2) (HG 2 G A i) := fun i =>
    if i < N then Submodule.span (ZMod 2) {wAct W i n α} else ⊤
  have h := mem_of_lifts W hG hA' P (fun {m i} him z hz => ?_) (fun i x => ?_) z
  · rw [show P m = Submodule.span (ZMod 2) {wAct W m n α} from ite_eq_left hm] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨c, hc.symm⟩
  · by_cases hmN : m < N
    · rw [show P i = Submodule.span (ZMod 2) {wAct W i n α} from ite_eq_left (by omega)] at hz
      rw [show P m = Submodule.span (ZMod 2) {wAct W m n α} from ite_eq_left hmN]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_smul]
      refine Submodule.smul_mem _ c ?_
      by_cases hin : n ≤ i
      · rw [wAct_eq W (Nat.sub_add_cancel him), act_wAct W _ hin, wSign_eq_one (Or.inl rfl),
          one_smul]
        exact Submodule.mem_span_singleton_self _
      · rw [show wAct W (A := A) i n = 0 from dite_eq_right hin, LinearMap.zero_apply, map_zero]
        exact Submodule.zero_mem _
    · rw [show P m = ⊤ from ite_eq_right hmN]
      exact Submodule.mem_top
  · by_cases hi : i < N
    · rw [show P i = Submodule.span (ZMod 2) {wAct W i n α} from ite_eq_left hi]
      by_cases hin : i = n
      · subst hin
        obtain ⟨c, rfl⟩ := hα x
        refine ⟨c • α, Submodule.smul_mem _ c ?_, map_smul _ _ _⟩
        rw [wAct_self]
        exact Submodule.mem_span_singleton_self _
      · have := h0 i hi hin
        exact ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
    · obtain ⟨z, hz⟩ := hT i x
      exact ⟨z, (show P i = ⊤ from ite_eq_right hi) ▸ Submodule.mem_top, hz⟩

end Generation

variable [ParacompactSpace X] (hX : Finitistic X) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
  {n k : ℕ} (hr : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) X A i) =
    if i = n ∨ i = n + k then 1 else 0)
  (hS : Cech.sq A k n (n + k) (Nat.add_comm k n) ≠ 0)

include hG hX hA hA' hr hS in
/-- **The lift of the lower class.** There is a class `α ∈ Ȟⁿ_G(X, A; ℤ₂)` such that the restriction
of `Sqᵏ α` to the fixed point set is not `c tᵏ j^*(α)` for `k > 0`, and `Sqⁱ α = c tⁱ α` for
`i < k`. -/
theorem exists_square_lift (W : ClassifyingGenerators.{u} 2 G) :
    TotallyNonhomologous (G := G) 2 A ∧ ∃ α : HG 2 G A n,
      (∀ c : ZMod 2, 0 < k → ∃ l, fixedCoord W hG l (n + k)
        ((sq Set.univ A k n (n + k) (Nat.add_comm k n)).hom α) ≠ c • fixedCoord W hG l n α) ∧
      ∀ i < k, ∃ c : ZMod 2, ∀ l, fixedCoord W hG l (n + i)
        ((sq Set.univ A i n (n + i) (Nat.add_comm i n)).hom α) = c • fixedCoord W hG l n α := by
  have hz : ∀ i, ¬(i = n ∨ i = n + k) → Subsingleton (PairGroup (ZMod 2) X A i) := fun i hi =>
    rank_zero_iff.1 ((hr i).trans (ite_eq_right hi))
  have hrn := (hr n).trans (ite_eq_left (Or.inl rfl))
  have hrk := (hr (n + k)).trans (ite_eq_left (Or.inr rfl))
  -- the lift of the lower class
  obtain ⟨a, ha⟩ : ∃ a, (Cech.sq A k n (n + k) (Nat.add_comm k n)).hom a ≠ 0 := by
    by_contra! h
    exact hS (ModuleCat.hom_ext (LinearMap.ext h))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (map_zero _)
  have hTn := surjective_toCech_of_lowest hG hA' n (fun i hi => hz i (by omega))
    (Module.finrank_eq_of_rank_eq (hrn.trans Nat.cast_one.symm))
  obtain ⟨α, rfl⟩ := hTn a
  have hT : TotallyNonhomologous (G := G) 2 A := fun i x => by
    by_cases hin : i = n
    · subst hin
      exact hTn x
    by_cases hik : i = n + k
    · subst hik
      obtain ⟨c, rfl⟩ := exists_smul_of_rank_one hrk ha x
      exact ⟨c • (sq Set.univ A k n (n + k) (Nat.add_comm k n)).hom α,
        (map_smul _ _ _).trans (congrArg _ (toCech_sq_apply _ _ _ _ α))⟩
    · have := hz i (by tauto)
      exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨hT, α, fun c hk => ?_, fun i hi => ?_⟩
  · by_contra! h
    have e := ext_fixedCoord W hG hX hA hA' (N := n + k) (fun i hi => hz i (by omega)) hT
      (z' := c • wAct W (n + k) n α) fun l => (h l).trans (by
        rw [map_smul, fixedCoord_wAct W hG (Nat.le_add_right n k)])
    refine ha ((toCech_sq_apply _ _ _ _ α).symm.trans ((congrArg _ e).trans ?_))
    rw [map_smul, toCech_wAct W hG hA' (by omega), smul_zero]
  · obtain ⟨c, hc⟩ := exists_eq_smul_wAct hG W hA' hT (N := n + k) (α := α)
      (exists_smul_of_rank_one hrn ha0) (fun i hi hin => hz i (by omega))
      (by omega : n + i < n + k) ((sq Set.univ A i n (n + i) (Nat.add_comm i n)).hom α)
    exact ⟨c, fun l => by rw [hc, map_smul, fixedCoord_wAct W hG (Nat.le_add_right n i)]⟩

include hG hX hA hA' hr hS in
/-- **More than one group of the fixed point set is not zero** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.11.1, p. 425, the last remark): for `k > 0` the groups
`Ȟⁱ(F, A ∩ F; ℤ₂)` are not zero in more than one degree. -/
theorem not_involution_square_single (hk : 0 < k) (q : ℕ) : ¬ ∀ i, i ≠ q →
    Subsingleton (PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) i) := by
  intro hF
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨-, α, h, -⟩ := exists_square_lift hG hX hA hA' hr hS W
  obtain ⟨l, hl⟩ := h ((n - q).choose k) hk
  by_cases hlq : l = q
  · subst hlq
    refine hl ((fixedCoord_sq W hG _ l α).trans ?_)
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos k)) fun i _ hi => ?_]
    · rw [dite_eq_left (Nat.zero_le l)]
      exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.sq_zero l)) _)
    · split_ifs with h
      · have := hF (l - i) (by omega)
        rw [Subsingleton.elim (fixedCoord W hG (l - i) n α) 0, map_zero, smul_zero]
      · rfl
  · have := hF l hlq
    exact hl (Subsingleton.elim _ _)

variable {q r : ℕ} (hF : ∀ i, Module.rank (ZMod 2)
    (PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) i) =
      if i = q ∨ i = q + r then 1 else 0)

include hG hX hA hA' hr hS hF in
/-- **Involutions and Steenrod squares** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.11.1, p. 425, for a closed invariant subspace `A` in the place of the fixed point `x`):
let `Ȟⁱ(X, A; ℤ₂)` be `ℤ₂` for `i = n, n + k` and zero otherwise, let `Sqᵏ` be nonzero on
`Ȟⁿ(X, A; ℤ₂)`, and let `Ȟⁱ(F, A ∩ F; ℤ₂)` be `ℤ₂` for `i = q, q + r` and zero otherwise, `k ≠ r`.
Then `q + r ≤ n`. If `r < k`, then `2 r = k` and `Sqʳ` is nonzero on `Ȟ^q(F, A ∩ F; ℤ₂)`. If
`r > k`, then `r = k + 2 k i` for some `i > 0`. -/
theorem involution_square_pair (hkr : k ≠ r) :
    q + r ≤ n ∧
    (r < k → 2 * r = k ∧ Cech.sq (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) r q (q + r)
      (Nat.add_comm r q) ≠ 0) ∧
    (k < r → ∃ i, 0 < i ∧ r = k + 2 * k * i) := by
  have hz : ∀ i, ¬(i = q ∨ i = q + r) → Subsingleton (PairGroup (ZMod 2)
      (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) i) := fun i hi =>
    rank_zero_iff.1 ((hF i).trans (ite_eq_right hi))
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨hT, α, hα, hc⟩ := exists_square_lift hG hX hA hA' hr hS W
  have hk : 0 < k := by
    by_contra hk
    obtain rfl : k = 0 := by omega
    have hz' : ∀ i > n, Subsingleton (PairGroup (ZMod 2) X A i) := fun i hi =>
      rank_zero_iff.1 ((hr i).trans (ite_eq_right (by omega)))
    have e1 : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) X A i) = if i = n then 1 else 0 :=
      fun i => by simp [finrank, hr i, apply_ite Cardinal.toNat]
    have e2 : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) i) = if i = q ∨ i = q + r then 1 else 0 :=
      fun i => by simp [finrank, hF i, apply_ite Cardinal.toNat]
    have hle : ∀ i, (i = q ∨ i = q + r) → i ∈ Finset.range (n + 1) := fun i hi => by
      by_contra h
      have := subsingleton_fixed_of_large 2 hG A hA hA' hX n hz' i (by
        by_contra h'
        exact h (Finset.mem_range.2 (by omega)))
      have e3 : Module.rank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) i) = 0 := rank_zero_iff.2 this
      have h1 := (hF i).trans (ite_eq_left hi)
      rw [e3] at h1
      exact zero_ne_one h1
    have : ∀ i, FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) X A i) := fun i =>
      Module.rank_lt_aleph0_iff.1 (by
        rw [hr i]
        split_ifs
        exacts [Cardinal.one_lt_aleph0, Cardinal.aleph0_pos])
    have h1 := (sum_finrank_fixed_eq_iff 2 hG A hA hA' hX n hz').2 hT
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
      Finset.sum_ite_eq' _ n,
      ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self n)), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, ← Finset.card_eq_sum_ones] at h1
    have h2 := Finset.card_le_card (s := {q, q + r}) (t := (Finset.range (n + 1)).filter
      fun i => i = q ∨ i = q + r) fun i hi => by
        have hi : i = q ∨ i = q + r := by simpa using hi
        exact Finset.mem_filter.2 ⟨hle i hi, hi⟩
    rw [Finset.card_pair (by omega), h1] at h2
    omega
  have hr0 : 0 < r := by
    by_contra h
    exact not_involution_square_single hG hX hA hA' hr hS hk q fun i hi => hz i (by omega)
  have hco := fixedCoord_sq_of_two W hG hr0 (α := α) fun l h h' => by
    have := hz l (by tauto)
    exact Subsingleton.elim _ _
  have hrq := (hF q).trans (ite_eq_left (Or.inl rfl))
  have hrr := (hF (q + r)).trans (ite_eq_left (Or.inr rfl))
  set x := fixedCoord W hG q n α with hx
  set y := fixedCoord W hG (q + r) n α with hy
  set S := Cech.sq (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) r q (q + r)
    (Nat.add_comm r q) with hSdef
  -- the components of `Sqᵏ α` are not a multiple of those of `α`
  have hne : ∀ c : ZMod 2, ((n - q).choose k : ZMod 2) • x = c • x →
      ((n - (q + r)).choose k : ZMod 2) • y +
        (if r ≤ k then ((n - q).choose (k - r) : ZMod 2) • S.hom x else 0) = c • y → False := by
    intro c h₁ h₂
    obtain ⟨l, hl⟩ := hα c hk
    by_cases hlq : l = q
    · subst hlq
      exact hl ((hco k).1.trans h₁)
    by_cases hlr : l = q + r
    · subst hlr
      exact hl ((hco k).2.trans h₂)
    · have := hz l (by tauto)
      exact hl (Subsingleton.elim _ _)
  have hx0 : x ≠ 0 := fun h => hne ((n - (q + r)).choose k) (by rw [h, smul_zero, smul_zero])
    (by rw [h, map_zero, smul_zero, ite_self, add_zero])
  have hqn : q ≤ n := by
    by_contra h
    exact hx0 (fixedCoord_of_lt W hG (not_le.1 h) α)
  obtain ⟨v, hv⟩ : ∃ v : PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A)
      (q + r), v ≠ 0 := by
    have : Nontrivial (PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A)
      (q + r)) := rank_pos_iff_nontrivial.1 (hrr ▸ zero_lt_one)
    exact exists_ne 0
  obtain ⟨B, hB⟩ := exists_smul_of_rank_one hrr hv y
  obtain ⟨ε, hε⟩ := exists_smul_of_rank_one hrr hv (S.hom x)
  have hS0 : ε ≠ 0 → S ≠ 0 := by
    intro h h'
    rw [h'] at hε
    exact (smul_ne_zero h hv) hε.symm
  -- the binomial sums
  let f : ℕ → ZMod 2 := fun i => B * ((n - (q + r)).choose i + (n - q).choose i) +
    if r ≤ i then ε * ((n - q).choose (i - r) : ZMod 2) else 0
  have hfs : ∀ i, f i • v = ((n - (q + r)).choose i : ZMod 2) • y +
      (if r ≤ i then ((n - q).choose (i - r) : ZMod 2) • S.hom x else 0) -
        ((n - q).choose i : ZMod 2) • y := fun i => by
    have h2 : ∀ x : ZMod 2, -x = x := CharTwo.neg_eq
    simp only [f]
    rw [hB, hε, mul_add, ← h2 (B * ((n - q).choose i : ZMod 2))]
    split_ifs <;> module
  have hf0 : ∀ i, 0 < i → i < k → f i = 0 := fun i _ hi => by
    obtain ⟨c, hc⟩ := hc i hi
    have h₁ := (hco i).1.symm.trans (hc q)
    have h₂ := (hco i).2.symm.trans (hc (q + r))
    have h₃ : ((n - q).choose i : ZMod 2) = c := smul_left_injective (ZMod 2) hx0 h₁
    have h₄ : f i • v = 0 := by rw [hfs, h₂, h₃, sub_self]
    exact (smul_eq_zero.1 h₄).resolve_right hv
  have hfk : f k ≠ 0 := fun h => by
    have h₄ := hfs k
    rw [h, zero_smul] at h₄
    exact hne _ rfl (sub_eq_zero.1 h₄.symm)
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz2 B with rfl | rfl
  · exfalso
    simp only [f, zero_mul, zero_add] at hfk hf0
    have hrk : r ≤ k := by
      by_contra h
      exact hfk (ite_eq_right h)
    rw [ite_eq_left hrk] at hfk
    have h := hf0 r hr0 (by omega)
    rw [ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    rw [h, zero_mul] at hfk
    exact hfk rfl
  · have hqr : q + r ≤ n := by
      by_contra h
      rw [one_smul] at hB
      exact hv (hB.symm.trans (fixedCoord_of_lt W hG (not_le.1 h) α))
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hqr
    have e₁ : q + r + N - (q + r) = N := by omega
    have e₂ : q + r + N - q = N + r := by omega
    refine ⟨hqr, ?_⟩
    rcases first_binomial_sum hr0 (N := N) (ε := ε) (f := f)
      (fun i => by simp only [f, e₁, e₂, one_mul]) hf0 hfk with ⟨i, hi⟩ | ⟨h₁, h₂⟩
    · refine ⟨fun h => absurd h ?_, fun h => ⟨i, Nat.pos_of_ne_zero ?_, hi⟩⟩
      · rw [hi]
        exact not_lt.2 (Nat.le_add_right _ _)
      · rintro rfl
        exact hkr (by omega)
    · exact ⟨fun _ => ⟨h₂.symm, hS0 (h₁ ▸ one_ne_zero)⟩, fun h => by omega⟩

end TopComb.CechBorel
