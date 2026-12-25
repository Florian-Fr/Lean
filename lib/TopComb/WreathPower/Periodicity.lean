module

public import TopComb.WreathPower.CyclicComplex
public import TopComb.WreathPower.Decomposition
public import TopComb.Cohomology.ReducedPower.Rotation
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-!
# Injectivity of the periodicity

Let `p` be prime, `F` a field of characteristic `p`, and let the cyclic group of order `p` rotate
the variables of the multilinear forms on a simplicial module `V`. A cocycle of degree `n` of the
total complex `WreathPower.CyclicComplex` is also a cocycle of degree `n + 2`; this is the
periodicity.

* `WreathPower.isCob_of_isCob_add_two`: **if the component in the top degree of a cocycle of
  degree `n` is a coboundary and the cocycle is a coboundary in degree `n + 2`, then it is a
  coboundary in degree `n`.** Here `V` is a simplicial module with finite dimensional modules
  spanned by degenerate elements in large degrees.

The proof decomposes `V` into normalized cochains and cocycles of simplices. The tuples of summands
that are not constant are permuted freely by the rotation, and they are treated by a contraction of
the periodic resolution (`WreathPower.CyclicComplex.isCob_trace`). For the constant tuples the
cohomology is concentrated in one degree and at most one-dimensional
(`WreathPower.CyclicComplex.isCob_of_isCob_add_two_of_concentrated`).
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower

/-! ### Cyclic actions on cosimplicial modules -/

section Action

variable {F : Type} [CommRing F] {M N : CosimplicialModule F} {p : ℕ}

/-- The complex of a cosimplicial module with an action of the cyclic group. -/
abbrev ofAction (R : CyclicAction p M) : CyclicComplex F p where
  obj := M.obj
  addCommGroup := M.addCommGroup
  module := M.module
  d := M.d
  d_d := M.d_d
  rot m := (R.act 1).app m
  rot_pow m := by
    have h : ∀ i : ℕ, ((R.act 1).app m) ^ i = (R.act (i : ZMod p)).app m := by
      intro i
      induction i with
      | zero => rw [pow_zero, Nat.cast_zero]; exact LinearMap.ext fun x => (R.act_zero x).symm
      | succ i ih =>
        rw [pow_succ, ih, Nat.cast_succ]
        exact LinearMap.ext fun x => (R.act_add _ _ x).symm
    rw [h, ZMod.natCast_self]
    exact LinearMap.ext fun x => R.act_zero x
  rot_d x := (R.act 1).app_d x

theorem rot_pow_ofAction (R : CyclicAction p M) {m : ℕ} (x : M.obj m) (i : ℕ) :
    ((ofAction R).rot m ^ i) x = (R.act (i : ZMod p)).app m x := by
  induction i generalizing x with
  | zero => rw [pow_zero, Nat.cast_zero, R.act_zero]; rfl
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, R.act_add, ← ih]
    rfl

theorem mem_cob_ofAction (R : CyclicAction p M) {m : ℕ} {x : M.obj m} :
    x ∈ (ofAction R).cob m ↔ x ∈ M.cob m := by
  cases m <;> exact Iff.rfl

theorem exactAt_ofAction {R : CyclicAction p M} {m : ℕ} (h : M.ExactAt m) :
    (ofAction R).ExactAt m := fun x hx => (mem_cob_ofAction R).2 (h x hx)

/-- An equivariant map of cosimplicial modules as a map of complexes. -/
abbrev homOfAction {R : CyclicAction p M} {S : CyclicAction p N} (φ : CosimplicialModule.Hom M N)
    (h : ∀ {m : ℕ} (x : M.obj m), φ.app m ((R.act 1).app m x) = (S.act 1).app m (φ.app m x)) :
    CyclicComplex.Hom (ofAction R) (ofAction S) where
  app := φ.app
  app_d x := φ.app_d x
  app_rot x := h x

end Action

namespace CyclicComplex

variable {F : Type} [Field F] {p : ℕ} {M : CyclicComplex F p}

/-! ### The trace -/

section Trace

variable {A : Type*} [Ring A] (T E : A) (p : ℕ)

/-- The sum of the conjugates of `E` by the powers of `T`. -/
def trace : A := ∑ a ∈ range p, T ^ a * E * T ^ (p - a)

/-- The contraction `∑ₐ (1 + T + ⋯ + Tᵃ⁻¹) E Tᵖ⁻ᵃ`. -/
def contraction : A := ∑ a ∈ range p, (∑ l ∈ range a, T ^ l) * E * T ^ (p - a)

variable {T p}

theorem sum_pow_sub (hT : T ^ p = 1) : ∑ a ∈ range p, T ^ (p - a) = ∑ a ∈ range p, T ^ a := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [← sum_range_reflect, sum_range_succ, sum_range_succ', pow_zero]
    refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) ?_
    · rw [mem_range] at ha
      exact congrArg _ (by omega)
    · rw [show p + 1 - (p + 1 - 1 - p) = p + 1 by omega, hT]

theorem sub_one_mul_contraction (hT : T ^ p = 1) :
    (T - 1) * contraction T E p + E * ∑ a ∈ range p, T ^ a = trace T E p := by
  rw [← sum_pow_sub hT, contraction, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← mul_assoc, mul_geom_sum, sub_mul, sub_mul, one_mul, sub_add_cancel]

theorem contraction_mul_sub_one :
    contraction T E p * (T - 1) + (∑ a ∈ range p, T ^ a) * (E * T) = trace T E p := by
  have h : ∑ a ∈ range p, (∑ l ∈ range a, T ^ l) * E * T ^ (p - a + 1) +
      (∑ a ∈ range p, T ^ a) * (E * T) =
        ∑ a ∈ range p, (∑ l ∈ range (a + 1), T ^ l) * E * T ^ (p - a) := by
    have h₁ := sum_range_succ (fun a => (∑ l ∈ range a, T ^ l) * E * T ^ (p - a + 1)) p
    rw [sum_range_succ', range_zero, sum_empty, zero_mul, zero_mul, add_zero, Nat.sub_self,
      zero_add, pow_one, mul_assoc _ E T] at h₁
    rw [← h₁]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [show p - (a + 1) + 1 = p - a by omega]
  rw [mul_sub, mul_one, contraction, sum_mul]
  simp only [mul_assoc _ _ T, ← pow_succ]
  rw [sub_add_eq_add_sub, h, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sub_mul, ← sub_mul, sum_range_succ, add_sub_cancel_left]

end Trace

theorem commute_rot_pow (i : ℕ) {m : ℕ} (x : M.obj m) :
    (M.rot (m + 1) ^ i) (M.d m x) = M.d m ((M.rot m ^ i) x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, M.rot_d, ih]

/-- **Traces are coboundaries**: if the top component of a cocycle `A` is zero, then the sum of the
conjugates of an operator `E` that commutes with the differential maps `A` to a coboundary. -/
theorem isCob_trace (E : ∀ m, Module.End F (M.obj m))
    (hE : ∀ {m : ℕ} (x : M.obj m), E (m + 1) (M.d m x) = M.d m (E m x)) {n : ℕ}
    {A : ∀ m, M.obj m} (hA : M.IsCocycle n A) (h₀ : A n = 0) :
    M.IsCob n fun m => trace (M.rot m) (E m) p (A m) := by
  let c : ℕ → ∀ m, Module.End F (M.obj m) := fun j m =>
    if Even j then E m * M.rot m else contraction (M.rot m) (E m) p
  have hc : ∀ (j m : ℕ) (x : M.obj m),
      c (j + 1) m (M.op (j + 1) m x) + M.op j m (c j m x) = trace (M.rot m) (E m) p x := by
    intro j m x
    by_cases hj : Even j
    · have hj' : ¬ Even (j + 1) := by rwa [Nat.even_add_one, not_not]
      rw [op_of_even hj, op_of_not_even hj', ← contraction_mul_sub_one]
      simp only [c, ite_eq_left hj, ite_eq_right hj']
      rfl
    · have hj' : Even (j + 1) := by rwa [Nat.even_add_one]
      rw [op_of_not_even hj, op_of_even hj', ← sub_one_mul_contraction (E m) (M.rot_pow m)]
      simp only [c, ite_eq_left hj', ite_eq_right hj]
      have h : M.rot m (M.norm m x) = M.norm m x :=
        sub_eq_zero.1 (LinearMap.congr_fun (rot_sub_one_mul_norm m) x)
      change E m (M.rot m (M.norm m x)) + _ = _ + E m (M.norm m x)
      rw [h, add_comm]
      rfl
  have hd : ∀ (j : ℕ) {m : ℕ} (x : M.obj m), c j (m + 1) (M.d m x) = M.d m (c j m x) := by
    intro j m x
    by_cases hj : Even j
    · simp only [c, ite_eq_left hj]
      change E (m + 1) (M.rot (m + 1) (M.d m x)) = M.d m (E m (M.rot m x))
      rw [M.rot_d, hE]
    · simp only [c, ite_eq_right hj, contraction, LinearMap.sum_apply, map_sum, sum_mul]
      refine sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
      change (M.rot (m + 1) ^ l) (E (m + 1) ((M.rot (m + 1) ^ (p - a)) (M.d m x))) =
        M.d m ((M.rot m ^ l) (E m ((M.rot m ^ (p - a)) x)))
      rw [commute_rot_pow, hE, commute_rot_pow]
  have hz : ∀ m, n ≤ m → A m = 0 := fun m hm => by
    rcases hm.eq_or_lt with rfl | h
    · exact h₀
    · exact hA.eq_zero m h
  refine ⟨fun m => c (n - m) m (A m), fun m hm => by dsimp only; rw [hz m hm, map_zero], ?_⟩
  funext m
  cases m with
  | zero =>
    change _ = M.op n 0 (c (n - 0) 0 (A 0))
    rw [Nat.sub_zero, ← hc n 0, hA.op_zero, map_zero, zero_add]
  | succ m =>
    change _ = M.d m (c (n - m) m (A m)) + M.op (n - (m + 1)) (m + 1) (c _ (m + 1) (A (m + 1)))
    rcases Nat.lt_or_ge m n with hm | hm
    · rw [← hd, hA.d_eq m hm.le, ← hc (n - (m + 1)) (m + 1), show n - (m + 1) + 1 = n - m by omega]
    · rw [hz m hm, hz (m + 1) (by omega)]
      simp only [map_zero, add_zero]

/-- The square of the differential of the total complex, with alternating signs. -/
theorem total_neg_one_pow_total {n : ℕ} {B : ∀ m, M.obj m} (h : ∀ m, n ≤ m → B m = 0) :
    M.total (n + 1) (fun m => (-1 : F) ^ m • M.total n B m) = 0 := by
  have hc := isCocycle_total h
  funext m
  cases m with
  | zero =>
    change M.op (n + 1) 0 ((-1 : F) ^ 0 • M.total n B 0) = 0
    rw [map_smul, hc.op_zero, smul_zero]
  | succ m =>
    change M.d m ((-1 : F) ^ m • M.total n B m) +
      M.op (n + 1 - (m + 1)) (m + 1) ((-1 : F) ^ (m + 1) • M.total n B (m + 1)) = 0
    rw [map_smul, map_smul, pow_succ, mul_neg_one, neg_smul, Nat.add_sub_add_right]
    rcases Nat.lt_or_ge n m with hm | hm
    · rw [hc.eq_zero m hm, hc.eq_zero (m + 1) (by omega), map_zero, map_zero, smul_zero, neg_zero,
        add_zero]
    · rw [hc.d_eq m hm, add_neg_cancel]

/-! ### One-dimensional cohomology -/

section Concentrated

variable [Fact p.Prime] [CharP F p]

/-- **The action on one-dimensional cohomology is trivial** in characteristic `p`. -/
theorem op_mem_cob_of_dependent {q : ℕ}
    (hM : ∀ x y : M.obj q, M.d q x = 0 → M.d q y = 0 →
      ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ M.cob q)
    {x : M.obj q} (hx : M.d q x = 0) (j : ℕ) : M.op j q x ∈ M.cob q := by
  have hd : ∀ y, M.d q y = 0 → M.d q ((M.rot q - 1) y) = 0 := fun y hy => by
    rw [← op_one, ← op_d, hy, map_zero]
  have h₁ : (M.rot q - 1) x ∈ M.cob q := by
    by_contra hne
    have hx' : x ∉ M.cob q := fun h => hne (by rw [← op_one]; exact op_mem_cob 1 h)
    obtain ⟨a, b, hab, h⟩ := hM x ((M.rot q - 1) x) hx (hd x hx)
    have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at h
      have ha : a ≠ 0 := hab.resolve_right fun h => h rfl
      exact hx' ((Submodule.smul_mem_iff _ ha).1 h)
    -- modulo coboundaries `T - 1` is the multiplication by `r`
    obtain ⟨r, hr⟩ : ∃ r : F, (M.rot q - 1) x - r • x ∈ M.cob q := by
      refine ⟨-(b⁻¹ * a), ?_⟩
      have := Submodule.smul_mem _ b⁻¹ h
      rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, add_comm,
        ← sub_neg_eq_add, ← neg_smul] at this
    have hpow : ∀ i : ℕ, ((M.rot q - 1) ^ i) x - r ^ i • x ∈ M.cob q := by
      intro i
      induction i with
      | zero => rw [pow_zero, pow_zero, one_smul, one_apply_eq_self, sub_self]
                exact Submodule.zero_mem _
      | succ i ih =>
        have h₂ := op_mem_cob 1 ih
        rw [op_one, map_sub, map_smul] at h₂
        have h₃ := Submodule.add_mem _ h₂ (Submodule.smul_mem _ (r ^ i) hr)
        rw [smul_sub, sub_add_sub_cancel, smul_smul, ← pow_succ] at h₃
        rw [pow_succ']
        exact h₃
    have hT : (M.rot q - 1) ^ p = 0 := by
      rcases subsingleton_or_nontrivial (M.obj q) with _ | _
      · exact Subsingleton.elim _ _
      · have : CharP (Module.End F (M.obj q)) p :=
          charP_of_injective_algebraMap (algebraMap F (Module.End F (M.obj q))).injective p
        rw [sub_pow_char_of_commute p (Commute.one_right _), M.rot_pow, one_pow, sub_self]
    have hr0 : r = 0 := by
      by_contra hr0
      have := hpow p
      rw [hT, LinearMap.zero_apply, zero_sub, ← neg_smul] at this
      exact hx' ((Submodule.smul_mem_iff _ (neg_ne_zero.2 (pow_ne_zero p hr0))).1 this)
    rw [hr0, zero_smul, sub_zero] at hr
    exact hne hr
  by_cases hj : Even j
  · rw [op_of_even hj]
    have hpow : ∀ i : ℕ, (M.rot q ^ i) x - x ∈ M.cob q := by
      intro i
      induction i with
      | zero => rw [pow_zero, one_apply_eq_self, sub_self]; exact Submodule.zero_mem _
      | succ i ih =>
        have h₂ := Submodule.add_mem _ (Submodule.add_mem _ (op_mem_cob 1 ih) h₁) ih
        rw [op_one] at h₂
        refine (congrArg (· ∈ M.cob q) ?_).mp h₂
        rw [pow_succ']
        change M.rot q ((M.rot q ^ i) x - x) - ((M.rot q ^ i) x - x) + (M.rot q x - x) +
          ((M.rot q ^ i) x - x) = M.rot q ((M.rot q ^ i) x) - x
        rw [map_sub]
        abel
    have h₂ := Submodule.sum_mem (M.cob q) fun i (_ : i ∈ range p) => hpow i
    rw [sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero,
      zero_smul, sub_zero, ← LinearMap.sum_apply] at h₂
    exact h₂
  · rw [op_of_not_even hj]
    exact h₁

/-- **Periodicity for one-dimensional cohomology**: if the cohomology of `M` is concentrated in one
degree and at most one-dimensional, then a cocycle of degree `n` whose top component is a
coboundary is a coboundary if it is one in degree `n + 2`. -/
theorem isCob_of_isCob_add_two_of_concentrated {q : ℕ} (hq : ∀ m, m ≠ q → M.ExactAt m)
    (hM : ∀ x y : M.obj q, M.d q x = 0 → M.d q y = 0 →
      ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ M.cob q)
    {n : ℕ} {A : ∀ m, M.obj m} (hA : M.IsCocycle n A) (h₀ : A n ∈ M.cob n)
    (h₂ : M.IsCob (n + 2) A) : M.IsCob n A := by
  obtain ⟨A', hA', hs, hz⟩ := hA.exists_clear_above (q := q) fun m hm => hq m (by omega)
  refine hs.of_sub ?_
  have h₀' : A' n ∈ M.cob n := by
    have := Submodule.sub_mem _ h₀ hs.apply_top
    rwa [Pi.sub_apply, sub_sub_cancel] at this
  have h₂' : M.IsCob (n + 2) A' := by
    have := h₂.sub hs.add_two
    rwa [sub_sub_cancel] at this
  have hAq : A' q ∈ M.cob q := by
    rcases lt_trichotomy n q with h | h | h
    · rw [hA'.eq_zero q h]
      exact Submodule.zero_mem _
    · subst h
      exact h₀'
    -- the class of the component of degree `q` is in the image of the action
    · obtain ⟨B, hB, hAB⟩ := h₂'
      have key : ∀ k, ∃ B : ∀ m, M.obj m, (∀ m, q + 1 ≤ m → n + 2 ≤ m + k → B m = 0) ∧
          A' = M.total (n + 2) B := by
        intro k
        induction k with
        | zero => exact ⟨B, fun m _ hm => hB m hm, hAB⟩
        | succ k ih =>
          obtain ⟨B, hB, hAB⟩ := ih
          by_cases hk : q + 1 ≤ n + 1 - k
          swap
          · exact ⟨B, fun m h₁ h₂ => hB m h₁ (by omega), hAB⟩
          obtain ⟨l, hl⟩ : ∃ l, n + 1 - k = l + 1 := ⟨n - k, by omega⟩
          have h₃ : M.d (l + 1) (B (l + 1)) = 0 := by
            have h₄ := congrFun hAB (l + 1 + 1)
            rw [hz _ (by omega)] at h₄
            change 0 = M.d (l + 1) (B (l + 1)) + M.op _ (l + 1 + 1) (B (l + 1 + 1)) at h₄
            rwa [hB (l + 1 + 1) (by omega) (by omega), map_zero, add_zero, eq_comm] at h₄
          obtain ⟨c, hc⟩ := mem_cob_succ.1 (hq (l + 1) (by omega) _ h₃)
          have h₆ := total_neg_one_pow_total (n := n + 1)
            (B := Pi.single l ((-1 : F) ^ (l + 1) • c)) fun m hm => Pi.single_eq_of_ne (by omega) _
          refine ⟨B - fun m => (-1 : F) ^ m •
            M.total (n + 1) (Pi.single l ((-1 : F) ^ (l + 1) • c)) m, fun m h₁ h₂ => ?_, ?_⟩
          · rw [Pi.sub_apply]
            by_cases hm : m = l + 1
            · subst hm
              rw [total_single_succ, map_smul, hc, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
                one_pow, one_smul, sub_self]
            · rw [hB m h₁ (by omega), total_single_of_ne _ _ _ (by omega) hm, smul_zero, sub_zero]
          · rw [sub_eq_add_neg, total_add, ← neg_one_smul F (fun m => _), total_smul, h₆, smul_zero,
              add_zero]
            exact hAB
      obtain ⟨B, hB, hAB⟩ := key (n + 2)
      have h₃ : M.d q (B q) = 0 := by
        have h₄ := congrFun hAB (q + 1)
        rw [hz _ (by omega)] at h₄
        change 0 = M.d q (B q) + M.op _ (q + 1) (B (q + 1)) at h₄
        rwa [hB (q + 1) le_rfl (by omega), map_zero, add_zero, eq_comm] at h₄
      have h₅ := fun j => op_mem_cob_of_dependent hM h₃ j
      rw [hAB]
      cases q with
      | zero => exact h₅ _
      | succ q => exact Submodule.add_mem _ (mem_cob_succ.2 ⟨_, rfl⟩) (h₅ _)
  obtain ⟨A'', hA'', hs', hz', -⟩ := hA'.exists_clear hz hAq
  exact hs'.of_sub (hA''.isCob_of_below (fun m hm => hq m (by omega)) hz')

end Concentrated

end CyclicComplex

/-! ### Multilinear forms -/

section Multi

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

variable (p) in
/-- **The complex of the multilinear forms** in `p` variables with the rotation of the variables. -/
abbrev multiComplex (V : SimplicialModule F) : CyclicComplex F p :=
  ofAction (rotation p V (CosimplicialModule.unit F))

variable (p) in
/-- The pullback of multilinear forms as a map of complexes. -/
abbrev multiPull {V W : SimplicialModule F} (s : SimplicialModule.Hom W V) :
    CyclicComplex.Hom (multiComplex p V) (multiComplex p W) :=
  homOfAction (pull s (CosimplicialModule.unit F) (ZMod p)) fun _ => rfl

/-- The periodicity for normalized cochains and cocycles of simplices. -/
theorem isCob_of_isCob_add_two_of_piece {V : SimplicialModule F} {q : ℕ}
    (hV : V = normCochains F q ∨ V = normCocycles F q) {n : ℕ}
    {A : ∀ m, (multiComplex p V).obj m} (hA : (multiComplex p V).IsCocycle n A)
    (h₀ : A n = 0) (h₂ : (multiComplex p V).IsCob (n + 2) A) : (multiComplex p V).IsCob n A := by
  rcases hV with rfl | rfl
  · exact CyclicComplex.isCob_of_exactAt
      (fun m => exactAt_ofAction (exactAt_multi_normCochains q _ m)) hA
  · have h := concentrated_multi_normCocycles (ι := ZMod p) q
      (CosimplicialModule.concentrated_unit (F := F))
    refine CyclicComplex.isCob_of_isCob_add_two_of_concentrated
      (fun m hm => exactAt_ofAction (h.exactAt m hm)) (fun x y hx hy => ?_) hA
      (h₀ ▸ Submodule.zero_mem _) h₂
    obtain ⟨a, b, hab, hc⟩ := h.dependent x y hx hy
    exact ⟨a, b, hab, (mem_cob_ofAction _).2 hc⟩

/-- The operator `φ ↦ φ ∘ (s (w i))ᵢ`. -/
def tupleOperator {V : SimplicialModule F} {β : Type} (s : β → SimplicialModule.Hom V V)
    (w : ZMod p → β) (m : ℕ) : Module.End F ((multiComplex p V).obj m) where
  toFun φ := (φ : MultilinearMap _ _ _).compLinearMap fun i => (s (w i)).app m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact p.Prime] [CharP F p] in
theorem tupleOperator_apply {V : SimplicialModule F} {β : Type} (s : β → SimplicialModule.Hom V V)
    (w : ZMod p → β) {m : ℕ} (φ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m)
    (x : ZMod p → V.obj m) :
    (tupleOperator s w m φ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m) x =
      φ fun i => (s (w i)).app m (x i) := rfl

omit [Fact p.Prime] [CharP F p] in
theorem tupleOperator_d {V : SimplicialModule F} {β : Type} (s : β → SimplicialModule.Hom V V)
    (w : ZMod p → β) {m : ℕ} (φ : (multiComplex p V).obj m) :
    tupleOperator s w (m + 1) ((multiComplex p V).d m φ) =
      (multiComplex p V).d m (tupleOperator s w m φ) := by
  let Φ : CosimplicialModule.Hom (multi V (CosimplicialModule.unit F) (ZMod p))
      (multi V (CosimplicialModule.unit F) (ZMod p)) :=
    { app := tupleOperator s w
      naturality := fun f φ => MultilinearMap.ext fun x =>
        congrArg (φ : MultilinearMap _ _ _) (funext fun i => ((s (w i)).naturality f (x i)).symm) }
  exact Φ.app_d φ

omit [CharP F p] in
theorem rot_tupleOperator {V : SimplicialModule F} {β : Type} (s : β → SimplicialModule.Hom V V)
    (w : ZMod p → β) (m a : ℕ) (ha : a ≤ p) :
    (multiComplex p V).rot m ^ a * tupleOperator s w m * (multiComplex p V).rot m ^ (p - a) =
      tupleOperator s (fun i => w (i - (a : ZMod p))) m := by
  refine LinearMap.ext fun φ => MultilinearMap.ext fun x => ?_
  change (((multiComplex p V).rot m ^ a)
    (tupleOperator s w m (((multiComplex p V).rot m ^ (p - a)) φ)) :
      (multi V (CosimplicialModule.unit F) (ZMod p)).obj m) x = _
  rw [rot_pow_ofAction, rot_pow_ofAction]
  change (φ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m) (fun i =>
    (s (w (i + (p - a : ℕ)))).app m (x (i + (p - a : ℕ) + (a : ZMod p)))) =
      (φ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m) fun i =>
        (s (w (i - a))).app m (x i)
  have h : ((p - a : ℕ) : ZMod p) = -a := by rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]
  simp only [h, ← sub_eq_add_neg, sub_add_cancel]

/-- **Injectivity of the periodicity.** Let `V` be a simplicial module with finite dimensional
modules that are spanned by degenerate elements in the degrees beyond `L`. A cocycle of degree `n`
of the complex of multilinear forms whose top component is a coboundary is a coboundary if it is one
in degree `n + 2`. -/
theorem isCob_of_isCob_add_two {V : SimplicialModule F} [∀ m, FiniteDimensional F (V.obj m)]
    {L : ℕ} (hL : ∀ m, L < m → degenerate V m = ⊤) {n : ℕ}
    {A : ∀ m, (multiComplex p V).obj m} (hA : (multiComplex p V).IsCocycle n A)
    (h₀ : A n ∈ (multiComplex p V).cob n) (h₂ : (multiComplex p V).IsCob (n + 2) A) :
    (multiComplex p V).IsCob n A := by
  obtain ⟨A', hA', hs, hz, -⟩ := hA.exists_clear (fun m hm => hA.eq_zero m hm) h₀
  refine hs.of_sub ?_
  have h₂' : (multiComplex p V).IsCob (n + 2) A' := by
    have := h₂.sub hs.add_two
    rwa [sub_sub_cancel] at this
  have h₀' := hz n le_rfl
  obtain ⟨β, _, _, W, ι, ρ, hW, hs⟩ := exists_decomposition V hL
  let s : β → SimplicialModule.Hom V V := fun b => homComp (ι b) (ρ b)
  obtain ⟨S, hS⟩ := exists_sum_orbits (p := p) (X := ZMod p → β)
    (act := fun a t i => t (i + a)) (fun t => funext fun i => congrArg t (add_zero i))
    (fun a b t => funext fun i => congrArg t (by ring))
  have h₁ : ∀ m, (1 : Module.End F ((multiComplex p V).obj m)) =
      ∑ w : ZMod p → β, tupleOperator s w m := by
    intro m
    refine LinearMap.ext fun φ => MultilinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ (sum_apply _ _ _).symm
    have := (φ : MultilinearMap (RingHom.id F) (fun _ : ZMod p => V.obj m) F).map_sum
      (fun i b => (s b).app m (x i))
    refine Eq.trans (congrArg _ (funext fun i => ?_)) this
    exact (hs m (x i)).symm
  have hdec : A' = (∑ w : ZMod p → β with (fun i => w (i + 1)) = w,
      fun m => tupleOperator s w m (A' m)) +
        fun m => CyclicComplex.trace ((multiComplex p V).rot m) (∑ w ∈ S, tupleOperator s w m) p
          (A' m) := by
    funext m
    refine (LinearMap.congr_fun ((h₁ m).trans (hS _)) (A' m)).trans ?_
    have h₄ : ∑ w ∈ S, ∑ a, tupleOperator s (fun i => w (i + a)) m =
        CyclicComplex.trace ((multiComplex p V).rot m) (∑ w ∈ S, tupleOperator s w m) p := ?_
    · rw [h₄]
      refine (LinearMap.add_apply _ _ _).trans (congrArg (· + _) ?_)
      exact (LinearMap.sum_apply _ _ _).trans
        (Finset.sum_apply m _ fun w m => tupleOperator s w m (A' m)).symm
    rw [CyclicComplex.trace]
    simp only [mul_sum, sum_mul]
    refine (sum_congr rfl fun w _ => ?_).trans sum_comm
    symm
    refine sum_nbij' (fun a => -(a : ZMod p)) (fun a => (-a).val) (fun _ _ => mem_univ _)
      (fun a _ => mem_range.2 (ZMod.val_lt _)) (fun a ha => ?_) (fun a _ => ?_) fun a ha => ?_
    · rw [neg_neg, ZMod.val_cast_of_lt (mem_range.1 ha)]
    · rw [ZMod.natCast_zmod_val, neg_neg]
    · rw [rot_tupleOperator s w m a (mem_range.1 ha).le]
      simp only [sub_eq_add_neg]
  rw [hdec]
  refine CyclicComplex.IsCob.add (CyclicComplex.IsCob.sum fun w hw => ?_)
    (CyclicComplex.isCob_trace _ (fun x => ?_) hA' h₀')
  · -- constant tuples
    have h : ∀ i : ZMod p, w (i + 1) = w i := congrFun (mem_filter.1 hw).2
    have key : ∀ i : ℕ, w (i : ZMod p) = w 0 := by
      intro i
      induction i with
      | zero => rw [Nat.cast_zero]
      | succ i ih => rw [Nat.cast_succ, h, ih]
    obtain ⟨b, rfl⟩ : ∃ b, w = fun _ => b := ⟨w 0, funext fun i => by
      rw [← ZMod.natCast_zmod_val i, key]⟩
    obtain ⟨q, -, hq⟩ := hW b
    have h₃ := isCob_of_isCob_add_two_of_piece hq ((multiPull p (ι b)).isCocycle hA')
      ((congrArg _ h₀').trans (map_zero _)) ((multiPull p (ι b)).isCob h₂')
    exact (multiPull p (ρ b)).isCob h₃
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun w _ => tupleOperator_d s w x

end Multi

end TopComb.WreathPower
