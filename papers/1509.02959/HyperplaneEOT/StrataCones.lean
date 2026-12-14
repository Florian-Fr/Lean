module

public import HyperplaneEOT.StrataBasic
public import TopComb.Index.Hyperoctahedral.Join
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section

/-!
# arXiv:1509.02959, Section 3.2: the cones `C^S_I(σ)`

The stratification of `ℝ^{(d+1)×k}` by the cones `C^S_I(σ)` of Section 3.2 of arXiv:1509.02959.
A point is `x = (x_1, …, x_k)` with columns `x_r ∈ ℝ^{d+1}` (`Amb d k`). A *symbol* `(σ|I|S)` is a
permutation `σ` of `Fin k`, indices `I t ∈ {1, …, d + 2}` (`IsSymbol`) and signs `S t ∈ ℤ/2`
(`0` for `+`, `1` for `−`). The cone `cone σ I S` is
`C^S_I(σ) = {0 <_{i_1} s_1 x_{σ_1} <_{i_2} s_2 x_{σ_2} <_{i_3} ⋯ <_{i_k} s_k x_{σ_k}}`,
where `y <_i y'` means that `y, y'` agree in the first `i − 1` coordinates and `y_i < y'_i`
(`y = y'` for `i = d + 2`).

* `exists_mem_cone` (Lemma 3.8): the cones cover `ℝ^{(d+1)×k}`.
* `coneStrat d k`: the stratification `𝒞` obtained (Example 3.6) from the flags of the subspaces
  `L_r = {x_r = 0}`, `L^+_{r,s} = {x_r = x_s}`, `L^-_{r,s} = {x_r = −x_s}` (`r < s`);
  `isConeStratification_coneStrat`.
* `coneStrat_eq_coneFamily`: `𝒞` coincides with the family `𝒞'` of all cones `C^S_I(σ)`;
  in particular `𝒞'` is a stratification by cones (`isConeStratification_coneFamily`).
* `coneDim_cone`: `dim C^S_I(σ) = (d + 2) k − (i_1 + ⋯ + i_k)` (dimension of the affine span).
* `wkAct_image_cone`, `wkAct_flip_image_cone`, `wkAct_perm_image_cone`: the action of `W_k`
  (`TopComb.MassPartition.wkAct`) on the cones, `π · C^S_I(σ) = C^S_I(πσ)` and
  `ε_r · C^S_I(σ) = C^{S'}_I(σ)` with the sign at the position `σ⁻¹(r)` of the column `r` changed.
-/

noncomputable section

open Set Filter Topology TopComb.MassPartition
open TopComb.Hyperoctahedral (Amb)

namespace HyperplaneEOT.Strata

variable {d k : ℕ}

/-- `I` is the index part of a symbol: `1 ≤ I t ≤ d + 2`. -/
def IsSymbol (d : ℕ) (I : Fin k → ℕ) : Prop := ∀ t, I t ∈ Icc 1 (d + 2)

/-- The chain `0, s_1 x_{σ_1}, …, s_k x_{σ_k}` (zero beyond `k`). -/
def chain (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k) :
    ℕ → EuclideanSpace ℝ (Fin (d + 1))
  | 0 => 0
  | t + 1 => if h : t < k then signFlip (S ⟨t, h⟩) (x (σ ⟨t, h⟩)) else 0

/-- The cone `C^S_I(σ) = {0 <_{i_1} s_1 x_{σ_1} <_{i_2} ⋯ <_{i_k} s_k x_{σ_k}}` of
arXiv:1509.02959, Section 3.2. -/
def cone (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) : Set (Amb d k) :=
  {x | ∀ t : Fin k, LexPos (I t) ⇑(chain σ S x ((t : ℕ) + 1) - chain σ S x t)}

/-- The family `𝒞'` of all cones `C^S_I(σ)`. -/
def coneFamily (d k : ℕ) : Set (Set (Amb d k)) :=
  {c | ∃ σ I S, IsSymbol d I ∧ c = cone σ I S}

@[simp] theorem chain_zero (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k) :
    chain σ S x 0 = 0 := rfl

theorem chain_succ (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k) (t : Fin k) :
    chain σ S x ((t : ℕ) + 1) = signFlip (S t) (x (σ t)) := by
  simp [chain, t.isLt]

theorem apply_eq_chain (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k) (t : Fin k) :
    x (σ t) = signFlip (S t) (chain σ S x ((t : ℕ) + 1)) := by
  rw [chain_succ, signFlip_signFlip]

theorem apply_eq_chain' (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k) (r : Fin k) :
    x r = signFlip (S (σ.symm r)) (chain σ S x ((σ.symm r : ℕ) + 1)) := by
  rw [← apply_eq_chain, Equiv.apply_symm_apply]

theorem chain_of_le (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k) {t : ℕ}
    (ht : k ≤ t) : chain σ S x (t + 1) = 0 := by
  simp [chain, show ¬ t < k by omega]

theorem ofLp_signFlip {n : ℕ} (b : ZMod 2) (v : EuclideanSpace ℝ (Fin n)) :
    ⇑(signFlip b v) = signFlip b ⇑v := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem signFlip_add_distrib {α : Type*} [SubtractionCommMonoid α] (b : ZMod 2) (u v : α) :
    signFlip b (u + v) = signFlip b u + signFlip b v := by
  rcases zmod2_cases b with rfl | rfl <;> simp [add_comm]

theorem signFlip_smul {α : Type*} [AddCommGroup α] [Module ℝ α] (b : ZMod 2) (c : ℝ) (v : α) :
    signFlip b (c • v) = c • signFlip b v := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

/-- `s_c v − s_b u = s_{b+1} (u + s_{b+c+1} v)`. -/
theorem signFlip_sub_signFlip {α : Type*} [AddCommGroup α] (b c : ZMod 2) (u v : α) :
    signFlip c v - signFlip b u = signFlip (b + 1) (u + signFlip (b + c + 1) v) := by
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl] <;> abel

/-- `s_c v − s_b u = s_c (v + s_{b+c+1} u)`. -/
theorem signFlip_sub_signFlip' {α : Type*} [AddCommGroup α] (b c : ZMod 2) (u v : α) :
    signFlip c v - signFlip b u = signFlip c (v + signFlip (b + c + 1) u) := by
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl] <;> abel

/-- `s_b u + s_e (s_c v) = s_b (u + s_{b+e+c} v)`. -/
theorem signFlip_add_signFlip {α : Type*} [AddCommGroup α] (b c e : ZMod 2) (u v : α) :
    signFlip b u + signFlip e (signFlip c v) = signFlip b (u + signFlip (b + e + c) v) := by
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    rcases zmod2_cases e with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl] <;> abel

/-! ### Runs of the chain -/

/-- `runMin d I a n = min (I a, …, I (a + n − 1))`, and `d + 2` for `n = 0`. -/
def runMin (d : ℕ) (I : Fin k → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => d + 2
  | n + 1 => min (runMin d I a n) (if h : a + n < k then I ⟨a + n, h⟩ else d + 2)

theorem runMin_mem {I : Fin k → ℕ} (hI : IsSymbol d I) (a n : ℕ) :
    runMin d I a n ∈ Icc 1 (d + 2) := by
  induction n with
  | zero => simp [runMin]
  | succ n ih =>
    simp only [runMin]
    split_ifs with h
    · have := hI ⟨a + n, h⟩
      simp only [mem_Icc] at ih this ⊢
      omega
    · simp only [mem_Icc] at ih ⊢
      omega

theorem runMin_le {I : Fin k → ℕ} (a n : ℕ) (t : Fin k) (h1 : a ≤ t) (h2 : (t : ℕ) < a + n) :
    runMin d I a n ≤ I t := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [runMin]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (by omega : (t : ℕ) < a + n + 1)) with h | h
    · exact (min_le_left _ _).trans (ih h)
    · have hlt : a + n < k := by omega
      simp only [hlt, ↓reduceDIte]
      exact (min_le_right _ _).trans (le_of_eq (by congr 1; exact Fin.ext h.symm))

/-- On the cone, `s_{a+n} x_{σ_{a+n}} − s_a x_{σ_a}` has type `min (i_{a+1}, …, i_{a+n})`. -/
theorem lexPos_chain_sub {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    {x : Amb d k} (hx : x ∈ cone σ I S) (a n : ℕ) (han : a + n ≤ k) :
    LexPos (runMin d I a n) ⇑(chain σ S x (a + n) - chain σ S x a) := by
  induction n with
  | zero => simpa [runMin] using (lexPos_top (n := d + 1)).2 rfl
  | succ n ih =>
    have hlt : a + n < k := by omega
    have h := (ih (by omega)).add (hx ⟨a + n, hlt⟩)
    simp only [runMin, hlt, ↓reduceDIte]
    convert h using 1
    simp only [← WithLp.ofLp_add]
    congr 1
    simp only [← add_assoc]
    abel_nf

theorem lexPos_chain {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    {x : Amb d k} (hx : x ∈ cone σ I S) (n : ℕ) (hn : n ≤ k) :
    LexPos (runMin d I 0 n) ⇑(chain σ S x n) := by
  simpa using lexPos_chain_sub hx 0 n (by omega)

/-! ### Lemma 3.8: the cones cover -/

theorem LexPos.toLex_nonneg {n i : ℕ} {v : Fin n → ℝ} (h : LexPos i v) (hi : i ∈ Icc 1 (n + 1)) :
    toLex (0 : Fin n → ℝ) ≤ toLex v := by
  simp only [mem_Icc] at hi
  rcases lt_or_eq_of_le hi.2 with h' | rfl
  · exact (h.toLex_pos hi.1 (by omega)).le
  · rw [lexPos_top.1 h]

/-- **Lemma 3.8** of arXiv:1509.02959: every point of `ℝ^{(d+1)×k}` lies in a cone
`C^S_I(σ)`. -/
theorem exists_mem_cone (x : Amb d k) : ∃ σ I S, IsSymbol d I ∧ x ∈ cone σ I S := by
  -- signs making every column lexicographically nonnegative
  have hb : ∀ r, ∃ b : ZMod 2, toLex (0 : Fin (d + 1) → ℝ) ≤ toLex ⇑(signFlip b (x r)) := by
    intro r
    obtain ⟨i, hi, b, h⟩ := exists_lexPos ⇑(x r)
    exact ⟨b, by rw [ofLp_signFlip]; exact h.toLex_nonneg hi⟩
  choose b hb using hb
  let f : Fin k → Lex (Fin (d + 1) → ℝ) := fun r => toLex ⇑(signFlip (b r) (x r))
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let S : Fin k → ZMod 2 := fun t => b (σ t)
  have hstep : ∀ t : Fin k, toLex (0 : Fin (d + 1) → ℝ) ≤
      toLex ⇑(chain σ S x ((t : ℕ) + 1) - chain σ S x t) := by
    intro t
    rcases t with ⟨_ | u, ht⟩
    · simpa [chain_succ σ S x ⟨0, ht⟩, S] using hb (σ ⟨0, ht⟩)
    · have h1 := chain_succ σ S x ⟨u + 1, ht⟩
      have h2 := chain_succ σ S x ⟨u, by omega⟩
      simp only at h1 h2
      rw [h1, h2, WithLp.ofLp_sub, toLex_sub, toLex_zero, sub_nonneg]
      exact hmono (show (⟨u, by omega⟩ : Fin k) ≤ ⟨u + 1, ht⟩ by simp [Fin.le_def])
  choose I hI hlex using fun t => exists_lexPos_of_toLex_nonneg (hstep t)
  exact ⟨σ, I, S, hI, hlex⟩

/-! ### The arrangement and the stratification `𝒞` -/

/-- Indices of the arrangement `𝒜`: `inl r` for `L_r = {x_r = 0}`, and `inr ((r, s), e)` with
`r < s` for `{x_r + (−1)^e x_s = 0}` (`e = 1`: `L^+_{r,s} = {x_r = x_s}`; `e = 0`:
`L^-_{r,s} = {x_r = −x_s}`). -/
abbrev ArrIdx (k : ℕ) := Fin k ⊕ ({p : Fin k × Fin k // p.1 < p.2} × ZMod 2)

/-- The column `x ↦ x_r`. -/
def colProj (r : Fin k) : Amb d k →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin (d + 1))) r

@[simp] theorem colProj_apply (r : Fin k) (x : Amb d k) : colProj r x = x r := rfl

/-- The linear map whose kernel is the subspace of `𝒜` with index `a`. -/
def arrMap : ArrIdx k → Amb d k →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))
  | .inl r => colProj r
  | .inr (p, e) => colProj p.1.1 + signFlip e (colProj p.1.2)

@[simp] theorem arrMap_inl (r : Fin k) (x : Amb d k) : arrMap (.inl r) x = x r := rfl

@[simp] theorem arrMap_inr (p : {p : Fin k × Fin k // p.1 < p.2}) (e : ZMod 2) (x : Amb d k) :
    arrMap (.inr (p, e)) x = x p.1.1 + signFlip e (x p.1.2) := by
  rcases zmod2_cases e with rfl | rfl <;> simp [arrMap]

/-- The flag of the subspace with index `a`: the coordinate functionals of `arrMap a`, so that
the flag is `{y_1 = 0} ⊃ {y_1 = y_2 = 0} ⊃ ⋯` with `y = arrMap a x`. -/
def arrFlag (a : ArrIdx k) : Fin (d + 1) → Amb d k →L[ℝ] ℝ :=
  fun t => (EuclideanSpace.proj t).comp (arrMap a)

@[simp] theorem flagVal_arrFlag (a : ArrIdx k) (x : Amb d k) :
    flagVal (arrFlag a) x = ⇑(arrMap a x) := rfl

theorem mem_flagSubspace_arrFlag {a : ArrIdx k} {x : Amb d k} :
    x ∈ flagSubspace (arrFlag a) ↔ arrMap a x = 0 := by
  simp only [flagSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    arrFlag, ContinuousLinearMap.coe_comp, Function.comp_apply]
  constructor
  · intro h; ext t; exact h t
  · intro h t; simp [h]

theorem surjective_flagVal_arrFlag (a : ArrIdx k) :
    Function.Surjective (flagVal (arrFlag (d := d) a)) := by
  intro w
  rcases a with r | ⟨⟨⟨r, s⟩, hrs⟩, e⟩
  · refine ⟨Pi.single r (WithLp.toLp 2 w), ?_⟩
    simp
  · refine ⟨Pi.single r (WithLp.toLp 2 w), ?_⟩
    have hsr : s ≠ r := (ne_of_lt hrs).symm
    simp [Pi.single_eq_of_ne hsr, signFlip]

/-- The stratification `𝒞` of `ℝ^{(d+1)×k}`: the common refinement of the flag stratifications
of the subspaces `L_r`, `L^±_{r,s}`. -/
def coneStrat (d k : ℕ) : Set (Set (Amb d k)) :=
  commonRefinement fun a : ArrIdx k => flagStrata (arrFlag (d := d) a)

/-- `𝒞` is a stratification by cones associated to the arrangement `𝒜` (Example 3.6). -/
theorem isConeStratification_coneStrat :
    IsConeStratification (range fun a : ArrIdx k => flagSubspace (arrFlag (d := d) a))
      (coneStrat d k) :=
  isConeStratification_refinement_flagStrata _ fun a => surjective_flagVal_arrFlag a

/-! ### `𝒞` and `𝒞'` coincide -/

/-- Each step `s_t x_{σ_t} − s_{t−1} x_{σ_{t−1}}` is `±` one of the maps of the arrangement. -/
theorem exists_step_eq (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (t : Fin k) :
    ∃ (a : ArrIdx k) (β : ZMod 2), ∀ x : Amb d k,
      chain σ S x ((t : ℕ) + 1) - chain σ S x t = signFlip β (arrMap a x) := by
  rcases t with ⟨_ | u, ht⟩
  · refine ⟨.inl (σ ⟨0, ht⟩), S ⟨0, ht⟩, fun x => ?_⟩
    simp [chain_succ σ S x ⟨0, ht⟩]
  · set p := σ ⟨u, by omega⟩
    set q := σ ⟨u + 1, ht⟩
    have hpq : p ≠ q := fun h => by
      have := σ.injective h
      simp [Fin.ext_iff] at this
    have h1 : ∀ x : Amb d k, chain σ S x (u + 1 + 1) = signFlip (S ⟨u + 1, ht⟩) (x q) :=
      fun x => chain_succ σ S x ⟨u + 1, ht⟩
    have h2 : ∀ x : Amb d k, chain σ S x (u + 1) = signFlip (S ⟨u, by omega⟩) (x p) :=
      fun x => chain_succ σ S x ⟨u, by omega⟩
    simp only
    rcases lt_or_gt_of_ne hpq with h | h
    · refine ⟨.inr (⟨(p, q), h⟩, S ⟨u, by omega⟩ + S ⟨u + 1, ht⟩ + 1), S ⟨u, by omega⟩ + 1,
        fun x => ?_⟩
      rw [h1, h2, arrMap_inr, signFlip_sub_signFlip]
    · refine ⟨.inr (⟨(q, p), h⟩, S ⟨u, by omega⟩ + S ⟨u + 1, ht⟩ + 1), S ⟨u + 1, ht⟩,
        fun x => ?_⟩
      rw [h1, h2, arrMap_inr, signFlip_sub_signFlip']

/-- On a cone, the sign type of each map of the arrangement depends only on the symbol. -/
theorem exists_type_on_cone {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) (a : ArrIdx k) :
    ∃ m ∈ Icc 1 (d + 2), ∃ β : ZMod 2, ∀ x ∈ cone (d := d) σ I S,
      LexPos m (signFlip β ⇑(arrMap a x)) := by
  rcases a with r | ⟨⟨⟨r, s⟩, hrs⟩, e⟩
  · set p := σ.symm r
    refine ⟨runMin d I 0 (p + 1), runMin_mem hI _ _, S p, fun x hx => ?_⟩
    rw [arrMap_inl, apply_eq_chain' σ S x r, ofLp_signFlip, signFlip_signFlip]
    exact lexPos_chain hx _ (by omega)
  · set p := σ.symm r
    set q := σ.symm s
    have hpq : p ≠ q := fun h => (ne_of_lt hrs) (σ.symm.injective h)
    have hform : ∀ x : Amb d k, arrMap (.inr (⟨(r, s), hrs⟩, e)) x =
        signFlip (S p) (chain σ S x ((p : ℕ) + 1) +
          signFlip (S p + e + S q) (chain σ S x ((q : ℕ) + 1))) := by
      intro x
      rw [arrMap_inr, apply_eq_chain' σ S x r, apply_eq_chain' σ S x s, signFlip_add_signFlip]
    rcases zmod2_cases (S p + e + S q) with hf | hf
    · refine ⟨min (runMin d I 0 (p + 1)) (runMin d I 0 (q + 1)), ?_, S p, fun x hx => ?_⟩
      · have h1 := runMin_mem hI 0 (p + 1)
        have h2 := runMin_mem (d := d) hI 0 (q + 1)
        simp only [mem_Icc] at h1 h2 ⊢
        omega
      rw [hform, hf, signFlip_zero, ofLp_signFlip, signFlip_signFlip, WithLp.ofLp_add]
      exact (lexPos_chain hx _ (by omega)).add (lexPos_chain hx _ (by omega))
    · rcases lt_or_gt_of_ne hpq with h | h
      · refine ⟨runMin d I (p + 1) (q - p), runMin_mem hI _ _, S p + 1, fun x hx => ?_⟩
        have := lexPos_chain_sub hx (p + 1) (q - p) (by omega)
        rw [show (p : ℕ) + 1 + (q - p) = q + 1 by omega] at this
        have h3 : S p + 1 + S p = 1 := by
          rw [add_comm, ← add_assoc, zmod2_add_self, zero_add]
        rw [hform, hf, ← ofLp_signFlip, ← signFlip_add, h3]
        convert this using 1
        congr 1
        simp only [signFlip_one]
        abel
      · refine ⟨runMin d I (q + 1) (p - q), runMin_mem hI _ _, S p, fun x hx => ?_⟩
        have := lexPos_chain_sub hx (q + 1) (p - q) (by omega)
        rw [show (q : ℕ) + 1 + (p - q) = p + 1 by omega] at this
        rw [hform, hf, ofLp_signFlip, signFlip_signFlip]
        convert this using 1
        simp [sub_eq_add_neg]

/-- A point of `ℝ^{(d+1)×k}` built from prescribed steps
`y_t = s_t x_{σ_t} − s_{t−1} x_{σ_{t−1}}`. -/
def ofSteps (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2)
    (y : Fin k → EuclideanSpace ℝ (Fin (d + 1))) : Amb d k :=
  fun r => signFlip (S (σ.symm r)) (∑ u ∈ Finset.univ.filter (· ≤ σ.symm r), y u)

theorem chain_ofSteps (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2)
    (y : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (t : Fin k) :
    chain σ S (ofSteps σ S y) ((t : ℕ) + 1) = ∑ u ∈ Finset.univ.filter (· ≤ t), y u := by
  rw [chain_succ]
  simp [ofSteps, signFlip_signFlip]

theorem chain_ofSteps' (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2)
    (y : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) (hn : n ≤ k) :
    chain σ S (ofSteps σ S y) n = ∑ u ∈ Finset.univ.filter (fun u : Fin k => (u : ℕ) < n), y u := by
  rcases n with _ | n
  · simp
  · rw [chain_ofSteps σ S y ⟨n, by omega⟩]
    congr 1

theorem step_ofSteps (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2)
    (y : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (t : Fin k) :
    chain σ S (ofSteps σ S y) ((t : ℕ) + 1) - chain σ S (ofSteps σ S y) t = y t := by
  rw [chain_ofSteps' σ S y _ (by omega), chain_ofSteps' σ S y _ t.isLt.le]
  · rw [sub_eq_iff_eq_add]
    have hset : (Finset.univ.filter fun u : Fin k => (u : ℕ) < (t : ℕ) + 1) =
        insert t (Finset.univ.filter fun u : Fin k => (u : ℕ) < t) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    simp only [hset]
    exact Finset.sum_insert (by simp)

/-- The unit step of type `i`: the `i`-th unit vector (zero for `i = d + 2`). -/
def unitStep (d i : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j : Fin (d + 1) => if (j : ℕ) + 1 = i then 1 else 0

theorem lexPos_unitStep (d i : ℕ) : LexPos i ⇑(unitStep d i) :=
  ⟨fun t ht => by simp [unitStep, ht.ne], fun t ht => by simp [unitStep, ht]⟩

theorem ofSteps_mem_cone (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    ofSteps σ S (fun t => unitStep d (I t)) ∈ cone σ I S := by
  intro t
  rw [step_ofSteps]
  exact lexPos_unitStep d (I t)

theorem cone_nonempty (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    (cone (d := d) σ I S).Nonempty :=
  ⟨_, ofSteps_mem_cone σ I S⟩

/-- The flag stratum of the arrangement map `a` that contains the cone `C^S_I(σ)`. -/
theorem cone_eq_iInter (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) :
    ∃ F : ArrIdx k → Set (Amb d k), (∀ a, F a ∈ flagStrata (arrFlag a)) ∧
      cone σ I S = ⋂ a, F a := by
  choose m hm β hβ using fun a => exists_type_on_cone (σ := σ) (S := S) hI a
  refine ⟨fun a => flagStratum (arrFlag a) (m a) (β a),
    fun a => mem_flagStrata.2 ⟨m a, hm a, β a, rfl⟩, Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact mem_iInter.2 fun a => hβ a x hx
  · intro y hy
    rw [mem_iInter] at hy
    obtain ⟨x₀, hx₀⟩ := cone_nonempty (d := d) σ I S
    intro t
    obtain ⟨a, b, hab⟩ := exists_step_eq (d := d) σ S t
    have h0 := hx₀ t
    rw [hab, ofLp_signFlip] at h0 ⊢
    exact (lexPos_iff_of_lexPos (hm a) (hβ a x₀ hx₀) (hy a) (hI t)).1 h0

/-- **`𝒞` and `𝒞'` coincide** (arXiv:1509.02959, Section 3.2): the strata of the common
refinement of the flag stratifications are exactly the cones `C^S_I(σ)`. -/
theorem coneStrat_eq_coneFamily : coneStrat d k = coneFamily d k := by
  ext c
  constructor
  · rintro ⟨⟨x, hx⟩, f, hf, rfl⟩
    obtain ⟨σ, I, S, hI, hxc⟩ := exists_mem_cone x
    obtain ⟨F, hF, hcF⟩ := cone_eq_iInter σ S hI
    refine ⟨σ, I, S, hI, ?_⟩
    rw [hcF]
    have hxF := hcF ▸ hxc
    rw [mem_iInter] at hx hxF
    congr 1
    funext a
    exact eq_of_mem_of_mem (isConeStratification_flagStrata
      (surjective_flagVal_arrFlag a)).pairwiseDisjoint (hf a) (hF a) (hx a) (hxF a)
  · rintro ⟨σ, I, S, hI, rfl⟩
    obtain ⟨F, hF, hcF⟩ := cone_eq_iInter σ S hI
    exact ⟨cone_nonempty σ I S, F, hF, hcF⟩

/-- The family `𝒞'` of the cones `C^S_I(σ)` is a stratification by cones associated to the
arrangement `𝒜`; in particular every cone is a nonempty relatively open polyhedral cone and two
cones are disjoint or equal. -/
theorem isConeStratification_coneFamily :
    IsConeStratification (range fun a : ArrIdx k => flagSubspace (arrFlag (d := d) a))
      (coneFamily d k) :=
  coneStrat_eq_coneFamily (d := d) (k := k) ▸ isConeStratification_coneStrat

theorem cone_mem_coneFamily (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) : cone σ I S ∈ coneFamily d k := ⟨σ, I, S, hI, rfl⟩

/-- Two cones `C^S_I(σ)`, `C^{S'}_{I'}(σ')` that meet are equal. -/
theorem cone_eq_of_mem {σ σ' : Equiv.Perm (Fin k)} {I I' : Fin k → ℕ} {S S' : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hI' : IsSymbol d I') {x : Amb d k} (hx : x ∈ cone σ I S)
    (hx' : x ∈ cone σ' I' S') : cone (d := d) σ I S = cone σ' I' S' :=
  eq_of_mem_of_mem isConeStratification_coneFamily.pairwiseDisjoint
    (cone_mem_coneFamily σ S hI) (cone_mem_coneFamily σ' S' hI') hx hx'

/-! ### Dimension -/

/-- The dimension of a set: the dimension of its affine span. -/
def coneDim {V : Type*} [AddCommGroup V] [Module ℝ V] (c : Set V) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ c)

theorem coneDim_image_linearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (e : V ≃ₗ[ℝ] W) (c : Set V) : coneDim (e '' c) = coneDim c := by
  unfold coneDim
  have : vectorSpan ℝ (e '' c) = (vectorSpan ℝ c).map (e : V →ₗ[ℝ] W) := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, by simp⟩
  rw [this, LinearEquiv.finrank_map_eq]

/-- The steps `x ↦ (s_t x_{σ_t} − s_{t−1} x_{σ_{t−1}})_t`, a linear map. -/
def stepMap (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) :
    Amb d k →ₗ[ℝ] Amb d k where
  toFun x t := chain σ S x ((t : ℕ) + 1) - chain σ S x t
  map_add' x y := by
    funext t
    have hc : ∀ n, chain σ S (x + y) n = chain σ S x n + chain σ S y n := by
      intro n
      rcases n with _ | n
      · simp
      · simp only [chain]
        split_ifs <;> simp [signFlip_add_distrib]
    simp only [hc, Pi.add_apply]
    abel
  map_smul' c x := by
    funext t
    have hc : ∀ n, chain σ S (c • x) n = c • chain σ S x n := by
      intro n
      rcases n with _ | n
      · simp
      · simp only [chain]
        split_ifs <;> simp [signFlip_smul]
    simp [hc, smul_sub]

theorem stepMap_ofSteps (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (y : Amb d k) :
    stepMap σ S (ofSteps σ S y) = y := by
  funext t
  exact step_ofSteps σ S y t

theorem bijective_stepMap (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) :
    Function.Bijective (stepMap (d := d) σ S) := by
  have hs : Function.Surjective (stepMap (d := d) σ S) := fun y => ⟨_, stepMap_ofSteps σ S y⟩
  exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩

/-- The model cone `{y | y_t has type i_t}`. -/
def stepCone (d : ℕ) (I : Fin k → ℕ) : Set (Amb d k) := {y | ∀ t, LexPos (I t) ⇑(y t)}

theorem cone_eq_preimage (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    cone (d := d) σ I S = stepMap σ S ⁻¹' stepCone d I := rfl

/-- The coordinate subspace `{y | y_{t,j} = 0 for j < i_t}`. -/
def stepSpace (d : ℕ) (I : Fin k → ℕ) : Submodule ℝ (Amb d k) where
  carrier := {y | ∀ t (j : Fin (d + 1)), (j : ℕ) + 1 < I t → y t j = 0}
  add_mem' hx hy t j hj := by simp [hx t j hj, hy t j hj]
  zero_mem' t j _ := by simp
  smul_mem' c x hx t j hj := by simp [hx t j hj]

theorem vectorSpan_stepCone {I : Fin k → ℕ} :
    vectorSpan ℝ (stepCone d I) = stepSpace d I := by
  refine le_antisymm ?_ fun v hv => ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩ t j hj
    simp [(ha t).1 j hj, (hb t).1 j hj]
  · let q : Amb d k := fun t => unitStep d (I t)
    let c : ℝ := ‖v‖ + 1
    have hc : 0 < c := by positivity
    have hq : c • q ∈ stepCone d I := fun t => by
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simp [q, unitStep, hj.ne]
      · simp [q, unitStep, hj, hc]
    have hqv : c • q + v ∈ stepCone d I := fun t => by
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simp [q, unitStep, hj.ne, hv t j hj]
      · simp only [q, unitStep, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
          hj, ite_true, smul_eq_mul, mul_one]
        have h1 : |v t j| ≤ ‖v‖ := by
          have := PiLp.norm_apply_le (v t) j
          rw [Real.norm_eq_abs] at this
          exact this.trans (norm_le_pi_norm v t)
        have := neg_abs_le (v t j)
        simp only [c]
        linarith
    have := vsub_mem_vectorSpan ℝ hqv hq
    simpa using this

theorem finrank_stepSpace {I : Fin k → ℕ} (hI : IsSymbol d I) :
    Module.finrank ℝ (stepSpace d I) = (d + 2) * k - ∑ t, I t := by
  let T := {p : Fin k × Fin (d + 1) // (p.2 : ℕ) + 1 < I p.1}
  let π : Amb d k →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun y p => y p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker π = stepSpace d I := by
    ext y
    simp only [LinearMap.mem_ker, π]
    constructor
    · intro h t j hj
      exact congrFun h ⟨(t, j), hj⟩
    · intro h
      funext p
      exact h p.1.1 p.1.2 p.2
  have hrange : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    refine ⟨fun t => WithLp.toLp 2 fun j => if h : (j : ℕ) + 1 < I t then w ⟨(t, j), h⟩ else 0,
      ?_⟩
    funext p
    obtain ⟨⟨t, j⟩, h⟩ := p
    change (if h' : (j : ℕ) + 1 < I t then w ⟨(t, j), h'⟩ else 0) = w ⟨(t, j), h⟩
    simp only [h, ↓reduceDIte]
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange, hker, finrank_top, Module.finrank_fintype_fun_eq_card] at hrn
  have hamb : Module.finrank ℝ (Amb d k) = k * (d + 1) := by
    simp [Module.finrank_pi_fintype]
  have hT : Fintype.card T = ∑ t, (I t - 1) := by
    simp only [T, Fintype.card_subtype]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hIt := hI t
    simp only [mem_Icc] at hIt
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun j : Fin (d + 1) => (j : ℕ) + 1 < I t) =
        (Finset.univ.filter fun j : Fin (d + 1) => (j : ℕ) < I t - 1) := by
      ext j; simp; omega
    rw [this, Fin.card_filter_val_lt]
    omega
  have hsum : ∑ t, I t = ∑ t, (I t - 1) + k := by
    have h1 : ∑ t, I t = ∑ t, (I t - 1 + 1) := Finset.sum_congr rfl fun t _ => by
      have := hI t
      simp only [mem_Icc] at this
      omega
    rw [h1, Finset.sum_add_distrib]
    simp
  have hle : ∑ t, (I t - 1) ≤ k * (d + 1) := by
    calc ∑ t, (I t - 1) ≤ ∑ _t : Fin k, (d + 1) := Finset.sum_le_sum fun t _ => by
            have := hI t; simp only [mem_Icc] at this; omega
      _ = k * (d + 1) := by simp
  rw [hamb] at hrn
  rw [hsum]
  have : (d + 2) * k = k * (d + 1) + k := by ring
  omega

/-- **Dimension of the cones** (arXiv:1509.02959, Section 3.2):
`dim C^S_I(σ) = (d + 2) k − (i_1 + ⋯ + i_k)`. -/
theorem coneDim_cone (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) : coneDim (cone (d := d) σ I S) = (d + 2) * k - ∑ t, I t := by
  let e := LinearEquiv.ofBijective (stepMap (d := d) σ S) (bijective_stepMap σ S)
  have : cone (d := d) σ I S = e.symm '' stepCone d I := by
    rw [cone_eq_preimage, LinearEquiv.image_symm_eq_preimage]
    rfl
  rw [this, coneDim_image_linearEquiv, coneDim, vectorSpan_stepCone, finrank_stepSpace hI]

/-! ### The action of `W_k` -/

theorem chain_wkAct (g : Wk k) (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (x : Amb d k)
    (n : ℕ) : chain (g.right * σ) (fun t => S t + Multiplicative.toAdd g.left (g.right (σ t)))
      (wkAct g x) n = chain σ S x n := by
  rcases n with _ | n
  · rfl
  · simp only [chain]
    split_ifs with h
    · simp only [wkAct, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, ← signFlip_add]
      rw [add_assoc, zmod2_add_self, add_zero]
    · rfl

/-- **The action of `W_k` on the cones** (arXiv:1509.02959, Section 3.3): for `g = β ⋊ π`,
`g · C^S_I(σ) = C^{S'}_I(πσ)` with `s'_t = s_t + β_{π σ_t}`. -/
theorem wkAct_image_cone (g : Wk k) (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ)
    (S : Fin k → ZMod 2) :
    wkAct g '' cone (d := d) σ I S =
      cone (g.right * σ) I (fun t => S t + Multiplicative.toAdd g.left (g.right (σ t))) := by
  have hinv : ∀ y : Amb d k, wkAct g (wkAct g⁻¹ y) = y := fun y => by
    rw [← isGroupAct_wkAct.mul, mul_inv_cancel, isGroupAct_wkAct.one]
  have hinv' : ∀ y : Amb d k, wkAct g⁻¹ (wkAct g y) = y := fun y => by
    rw [← isGroupAct_wkAct.mul, inv_mul_cancel, isGroupAct_wkAct.one]
  rw [Set.image_eq_preimage_of_inverse hinv' hinv]
  ext y
  simp only [mem_preimage, cone, mem_ofPred_eq]
  have := fun n => chain_wkAct (d := d) g σ S (wkAct g⁻¹ y) n
  simp only [hinv] at this
  simp only [this]

/-- `π · C^S_I(σ) = C^S_I(πσ)` (formula (3.1) of arXiv:1509.02959). -/
theorem wkAct_perm_image_cone (π σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    wkAct (Wk.perm π) '' cone (d := d) σ I S = cone (π * σ) I S := by
  rw [wkAct_image_cone]
  simp [Wk.perm]

/-- `ε_r · C^S_I(σ) = C^{S'}_I(σ)`, where `S'` changes the sign at the position `σ⁻¹(r)` of the
column `r` (formula (3.2) of arXiv:1509.02959 reads the index of `ε` as a position; the two
agree for `σ = id`). -/
theorem wkAct_flip_image_cone (r : Fin k) (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ)
    (S : Fin k → ZMod 2) :
    wkAct (Wk.flip r) '' cone (d := d) σ I S = cone σ I (S + Pi.single (σ.symm r) 1) := by
  rw [wkAct_image_cone]
  simp only [Wk.flip, one_mul, toAdd_ofAdd, Equiv.Perm.one_apply]
  congr 1
  funext t
  simp only [Pi.add_apply]
  congr 1
  by_cases h : σ t = r
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'
    exact h (by rw [h', Equiv.apply_symm_apply])

end HyperplaneEOT.Strata
