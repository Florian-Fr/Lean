module

public import TopComb.WreathSquareSpectral.InvolutionCochains

/-!
# The cohomology of equivariant cochains for a free involution

Let `K` be a simplicial set with a labelled involution, `t` a linear involution of an
`𝔽₂`-vector space `M` and `f = δℓ` the cocycle of the labels. The equivariant cocycles modulo the
coboundaries of equivariant cochains are computed from the cohomology of `K`:

* `TopComb.WreathSquareSpectral.exists_power_smul`: if the cohomology of `K` with coefficients in
  `M` vanishes in the degrees `1, …, N`, every equivariant cocycle of degree `n ≤ N` is cohomologous
  to `fⁿ · u` for an element `u ∈ M` with `t u = u`;
* `TopComb.WreathSquareSpectral.isEquivariantCobd_power_smul_iff`: for `1 ≤ n ≤ N + 1` the cocycle
  `fⁿ · u` is the coboundary of an equivariant cochain if and only if `u = m + t m` for some `m`;
* `TopComb.WreathSquareSpectral.isEquivariantCobd_of_lt`: if the cohomology vanishes in the degrees
  `> N` and `f^{N+1}` is the coboundary of an invariant cochain, every equivariant cocycle of degree
  `> N` is the coboundary of an equivariant cochain;
* `TopComb.WreathSquareSpectral.TopEvaluation`: in the degree `N` with an evaluation
  `H^N(K; M) ≅ M`, the equivariant cocycles are classified by `M / (1 + t) M`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet TauCeti

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)

local notation "𝔽" => ZMod 2

variable {K : SSet.{0}} (I : LabelledInvolution K) {M : Type} [AddCommGroup M] [Module 𝔽 M]
  (t : M →ₗ[𝔽] M)

/-- The powers `fⁿ` of the cocycle `f = δℓ`, as functions on the simplices. -/
def stepPower (n : ℕ) : K _⦋n⦌ → 𝔽 := match n with
  | 0 => fun _ ↦ 1
  | n + 1 => stepMul I n (stepPower n)

/-- The cochain `fⁿ · u`. -/
def powerSmul (n : ℕ) : M →ₗ[𝔽] (K _⦋n⦌ → M) where
  toFun u σ := stepPower I n σ • u
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

theorem powerSmul_succ (n : ℕ) (u : M) :
    powerSmul I (n + 1) u = stepMul I n (powerSmul I n u) :=
  funext fun σ ↦ mul_smul (I.step σ) (stepPower I n (K.δ 0 σ)) u

theorem powerSmul_zero (u : M) : powerSmul I 0 u = fun _ ↦ u := funext fun _ ↦ one_smul 𝔽 u

theorem valueCobd_powerSmul (n : ℕ) (u : M) : valueCobd K M n (powerSmul I n u) = 0 := by
  induction n with
  | zero =>
    rw [powerSmul_zero]
    refine funext fun σ ↦ (Fin.sum_univ_two (f := fun _ : Fin 2 ↦ u)).trans (add_self_eq_zero' u)
  | succ n ih => rw [powerSmul_succ, valueCobd_stepMul, ih, map_zero]

theorem stepPower_eq (n : ℕ) : stepPower I n = powerSmul I n (1 : 𝔽) :=
  funext fun _ ↦ (mul_one _).symm

theorem valueCobd_stepPower (n : ℕ) : valueCobd K 𝔽 n (stepPower I n) = 0 := by
  rw [stepPower_eq, valueCobd_powerSmul]

theorem stepPower_map (n : ℕ) (σ : K _⦋n⦌) : stepPower I n (I.map.app _ σ) = stepPower I n σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change I.step _ * stepPower I n (K.δ 0 (I.map.app _ σ)) = I.step σ * stepPower I n (K.δ 0 σ)
    rw [I.step_map, Steenrod.δ_app, ih]

variable {t}

theorem twist_powerSmul (n : ℕ) (u : M) :
    twist I t n (powerSmul I n u) = powerSmul I n (t u) := funext fun σ ↦ by
  change t (stepPower I n (I.map.app _ σ) • u) = _
  rw [map_smul, stepPower_map]
  rfl

variable (t) in
/-- The cochain is the coboundary of an equivariant cochain; in degree zero, it is zero. -/
def IsEquivariantCobd {n : ℕ} (c : K _⦋n⦌ → M) : Prop := match n, c with
  | 0, c => c = 0
  | n + 1, c => ∃ w : K _⦋n⦌ → M, twist I t _ w = w ∧ valueCobd K M n w = c

variable {I}

theorem isEquivariantCobd_zero {n : ℕ} : IsEquivariantCobd I t (0 : K _⦋n⦌ → M) := by
  cases n with
  | zero => exact rfl
  | succ n => exact ⟨0, map_zero _, map_zero _⟩

theorem IsEquivariantCobd.add {n : ℕ} {c d : K _⦋n⦌ → M} (hc : IsEquivariantCobd I t c)
    (hd : IsEquivariantCobd I t d) : IsEquivariantCobd I t (c + d) := by
  cases n with
  | zero => rw [show c = 0 from hc, show d = 0 from hd, add_zero]; exact rfl
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := hc
    obtain ⟨v, hv, rfl⟩ := hd
    exact ⟨w + v, by rw [map_add, hw, hv], map_add _ _ _⟩

theorem IsEquivariantCobd.stepMul {n : ℕ} {c : K _⦋n⦌ → M} (hc : IsEquivariantCobd I t c) :
    IsEquivariantCobd I t (stepMul I n c) := by
  cases n with
  | zero => rw [show c = 0 from hc, map_zero]; exact isEquivariantCobd_zero
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := hc
    exact ⟨WreathSquareSpectral.stepMul I n w, by rw [twist_stepMul, hw], valueCobd_stepMul I w⟩

/-- The cohomology of `K` with coefficients in `M` vanishes in degree `n + 1`. -/
def AcyclicAt (K : SSet.{0}) (M : Type) [AddCommGroup M] [Module 𝔽 M] (n : ℕ) : Prop :=
  ∀ c : K _⦋n + 1⦌ → M, valueCobd K M (n + 1) c = 0 → ∃ b, valueCobd K M n b = c

/-- The cocycles of degree zero are constant. -/
def ConstantCocycles (K : SSet.{0}) (M : Type) [AddCommGroup M] [Module 𝔽 M] : Prop :=
  ∀ c : K _⦋0⦌ → M, valueCobd K M 0 c = 0 → ∃ m, c = fun _ ↦ m

theorem cochain_add_self {S : Type} (c : S → M) : c + c = 0 := funext fun _ ↦ add_self_eq_zero' _

/-- **Representatives in low degrees.** If the cohomology of `K` with coefficients in `M` vanishes
in the degrees `1, …, N`, every equivariant cocycle of degree `n ≤ N` is cohomologous to `fⁿ · u`
for an invariant element `u`. -/
theorem exists_power_smul (ht : ∀ m, t (t m) = m) (h₀ : ConstantCocycles K M) [Nonempty (K _⦋0⦌)]
    {N : ℕ} (hN : ∀ n < N, AcyclicAt K M n) {n : ℕ} (hn : n ≤ N) {c : K _⦋n⦌ → M}
    (hc : twist I t _ c = c) (hd : valueCobd K M n c = 0) :
    ∃ u, t u = u ∧ IsEquivariantCobd I t (c + powerSmul I n u) := by
  induction n with
  | zero =>
    obtain ⟨u, rfl⟩ := h₀ c hd
    refine ⟨u, congrFun hc (Classical.arbitrary _), ?_⟩
    rw [powerSmul_zero, cochain_add_self]
    exact rfl
  | succ n ih =>
    obtain ⟨b, hb⟩ := hN n hn c hd
    obtain ⟨b', h₁, h₂, w, hw, h₃⟩ := exists_step_of_cobd I ht hc hb
    obtain ⟨u, hu, h⟩ := ih (by omega) h₁ h₂
    refine ⟨u, hu, ?_⟩
    have h₄ : c + powerSmul I (n + 1) u =
        stepMul I n (b' + powerSmul I n u) + valueCobd K M n w := by
      rw [h₃, powerSmul_succ, map_add]
      abel
    rw [h₄]
    exact h.stepMul.add ⟨w, hw, rfl⟩

theorem isEquivariantCobd_power_smul_norm (ht : ∀ m, t (t m) = m) (n : ℕ) (m : M) :
    IsEquivariantCobd I t (powerSmul I (n + 1) (m + t m)) := by
  induction n with
  | zero =>
    refine ⟨(fun _ ↦ m) + labelMul I 0 (fun _ ↦ m + t m), ?_, ?_⟩
    · have h : twist I t 0 (fun _ ↦ m + t m) = fun _ ↦ m + t m := funext fun _ ↦ by
        rw [twist_apply, map_add, ht, add_comm]
      rw [map_add, twist_labelMul, h]
      refine funext fun σ ↦ ?_
      change t m + (labelMul I 0 (fun _ ↦ m + t m) σ + (m + t m)) =
        m + labelMul I 0 (fun _ ↦ m + t m) σ
      generalize labelMul I 0 (fun _ ↦ m + t m) σ = z
      calc t m + (z + (m + t m)) = m + z + (t m + t m) := by abel
        _ = m + z := by rw [add_self_eq_zero', add_zero]
    · have h (u : M) : valueCobd K M 0 (fun _ ↦ u) = 0 :=
        (congrArg _ (powerSmul_zero I u).symm).trans (valueCobd_powerSmul I 0 u)
      rw [map_add, valueCobd_labelMul, h, h, map_zero, add_zero, zero_add, powerSmul_succ,
        powerSmul_zero]
  | succ n ih =>
    rw [powerSmul_succ]
    exact ih.stepMul

/-- **The coboundaries among the representatives.** If the cohomology of `K` with coefficients in
`M` vanishes in the degrees `1, …, n`, the cocycle `fⁿ⁺¹ · u` is the coboundary of an equivariant
cochain if and only if `u = m + t m` for some `m`. -/
theorem isEquivariantCobd_power_smul_iff (ht : ∀ m, t (t m) = m) (h₀ : ConstantCocycles K M)
    [Nonempty (K _⦋0⦌)] {n : ℕ} (hN : ∀ i < n, AcyclicAt K M i) {u : M} (hu : t u = u) :
    IsEquivariantCobd I t (powerSmul I (n + 1) u) ↔ ∃ m, u = m + t m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ isEquivariantCobd_power_smul_norm ht n m⟩
  have hp (n : ℕ) : twist I t n (powerSmul I n u) = powerSmul I n u := by rw [twist_powerSmul, hu]
  induction n with
  | zero =>
    obtain ⟨w, hw, h⟩ := h
    rw [powerSmul_succ] at h
    obtain ⟨b, hb, h'⟩ := exists_norm_of_step I (hp 0) (valueCobd_powerSmul I 0 u) hw h.symm
    obtain ⟨m, rfl⟩ := h₀ b hb
    rw [powerSmul_zero] at h'
    exact ⟨m, congrFun h' (Classical.arbitrary _)⟩
  | succ n ih =>
    obtain ⟨w, hw, h⟩ := h
    rw [powerSmul_succ] at h
    obtain ⟨b, hb, h'⟩ := exists_norm_of_step I (hp _) (valueCobd_powerSmul I _ u) hw h.symm
    obtain ⟨v, rfl⟩ := hN n (by omega) b hb
    refine ih (fun i hi ↦ hN i (by omega)) ⟨v + twist I t _ v, ?_, ?_⟩
    · rw [map_add, twist_twist I t ht, add_comm]
    · rw [map_add, valueCobd_twist, h']

/-! ### High degrees -/

/-- The product `a ∪ c` by front and back faces. -/
def cupSmul {p s n : ℕ} (h : p + s = n) (a : K _⦋p⦌ → 𝔽) (c : K _⦋s⦌ → M) : K _⦋n⦌ → M :=
  fun σ ↦ a (simplexFront p (by omega) σ) • c (simplexBack p s h.le σ)

theorem valueCobd_cupSmul {p s n : ℕ} (h : p + s = n) (a : K _⦋p⦌ → 𝔽) (c : K _⦋s⦌ → M) :
    valueCobd K M n (cupSmul h a c) =
      cupSmul (by omega : p + 1 + s = n + 1) (valueCobd K 𝔽 p a) c +
        cupSmul (by omega : p + (s + 1) = n + 1) a (valueCobd K M s c) := by
  refine cochain_ext_dual fun f ↦ ?_
  have h₁ {p s n : ℕ} (h : p + s = n) (a : K _⦋p⦌ → 𝔽) (c : K _⦋s⦌ → M) :
      f ∘ cupSmul h a c = (diagonalProduct K).cochain (k := 𝔽) h a (f ∘ c) :=
    funext fun σ ↦ map_smul f _ _
  have h₂ (c d : K _⦋n + 1⦌ → M) : f ∘ (c + d) = f ∘ c + f ∘ d := funext fun _ ↦ map_add f _ _
  rw [← valueCobd_comp_linear, h₂, h₁, h₁, h₁, valueCobd_eq_simplexCobd]
  refine (valueCobd_eq_simplexCobd _).trans ?_
  refine (PairProduct.cobd_cochain (diagonalProduct K) h a (f ∘ c)).trans (congrArg _ ?_)
  refine (neg_one_pow_smul (M := K _⦋n + 1⦌ → 𝔽) p _).trans (congrArg _ ?_)
  exact (valueCobd_eq_simplexCobd (K := K) (f ∘ c)).symm.trans
    (valueCobd_comp_linear (K := K) f c)

theorem cupSmul_stepPower_succ {p s n : ℕ} (h : p + s = n) (c : K _⦋s⦌ → M) :
    cupSmul (by omega : p + 1 + s = n + 1) (stepPower I (p + 1)) c =
      stepMul I n (cupSmul h (stepPower I p) c) := funext fun σ ↦ by
  change (I.step _ * stepPower I p _) • c _ = I.step σ • stepPower I p _ • c _
  rw [mul_smul]
  have h₁ : K.δ 0 (simplexFront (p + 1) (by omega) σ) = simplexFront p (by omega) (K.δ 0 σ) :=
    map_map_eq (SimplexCategory.δ_comp_subinterval_zero (p := p) (n := n) 0 0 rfl
      (by omega)) σ
  have h₂ : firstVertex (simplexFront (p + 1) (by omega) σ) = firstVertex σ :=
    map_map_eq_map (Steenrod.vtx_comp _ rfl) σ
  have h₃ : firstVertex (K.δ 0 (simplexFront (p + 1) (by omega) σ)) = firstVertex (K.δ 0 σ) := by
    rw [h₁]
    exact map_map_eq_map (Steenrod.vtx_comp _ rfl) (K.δ 0 σ)
  have h₄ : simplexBack (p + 1) s (by omega) σ = simplexBack p s h.le (K.δ 0 σ) :=
    (map_map_eq_map (SimplexCategory.subinterval_comp_δ_of_le 0 (Nat.zero_le _) h.le) σ).symm
  rw [h₄, h₁]
  refine congrArg (· • _) ?_
  change I.label _ + I.label _ = I.label _ + I.label _
  rw [h₂, h₃]

/-- **High degrees.** If the cohomology of `K` with coefficients in `M` vanishes in the degrees
`> N` and `f^{N+1}` is the coboundary of an invariant cochain, every equivariant cocycle of degree
`> N` is the coboundary of an equivariant cochain. -/
theorem isEquivariantCobd_of_lt (ht : ∀ m, t (t m) = m) {N : ℕ}
    (hN : ∀ n ≥ N, AcyclicAt K M n) {g : K _⦋N⦌ → 𝔽} (hg : ∀ σ, g (I.map.app _ σ) = g σ)
    (hg' : valueCobd K 𝔽 N g = stepPower I (N + 1)) {s : ℕ}
    (hs : N < s) {c : K _⦋s⦌ → M} (hc : twist I t _ c = c) (hd : valueCobd K M s c = 0) :
    IsEquivariantCobd I t c := by
  have hcup {p n : ℕ} (h : p + s = n) (a : K _⦋p⦌ → 𝔽) (ha : ∀ σ, a (I.map.app _ σ) = a σ) :
      twist I t n (cupSmul h a c) = cupSmul h a c := funext fun σ ↦ by
    change t (a (simplexFront p _ (I.map.app _ σ)) • c (K.map _ (I.map.app _ σ))) = _
    rw [map_smul, simplexFront_app, ha]
    refine congrArg (a _ • ·) (Eq.trans (congrArg (fun σ ↦ t (c σ)) ?_)
      (congrFun hc (simplexBack p s h.le σ)))
    exact (NatTrans.naturality_apply I.map (SimplexCategory.subinterval p s h.le).op σ).symm
  have key (p : ℕ) : ∀ n (h : p + s = n),
      IsEquivariantCobd I t (cupSmul h (stepPower I p) c) → IsEquivariantCobd I t c := by
    induction p with
    | zero =>
      intro n h h'
      obtain rfl : s = n := by omega
      have e : cupSmul h (stepPower I 0) c = c := funext fun σ ↦ by
        change (1 : 𝔽) • c _ = c σ
        rw [one_smul, simplexBack, SimplexCategory.subinterval_zero_eq_id, op_id,
          Functor.map_id_apply]
      rwa [e] at h'
    | succ p ih =>
      rintro n h h'
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨p + s, by omega⟩
      have h₀ : p + s = n := by omega
      refine ih n h₀ ?_
      obtain ⟨w, hw, e⟩ := h'
      rw [cupSmul_stepPower_succ h₀] at e
      have hd' : valueCobd K M n (cupSmul h₀ (stepPower I p) c) = 0 := by
        rw [valueCobd_cupSmul, valueCobd_stepPower, hd]
        refine funext fun σ ↦ (congrArg₂ (· + ·) (zero_smul 𝔽 _) (smul_zero _)).trans (add_zero _)
      obtain ⟨b, hb, e'⟩ := exists_norm_of_step I (hcup h₀ _ (stepPower_map I p)) hd' hw e.symm
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨v, rfl⟩ := hN n (by omega) b hb
      refine ⟨v + twist I t _ v, ?_, ?_⟩
      · rw [map_add, twist_twist I t ht, add_comm]
      · rw [map_add, valueCobd_twist, e']
  refine key (N + 1) (N + s + 1) (by omega) ⟨cupSmul rfl g c, hcup rfl g hg, ?_⟩
  rw [valueCobd_cupSmul, hg', hd]
  refine funext fun σ ↦ (congrArg (_ + ·) (smul_zero _)).trans (add_zero _)

/-! ### The top degree -/

theorem valueCobd_add_twist {n : ℕ} (w : K _⦋n⦌ → M) :
    valueCobd K M n (w + twist I t _ w) =
      valueCobd K M n w + twist I t _ (valueCobd K M n w) := by
  rw [map_add, valueCobd_twist]

theorem isEquivariantCobd_add_twist (ht : ∀ m, t (t m) = m) {n : ℕ} (w : K _⦋n⦌ → M) :
    IsEquivariantCobd I t (valueCobd K M n w + twist I t _ (valueCobd K M n w)) :=
  ⟨w + twist I t _ w, by rw [map_add, twist_twist I t ht, add_comm], valueCobd_add_twist w⟩

variable (I t) in
/-- An isomorphism `H^{n+1}(K; M) ≅ M` that is compatible with the involutions, on the level of
cochains. -/
structure TopEvaluation (n : ℕ) where
  /-- The evaluation of a cochain. -/
  eval : (K _⦋n + 1⦌ → M) →ₗ[𝔽] M
  /-- A cocycle with a given evaluation. -/
  lift : M →ₗ[𝔽] (K _⦋n + 1⦌ → M)
  cobd_lift : ∀ m, valueCobd K M (n + 1) (lift m) = 0
  eval_lift : ∀ m, eval (lift m) = m
  eval_cobd : ∀ w, eval (valueCobd K M n w) = 0
  eval_twist : ∀ c, valueCobd K M (n + 1) c = 0 → eval (twist I t _ c) = t (eval c)
  exists_cobd : ∀ c, valueCobd K M (n + 1) c = 0 → eval c = 0 → ∃ w, valueCobd K M n w = c

namespace TopEvaluation

variable {n : ℕ} (V : TopEvaluation I t n)

/-- The equivariant cocycle `b + T b` for a cocycle `b` with a given evaluation. -/
def normCochain : M →ₗ[𝔽] (K _⦋n + 1⦌ → M) := V.lift + twist I t _ ∘ₗ V.lift

theorem normCochain_apply (m : M) : V.normCochain m = V.lift m + twist I t _ (V.lift m) := rfl

theorem twist_normCochain (ht : ∀ m, t (t m) = m) (m : M) :
    twist I t _ (V.normCochain m) = V.normCochain m := by
  rw [normCochain_apply, map_add, twist_twist I t ht]
  exact add_comm _ _

theorem cobd_normCochain (m : M) : valueCobd K M _ (V.normCochain m) = 0 := by
  rw [normCochain_apply, valueCobd_add_twist, V.cobd_lift, map_zero, add_zero]

theorem eval_normCochain (m : M) : V.eval (V.normCochain m) = m + t m := by
  rw [normCochain_apply, map_add, V.eval_twist _ (V.cobd_lift m), V.eval_lift]

/-- If the product with `f` vanishes, every equivariant cocycle of the top degree is cohomologous to
a cocycle `b + T b`. -/
theorem exists_normCochain (ht : ∀ m, t (t m) = m) {c : K _⦋n + 1⦌ → M} (hc : twist I t _ c = c)
    (hd : valueCobd K M _ c = 0) (h : IsEquivariantCobd I t (stepMul I _ c)) :
    ∃ m, IsEquivariantCobd I t (c + V.normCochain m) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨b, hb, rfl⟩ := exists_norm_of_step I hc hd hu h.symm
  obtain ⟨w, hw⟩ := V.exists_cobd (b + V.lift (V.eval b))
    (by rw [map_add, hb, V.cobd_lift, add_zero])
    (by rw [map_add, V.eval_lift, add_self_eq_zero'])
  refine ⟨V.eval b, ?_⟩
  have h₁ : b + twist I t _ b + V.normCochain (V.eval b) =
      valueCobd K M n w + twist I t _ (valueCobd K M n w) := by
    rw [hw, normCochain_apply, map_add]
    abel
  rw [h₁]
  exact isEquivariantCobd_add_twist ht w

/-- **The kernel in the top degree**: `b + T b` is the coboundary of an equivariant cochain if and
only if the evaluation of `b` lies in `(1 + t) M`. -/
theorem isEquivariantCobd_normCochain_iff (ht : ∀ m, t (t m) = m)
    (h : ∀ c : K _⦋n + 1⦌ → M, twist I t _ c = c → valueCobd K M _ c = 0 →
      IsEquivariantCobd I t (stepMul I _ c)) (m : M) :
    IsEquivariantCobd I t (V.normCochain m) ↔ ∃ m', m = m' + t m' := by
  constructor
  · rintro ⟨u, hu, hu'⟩
    have h₁ := exists_equivariant_of_norm I (b := V.lift m) hu hu'.symm
    have h₂ : valueCobd K M _ (V.lift m + valueCobd K M n (labelMul I n u)) = 0 := by
      rw [map_add, V.cobd_lift, valueCobd_valueCobd, add_zero]
    obtain ⟨m', w, -, hw⟩ := V.exists_normCochain ht h₁ h₂ (h _ h₁ h₂)
    have h₃ := congrArg V.eval hw
    rw [V.eval_cobd, map_add, map_add, V.eval_lift, V.eval_cobd, add_zero,
      V.eval_normCochain] at h₃
    exact ⟨m', eq_of_add_eq_zero' h₃.symm⟩
  · rintro ⟨m', rfl⟩
    obtain ⟨w, hw⟩ := V.exists_cobd (twist I t _ (V.lift m') + V.lift (t m'))
      (by rw [map_add, valueCobd_twist, V.cobd_lift, V.cobd_lift, map_zero, add_zero])
      (by rw [map_add, V.eval_lift, V.eval_twist _ (V.cobd_lift _), V.eval_lift,
        add_self_eq_zero'])
    have h₁ : V.normCochain (m' + t m') =
        valueCobd K M n w + twist I t _ (valueCobd K M n w) := by
      rw [hw, normCochain_apply, map_add, map_add, map_add, twist_twist I t ht]
      abel
    rw [h₁]
    exact isEquivariantCobd_add_twist ht w

end TopEvaluation

end TopComb.WreathSquareSpectral
